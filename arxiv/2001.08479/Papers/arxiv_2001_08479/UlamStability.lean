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
import PaperLib.Analysis.IntegralEquation.Volterra.PsiFractionalGronwall
import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferComposition
import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferInversion
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Ulam Stability Results for Generalized Hilfer Implicit FDEs

Formalizes Section 5 (`main.tex:617–836`) of `arXiv:2001.08479v1` (Mali and Kucche, 2020) under
standard Lean axioms: perturbation characterizations (`Remark 5.1`), unconditional Cauchy integral
existence/uniqueness (`existsUnique_cauchyIntegralSolution`), classical $\nu = 0$ uplift,
`Theorem 5.2`, `Remark 5.3`, `Theorem 5.4`, `Remark 5.5`,
and Section 5 counterexamples (`main.tex:759, 786`).
-/

public section

namespace Papers.arxiv_2001_08479

open Filter Function MeasureTheory PsiHilfer Set
open scoped Topology

/-! ### 1. Perturbation Characterizations (Remark 5.1) -/

private lemma residual_iff_perturbation_aux (D F R : ℝ → ℝ) (s : Set ℝ) :
    (∀ t ∈ s, |D t - F t| ≤ R t) ↔
      ∃ w : ℝ → ℝ, (∀ t ∈ s, |w t| ≤ R t) ∧ ∀ t ∈ s, D t = F t + w t :=
  ⟨fun h ↦ ⟨fun t ↦ D t - F t, h, fun _ _ ↦ (add_sub_cancel _ _).symm⟩,
    fun ⟨w, hw, heq⟩ t ht ↦ by
      have hs : D t - F t = w t := by linarith [heq t ht]
      rw [hs]; exact hw t ht⟩

/-- **Remark 5.1 (`main.tex:665–673`)**, pointwise perturbation form for `\eqref{ed1}`. -/
theorem ulam_residual_iff_exists_perturbation (μ ν a b ε : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (z : ℝ → ℝ) :
    (∀ t ∈ Ioo a b, |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) ↔
      ∃ w : ℝ → ℝ, (∀ t ∈ Ioo a b, |w t| ≤ ε) ∧ ∀ t ∈ Ioo a b,
        psiHilferDerivOrder 2 μ ν a φ z t =
          f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t) + w t :=
  residual_iff_perturbation_aux _ _ (fun _ ↦ ε) (Ioo a b)

/-- Pointwise perturbation characterization for the Ulam–Hyers–Rassias inequality `\eqref{ed3}`. -/
theorem ulam_rassias_residual_iff_exists_perturbation (μ ν a b ε : ℝ) (φ : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (χ z : ℝ → ℝ) :
    (∀ t ∈ Ioo a b, |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) ↔
      ∃ w : ℝ → ℝ, (∀ t ∈ Ioo a b, |w t| ≤ ε * χ t) ∧ ∀ t ∈ Ioo a b,
        psiHilferDerivOrder 2 μ ν a φ z t =
          f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t) + w t :=
  residual_iff_perturbation_aux _ _ (fun t ↦ ε * χ t) (Ioo a b)

private lemma weighted_residual_iff_aux {μ ν a b : ℝ} {φ R : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hR : ContinuousOn R (Ioc a b)) (hz : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ z)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hDz : ∃ Dz : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ Dz ∧
      EqOn (psiHilferDerivOrder 2 μ ν a φ z) Dz (Ioo a b)) :
    (∀ t ∈ Ioo a b, |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ R t) ↔
      ∃ w : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w ∧
        (∀ t ∈ Ioc a b, |w t| ≤ R t) ∧ ∀ t ∈ Ioo a b,
          psiHilferDerivOrder 2 μ ν a φ z t =
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t) + w t := by
  refine ⟨fun h ↦ ?_, fun ⟨w, _, hw, heq⟩ t ht ↦ ?_⟩
  · obtain ⟨Dz, hDz_mem, hDz_eq⟩ := hDz
    let w : ℝ → ℝ := fun t ↦ Dz t - f t (z t) (Dz t)
    have hw_mem := hDz_mem.sub ((mapsWeightedSpace_def _ a b φ f).mp hMap z Dz hz hDz_mem)
    have hle_oo : ∀ t ∈ Ioo a b, |w t| ≤ R t := fun t ht ↦ by
      dsimp only [w]; rw [← hDz_eq ht]; exact h t ht
    refine ⟨w, hw_mem, fun t ht ↦ ?_, fun t ht ↦ by
      dsimp only [w]; rw [← hDz_eq ht, add_sub_cancel]⟩
    rcases ht.2.eq_or_lt with rfl | htb
    · have hsub := nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Ioc_self)
      have hc := (continuous_abs.comp_continuousOn (hw_mem.continuousOn_Ioc hφ) _ ⟨hab, le_rfl⟩)
      exact le_of_tendsto_of_tendsto (hc.mono_left hsub) ((hR _ ⟨hab, le_rfl⟩).mono_left hsub)
        (eventually_of_mem (Ioo_mem_nhdsLT hab) hle_oo)
    · exact hle_oo t ⟨ht.1, htb⟩
  · have hsub : psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t) = w t := by linarith [heq t ht]
    rw [hsub]; exact hw t (Ioo_subset_Ioc_self ht)

/-- **Remark 5.1 (`main.tex:665–673`)**, weighted-space form in
$C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$. -/
theorem ulam_residual_iff_exists_weighted_perturbation {μ ν a b ε : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {z : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hz : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ z)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hDz : ∃ Dz : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ Dz ∧
      EqOn (psiHilferDerivOrder 2 μ ν a φ z) Dz (Ioo a b)) :
    (∀ t ∈ Ioo a b, |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε) ↔
      ∃ w : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w ∧
        (∀ t ∈ Ioc a b, |w t| ≤ ε) ∧ ∀ t ∈ Ioo a b,
          psiHilferDerivOrder 2 μ ν a φ z t =
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t) + w t :=
  weighted_residual_iff_aux hab hφ continuousOn_const hz hMap hDz

/-- Weighted-space perturbation characterization in $C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$ for
the Ulam–Hyers–Rassias inequality `\eqref{ed3}`. -/
theorem ulam_rassias_residual_iff_exists_weighted_perturbation {μ ν a b ε : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ z : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hχ : ContinuousOn χ (Icc a b)) (hz : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ z)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hDz : ∃ Dz : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ Dz ∧
      EqOn (psiHilferDerivOrder 2 μ ν a φ z) Dz (Ioo a b)) :
    (∀ t ∈ Ioo a b, |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t) ↔
      ∃ w : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w ∧
        (∀ t ∈ Ioc a b, |w t| ≤ ε * χ t) ∧ ∀ t ∈ Ioo a b,
          psiHilferDerivOrder 2 μ ν a φ z t =
            f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t) + w t :=
  weighted_residual_iff_aux hab hφ (continuousOn_const.mul (hχ.mono Ioc_subset_Icc_self))
    hz hMap hDz

/-! ### 2. Cauchy Initial-Mode Integral Solution Engine -/

/-- Singular initial-mode profile generated by the second-order $\varphi$-Hilfer FTC. -/
noncomputable def initialModeProfile (μ ν a : ℝ) (φ : ℝ → ℝ) (c₀ c₁ t : ℝ) : ℝ :=
  c₁ * ((φ t - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν)) +
    c₀ * ((φ t - φ a) ^ (hilferXi μ ν - 2) / Real.Gamma (hilferXi μ ν - 1))

theorem initialModeProfile_def (μ ν a : ℝ) (φ : ℝ → ℝ) (c₀ c₁ t : ℝ) :
    initialModeProfile μ ν a φ c₀ c₁ t =
      c₁ * ((φ t - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν)) +
        c₀ * ((φ t - φ a) ^ (hilferXi μ ν - 2) / Real.Gamma (hilferXi μ ν - 1)) := by rfl

@[simp] theorem initialModeProfile_apply (μ ν a : ℝ) (φ : ℝ → ℝ) (c₀ c₁ t : ℝ) :
    initialModeProfile μ ν a φ c₀ c₁ t =
      c₁ * ((φ t - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν)) +
        c₀ * ((φ t - φ a) ^ (hilferXi μ ν - 2) / Real.Gamma (hilferXi μ ν - 1)) := by rfl

theorem memPsiWeightedContinuousOn_initialModeProfile (μ ν a b : ℝ) {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn a b φ) (c₀ c₁ : ℝ) :
    MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ (initialModeProfile μ ν a φ c₀ c₁) := by
  have h₁ := memPsiWeightedContinuousOn_sub_rpow_smul (γ := 2 - hilferXi μ ν) (δ := hilferXi μ ν)
    hφ (by linarith) (c₁ / Real.Gamma (hilferXi μ ν))
  have h₂ := memPsiWeightedContinuousOn_sub_rpow_smul (γ := 2 - hilferXi μ ν)
    (δ := hilferXi μ ν - 1) hφ (by linarith) (c₀ / Real.Gamma (hilferXi μ ν - 1))
  refine (h₁.add h₂).congr fun t _ ↦ ?_
  dsimp only [smul_eq_mul]
  rw [initialModeProfile_apply, show hilferXi μ ν - 1 - 1 = hilferXi μ ν - 2 by ring]; ring

private lemma memPsiWeightedContinuousOn_abs {γ a b : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScaleOn a b φ) (hu : MemPsiWeightedContinuousOn γ a b φ u) :
    MemPsiWeightedContinuousOn γ a b φ (fun t ↦ |u t|) := by
  obtain ⟨g, hg, hgu⟩ := (memPsiWeightedContinuousOn_iff).mp hu
  exact (memPsiWeightedContinuousOn_iff).mpr ⟨fun t ↦ |g t|, continuous_abs.comp_continuousOn hg,
    fun t ht ↦ by dsimp only; rw [hgu t ht, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (hφ.sub_pos ht) γ)]⟩

private lemma sub_rpow_le_on_Icc {a b α t : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (hφ : IsPsiScaleOn a b φ) (hα : 0 ≤ α) (ht : t ∈ Icc a b) :
    (φ t - φ a) ^ α ≤ (φ b - φ a) ^ α :=
  have hm := (hφ.strictMonoOn hab).monotoneOn
  Real.rpow_le_rpow (sub_nonneg.mpr (hm ⟨le_rfl, hab⟩ ht ht.1))
    (sub_le_sub_right (hm ht ⟨hab, le_rfl⟩ ht.2) (φ a)) hα

/-- **Unconditional Cauchy-type Volterra existence and uniqueness** on
$C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$ for arbitrary $(c_0, c_1)$, $K \ge 0$,
and $0 \le L < 1$. -/
theorem existsUnique_cauchyIntegralSolution {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (c₀ c₁ : ℝ) :
    ∃! y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ, ∀ t ∈ Ioc a b,
      y t = initialModeProfile μ ν a φ c₀ c₁ t +
        psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t := by
  set ξ := hilferXi μ ν; set γ := 2 - ξ; set M := K / (1 - L)
  have hμ_pos : 0 < μ := by linarith
  have hξ1_pos : 0 < ξ - 1 := sub_pos.mpr (one_lt_hilferXi hμ_lo hμ_hi hν₀)
  have hγ_lt : γ < 1 := by dsimp only [γ]; linarith
  have hM : 0 ≤ M := div_nonneg hK (sub_pos.mpr hL₁).le
  let X := PsiWeightedContinuousMap γ a b φ ℝ
  have hInit := memPsiWeightedContinuousOn_initialModeProfile μ ν a b hφ c₀ c₁
  have hg_mem : ∀ y : X, MemPsiWeightedContinuousOn γ a b φ (fun s ↦ implicitSlope f s (y s)) :=
    fun y ↦ memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip
      (y.memPsiWeightedContinuousOn hφ)
  let T : X → X := fun y ↦ PsiWeightedContinuousMap.ofMem hab hφ
    (hInit.add (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hμ_pos hγ_lt hab hφ
      (hg_mem y)))
  have hT_apply : ∀ (y : X) {t : ℝ}, t ∈ Ioc a b → T y t = initialModeProfile μ ν a φ c₀ c₁ t +
      psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t :=
    fun y _ ht ↦ PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht
  have hiter : ∀ (n : ℕ) (y₁ y₂ : X) {t : ℝ}, t ∈ Ioc a b →
      |(φ t - φ a) ^ γ * (T^[n] y₁ t - T^[n] y₂ t)| ≤
        (M ^ n * Real.Gamma (ξ - 1) / Real.Gamma ((n : ℝ) * μ + (ξ - 1))) *
          (φ t - φ a) ^ ((n : ℝ) * μ) * ‖y₁ - y₂‖ := by
    intro n; induction n with
    | zero =>
      intro y₁ y₂ t ht
      have hle := ((y₁ - y₂).norm_le_iff hab hφ (norm_nonneg _)).mp le_rfl t ht
      rw [PsiWeightedContinuousMap.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (hφ.sub_pos ht) γ)] at hle
      simpa [div_self (Real.Gamma_pos_of_pos hξ1_pos).ne', abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (hφ.sub_pos ht) γ)] using hle
    | succ n ih =>
      intro y₁ y₂ t ht
      set u₁ := T^[n] y₁; set u₂ := T^[n] y₂; set δ := (n : ℝ) * μ + (ξ - 1)
      have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
      set C_n := M ^ n * Real.Gamma (ξ - 1) / Real.Gamma δ
      let hint := fun {u : ℝ → ℝ} (hu : MemPsiWeightedContinuousOn γ a b φ u) ↦
        psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hμ_pos hγ_lt hab hφ hu
          (Ioc_subset_Icc_self ht)
      have hsub_eq : T u₁ t - T u₂ t = psiRiemannLiouvilleIntegral μ a φ
          (fun s ↦ implicitSlope f s (u₁ s) - implicitSlope f s (u₂ s)) t := by
        rw [hT_apply u₁ ht, hT_apply u₂ ht, add_sub_add_left_eq_sub]
        exact (psiRiemannLiouvilleIntegral_sub (hint (hg_mem u₁)) (hint (hg_mem u₂))).symm
      have hp_int := hint (memPsiWeightedContinuousOn_sub_rpow_smul (γ := γ) (δ := δ) hφ
        (by dsimp only [γ, δ]; linarith [show 0 ≤ (n : ℝ) * μ by positivity]) (M * C_n * ‖y₁ - y₂‖))
      have hI_le : |T u₁ t - T u₂ t| ≤ (Real.Gamma δ / Real.Gamma (μ + δ) *
          (φ t - φ a) ^ (μ + δ - 1)) * (M * C_n * ‖y₁ - y₂‖) := by
        rw [hsub_eq, ← Real.norm_eq_abs]
        refine (norm_psiRiemannLiouvilleIntegral_le_integral_norm hμ_pos hφ
          (Ioc_subset_Icc_self ht)).trans ((psiRiemannLiouvilleIntegral_mono_on hμ_pos hφ
          (Ioc_subset_Icc_self ht) (hint (memPsiWeightedContinuousOn_abs hφ
            ((hg_mem u₁).sub (hg_mem u₂)))) hp_int fun s hs ↦ ?_).trans_eq ?_)
        · have hs_oc : s ∈ Ioc a b := ⟨hs.1, hs.2.le.trans ht.2⟩
          have hs_pos := hφ.sub_pos hs_oc
          have hih := ih y₁ y₂ hs_oc
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos γ)] at hih
          have hmul := mul_le_mul_of_nonneg_left hih (Real.rpow_pos_of_pos hs_pos (-γ)).le
          have h1 : (φ s - φ a) ^ (-γ) * ((φ s - φ a) ^ γ * |u₁ s - u₂ s|) = |u₁ s - u₂ s| := by
            rw [← mul_assoc, ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          have h2 : (φ s - φ a) ^ (-γ) * (C_n * (φ s - φ a) ^ ((n : ℝ) * μ) * ‖y₁ - y₂‖) =
              (φ s - φ a) ^ (δ - 1) * (C_n * ‖y₁ - y₂‖) := by
            rw [show δ - 1 = -γ + (n : ℝ) * μ by dsimp only [γ, δ]; ring, Real.rpow_add hs_pos]
            ring
          have hu_le : |u₁ s - u₂ s| ≤ (φ s - φ a) ^ (δ - 1) * (C_n * ‖y₁ - y₂‖) := by
            simpa [u₁, u₂, C_n, δ, h1, h2] using hmul
          change |implicitSlope f s (u₁ s) - implicitSlope f s (u₂ s)| ≤ _
          exact (abs_implicitSlope_sub_le hL₀ hL₁ hLip hs_oc _ _).trans
            ((mul_le_mul_of_nonneg_left hu_le hM).trans_eq (by dsimp only [smul_eq_mul]; ring))
        · rw [psiRiemannLiouvilleIntegral_sub_rpow_smul hμ_pos hδ_pos hab hφ ht, smul_eq_mul]
      have ht_pos := hφ.sub_pos ht
      rw [Function.iterate_succ_apply' T n y₁, Function.iterate_succ_apply' T n y₂,
        abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos γ)]
      refine (mul_le_mul_of_nonneg_left hI_le (Real.rpow_pos_of_pos ht_pos γ).le).trans_eq ?_
      have hrpow_mul : (φ t - φ a) ^ γ * (φ t - φ a) ^ (μ + δ - 1) =
          (φ t - φ a) ^ (((n + 1 : ℕ) : ℝ) * μ) := by
        rw [← Real.rpow_add ht_pos]; congr 1; dsimp only [γ, δ]; push_cast; ring
      have hgam : μ + δ = ((n + 1 : ℕ) : ℝ) * μ + (ξ - 1) := by dsimp only [δ]; push_cast; ring
      rw [show (φ t - φ a) ^ γ * ((Real.Gamma δ / Real.Gamma (μ + δ) * (φ t - φ a) ^ (μ + δ - 1)) *
          (M * C_n * ‖y₁ - y₂‖)) = M * C_n * (Real.Gamma δ / Real.Gamma (μ + δ)) *
          ((φ t - φ a) ^ γ * (φ t - φ a) ^ (μ + δ - 1)) * ‖y₁ - y₂‖ by ring,
        hrpow_mul, hgam, pow_succ']
      dsimp only [C_n]; field_simp [(Real.Gamma_pos_of_pos hδ_pos).ne']
  set R := M * (φ b - φ a) ^ μ; have hba_pos := hφ.sub_pos ⟨hab, le_rfl⟩
  let q : ℕ → ℝ := fun n ↦ R ^ n * Real.Gamma (ξ - 1) / Real.Gamma (μ * (n : ℝ) + (ξ - 1))
  have hq_tend : Tendsto q atTop (𝓝 0) := by
    simpa [q, mul_div_right_comm] using
      ((Real.hasSum_mittagLeffler hμ_pos (ξ - 1) R).summable.tendsto_atTop_zero).mul_const
        (Real.Gamma (ξ - 1))
  obtain ⟨n, hn_lt⟩ := (hq_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hqn_nn : 0 ≤ q n := div_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hM
    (Real.rpow_pos_of_pos hba_pos μ).le) n) (Real.Gamma_pos_of_pos hξ1_pos).le)
    (Real.Gamma_pos_of_pos (by positivity)).le
  have hTn_contr : ContractingWith (Real.toNNReal (q n)) (T^[n]) := by
    refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hqn_nn, NNReal.coe_one]; linarith,
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [Real.coe_toNNReal _ hqn_nn, dist_eq_norm, dist_eq_norm,
      (T^[n] y₁ - T^[n] y₂).norm_le_iff hab hφ (mul_nonneg hqn_nn (norm_nonneg _))]
    intro t ht; rw [PsiWeightedContinuousMap.sub_apply, smul_eq_mul, Real.norm_eq_abs]
    have hpow_le : (φ t - φ a) ^ ((n : ℝ) * μ) ≤ ((φ b - φ a) ^ μ) ^ n := by
      rw [← Real.rpow_natCast ((φ b - φ a) ^ μ) n, ← Real.rpow_mul hba_pos.le, mul_comm μ (n : ℝ)]
      exact sub_rpow_le_on_Icc hab.le hφ (by positivity) (Ioc_subset_Icc_self ht)
    refine (hiter n y₁ y₂ ht).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      hpow_le (div_nonneg (mul_nonneg (pow_nonneg hM n) (Real.Gamma_pos_of_pos hξ1_pos).le)
        (Real.Gamma_pos_of_pos (by positivity)).le)) (norm_nonneg _)).trans_eq ?_)
    dsimp only [q, R]; rw [mul_pow, show (n : ℝ) * μ = μ * (n : ℝ) by ring]; ring
  let y_star := hTn_contr.fixedPoint (T^[n])
  have hfp : T y_star = y_star := hTn_contr.isFixedPt_fixedPoint_iterate
  refine ⟨y_star, fun t ht ↦ ?_, fun y hy ↦ ?_⟩
  · conv_lhs => rw [← hfp]
    exact hT_apply y_star ht
  · have hy_fp : IsFixedPt T y :=
      PsiWeightedContinuousMap.ext_Ioc hab hφ fun t ht ↦ by rw [hT_apply y ht, hy t ht]
    exact hTn_contr.fixedPoint_unique (hy_fp.iterate n)

/-- Classical solution upgrade at $\nu = 0$: for arbitrary $(c_0, c_1)$, the Cauchy integral
solution satisfies `IsImplicitFDESolution μ 0 a b φ f`. -/
theorem exists_isImplicitFDESolution_zero_type_with_initialModes {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (c₀ c₁ : ℝ) :
    ∃ y : ℝ → ℝ, IsImplicitFDESolution μ 0 a b φ f y ∧ ∀ t ∈ Ioc a b,
      y t = initialModeProfile μ 0 a φ c₀ c₁ t +
        psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t := by
  obtain ⟨Y, hY, -⟩ := existsUnique_cauchyIntegralSolution hab hφ hμ_lo hμ_hi.le le_rfl
    hK hL₀ hL₁ hMap hLip c₀ c₁
  set g : ℝ → ℝ := fun s ↦ implicitSlope f s (Y s)
  have hg_mem := memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip
    (Y.memPsiWeightedContinuousOn hφ)
  let y : ℝ → ℝ := fun t ↦ initialModeProfile μ 0 a φ c₀ c₁ t +
    psiRiemannLiouvilleIntegral μ a φ g t
  have hg_congr : EqOn (fun s ↦ implicitSlope f s (y s)) g (Ioc a b) := fun s hs ↦ by
    dsimp only [g, y]; rw [← hY s hs]
  refine ⟨y, ?_, fun t ht ↦ by
    dsimp only [y]; rw [psiRiemannLiouvilleIntegral_congr
      (fun s hs ↦ (hg_congr ⟨hs.1, hs.2.le.trans ht.2⟩).symm)]⟩
  rw [isImplicitFDESolution_def]
  have hμ_pos : 0 < μ := by linarith
  have h2μ_pos : 0 < 2 - μ := by linarith
  have hγ_lt : 2 - hilferXi μ 0 < 1 := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le le_rfl
  obtain ⟨hcomp_eq, hu_Ig_lim0, hu_Ig_lim1, hu_Ig_diff, ζ, hζ, d₂, hd₂_mem, hd₂_eq⟩ :=
    psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral hμ_lo hμ_hi le_rfl zero_le_one hγ_lt
      hab hφ hg_mem (Or.inl rfl)
  set Ig := psiRiemannLiouvilleIntegral μ a φ g
  have hInit := memPsiWeightedContinuousOn_initialModeProfile μ 0 a b hφ c₀ c₁
  have hIg_mem := memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hμ_pos hγ_lt hab hφ hg_mem
  set u := unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ 0) a φ y
  set u_Ig := unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ 0) a φ Ig
  set p : ℝ → ℝ := fun t ↦ c₀ + c₁ * (φ t - φ a)
  have hu_eq : ∀ t ∈ Ioc a b, u t = p t + u_Ig t := by
    intro t ht; have ht_cc := Ioc_subset_Icc_self ht
    change unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ 0) a φ y t =
      p t + unitalPsiRiemannLiouvilleIntegral (2 - hilferParamOrder 2 μ 0) a φ Ig t
    rw [show 2 - hilferXi μ 0 = 2 - μ by rw [hilferXi_zero_right],
      show 2 - hilferParamOrder 2 μ 0 = 2 - μ by rw [hilferParamOrder_zero_right],
      unitalPsiRiemannLiouvilleIntegral_of_pos h2μ_pos,
      unitalPsiRiemannLiouvilleIntegral_of_pos h2μ_pos]
    set m₁ : ℝ → ℝ := fun s ↦ (φ s - φ a) ^ (μ - 1) • (c₁ / Real.Gamma μ)
    set m₀ : ℝ → ℝ := fun s ↦ (φ s - φ a) ^ ((μ - 1) - 1) • (c₀ / Real.Gamma (μ - 1))
    have hm₁ : MemPsiWeightedContinuousOn (2 - hilferXi μ 0) a b φ m₁ :=
      memPsiWeightedContinuousOn_sub_rpow_smul (δ := μ) hφ (by rw [hilferXi_zero_right]; linarith) _
    have hm₀ : MemPsiWeightedContinuousOn (2 - hilferXi μ 0) a b φ m₀ :=
      memPsiWeightedContinuousOn_sub_rpow_smul (δ := μ - 1) hφ
        (by rw [hilferXi_zero_right]; linarith) _
    let hint2 := fun {w : ℝ → ℝ} (hw : MemPsiWeightedContinuousOn (2 - hilferXi μ 0) a b φ w) ↦
      psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn h2μ_pos hγ_lt hab hφ hw ht_cc
    have hm10 : MemPsiWeightedContinuousOn (2 - hilferXi μ 0) a b φ (m₁ + m₀) := hm₁.add hm₀
    have hy_split : y = (m₁ + m₀) + Ig := by
      ext s; dsimp only [y, m₁, m₀, Ig, Pi.add_apply, smul_eq_mul]
      rw [initialModeProfile_apply, hilferXi_zero_right, show μ - 1 - 1 = μ - 2 by ring]; ring
    rw [hy_split, psiRiemannLiouvilleIntegral_add (hint2 hm10) (hint2 hIg_mem),
      psiRiemannLiouvilleIntegral_add (hint2 hm₁) (hint2 hm₀),
      psiRiemannLiouvilleIntegral_sub_rpow_smul h2μ_pos hμ_pos hab hφ ht,
      psiRiemannLiouvilleIntegral_sub_rpow_smul h2μ_pos (by linarith : 0 < μ - 1) hab hφ ht]
    dsimp only [p]; rw [show 2 - μ + μ - 1 = 1 by ring, show 2 - μ + μ = 2 by ring,
      Real.rpow_one, show Real.Gamma 2 = 1 by simp, show 2 - μ + (μ - 1) - 1 = 0 by ring,
      show 2 - μ + (μ - 1) = 1 by ring, Real.rpow_zero, Real.Gamma_one, smul_eq_mul, smul_eq_mul]
    field_simp [(Real.Gamma_pos_of_pos hμ_pos).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < μ - 1)).ne']
    ring
  have hp_diff : ∀ t ∈ Ioo a b, HasDerivAt p (c₁ * deriv φ t) t := fun t ht ↦
    ((((hφ.hasDerivAt_on_Ioo ht).sub_const (φ a)).const_mul c₁).const_add c₀).congr_deriv (by simp)
  have hu_diff0 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ u t := fun t ht ↦
    ((hp_diff t ht).differentiableAt.add
      (by simpa using hu_Ig_diff 0 (by omega) t ht)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hu_eq s (Ioo_subset_Ioc_self hs))
  have hdu_eq : ∀ t ∈ Ioo a b, psiDeriv φ u t = c₁ + psiDeriv φ u_Ig t := fun t ht ↦ by
    have hp_d : psiDeriv φ p t = c₁ := by
      rw [psiDeriv_def, (hp_diff t ht).deriv, smul_eq_mul]
      field_simp [(hφ.deriv_pos_on_Ioo ht).ne']
    rw [psiDeriv_congr_on_Ioo (g := p + u_Ig) ht (fun s hs ↦ hu_eq s (Ioo_subset_Ioc_self hs)),
      psiDeriv_add (hp_diff t ht).differentiableAt
        (by simpa using hu_Ig_diff 0 (by omega) t ht), hp_d]
  have hu_diff1 : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (psiDeriv φ u) t := fun t ht ↦
    ((differentiableAt_const c₁).add
      (by simpa using hu_Ig_diff 1 (by omega) t ht)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hdu_eq s hs)
  have hd2_eq_Ig : ∀ t ∈ Ioo a b, iteratedPsiDeriv 2 φ u t = iteratedPsiDeriv 2 φ u_Ig t :=
    fun t ht ↦ by
      rw [iteratedPsiDeriv_two, iteratedPsiDeriv_two,
        psiDeriv_congr_on_Ioo (g := (fun _ ↦ c₁) + psiDeriv φ u_Ig) ht (fun s hs ↦ hdu_eq s hs),
        psiDeriv_add (differentiableAt_const c₁) (by simpa using hu_Ig_diff 1 (by omega) t ht),
        psiDeriv_const, zero_add]
  have hφ_lim : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) :=
    (hφ.continuousOn.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self))
  have hp_lim : Tendsto p (𝓝[>] a) (𝓝 c₀) := by
    simpa [p] using tendsto_const_nhds.add ((hφ_lim.sub_const (φ a)).const_mul c₁)
  refine ⟨(memHilferDomain_def μ 0 a b φ y).mpr ⟨hInit.add hIg_mem, hu_diff0, hu_diff1,
    ⟨c₀, by have h := hp_lim.add hu_Ig_lim0; rw [add_zero] at h
            exact h.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦ (hu_eq s hs).symm)⟩,
    ⟨c₁, by have h := (tendsto_const_nhds (x := c₁)).add hu_Ig_lim1; rw [add_zero] at h
            exact h.congr'
              (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun s hs ↦ (hdu_eq s hs).symm)⟩,
    ζ, hζ, d₂, hd₂_mem, fun t ht ↦ (hd2_eq_Ig t ht).trans (hd₂_eq ht)⟩, fun t ht ↦ ?_⟩
  have hDy : psiHilferDerivOrder 2 μ 0 a φ y t = g t := by
    have heq1 : unitalPsiRiemannLiouvilleIntegral ((1 - 0) * (((2 : ℕ) : ℝ) - μ)) a φ y = u := by
      dsimp only [u]; rw [hilferXi_zero_right, sub_zero, one_mul, Nat.cast_ofNat]
    have heq2 :
        unitalPsiRiemannLiouvilleIntegral ((1 - 0) * (((2 : ℕ) : ℝ) - μ)) a φ Ig = u_Ig := by
      dsimp only [u_Ig]; rw [hilferParamOrder_zero_right, sub_zero, one_mul, Nat.cast_ofNat]
    rw [psiHilferDerivOrder_def, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order, heq1,
      hd2_eq_Ig t ht, ← show psiHilferDerivOrder 2 μ 0 a φ Ig t = g t from hcomp_eq t ht,
      psiHilferDerivOrder_def, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order, heq2]
  rw [hDy, ← hg_congr (Ioo_subset_Ioc_self ht)]
  exact implicitSlope_fixed hL₀ hL₁ hLip (Ioo_subset_Ioc_self ht) (y t)

/-- Every classical solution `IsImplicitFDESolution` is an integral solution
`IsImplicitIntegralFDESolution` under hypothesis $(H1)$. -/
theorem IsImplicitFDESolution.isImplicitIntegralFDESolution {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hy : IsImplicitFDESolution μ ν a b φ f y) :
    IsImplicitIntegralFDESolution μ ν a b φ f y := by
  obtain ⟨hy_dom, hy_eq⟩ := (isImplicitFDESolution_def μ ν a b φ f y).mp hy
  obtain ⟨hy_mem, hdiff₀, hdiff₁, ⟨c₀, hlim₀⟩, ⟨c₁, hlim₁⟩, γ, hγ, d, hd_mem, hd_eq⟩ :=
    (memHilferDomain_def μ ν a b φ y).mp hy_dom
  set g : ℝ → ℝ := fun t ↦ implicitSlope f t (y t)
  rw [isImplicitIntegralFDESolution_def]
  refine ⟨c₀, c₁, g, memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip hy_mem,
    fun t ht ↦ implicitSlope_fixed hL₀ hL₁ hLip ht (y t), fun t ht ↦ ?_⟩
  have hftc := psiRiemannLiouvilleIntegral_psiHilferDerivOrder_two hμ_lo hμ_hi hν₀ hν₁ hab hφ
    hγ (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hy_mem
    (by simpa [← hilferXi_eq_hilferParamOrder] using hdiff₀)
    (by simpa [← hilferXi_eq_hilferParamOrder] using hdiff₁)
    (by simpa [← hilferXi_eq_hilferParamOrder] using hlim₀)
    (by simpa [← hilferXi_eq_hilferParamOrder] using hlim₁)
    hd_mem (by simpa [← hilferXi_eq_hilferParamOrder] using hd_eq) ht
  rw [psiRiemannLiouvilleIntegral_congr (fun s hs ↦
      (eq_implicitSlope_iff hL₀ hL₁ hLip (Ioo_subset_Ioc_self ⟨hs.1, hs.2.trans_le ht.2⟩)).mpr
        (hy_eq s ⟨hs.1, hs.2.trans_le ht.2⟩)), ← hilferXi_eq_hilferParamOrder] at hftc
  simp only [smul_eq_mul] at hftc; linarith

/-! ### 3. Fractional Derivative Regularity and Matched-Mode Volterra Error Inequality -/

/-- For any $z$ in `MemHilferDomain μ ν a b φ`, ${}^H\mathcal{D}_{a^+}^{\mu, \nu; \varphi, 2} z$
agrees on $(a, b)$ with a function $D \in C_{\eta; \varphi}([a, b]; \mathbb{R})$ ($\eta < 1$). -/
theorem exists_memPsiWeightedContinuousOn_psiHilferDeriv_of_memHilferDomain
    {μ ν a b : ℝ} {φ z : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hz : MemHilferDomain μ ν a b φ z) :
    ∃ η < 1, ∃ D : ℝ → ℝ, MemPsiWeightedContinuousOn η a b φ D ∧
      EqOn (psiHilferDerivOrder 2 μ ν a φ z) D (Ioo a b) := by
  obtain ⟨-, -, -, -, -, γ, hγ, d, hd_mem, hd_eq⟩ := (memHilferDomain_def μ ν a b φ z).mp hz
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · refine ⟨γ, hγ, d, hd_mem, fun t ht ↦ ?_⟩
    rw [psiHilferDerivOrder_def, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order,
      show ((1 - 0) * (((2 : ℕ) : ℝ) - μ)) = 2 - hilferXi μ 0 by
        rw [hilferXi_zero_right, sub_zero, one_mul, Nat.cast_ofNat]]
    exact hd_eq ht
  · have hν2μ : 0 < ν * (((2 : ℕ) : ℝ) - μ) := mul_pos hν_pos (by norm_num; linarith)
    refine ⟨γ, hγ, psiRiemannLiouvilleIntegral (ν * (((2 : ℕ) : ℝ) - μ)) a φ d,
      memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hν2μ hγ hab hφ hd_mem, fun t ht ↦ ?_⟩
    rw [psiHilferDerivOrder_def, show (1 - ν) * (((2 : ℕ) : ℝ) - μ) = 2 - hilferXi μ ν by
        rw [Nat.cast_ofNat, ← two_sub_hilferXi_eq], unitalPsiRiemannLiouvilleIntegral_of_pos hν2μ]
    exact psiRiemannLiouvilleIntegral_congr fun s hs ↦ hd_eq ⟨hs.1, hs.2.trans ht.2⟩

private lemma residual_to_slope_bound {a b K L : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    {s Dz y R : ℝ} (hs : s ∈ Ioc a b) (hres : |Dz - f s y Dz| ≤ R) (x : ℝ) :
    |Dz - implicitSlope f s x| ≤ (1 - L)⁻¹ * R + K / (1 - L) * |y - x| := by
  set g := implicitSlope f s x
  have hg_eq : g = f s x g := implicitSlope_fixed hL₀ hL₁ hLip hs x
  have h2 := (isImplicitLipschitzOn_def a b K L f).mp hLip s hs y x Dz g
  have hsum : (Dz - f s y Dz) + (f s y Dz - f s x g) = Dz - g := by linarith [hg_eq]
  have htri : |Dz - g| ≤ |Dz - f s y Dz| + |f s y Dz - f s x g| := by
    simpa [hsum] using abs_add_le (Dz - f s y Dz) (f s y Dz - f s x g)
  rw [show (1 - L)⁻¹ * R + K / (1 - L) * |y - x| = (R + K * |y - x|) / (1 - L) by ring,
    le_div_iff₀ (sub_pos.mpr hL₁)]
  linarith

private lemma cauchy_error_volterra_ineq {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {z : ℝ → ℝ} (R : ℝ → ℝ) (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ)
    (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hR_cont : ContinuousOn R (Icc a b)) (hz : MemHilferDomain μ ν a b φ z)
    (hres : ∀ t ∈ Ioo a b, |psiHilferDerivOrder 2 μ ν a φ z t -
      f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ R t) {c₀ c₁ : ℝ}
    (hlim₀ : Tendsto (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z) (𝓝[>] a) (𝓝 c₀))
    (hlim₁ : Tendsto (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z))
      (𝓝[>] a) (𝓝 c₁)) {y : ℝ → ℝ} (hy_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y)
    (hy_int : ∀ t ∈ Ioc a b, y t = initialModeProfile μ ν a φ c₀ c₁ t +
      psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t) :
    ∀ t ∈ Ioc a b, |z t - y t| ≤ (1 - L)⁻¹ * psiRiemannLiouvilleIntegral μ a φ R t +
      K / (1 - L) * psiRiemannLiouvilleIntegral μ a φ (fun s ↦ |z s - y s|) t := by
  have hμ_pos : 0 < μ := by linarith
  have hγ_lt := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀
  obtain ⟨η, hη, D, hD_mem, hD_eq⟩ :=
    exists_memPsiWeightedContinuousOn_psiHilferDeriv_of_memHilferDomain hab hφ hμ_hi hν₀ hz
  obtain ⟨hz_mem, hdiff₀, hdiff₁, -, -, γ₀, hγ₀, d₀, hd₀_mem, hd₀_eq⟩ :=
    (memHilferDomain_def μ ν a b φ z).mp hz
  set g_y : ℝ → ℝ := fun s ↦ implicitSlope f s (y s)
  have hgy_mem := memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip hy_mem
  have hDg_mem := (hD_mem.mono_weight hφ (le_max_left η (2 - hilferXi μ ν))).sub
    (hgy_mem.mono_weight hφ (le_max_right η (2 - hilferXi μ ν)))
  intro t ht; have ht_cc := Ioc_subset_Icc_self ht
  have hftc := psiRiemannLiouvilleIntegral_psiHilferDerivOrder_two hμ_lo hμ_hi hν₀ hν₁ hab hφ
    hγ₀ hγ_lt hz_mem (by simpa [← hilferXi_eq_hilferParamOrder] using hdiff₀)
    (by simpa [← hilferXi_eq_hilferParamOrder] using hdiff₁)
    (by simpa [← hilferXi_eq_hilferParamOrder] using hlim₀)
    (by simpa [← hilferXi_eq_hilferParamOrder] using hlim₁)
    hd₀_mem (by simpa [← hilferXi_eq_hilferParamOrder] using hd₀_eq) ht
  rw [psiRiemannLiouvilleIntegral_congr (fun s hs ↦ hD_eq ⟨hs.1, hs.2.trans_le ht.2⟩),
    ← hilferXi_eq_hilferParamOrder] at hftc
  simp only [smul_eq_mul] at hftc
  have hsub_eq : z t - y t = psiRiemannLiouvilleIntegral μ a φ (fun s ↦ D s - g_y s) t := by
    rw [show z t = initialModeProfile μ ν a φ c₀ c₁ t + psiRiemannLiouvilleIntegral μ a φ D t by
        rw [initialModeProfile_apply]; linarith, hy_int t ht, add_sub_add_left_eq_sub]
    exact (psiRiemannLiouvilleIntegral_sub
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hμ_pos hη hab hφ hD_mem ht_cc)
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hμ_pos hγ_lt hab hφ
        hgy_mem ht_cc)).symm
  have hR_int := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hμ_pos zero_lt_one
    hab hφ (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hφ hR_cont) ht_cc
  have hzy_int := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hμ_pos hγ_lt hab hφ
    (memPsiWeightedContinuousOn_abs hφ (hz_mem.sub hy_mem)) ht_cc
  rw [hsub_eq, ← Real.norm_eq_abs]
  refine (norm_psiRiemannLiouvilleIntegral_le_integral_norm hμ_pos hφ ht_cc).trans
    ((psiRiemannLiouvilleIntegral_mono_on hμ_pos hφ ht_cc
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hμ_pos (max_lt hη hγ_lt)
        hab hφ (memPsiWeightedContinuousOn_abs hφ hDg_mem) ht_cc)
      ((hR_int.smul (1 - L)⁻¹).add (hzy_int.smul (K / (1 - L)))) fun s hs ↦ ?_).trans_eq ?_)
  · have hs_oo : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    simpa [Real.norm_eq_abs, g_y] using residual_to_slope_bound hL₀ hL₁ hLip
      (Ioo_subset_Ioc_self hs_oo) (by rw [← hD_eq hs_oo]; exact hres s hs_oo) (y s)
  · rw [psiRiemannLiouvilleIntegral_add (hR_int.smul _) (hzy_int.smul _),
      psiRiemannLiouvilleIntegral_const_smul, psiRiemannLiouvilleIntegral_const_smul,
      smul_eq_mul, smul_eq_mul]

private lemma mittagLefflerOne_mono_nonneg {μ x y : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.mittagLefflerOne μ x ≤ Real.mittagLefflerOne μ y := by
  rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def,
    ← (Real.hasSum_mittagLeffler hμ 1 x).tsum_eq, ← (Real.hasSum_mittagLeffler hμ 1 y).tsum_eq]
  exact Summable.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy n)
    (Real.Gamma_pos_of_pos (by positivity)).le)
    (Real.hasSum_mittagLeffler hμ 1 x).summable (Real.hasSum_mittagLeffler hμ 1 y).summable

/-! ### 4. Theorems 5.2 & 5.4 and Remarks 5.3 & 5.5 -/

/-- Explicit Ulam–Hyers stability constant for `Theorem 5.2` (`\label{th6.1}`, `main.tex:786`,
incorporating $(1 - L)^{-1}$). -/
noncomputable def ulamHyersConst (μ ν a b K L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (φ b - φ a) ^ (μ + 2 - hilferXi μ ν) / ((1 - L) * Real.Gamma (μ + 1)) *
    Real.mittagLefflerOne μ (K / (1 - L) * (φ b - φ a) ^ μ)

theorem ulamHyersConst_def (μ ν a b K L : ℝ) (φ : ℝ → ℝ) :
    ulamHyersConst μ ν a b K L φ =
      (φ b - φ a) ^ (μ + 2 - hilferXi μ ν) / ((1 - L) * Real.Gamma (μ + 1)) *
        Real.mittagLefflerOne μ (K / (1 - L) * (φ b - φ a) ^ μ) := by rfl

theorem ulamHyersConst_pos {μ ν a b K L : ℝ} {φ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hK : 0 ≤ K) (hL₁ : L < 1) : 0 < ulamHyersConst μ ν a b K L φ := by
  have hba := hφ.sub_pos ⟨hab, le_rfl⟩; have h1L := sub_pos.mpr hL₁
  rw [ulamHyersConst_def]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hba _) (mul_pos h1L
    (Real.Gamma_pos_of_pos (by linarith)))) (Real.mittagLefflerOne_pos (by linarith)
    (mul_nonneg (div_nonneg hK h1L.le) (Real.rpow_pos_of_pos hba μ).le))

private lemma weighted_error_le_gronwall_aux {μ ν a b K L : ℝ} {φ R v : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {z y : ℝ → ℝ} {c₀ c₁ : ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L)
    (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hR_cont : ContinuousOn R (Icc a b))
    (hv_nn : ∀ t ∈ Icc a b, 0 ≤ v t) (hv_mono : MonotoneOn v (Icc a b))
    (hv_bd : ∀ t ∈ Ioc a b, (1 - L)⁻¹ * psiRiemannLiouvilleIntegral μ a φ R t ≤ v t)
    (hz : MemHilferDomain μ ν a b φ z) (hres : ∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t - f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ R t)
    (hlim₀ : Tendsto (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z) (𝓝[>] a) (𝓝 c₀))
    (hlim₁ : Tendsto (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z))
      (𝓝[>] a) (𝓝 c₁)) (hy_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y)
    (hy_int : ∀ t ∈ Ioc a b, y t = initialModeProfile μ ν a φ c₀ c₁ t +
      psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t) {t : ℝ}
    (ht : t ∈ Ioc a b) : |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤
      (φ b - φ a) ^ (2 - hilferXi μ ν) *
        (v t * Real.mittagLefflerOne μ (K / (1 - L) * (φ b - φ a) ^ μ)) := by
  have hμ_pos : 0 < μ := by linarith
  have hba := hφ.sub_pos ⟨hab, le_rfl⟩
  have hz_mem := ((memHilferDomain_def μ ν a b φ z).mp hz).1
  have hvolt := cauchy_error_volterra_ineq R hab hφ hμ_lo hμ_hi hν₀ hν₁ hL₀ hL₁ hMap hLip
    hR_cont hz hres hlim₀ hlim₁ hy_mem hy_int
  have hc_nn : 0 ≤ K / (1 - L) := div_nonneg hK (sub_pos.mpr hL₁).le
  have hgron := psi_fractional_gronwall_of_memPsiWeightedContinuousOn hab hφ hμ_pos
    (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hc_nn hv_nn hv_mono (fun _ _ ↦ abs_nonneg _)
    (memPsiWeightedContinuousOn_abs hφ (hz_mem.sub hy_mem))
    (fun r hr ↦ by linarith [hvolt r hr, hv_bd r hr]) ht
  have hml := mittagLefflerOne_mono_nonneg hμ_pos
    (mul_nonneg hc_nn (Real.rpow_pos_of_pos (hφ.sub_pos ht) μ).le) (mul_le_mul_of_nonneg_left
      (sub_rpow_le_on_Icc hab.le hφ hμ_pos.le (Ioc_subset_Icc_self ht)) hc_nn)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hφ.sub_pos ht) _)]
  exact mul_le_mul (sub_rpow_le_on_Icc hab.le hφ (two_sub_hilferXi_nonneg hμ_hi.le hν₁)
      (Ioc_subset_Icc_self ht))
    (hgron.trans (mul_le_mul_of_nonneg_left hml (hv_nn t (Ioc_subset_Icc_self ht))))
    (abs_nonneg _) (Real.rpow_pos_of_pos hba _).le

private lemma weighted_error_le_ulamHyersConst {μ ν a b K L ε : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {z y : ℝ → ℝ} {c₀ c₁ : ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L)
    (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hε : 0 < ε) (hz : MemHilferDomain μ ν a b φ z)
    (hres : ∀ t ∈ Ioo a b, |psiHilferDerivOrder 2 μ ν a φ z t -
      f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε)
    (hlim₀ : Tendsto (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z) (𝓝[>] a) (𝓝 c₀))
    (hlim₁ : Tendsto (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z))
      (𝓝[>] a) (𝓝 c₁)) (hy_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y)
    (hy_int : ∀ t ∈ Ioc a b, y t = initialModeProfile μ ν a φ c₀ c₁ t +
      psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t) :
    psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤
      ulamHyersConst μ ν a b K L φ * ε := by
  have h1L := sub_pos.mpr hL₁; have hba := hφ.sub_pos ⟨hab, le_rfl⟩
  have hGμ1 := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)
  set v₀ := ε * (φ b - φ a) ^ μ / ((1 - L) * Real.Gamma (μ + 1))
  have hv₀_nn : 0 ≤ v₀ := div_nonneg (mul_nonneg hε.le (Real.rpow_pos_of_pos hba μ).le)
    (mul_pos h1L hGμ1).le
  have hzy_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ (z - y) :=
    ((memHilferDomain_def μ ν a b φ z).mp hz).1.sub hy_mem
  rw [psiWeightedContinuousNorm_le_iff hφ hzy_mem
    (mul_nonneg (ulamHyersConst_pos (ν := ν) hab hφ hμ_lo hK hL₁).le hε.le)]
  intro t ht
  have hv_bd : ∀ r ∈ Ioc a b, (1 - L)⁻¹ * psiRiemannLiouvilleIntegral μ a φ (fun _ ↦ ε) r ≤ v₀ := by
    intro r hr
    rw [show (fun _ : ℝ ↦ ε) = ε • fun s ↦ (φ s - φ a) ^ ((1 : ℝ) - 1) from by ext s; simp,
      psiRiemannLiouvilleIntegral_const_smul,
      psiRiemannLiouvilleIntegral_sub_rpow (by linarith) zero_lt_one hab hφ hr,
      Real.Gamma_one, smul_eq_mul, show μ + 1 - 1 = μ by ring]
    have hpow := sub_rpow_le_on_Icc hab.le hφ (by linarith : 0 ≤ μ) (Ioc_subset_Icc_self hr)
    calc (1 - L)⁻¹ * (ε * (1 / Real.Gamma (μ + 1) * (φ r - φ a) ^ μ))
        ≤ (1 - L)⁻¹ * (ε * (1 / Real.Gamma (μ + 1) * (φ b - φ a) ^ μ)) := by gcongr
      _ = v₀ := by dsimp only [v₀]; field_simp [h1L.ne', hGμ1.ne']
  refine (weighted_error_le_gronwall_aux hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip
    continuousOn_const (fun _ _ ↦ hv₀_nn) monotoneOn_const hv_bd hz hres hlim₀ hlim₁
    hy_mem hy_int ht).trans_eq ?_
  rw [ulamHyersConst_def]; dsimp only [v₀]
  have hexp : (φ b - φ a) ^ (2 - hilferXi μ ν) * (φ b - φ a) ^ μ =
      (φ b - φ a) ^ (μ + 2 - hilferXi μ ν) := by rw [← Real.rpow_add hba]; congr 1; ring
  linear_combination ε * Real.mittagLefflerOne μ (K / (1 - L) * (φ b - φ a) ^ μ) /
    ((1 - L) * Real.Gamma (μ + 1)) * hexp

/-- **Theorem 5.2 (`\label{th6.1}`, `main.tex:676–787`)**: under hypothesis $(H1)$, the
$\varphi$-Hilfer implicit FDE `\eqref{eq1}` is Ulam–Hyers stable (unconditionally on $K$). -/
theorem isUlamHyersStable_of_lipschitz {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f) :
    IsUlamHyersStable μ ν a b φ f := by
  rw [isUlamHyersStable_def]
  refine ⟨ulamHyersConst μ ν a b K L φ, ulamHyersConst_pos hab hφ hμ_lo hK hL₁,
    fun ε hε z hz hres ↦ ?_⟩
  have hz_dom := (memHilferDomain_def μ ν a b φ z).mp hz
  obtain ⟨c₀, hlim₀⟩ := hz_dom.2.2.2.1; obtain ⟨c₁, hlim₁⟩ := hz_dom.2.2.2.2.1
  obtain ⟨Y, hY, -⟩ :=
    existsUnique_cauchyIntegralSolution hab hφ hμ_lo hμ_hi.le hν₀ hK hL₀ hL₁ hMap hLip c₀ c₁
  exact ⟨Y, (isImplicitIntegralFDESolution_def μ ν a b φ f Y).mpr ⟨c₀, c₁,
      fun s ↦ implicitSlope f s (Y s), memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁
        hMap hLip (Y.memPsiWeightedContinuousOn hφ),
      fun t ht ↦ implicitSlope_fixed hL₀ hL₁ hLip ht (Y t), hY⟩,
    weighted_error_le_ulamHyersConst hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip hε hz hres
      hlim₀ hlim₁ (Y.memPsiWeightedContinuousOn hφ) hY⟩

/-- Classical differential form of `Theorem 5.2` at $\nu = 0$. -/
theorem isUlamHyersStableClassical_zero_type_of_lipschitz {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) : IsUlamHyersStableClassical μ 0 a b φ f := by
  rw [isUlamHyersStableClassical_def]
  refine ⟨ulamHyersConst μ 0 a b K L φ, ulamHyersConst_pos hab hφ hμ_lo hK hL₁,
    fun ε hε z hz hres ↦ ?_⟩
  have hz_dom := (memHilferDomain_def μ 0 a b φ z).mp hz
  obtain ⟨c₀, hlim₀⟩ := hz_dom.2.2.2.1; obtain ⟨c₁, hlim₁⟩ := hz_dom.2.2.2.2.1
  obtain ⟨y, hy_sol, hy_int⟩ := exists_isImplicitFDESolution_zero_type_with_initialModes
    hab hφ hμ_lo hμ_hi hK hL₀ hL₁ hMap hLip c₀ c₁
  have hy_dom := (memHilferDomain_def μ 0 a b φ y).mp
    ((isImplicitFDESolution_def μ 0 a b φ f y).mp hy_sol).1
  exact ⟨y, hy_sol, weighted_error_le_ulamHyersConst hab hφ hμ_lo hμ_hi le_rfl zero_le_one
    hK hL₀ hL₁ hMap hLip hε hz hres hlim₀ hlim₁ hy_dom.1 hy_int⟩

/-- **Remark 5.3 (`main.tex:789–794`)**: Ulam–Hyers stability implies generalized Ulam–Hyers
stability via $\phi_f(\varepsilon) = C_f \varepsilon$. -/
theorem IsUlamHyersStable.isGeneralizedUlamHyersStable {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (h : IsUlamHyersStable μ ν a b φ f) :
    IsGeneralizedUlamHyersStable μ ν a b φ f := by
  obtain ⟨C_f, hC_pos, hstab⟩ := (isUlamHyersStable_def μ ν a b φ f).mp h
  exact (isGeneralizedUlamHyersStable_def μ ν a b φ f).mpr ⟨fun r ↦ C_f * r,
    (continuous_const.mul continuous_id).continuousOn, fun r hr ↦ mul_nonneg hC_pos.le hr,
    mul_zero C_f, hstab⟩

/-- **Remark 5.3 (`main.tex:789–794`)** under hypothesis $(H1)$. -/
theorem isGeneralizedUlamHyersStable_of_lipschitz {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f) :
    IsGeneralizedUlamHyersStable μ ν a b φ f :=
  (isUlamHyersStable_of_lipschitz hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁
    hMap hLip).isGeneralizedUlamHyersStable

/-- Explicit Ulam–Hyers–Rassias stability constant for `Theorem 5.4` (`\label{th6.2}`,
`main.tex:830`, incorporating $(1 - L)^{-1}$). -/
noncomputable def ulamHyersRassiasConst (μ ν a b K L K_star : ℝ) (φ : ℝ → ℝ) : ℝ :=
  K_star * ((φ b - φ a) ^ (2 - hilferXi μ ν) / (1 - L)) *
    Real.mittagLefflerOne μ (K / (1 - L) * (φ b - φ a) ^ μ)

theorem ulamHyersRassiasConst_def (μ ν a b K L K_star : ℝ) (φ : ℝ → ℝ) :
    ulamHyersRassiasConst μ ν a b K L K_star φ =
      K_star * ((φ b - φ a) ^ (2 - hilferXi μ ν) / (1 - L)) *
        Real.mittagLefflerOne μ (K / (1 - L) * (φ b - φ a) ^ μ) := by rfl

theorem ulamHyersRassiasConst_pos {μ ν a b K L K_star : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hK : 0 ≤ K) (hL₁ : L < 1) (hK_star : 0 < K_star) :
    0 < ulamHyersRassiasConst μ ν a b K L K_star φ := by
  have hba := hφ.sub_pos ⟨hab, le_rfl⟩; have h1L := sub_pos.mpr hL₁
  rw [ulamHyersRassiasConst_def]
  exact mul_pos (mul_pos hK_star (div_pos (Real.rpow_pos_of_pos hba _) h1L))
    (Real.mittagLefflerOne_pos (by linarith)
      (mul_nonneg (div_nonneg hK h1L.le) (Real.rpow_pos_of_pos hba μ).le))

private lemma weighted_error_le_ulamHyersRassiasConst {μ ν a b K L K_star ε : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ z y : ℝ → ℝ} {c₀ c₁ : ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L)
    (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hχ_cont : ContinuousOn χ (Icc a b))
    (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t) (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t) (hε : 0 < ε)
    (hz : MemHilferDomain μ ν a b φ z) (hres : ∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t - f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ ε * χ t)
    (hlim₀ : Tendsto (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z) (𝓝[>] a) (𝓝 c₀))
    (hlim₁ : Tendsto (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ z))
      (𝓝[>] a) (𝓝 c₁)) (hy_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y)
    (hy_int : ∀ t ∈ Ioc a b, y t = initialModeProfile μ ν a φ c₀ c₁ t +
      psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t) :
    ∀ t ∈ Ioc a b, |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)| ≤
      ε * ulamHyersRassiasConst μ ν a b K L K_star φ * χ t := by
  have h1L := sub_pos.mpr hL₁; let v : ℝ → ℝ := fun s ↦ (ε * K_star / (1 - L)) * χ s
  have hv_bd : ∀ r ∈ Ioc a b,
      (1 - L)⁻¹ * psiRiemannLiouvilleIntegral μ a φ (fun s ↦ ε * χ s) r ≤ v r := by
    intro r hr
    rw [show (fun s ↦ ε * χ s) = ε • χ from rfl, psiRiemannLiouvilleIntegral_const_smul,
      smul_eq_mul, inv_mul_eq_div]
    change (ε * psiRiemannLiouvilleIntegral μ a φ χ r) / (1 - L) ≤ (ε * K_star / (1 - L)) * χ r
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left (hχ_int r (Ioc_subset_Icc_self hr)) hε.le]) h1L.le
  intro t ht
  exact (weighted_error_le_gronwall_aux hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip
    (continuousOn_const.mul hχ_cont)
    (fun s hs ↦ mul_nonneg (div_nonneg (mul_pos hε hK_star).le h1L.le) (hχ_nn s hs))
    (fun s hs r hr hsr ↦ mul_le_mul_of_nonneg_left (hχ_mono hs hr hsr)
      (div_nonneg (mul_pos hε hK_star).le h1L.le))
    hv_bd hz hres hlim₀ hlim₁ hy_mem hy_int ht).trans_eq (by rw [ulamHyersRassiasConst_def]; ring)

/-- **Theorem 5.4 (`\label{th6.2}`, `main.tex:798–831`)**: under hypothesis $(H1)$ and
`\eqref{5.11}`, `\eqref{eq1}` is Ulam–Hyers–Rassias stable with respect to $\chi$. -/
theorem isUlamHyersRassiasStable_of_lipschitz {μ ν a b K L K_star : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ)
    (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hχ_cont : ContinuousOn χ (Icc a b)) (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t) :
    IsUlamHyersRassiasStable μ ν a b φ f χ := by
  rw [isUlamHyersRassiasStable_def]
  refine ⟨ulamHyersRassiasConst μ ν a b K L K_star φ,
    ulamHyersRassiasConst_pos hab hφ hμ_lo hK hL₁ hK_star, fun ε hε z hz hres ↦ ?_⟩
  have hz_dom := (memHilferDomain_def μ ν a b φ z).mp hz
  obtain ⟨c₀, hlim₀⟩ := hz_dom.2.2.2.1; obtain ⟨c₁, hlim₁⟩ := hz_dom.2.2.2.2.1
  obtain ⟨Y, hY, -⟩ :=
    existsUnique_cauchyIntegralSolution hab hφ hμ_lo hμ_hi.le hν₀ hK hL₀ hL₁ hMap hLip c₀ c₁
  exact ⟨Y, (isImplicitIntegralFDESolution_def μ ν a b φ f Y).mpr ⟨c₀, c₁,
      fun s ↦ implicitSlope f s (Y s), memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁
        hMap hLip (Y.memPsiWeightedContinuousOn hφ),
      fun t ht ↦ implicitSlope_fixed hL₀ hL₁ hLip ht (Y t), hY⟩,
    weighted_error_le_ulamHyersRassiasConst hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip
      hχ_cont hχ_nn hχ_mono hK_star hχ_int hε hz hres hlim₀ hlim₁
      (Y.memPsiWeightedContinuousOn hφ) hY⟩

/-- Classical differential form of `Theorem 5.4` at $\nu = 0$. -/
theorem isUlamHyersRassiasStableClassical_zero_type_of_lipschitz {μ a b K L K_star : ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hχ_cont : ContinuousOn χ (Icc a b)) (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t) :
    IsUlamHyersRassiasStableClassical μ 0 a b φ f χ := by
  rw [isUlamHyersRassiasStableClassical_def]
  refine ⟨ulamHyersRassiasConst μ 0 a b K L K_star φ,
    ulamHyersRassiasConst_pos hab hφ hμ_lo hK hL₁ hK_star, fun ε hε z hz hres ↦ ?_⟩
  have hz_dom := (memHilferDomain_def μ 0 a b φ z).mp hz
  obtain ⟨c₀, hlim₀⟩ := hz_dom.2.2.2.1; obtain ⟨c₁, hlim₁⟩ := hz_dom.2.2.2.2.1
  obtain ⟨y, hy_sol, hy_int⟩ := exists_isImplicitFDESolution_zero_type_with_initialModes
    hab hφ hμ_lo hμ_hi hK hL₀ hL₁ hMap hLip c₀ c₁
  have hy_dom := (memHilferDomain_def μ 0 a b φ y).mp
    ((isImplicitFDESolution_def μ 0 a b φ f y).mp hy_sol).1
  exact ⟨y, hy_sol, weighted_error_le_ulamHyersRassiasConst hab hφ hμ_lo hμ_hi le_rfl zero_le_one
    hK hL₀ hL₁ hMap hLip hχ_cont hχ_nn hχ_mono hK_star hχ_int hε hz hres hlim₀ hlim₁
    hy_dom.1 hy_int⟩

/-- **Remark 5.5 (`main.tex:833–835`)**: Ulam–Hyers–Rassias stability implies generalized
Ulam–Hyers–Rassias stability by specializing $\varepsilon = 1$. -/
theorem IsUlamHyersRassiasStable.isGeneralizedUlamHyersRassiasStable {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (h : IsUlamHyersRassiasStable μ ν a b φ f χ) :
    IsGeneralizedUlamHyersRassiasStable μ ν a b φ f χ := by
  obtain ⟨C_fχ, hC_pos, hstab⟩ := (isUlamHyersRassiasStable_def μ ν a b φ f χ).mp h
  refine (isGeneralizedUlamHyersRassiasStable_def μ ν a b φ f χ).mpr
    ⟨C_fχ, hC_pos, fun z hz hres ↦ ?_⟩
  obtain ⟨y, hy, hb⟩ := hstab 1 zero_lt_one z hz (by simpa only [one_mul] using hres)
  exact ⟨y, hy, fun t ht ↦ by simpa only [one_mul] using hb t ht⟩

/-- **Remark 5.5 (`main.tex:833–835`)** under the hypotheses of `Theorem 5.4`. -/
theorem isGeneralizedUlamHyersRassiasStable_of_lipschitz {μ ν a b K L K_star : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ)
    (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hχ_cont : ContinuousOn χ (Icc a b)) (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t) :
    IsGeneralizedUlamHyersRassiasStable μ ν a b φ f χ :=
  (isUlamHyersRassiasStable_of_lipschitz hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip
    hχ_cont hχ_nn hχ_mono hK_star hχ_int).isGeneralizedUlamHyersRassiasStable

/-! ### 5. Section 5 Counterexamples (`main.tex:759` and `main.tex:786`) -/

private lemma contDiff_two_memHilferDomain_caputo {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    MemHilferDomain (3 / 2) 1 0 1 id u := by
  have hsc := isPsiScaleOn_id zero_lt_one
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hilferXi_one_right, sub_self]
  have hu_eq : unitalPsiRiemannLiouvilleIntegral (2 - hilferXi (3 / 2) 1) 0 id u = u := by
    ext t; rw [h2ξ, unitalPsiRiemannLiouvilleIntegral_zero_order]
  have hu1 : ContDiff ℝ 1 (deriv u) := hu.deriv'
  exact (memHilferDomain_def _ _ _ _ _ _).mpr ⟨MemPsiWeightedContinuousOn.of_continuousOn
      (by rw [h2ξ]) hsc hu.continuous.continuousOn,
    fun _ _ ↦ by rw [hu_eq]; exact (hu.differentiable two_ne_zero).differentiableAt,
    fun _ _ ↦ by rw [hu_eq, psiDeriv_id]; exact (hu1.differentiable one_ne_zero).differentiableAt,
    ⟨u 0, by rw [hu_eq]; exact (hu.continuous.tendsto 0).mono_left nhdsWithin_le_nhds⟩,
    ⟨deriv u 0, by rw [hu_eq, psiDeriv_id]
                   exact ((hu.continuous_deriv (by norm_num)).tendsto 0).mono_left
                     nhdsWithin_le_nhds⟩,
    0, zero_lt_one, deriv (deriv u),
    MemPsiWeightedContinuousOn.of_continuousOn le_rfl hsc (hu1.continuous_deriv_one).continuousOn,
    fun _ _ ↦ by rw [hu_eq, iteratedPsiDeriv_two, psiDeriv_id, psiDeriv_id]⟩

private lemma psiHilferDerivOrder_caputo_three_halves (u : ℝ → ℝ) (t : ℝ) :
    psiHilferDerivOrder 2 (3 / 2) 1 0 id u t =
      psiRiemannLiouvilleIntegral (1 / 2) 0 id (deriv (deriv u)) t := by
  have h0 : unitalPsiRiemannLiouvilleIntegral ((1 - 1) * (((2 : ℕ) : ℝ) - 3 / 2)) 0 id u = u := by
    ext s; rw [sub_self, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order]
  rw [psiHilferDerivOrder_def, h0, iteratedPsiDeriv_two, psiDeriv_id, psiDeriv_id,
    show 1 * (((2 : ℕ) : ℝ) - 3 / 2) = 1 / 2 by norm_num,
    unitalPsiRiemannLiouvilleIntegral_of_pos (by norm_num)]

private lemma caputo_ex_lambda :
    nonlocalLambda (3 / 2) 1 0 1 id ![1] ![1] ![1 / 2] = 7 / 8 := by
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG3 : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  rw [nonlocalLambda_def, hilferXi_one_right, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, id_eq, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, hG2, show (2 : ℝ) + 1 = 3 by norm_num, hG3,
    show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num

private lemma psiRL_id_rpow {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : t ∈ Ioc 0 1) (c : ℝ) :
    psiRiemannLiouvilleIntegral α 0 id (fun s ↦ c * s ^ (β - 1)) t =
      c * (Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) := by
  rw [show (fun s : ℝ ↦ c * s ^ (β - 1)) = c • fun s ↦ (id s - id 0) ^ (β - 1) by ext s; simp,
    psiRiemannLiouvilleIntegral_const_smul,
    psiRiemannLiouvilleIntegral_sub_rpow hα hβ zero_lt_one (isPsiScaleOn_id zero_lt_one) ht,
    smul_eq_mul]; simp only [id_eq, sub_zero, mul_assoc]

private lemma gamma_ge_of_ge_one {s : ℝ} (hs : 1 ≤ s) : (1 / 16 : ℝ) ≤ Real.Gamma s := by
  have hs_pos : 0 < s := by linarith
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hb := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at hb; linarith
  have hexp2 : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, show (2 : ℝ) = (4 : ℕ) * (1 / 2) by norm_num, Real.exp_nat_mul]
    exact (inv_anti₀ (pow_pos (Real.exp_pos _) 4) ((pow_le_pow_left₀ (Real.exp_pos _).le
      hexp_half 4).trans_eq (by norm_num : (2 : ℝ) ^ 4 = 16))).trans_eq' (by norm_num)
  have hint : (1 / 16 : ℝ) ≤ ∫ x in Ioc 1 2, Real.exp (-x) * x ^ (s - 1) := by
    have hconst : (1 / 16 : ℝ) = ∫ _ in Ioc (1 : ℝ) 2, (1 / 16 : ℝ) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      ((Real.GammaIntegral_convergent hs_pos).mono_set (fun _ hx ↦ zero_lt_one.trans hx.1))
      measurableSet_Ioc fun x hx ↦ ?_
    exact (mul_le_mul (hexp2.trans (Real.exp_le_exp.mpr (by linarith [hx.2])))
      (Real.one_le_rpow hx.1.le (by linarith)) zero_le_one (Real.exp_pos (-x)).le).trans_eq'
      (by norm_num)
  rw [Real.Gamma_eq_integral hs_pos]
  exact hint.trans (setIntegral_mono_set (Real.GammaIntegral_convergent hs_pos)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
    (Eventually.of_forall fun _ hx ↦ zero_lt_one.trans hx.1))

/-- **Erratum 3, Part (a) (`main.tex:759`)**: matching nonlocal boundary values $y(b) = z(b)$ at
the right endpoint does **not** force $y(\tau_i) = z(\tau_i)$ or equality of the boundary
amplitudes $\tilde{A}_y = \tilde{A}_z$. -/
theorem sec5_proof_step_counterexample_boundary_amplitude :
    ∃ y z : ℝ → ℝ, ContDiff ℝ 2 y ∧ ContDiff ℝ 2 z ∧
      MemHilferDomain (3 / 2) 1 0 1 id y ∧ MemHilferDomain (3 / 2) 1 0 1 id z ∧
      y 0 = 0 ∧ z 0 = 0 ∧ nonlocalLambda (3 / 2) 1 0 1 id ![1] ![1] ![1 / 2] ≠ 0 ∧
      y 1 = nonlocalBoundaryFunctional 0 id ![1] ![1] ![1 / 2] y ∧
      z 1 = nonlocalBoundaryFunctional 0 id ![1] ![1] ![1 / 2] z ∧ y 1 = z 1 ∧
      y (![1 / 2] 0) ≠ z (![1 / 2] 0) ∧
      boundaryCoeff (3 / 2) 1 0 1 id ![1] ![1] ![1 / 2] (psiHilferDerivOrder 2 (3 / 2) 1 0 id y) ≠
        boundaryCoeff (3 / 2) 1 0 1 id ![1] ![1] ![1 / 2]
          (psiHilferDerivOrder 2 (3 / 2) 1 0 id z) := by
  let y : ℝ → ℝ := fun t ↦ 21 * t ^ 2 - 23 * t; let z : ℝ → ℝ := fun t ↦ 16 * t ^ 3 - 18 * t
  have hy_cd : ContDiff ℝ 2 y := by dsimp only [y]; fun_prop
  have hz_cd : ContDiff ℝ 2 z := by dsimp only [z]; fun_prop
  have hsc := isPsiScaleOn_id zero_lt_one
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG3 : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  have hG4 : Real.Gamma 4 = 6 := by simp [Nat.factorial]
  have hG5 : Real.Gamma 5 = 24 := by simp [Nat.factorial]
  have hrl : ∀ (a₁ a₂ : ℝ) (k₁ k₂ : ℕ),
      psiRiemannLiouvilleIntegral 1 0 id (fun s ↦ a₁ * s ^ k₁ - a₂ * s ^ k₂) (1 / 2) =
        a₁ * (Real.Gamma (k₁ + 1) / Real.Gamma (k₁ + 2)) * (1 / 2 : ℝ) ^ (k₁ + 1) -
          a₂ * (Real.Gamma (k₂ + 1) / Real.Gamma (k₂ + 2)) * (1 / 2 : ℝ) ^ (k₂ + 1) := by
    intro a₁ a₂ k₁ k₂
    have hint : ∀ (c : ℝ) (k : ℕ),
        PsiRiemannLiouvilleIntegrable 1 0 id (fun s ↦ c * s ^ k) (1 / 2) := fun c k ↦
      psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn zero_lt_one zero_lt_one
        zero_lt_one hsc (MemPsiWeightedContinuousOn.of_continuousOn le_rfl hsc (by fun_prop))
        ⟨by norm_num, by norm_num⟩
    have hterm : ∀ (c : ℝ) (k : ℕ),
        psiRiemannLiouvilleIntegral 1 0 id (fun s ↦ c * s ^ k) (1 / 2) =
          c * (Real.Gamma (k + 1) / Real.Gamma (k + 2)) * (1 / 2 : ℝ) ^ (k + 1) := by
      intro c k
      rw [show (fun s : ℝ ↦ c * s ^ k) = fun s ↦ c * s ^ (((k + 1 : ℕ) : ℝ) - 1) by
          ext s; rw [Nat.cast_add_one, add_sub_cancel_right, Real.rpow_natCast],
        psiRL_id_rpow zero_lt_one (by positivity) ⟨by norm_num, by norm_num⟩,
        show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring,
        show (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, Nat.cast_add_one]
    rw [show (fun s : ℝ ↦ a₁ * s ^ k₁ - a₂ * s ^ k₂) =
          (fun s ↦ a₁ * s ^ k₁) - (fun s ↦ a₂ * s ^ k₂) from rfl,
      psiRiemannLiouvilleIntegral_sub (hint a₁ k₁) (hint a₂ k₂), hterm, hterm]
  have hddy : deriv (deriv y) = fun _ ↦ 42 := by
    have h1 : deriv y = fun s ↦ 42 * s - 23 := by
      ext s; exact ((((hasDerivAt_pow 2 s).const_mul 21).sub
        ((hasDerivAt_id s).const_mul 23)).congr_deriv (by simp; ring)).deriv
    ext s; rw [h1]
    exact ((((hasDerivAt_id s).const_mul 42).sub_const 23).congr_deriv (by simp)).deriv
  have hddz : deriv (deriv z) = fun s ↦ 96 * s := by
    have h1 : deriv z = fun s ↦ 48 * s ^ 2 - 18 := by
      ext s; exact ((((hasDerivAt_pow 3 s).const_mul 16).sub
        ((hasDerivAt_id s).const_mul 18)).congr_deriv (by simp; ring)).deriv
    ext s; rw [h1]; exact ((((hasDerivAt_pow 2 s).const_mul 48).sub_const 18).congr_deriv
      (by simp; ring)).deriv
  have hDy : ∀ t ∈ Ioo (0 : ℝ) 1,
      psiHilferDerivOrder 2 (3 / 2) 1 0 id y t = 42 / Real.Gamma (3 / 2) * t ^ (3 / 2 - 1 : ℝ) := by
    intro t ht; rw [psiHilferDerivOrder_caputo_three_halves, hddy,
      show (fun _ : ℝ ↦ (42 : ℝ)) = fun s ↦ 42 * s ^ ((1 : ℝ) - 1) by ext s; simp,
      psiRL_id_rpow (by norm_num) zero_lt_one (Ioo_subset_Ioc_self ht), Real.Gamma_one]
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 3 / 2 - 1 by rfl]; ring
  have hDz : ∀ t ∈ Ioo (0 : ℝ) 1,
      psiHilferDerivOrder 2 (3 / 2) 1 0 id z t = 96 / Real.Gamma (5 / 2) * t ^ (5 / 2 - 1 : ℝ) := by
    intro t ht; rw [psiHilferDerivOrder_caputo_three_halves, hddz,
      show (fun s : ℝ ↦ 96 * s) = fun s ↦ 96 * s ^ ((2 : ℝ) - 1) by
        ext s; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one],
      psiRL_id_rpow (by norm_num) (by norm_num) (Ioo_subset_Ioc_self ht), hG2]
    rw [show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num]; ring
  have hcoeff : ∀ (D : ℝ → ℝ) (c β : ℝ), 0 < β →
      (∀ t ∈ Ioo (0 : ℝ) 1, D t = c / Real.Gamma β * t ^ (β - 1)) →
      boundaryCoeff (3 / 2) 1 0 1 id ![1] ![1] ![1 / 2] D = (8 / 7) *
        (c * ((1 / 2 : ℝ) ^ (β + 3 / 2) / Real.Gamma (β + 5 / 2)) -
          c / Real.Gamma (β + 3 / 2)) := by
    intro D c β hβ hD
    rw [boundaryCoeff_def, caputo_ex_lambda, hilferXi_one_right, hG2, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, one_mul, mul_one]
    rw [psiRiemannLiouvilleIntegral_congr (fun s hs ↦ hD s ⟨hs.1, hs.2.trans (by norm_num)⟩),
      psiRiemannLiouvilleIntegral_congr (fun s hs ↦ hD s hs),
      psiRL_id_rpow (by norm_num) hβ ⟨by norm_num, by norm_num⟩,
      psiRL_id_rpow (by norm_num) hβ ⟨by norm_num, by norm_num⟩, Real.one_rpow, mul_one,
      show (3 / 2 : ℝ) + 1 + β = β + 5 / 2 by ring,
      show β + 5 / 2 - 1 = β + 3 / 2 by ring, add_comm (3 / 2 : ℝ) β]
    field_simp [(Real.Gamma_pos_of_pos hβ).ne']
  have hAy := hcoeff _ 42 (3 / 2) (by norm_num) hDy
  have hAz := hcoeff _ 96 (5 / 2) (by norm_num) hDz
  rw [show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num,
    show (3 / 2 : ℝ) + 5 / 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
    show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num, hG3, hG4] at hAy
  rw [show (5 / 2 : ℝ) + 3 / 2 = (4 : ℕ) by norm_num,
    show (5 / 2 : ℝ) + 5 / 2 = (5 : ℕ) by norm_num, Real.rpow_natCast,
    show ((4 : ℕ) : ℝ) = 4 by norm_num, show ((5 : ℕ) : ℝ) = 5 by norm_num, hG4, hG5] at hAz
  refine ⟨y, z, hy_cd, hz_cd, contDiff_two_memHilferDomain_caputo hy_cd,
    contDiff_two_memHilferDomain_caputo hz_cd, by simp [y], by simp [z],
    by rw [caputo_ex_lambda]; norm_num, ?_, ?_, by norm_num [y, z], by norm_num [y, z],
    by rw [hAy, hAz]; norm_num⟩
  · rw [nonlocalBoundaryFunctional_def, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, one_mul]; dsimp only [y]
    rw [show (fun s : ℝ ↦ 21 * s ^ 2 - 23 * s) = fun s ↦ 21 * s ^ 2 - 23 * s ^ 1 by
      ext s; ring, hrl 21 23 2 1]
    norm_num [hG2, hG3, hG4]
  · rw [nonlocalBoundaryFunctional_def, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, one_mul]; dsimp only [z]
    rw [show (fun s : ℝ ↦ 16 * s ^ 3 - 18 * s) = fun s ↦ 16 * s ^ 3 - 18 * s ^ 1 by
      ext s; ring, hrl 16 18 3 1]
    norm_num [hG2, hG3, hG4, hG5]

/-- **Erratum 3, Part (b) (`main.tex:786`)**: the unscaled formula
$C_{f,\mathrm{paper}} = \frac{(\varphi(b) - \varphi(a))^{\mu + 2 - \xi}}{\Gamma(\mu + 1)}
E_\mu\!\left(\frac{K}{1 - L}(\varphi(b) - \varphi(a))^\mu\right)$ omits $(1 - L)^{-1}$. -/
theorem sec5_ulam_constant_counterexample_missing_factor :
    let K : ℝ := 1 / 400000000000; let L : ℝ := 39999999 / 40000000
    let f : ℝ → ℝ → ℝ → ℝ := fun _ u v ↦ K * u + L * v
    let C_paper : ℝ := (id 1 - id 0) ^ ((3 / 2 : ℝ) + 2 - hilferXi (3 / 2) 1) /
      Real.Gamma ((3 / 2 : ℝ) + 1) *
        Real.mittagLefflerOne (3 / 2) (K / (1 - L) * (id 1 - id 0) ^ (3 / 2 : ℝ))
    0 < K ∧ 0 ≤ L ∧ L < 1 ∧ MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id f ∧
      IsImplicitLipschitzOn 0 1 K L f ∧
      0 < nonlocalLambda (3 / 2) 1 0 1 id ![1] ![1] ![1 / 2] ∧
      contractionSigma (3 / 2) 1 0 1 K L id ![1] ![1] ![1 / 2] < 1 ∧
      ∃ z : ℝ → ℝ, MemHilferDomain (3 / 2) 1 0 1 id z ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, |psiHilferDerivOrder 2 (3 / 2) 1 0 id z t -
          f t (z t) (psiHilferDerivOrder 2 (3 / 2) 1 0 id z t)| ≤ 1) ∧
        ∀ y : ℝ → ℝ, IsImplicitIntegralFDESolution (3 / 2) 1 0 1 id f y →
          ¬ psiWeightedContinuousNorm (2 - hilferXi (3 / 2) 1) 0 1 id (z - y) ≤ C_paper * 1 := by
  dsimp only; set K : ℝ := 1 / 400000000000; set L : ℝ := 39999999 / 40000000
  let f : ℝ → ℝ → ℝ → ℝ := fun _ u v ↦ K * u + L * v
  set C_paper : ℝ := (id 1 - id 0) ^ ((3 / 2 : ℝ) + 2 - hilferXi (3 / 2) 1) /
    Real.Gamma ((3 / 2 : ℝ) + 1) *
      Real.mittagLefflerOne (3 / 2) (K / (1 - L) * (id 1 - id 0) ^ (3 / 2 : ℝ))
  have hsc := isPsiScaleOn_id zero_lt_one
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hilferXi_one_right, sub_self]
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hMap : MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id f := by
    rw [mapsWeightedSpace_def]; intro y g hy hg; exact (hy.smul K).add (hg.smul L)
  have hLip : IsImplicitLipschitzOn 0 1 K L f := by
    rw [isImplicitLipschitzOn_def]; intro t _ x₁ x₂ y₁ y₂; dsimp only [f]
    calc |K * x₁ + L * y₁ - (K * x₂ + L * y₂)| = |K * (x₁ - x₂) + L * (y₁ - y₂)| := by ring_nf
      _ ≤ |K * (x₁ - x₂)| + |L * (y₁ - y₂)| := abs_add_le _ _
      _ = K * |x₁ - x₂| + L * |y₁ - y₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < K),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ L)]
  have hGinv : ∀ {s : ℝ}, 1 ≤ s → (Real.Gamma s)⁻¹ ≤ 16 := fun {s} hs ↦ by
    rw [← one_div]
    exact div_le_of_le_mul₀ (Real.Gamma_pos_of_pos (by linarith)).le (by norm_num)
      (by linarith [gamma_ge_of_ge_one hs])
  have hG32 := hGinv (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hG52 := hGinv (by norm_num : (1 : ℝ) ≤ 5 / 2)
  have hG72 := hGinv (by norm_num : (1 : ℝ) ≤ 7 / 2)
  have hσ : contractionSigma (3 / 2) 1 0 1 K L id ![1] ![1] ![1 / 2] < 1 := by
    rw [contractionSigma_def, boundaryOmega_def, caputo_ex_lambda, hilferXi_one_right,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one, hG2, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, id_eq, sub_zero, Real.rpow_one, Real.one_rpow, one_mul,
      div_eq_mul_inv]
    rw [show (2 : ℝ) + 3 * 2⁻¹ + 1 - 1 = 7 / 2 by norm_num,
      show (2 : ℝ) + 3 * 2⁻¹ - 1 = 5 / 2 by norm_num,
      show K * 1 * 1 * (1 - L)⁻¹ = 1 / 10000 by dsimp only [K, L]; norm_num]
    nlinarith
  have hML_le : Real.mittagLefflerOne (3 / 2) (1 / 10000) ≤ 17 := by
    have hML_sum := Real.hasSum_mittagLeffler (α := 3 / 2) (by norm_num) 1 (1 / 10000)
    rw [Real.mittagLefflerOne_def, ← hML_sum.tsum_eq]
    have hgeom :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 10000 : ℝ) < 1)).mul_left 16
    have htsum := Summable.tsum_le_tsum (fun n : ℕ ↦ by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hGinv (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity))
      hML_sum.summable hgeom.summable
    rw [hgeom.tsum_eq] at htsum; linarith [show 16 * (1 - (1 / 10000 : ℝ))⁻¹ ≤ 17 by norm_num]
  have hC_le : C_paper ≤ 272 := by
    have hC_eq : C_paper = (Real.Gamma (5 / 2))⁻¹ * Real.mittagLefflerOne (3 / 2) (1 / 10000) := by
      dsimp only [C_paper, K, L]; rw [hilferXi_one_right]
      simp only [id_eq, sub_zero, Real.one_rpow]; norm_num [div_eq_mul_inv]
    rw [hC_eq]
    nlinarith [(Real.mittagLefflerOne_pos (α := 3 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 10000)).le]
  let z : ℝ → ℝ := fun t ↦ 40000 * t ^ 2
  have hz_cd : ContDiff ℝ 2 z := by dsimp only [z]; fun_prop
  have hddz : deriv (deriv z) = fun _ ↦ 80000 := by
    have h1 : deriv z = fun s ↦ 80000 * s := by
      ext s; exact (((hasDerivAt_pow 2 s).const_mul 40000).congr_deriv (by simp; ring)).deriv
    ext s; rw [h1]; exact (((hasDerivAt_id s).const_mul 80000).congr_deriv (by simp)).deriv
  have hDz : ∀ t ∈ Ioo (0 : ℝ) 1,
      psiHilferDerivOrder 2 (3 / 2) 1 0 id z t = 80000 * t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) := by
    intro t ht; rw [psiHilferDerivOrder_caputo_three_halves, hddz,
      show (fun _ : ℝ ↦ (80000 : ℝ)) = fun s ↦ 80000 * s ^ ((1 : ℝ) - 1) by ext s; simp,
      psiRL_id_rpow (by norm_num) zero_lt_one (Ioo_subset_Ioc_self ht), Real.Gamma_one]
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring
  have hz_res : ∀ t ∈ Ioo (0 : ℝ) 1, |psiHilferDerivOrder 2 (3 / 2) 1 0 id z t -
      f t (z t) (psiHilferDerivOrder 2 (3 / 2) 1 0 id z t)| ≤ 1 := by
    intro t ht; rw [hDz t ht]; dsimp only [f, z, K, L]
    rw [show 80000 * t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2) - (1 / 400000000000 * (40000 * t ^ 2) +
        39999999 / 40000000 * (80000 * t ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2))) =
      (1 / 500) * t ^ (1 / 2 : ℝ) * (Real.Gamma (3 / 2))⁻¹ - (1 / 10000000) * t ^ 2 by
        rw [div_eq_mul_inv]; ring]
    have ht_half :=
      (Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num)).trans_eq (Real.one_rpow (1 / 2))
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h1 : |(1 / 500 : ℝ) * t ^ (1 / 2 : ℝ) * (Real.Gamma (3 / 2))⁻¹| ≤ 16 / 500 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _))
        (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le))]
      nlinarith [Real.rpow_nonneg ht.1.le (1 / 2 : ℝ), hG32]
    have h2 : |(1 / 10000000 : ℝ) * t ^ 2| ≤ 1 / 10000000 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    linarith [abs_sub ((1 / 500 : ℝ) * t ^ (1 / 2 : ℝ) * (Real.Gamma (3 / 2))⁻¹)
      ((1 / 10000000 : ℝ) * t ^ 2)]
  refine ⟨by norm_num, by norm_num, by norm_num, hMap, hLip, by rw [caputo_ex_lambda]; norm_num,
    hσ, z, contDiff_two_memHilferDomain_caputo hz_cd, hz_res, fun y hy hnorm_le ↦ ?_⟩
  obtain ⟨c₀, c₁, g, hg_mem, hg_eq, hy_eq⟩ :=
    (isImplicitIntegralFDESolution_def (3 / 2) 1 0 1 id f y).mp hy
  have hz_mem :=
    ((memHilferDomain_def (3 / 2) 1 0 1 id z).mp (contDiff_two_memHilferDomain_caputo hz_cd)).1
  have hy_mem : MemPsiWeightedContinuousOn (2 - hilferXi (3 / 2) 1) 0 1 id y :=
    ((memPsiWeightedContinuousOn_initialModeProfile (3 / 2) 1 0 1 hsc c₀ c₁).add
      (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral (by norm_num)
        (two_sub_hilferXi_lt_one (by norm_num) (by norm_num) zero_le_one)
        zero_lt_one hsc hg_mem)).congr fun t ht ↦ (hy_eq t ht).symm
  have hd_le : ∀ t ∈ Ioc (0 : ℝ) 1, |z t - y t| ≤ 272 := fun t ht ↦ by
    have h1 := norm_rpow_smul_le_psiWeightedContinuousNorm hsc (hz_mem.sub hy_mem) ht
    rw [h2ξ, Real.rpow_zero, one_smul, Real.norm_eq_abs] at h1
    change |z t - y t| ≤ psiWeightedContinuousNorm 0 0 1 id (z - y) at h1
    rw [h2ξ] at hnorm_le; linarith
  have hIg_le : ∀ t ∈ Ioc (0 : ℝ) 1, |psiRiemannLiouvilleIntegral (3 / 2) 0 id g t| ≤ 80 := by
    intro t ht
    have hg_bd : ∀ s ∈ Ioo (0 : ℝ) t, ‖g s‖ ≤ (5 : ℝ) := fun s hs ↦ by
      have hs_oc : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hgs := hg_eq s hs_oc; dsimp only [f] at hgs
      have hgy : g s = (1 / 10000) * y s := by dsimp only [K, L] at hgs; linarith
      have hzs : |z s| ≤ 40000 := by
        dsimp only [z]; rw [abs_of_nonneg (by positivity)]; nlinarith [hs_oc.1, hs_oc.2]
      have htri := abs_sub_le (y s) (z s) 0
      simp only [sub_zero] at htri; rw [abs_sub_comm (y s) (z s)] at htri
      rw [Real.norm_eq_abs, hgy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10000)]
      linarith [hd_le s hs_oc]
    rw [← Real.norm_eq_abs]
    refine (norm_psiRiemannLiouvilleIntegral_le_integral_norm
        (by norm_num) hsc (Ioc_subset_Icc_self ht)).trans
      ((psiRiemannLiouvilleIntegral_mono_on (by norm_num) hsc (Ioc_subset_Icc_self ht)
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn (by norm_num)
          (by rw [h2ξ]; exact zero_lt_one) zero_lt_one hsc
          (memPsiWeightedContinuousOn_abs hsc hg_mem) (Ioc_subset_Icc_self ht))
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn (by norm_num)
          zero_lt_one zero_lt_one hsc (MemPsiWeightedContinuousOn.const le_rfl hsc (5 : ℝ))
          (Ioc_subset_Icc_self ht)) hg_bd).trans ?_)
    rw [psiRiemannLiouvilleIntegral_congr (g := fun s : ℝ ↦ (5 : ℝ) * s ^ ((1 : ℝ) - 1))
        (fun s _ ↦ by simp), psiRL_id_rpow (by norm_num) zero_lt_one ht, Real.Gamma_one,
      show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
    have ht32 := (Real.rpow_le_rpow ht.1.le ht.2 (by norm_num)).trans_eq (Real.one_rpow (3 / 2))
    rw [div_eq_mul_inv, one_mul]; nlinarith [Real.rpow_nonneg ht.1.le (3 / 2 : ℝ), hG52]
  have h14 : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h12 : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h34 : (3 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hy_val : ∀ t ∈ Ioc (0 : ℝ) 1,
      y t = c₁ * t + c₀ + psiRiemannLiouvilleIntegral (3 / 2) 0 id g t := fun t ht ↦ by
    rw [hy_eq t ht, hilferXi_one_right]
    simp only [id_eq, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
      show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_one, Real.rpow_zero, Real.Gamma_one, hG2]; ring
  set Ig := psiRiemannLiouvilleIntegral (3 / 2) 0 id g
  have hdiff_id : (z (1 / 4) - y (1 / 4)) - 2 * (z (1 / 2) - y (1 / 2)) + (z (3 / 4) - y (3 / 4)) =
      5000 - (Ig (1 / 4) - 2 * Ig (1 / 2) + Ig (3 / 4)) := by
    rw [hy_val _ h14, hy_val _ h12, hy_val _ h34]; dsimp only [z, Ig]; ring
  have hub :
      |(z (1 / 4) - y (1 / 4)) - 2 * (z (1 / 2) - y (1 / 2)) + (z (3 / 4) - y (3 / 4))| ≤ 1088 := by
    have htri1 := abs_add_le
      ((z (1 / 4) - y (1 / 4)) - 2 * (z (1 / 2) - y (1 / 2))) (z (3 / 4) - y (3 / 4))
    have htri2 := abs_sub (z (1 / 4) - y (1 / 4)) (2 * (z (1 / 2) - y (1 / 2)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
    linarith [hd_le _ h14, hd_le _ h12, hd_le _ h34]
  have hIg_comb : |Ig (1 / 4) - 2 * Ig (1 / 2) + Ig (3 / 4)| ≤ 320 := by
    have htri1 := abs_add_le (Ig (1 / 4) - 2 * Ig (1 / 2)) (Ig (3 / 4))
    have htri2 := abs_sub (Ig (1 / 4)) (2 * Ig (1 / 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
    linarith [hIg_le _ h14, hIg_le _ h12, hIg_le _ h34]
  have hlb :
      4680 ≤ |(z (1 / 4) - y (1 / 4)) - 2 * (z (1 / 2) - y (1 / 2)) + (z (3 / 4) - y (3 / 4))| := by
    rw [hdiff_id]
    have htri := abs_sub_le (5000 : ℝ) (5000 - (Ig (1 / 4) - 2 * Ig (1 / 2) + Ig (3 / 4))) 0
    simp only [sub_zero, sub_sub_cancel, abs_of_pos (by norm_num : (0 : ℝ) < 5000)] at htri
    linarith
  linarith

end Papers.arxiv_2001_08479
