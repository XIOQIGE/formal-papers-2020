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
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2001_08479.Existence
import Papers.arxiv_2001_08479.UlamStability

/-!
# Repaired Matched-Boundary Nonlocal BVP Ulam Stability

Establishes the repaired Ulam–Hyers and Ulam–Hyers–Rassias stability theorems for matched-boundary
approximate solutions of the nonlocal $\varphi$-Hilfer BVP (`IsBVPUlamHyersStable`,
`IsBVPUlamHyersRassiasStable`) under $\sigma_{\mathrm{abs}} < 1$, accounting for $(1 - L)^{-1}$,
distinct boundary amplitudes $\tilde{A}_z \ne \tilde{A}_y$, and $(1 - \sigma_{\mathrm{abs}})^{-1}$.
-/

public section

namespace Papers.arxiv_2001_08479

open Filter Function MeasureTheory PsiHilfer Set
open scoped Topology

/-- Repaired stability constant for matched-boundary nonlocal BVP Ulam–Hyers stability under
$\sigma_{\mathrm{abs}} < 1$, accounting for $(1 - L)^{-1}$, distinct boundary amplitudes
$\tilde{A}_z \ne \tilde{A}_y$, and fixed-point contraction amplification
$(1 - \sigma_{\mathrm{abs}})^{-1}$. -/
noncomputable def bvpUlamHyersConst {m : ℕ} (μ ν a b K L : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) : ℝ :=
  (1 - contractionSigmaAbs μ ν a b K L φ lam δ τ)⁻¹ *
    ((φ b - φ a) ^ (μ + 2 - hilferXi μ ν) / (1 - L) *
      ((φ b - φ a) ^ (hilferXi μ ν - 1) /
          (Real.Gamma (hilferXi μ ν) * |nonlocalLambda μ ν a b φ lam δ τ|) *
          ((∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1)) +
            (Real.Gamma (μ + 1))⁻¹) +
        (Real.Gamma (μ + 1))⁻¹))

theorem bvpUlamHyersConst_def {m : ℕ} (μ ν a b K L : ℝ) (φ : ℝ → ℝ)
    (lam δ τ : Fin m → ℝ) : bvpUlamHyersConst μ ν a b K L φ lam δ τ =
    (1 - contractionSigmaAbs μ ν a b K L φ lam δ τ)⁻¹ *
      ((φ b - φ a) ^ (μ + 2 - hilferXi μ ν) / (1 - L) *
        ((φ b - φ a) ^ (hilferXi μ ν - 1) /
            (Real.Gamma (hilferXi μ ν) * |nonlocalLambda μ ν a b φ lam δ τ|) *
            ((∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1)) +
              (Real.Gamma (μ + 1))⁻¹) +
          (Real.Gamma (μ + 1))⁻¹)) := by rfl

theorem bvpUlamHyersConst_pos {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hδ : ∀ i : Fin m, 0 < δ i) (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hL₁ : L < 1)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1) :
    0 < bvpUlamHyersConst μ ν a b K L φ lam δ τ := by
  have hba := hφ.sub_pos ⟨hab, le_rfl⟩
  have h1σ := sub_pos.mpr hσ; have h1L := sub_pos.mpr hL₁; have hΛp := abs_pos.mpr hΛ
  have hξ := hilferXi_pos hμ_lo hμ_hi.le hν₀
  have hGξ := Real.Gamma_pos_of_pos hξ; have hGμ1 := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)
  have hsum : 0 ≤ ∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1) :=
    Finset.sum_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hba _).le)
        (Real.Gamma_pos_of_pos (by linarith [hδ i] : 0 < μ + δ i + 1)).le
  rw [bvpUlamHyersConst_def]; positivity

private lemma memPsiWeightedContinuousOn_abs_bvp {γ a b : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScaleOn a b φ) (hu : MemPsiWeightedContinuousOn γ a b φ u) :
    MemPsiWeightedContinuousOn γ a b φ (fun t ↦ |u t|) := by
  obtain ⟨g, hg, hgu⟩ := (memPsiWeightedContinuousOn_iff).mp hu
  exact (memPsiWeightedContinuousOn_iff).mpr ⟨fun t ↦ |g t|, continuous_abs.comp_continuousOn hg,
    fun t ht ↦ by dsimp only; rw [hgu t ht, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (hφ.sub_pos ht) γ)]⟩

private lemma bvp_ulam_norm_bound_aux {m : ℕ} {μ ν a b K L M_R : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hMR : 0 ≤ M_R) {z : ℝ → ℝ} (hz_dom : MemHilferDomain μ ν a b φ z)
    (hz_lim : Tendsto z (𝓝[>] a) (𝓝 0)) (hz_b : z b = nonlocalBoundaryFunctional a φ lam δ τ z)
    (hres : ∀ t ∈ Ioo a b,
      |psiHilferDerivOrder 2 μ ν a φ z t -
        f t (z t) (psiHilferDerivOrder 2 μ ν a φ z t)| ≤ M_R) :
    ∃ y : ℝ → ℝ, IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ∧
      psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (z - y) ≤
        bvpUlamHyersConst μ ν a b K L φ lam δ τ * M_R := by
  set ξ := hilferXi μ ν
  have hμp : 0 < μ := by linarith
  have hξ1 := one_lt_hilferXi hμ_lo hμ_hi.le hν₀
  have hξp := hilferXi_pos hμ_lo hμ_hi.le hν₀
  have h2ξ_nn := two_sub_hilferXi_nonneg hμ_hi.le hν₁
  have h2ξ_lt := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀
  have hba := hφ.sub_pos ⟨hab, le_rfl⟩
  have h1L := sub_pos.mpr hL₁; have hΛp := abs_pos.mpr hΛ
  have hGξ := Real.Gamma_pos_of_pos hξp
  have hGμ1 := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)
  obtain ⟨η, hη, D, hD_mem, hD_eq⟩ :=
    exists_memPsiWeightedContinuousOn_psiHilferDeriv_of_memHilferDomain hab hφ hμ_hi hν₀ hz_dom
  obtain ⟨hz_mem, hdiff₀, hdiff₁, ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, γ₀, hγ₀, d₀, hd₀_mem, hd₀_eq⟩ :=
    (memHilferDomain_def μ ν a b φ z).mp hz_dom
  have hz_ftc : ∀ t ∈ Ioc a b, z t = c₁ * ((φ t - φ a) ^ (ξ - 1) / Real.Gamma ξ) +
      c₀ * ((φ t - φ a) ^ (ξ - 2) / Real.Gamma (ξ - 1)) +
      psiRiemannLiouvilleIntegral μ a φ D t := fun t ht ↦ by
    have hftc := psiRiemannLiouvilleIntegral_psiHilferDerivOrder_two hμ_lo hμ_hi hν₀ hν₁ hab hφ
      hγ₀ h2ξ_lt hz_mem (by simpa [← hilferXi_eq_hilferParamOrder] using hdiff₀)
      (by simpa [← hilferXi_eq_hilferParamOrder] using hdiff₁)
      (by simpa [← hilferXi_eq_hilferParamOrder] using hc₀)
      (by simpa [← hilferXi_eq_hilferParamOrder] using hc₁)
      hd₀_mem (by simpa [← hilferXi_eq_hilferParamOrder] using hd₀_eq) ht
    rw [psiRiemannLiouvilleIntegral_congr (fun s hs ↦ hD_eq ⟨hs.1, hs.2.trans_le ht.2⟩),
      ← hilferXi_eq_hilferParamOrder] at hftc
    simp only [smul_eq_mul] at hftc; linarith
  have hc₀_zero : c₀ = 0 := by
    have hsub : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)
    have hφ_lim : Tendsto (fun s ↦ φ s - φ a) (𝓝[>] a) (𝓝 0) := by
      simpa [sub_self] using ((hφ.continuousOn.continuousWithinAt
        (left_mem_Icc.mpr hab.le)).mono_left hsub).sub (tendsto_const_nhds (x := φ a))
    have hr_lim : Tendsto (fun s ↦ (φ s - φ a) ^ (2 - ξ)) (𝓝[>] a)
        (𝓝 ((0 : ℝ) ^ (2 - ξ))) :=
      hφ_lim.rpow_const (Or.inr h2ξ_nn)
    have hID_lim : Tendsto (psiRiemannLiouvilleIntegral μ a φ D) (𝓝[>] a) (𝓝 0) := by
      have hc := continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hμp hη (hη.trans hμ_lo) hab
        hφ hD_mem
      simpa [psiRiemannLiouvilleIntegral_same] using
        (hc.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left hsub
    let Q₀ : ℝ → ℝ := fun s ↦ (φ s - φ a) ^ (2 - ξ) * z s - (c₁ / Real.Gamma ξ) * (φ s - φ a) -
      (φ s - φ a) ^ (2 - ξ) * psiRiemannLiouvilleIntegral μ a φ D s
    have hQ₀_lim : Tendsto Q₀ (𝓝[>] a) (𝓝 0) := by
      simpa [Q₀] using ((hr_lim.mul hz_lim).sub (hφ_lim.const_mul (c₁ / Real.Gamma ξ))).sub
        (hr_lim.mul hID_lim)
    have hQ₀_const : ∀ s ∈ Ioc a b, Q₀ s = c₀ / Real.Gamma (ξ - 1) := fun s hs ↦ by
      have hpos := hφ.sub_pos hs
      have hr1 : (φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 1) = φ s - φ a := by
        rw [← Real.rpow_add hpos, show 2 - ξ + (ξ - 1) = (1 : ℝ) by ring, Real.rpow_one]
      have hr2 : (φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 2) = 1 := by
        rw [← Real.rpow_add hpos, show 2 - ξ + (ξ - 2) = (0 : ℝ) by ring, Real.rpow_zero]
      dsimp only [Q₀]; rw [hz_ftc s hs]
      calc _ = (c₁ / Real.Gamma ξ) * ((φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 1)) +
            (c₀ / Real.Gamma (ξ - 1)) * ((φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 2)) -
            c₁ / Real.Gamma ξ * (φ s - φ a) := by ring
        _ = c₀ / Real.Gamma (ξ - 1) := by rw [hr1, hr2]; ring
    have : (𝓝[>] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hdiv0 := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦ (hQ₀_const s hs).symm)) hQ₀_lim
    exact (div_eq_zero_iff.mp hdiv0).resolve_right (Real.Gamma_pos_of_pos (sub_pos.mpr hξ1)).ne'
  set K_z : ℝ := c₁ / Real.Gamma ξ
  have hz_eq : ∀ t ∈ Ioc a b, z t = (φ t - φ a) ^ (ξ - 1) * K_z +
      psiRiemannLiouvilleIntegral μ a φ D t := fun t ht ↦ by
    rw [hz_ftc t ht, hc₀_zero, zero_mul, add_zero]; dsimp only [K_z]; ring
  set θ : ℝ := max (2 - ξ) η
  have hθ : θ < 1 := max_lt h2ξ_lt hη
  have hD_θ : MemPsiWeightedContinuousOn θ a b φ D := hD_mem.mono_weight hφ (le_max_right _ _)
  let z₁ : ℝ → ℝ := K_z • fun s ↦ (φ s - φ a) ^ (ξ - 1)
  have hz₁_mem : MemPsiWeightedContinuousOn (2 - ξ) a b φ z₁ :=
    (memPsiWeightedContinuousOn_sub_rpow_smul (γ := 2 - ξ) (δ := ξ) hφ (by linarith) K_z).congr
      fun _ _ ↦ by simp [z₁, smul_eq_mul, mul_comm]
  have hz₂_mem : MemPsiWeightedContinuousOn η a b φ (psiRiemannLiouvilleIntegral μ a φ D) :=
    memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hμp hη hab hφ hD_mem
  have hbf : nonlocalBoundaryFunctional a φ lam δ τ z =
      (K_z * Real.Gamma ξ) *
        (∑ i : Fin m, lam i / Real.Gamma (ξ + δ i) * (φ (τ i) - φ a) ^ (ξ + δ i - 1)) +
        ∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ D (τ i) := by
    have hterm : ∀ i : Fin m, psiRiemannLiouvilleIntegral (δ i) a φ z (τ i) =
        K_z * Real.Gamma ξ / Real.Gamma (ξ + δ i) * (φ (τ i) - φ a) ^ (ξ + δ i - 1) +
          psiRiemannLiouvilleIntegral (μ + δ i) a φ D (τ i) := fun i ↦ by
      have hδi := hδ i; have hτi := hτ i
      rw [psiRiemannLiouvilleIntegral_congr (g := z₁ + psiRiemannLiouvilleIntegral μ a φ D)
          fun s hs ↦ by simpa [z₁, smul_eq_mul, mul_comm] using hz_eq s ⟨hs.1, hs.2.le.trans hτi.2⟩,
        psiRiemannLiouvilleIntegral_add
          (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hδi hθ hab hφ
            (hz₁_mem.mono_weight hφ (le_max_left _ _)) hτi)
          (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hδi hθ hab hφ
            (hz₂_mem.mono_weight hφ (le_max_right _ _)) hτi),
        psiRiemannLiouvilleIntegral_const_smul, smul_eq_mul]
      rcases hτi.1.eq_or_lt with hτa | hτa
      · rw [hτa, psiRiemannLiouvilleIntegral_same, mul_zero, sub_self,
          Real.zero_rpow (by linarith : ξ + δ i - 1 ≠ 0), mul_zero,
          psiRiemannLiouvilleIntegral_same, psiRiemannLiouvilleIntegral_same]
      · rw [psiRiemannLiouvilleIntegral_sub_rpow hδi hξp hab hφ ⟨hτa, hτi.2⟩, add_comm (δ i) ξ,
          psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hδi hμp hη hab hφ hD_mem
            hτi, add_comm (δ i) μ]
        ring
    rw [nonlocalBoundaryFunctional_def]; simp_rw [hterm, mul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hKz_eq : K_z = boundaryCoeff μ ν a b φ lam δ τ D := by
    have hzb := hz_eq b ⟨hab, le_rfl⟩
    have hres_b : K_z * (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma ξ) =
        (∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ D (τ i)) -
          psiRiemannLiouvilleIntegral μ a φ D b := by
      rw [hz_b, hbf] at hzb
      rw [nonlocalLambda_def]; dsimp only [ξ] at hzb ⊢
      have hsub : (φ b - φ a) ^ (hilferXi μ ν - 1) * K_z =
          K_z * Real.Gamma (hilferXi μ ν) *
            ((φ b - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν)) := by
        field_simp [hGξ.ne']
      linarith
    rw [boundaryCoeff_def]
    exact (eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hΛ hGξ.ne')).mpr (by rw [mul_comm]; exact hres_b)
  have hz_lin : ∀ t ∈ Ioc a b, z t = linearIntegralSolution μ ν a b φ lam δ τ D t :=
    fun t ht ↦ by rw [hz_eq t ht, hKz_eq, linearIntegralSolution_apply, mul_comm]
  let Z := PsiWeightedContinuousMap.ofMem hab hφ hz_mem
  have hZz : ∀ t ∈ Ioc a b, Z t = z t := fun _ ht ↦
    PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht
  let g_z : ℝ → ℝ := fun s ↦ implicitSlope f s (Z s)
  have hgz_mem := memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip
    (Z.memPsiWeightedContinuousOn hφ)
  let w : ℝ → ℝ := fun s ↦ D s - g_z s
  have hw_mem : MemPsiWeightedContinuousOn θ a b φ w :=
    hD_θ.sub (hgz_mem.mono_weight hφ (le_max_left _ _))
  have hw_bd : ∀ s ∈ Ioo a b, |w s| ≤ (1 - L)⁻¹ * M_R := fun s hs ↦ by
    have hs_oc := Ioo_subset_Ioc_self hs
    change |D s - implicitSlope f s (Z s)| ≤ _
    rw [hZz s hs_oc]
    set gz := implicitSlope f s (z s)
    have hgz_eq : gz = f s (z s) gz := implicitSlope_fixed hL₀ hL₁ hLip hs_oc (z s)
    have hDz : |D s - f s (z s) (D s)| ≤ M_R := by rw [← hD_eq hs]; exact hres s hs
    have h2 := (isImplicitLipschitzOn_def a b K L f).mp hLip s hs_oc (z s) (z s) (D s) gz
    have hsum : (D s - f s (z s) (D s)) + (f s (z s) (D s) - f s (z s) gz) = D s - gz := by
      linarith [hgz_eq]
    have htri : |D s - gz| ≤ |D s - f s (z s) (D s)| + |f s (z s) (D s) - f s (z s) gz| := by
      simpa [hsum] using abs_add_le (D s - f s (z s) (D s)) (f s (z s) (D s) - f s (z s) gz)
    rw [sub_self, abs_zero, mul_zero, zero_add] at h2
    rw [inv_mul_eq_div, le_div_iff₀ h1L]
    linarith
  have hw_int_bd : ∀ (p : ℝ), 0 < p → ∀ t ∈ Icc a b,
      |psiRiemannLiouvilleIntegral p a φ w t| ≤ (1 - L)⁻¹ * M_R * (φ t - φ a) ^ p /
        Real.Gamma (p + 1) := fun p hp t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hta
    · rw [psiRiemannLiouvilleIntegral_same, abs_zero, sub_self, Real.zero_rpow hp.ne', mul_zero,
        zero_div]
    · have hGp1 := Real.Gamma_pos_of_pos (by linarith : 0 < p + 1)
      have hc := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hp zero_lt_one hab hφ
        (MemPsiWeightedContinuousOn.const le_rfl hφ ((1 - L)⁻¹ * M_R)) ht
      have hw_i := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hp hθ hab hφ
        (memPsiWeightedContinuousOn_abs_bvp hφ hw_mem) ht
      rw [← Real.norm_eq_abs]
      refine (norm_psiRiemannLiouvilleIntegral_le_integral_norm hp hφ ht).trans
        ((psiRiemannLiouvilleIntegral_mono_on hp hφ ht hw_i hc fun s hs ↦ by
          simpa [Real.norm_eq_abs] using hw_bd s ⟨hs.1, hs.2.trans_le ht.2⟩).trans_eq ?_)
      rw [show (fun _ : ℝ ↦ (1 - L)⁻¹ * M_R) = ((1 - L)⁻¹ * M_R) • fun s ↦ (φ s - φ a) ^
          ((1 : ℝ) - 1) by ext s; simp, psiRiemannLiouvilleIntegral_const_smul,
        psiRiemannLiouvilleIntegral_sub_rpow hp zero_lt_one hab hφ ⟨hta, ht.2⟩,
        Real.Gamma_one, smul_eq_mul, add_sub_cancel_right]
      ring
  have hint_eq : ∀ (p : ℝ), 0 < p → ∀ (t : ℝ), t ∈ Icc a b →
      psiRiemannLiouvilleIntegral p a φ D t - psiRiemannLiouvilleIntegral p a φ g_z t =
        psiRiemannLiouvilleIntegral p a φ w t := fun p hp t ht ↦
    (psiRiemannLiouvilleIntegral_sub
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hp hθ hab hφ hD_θ ht)
      (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hp hθ hab hφ
        (hgz_mem.mono_weight hφ (le_max_left _ _)) ht)).symm
  have hbc_sub : |boundaryCoeff μ ν a b φ lam δ τ w| ≤ (φ b - φ a) ^ μ / (1 - L) *
      ((Real.Gamma ξ * |nonlocalLambda μ ν a b φ lam δ τ|)⁻¹ *
        ((∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1)) +
          (Real.Gamma (μ + 1))⁻¹)) * M_R := by
    have hsum : |∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ w (τ i)| ≤
        (1 - L)⁻¹ * M_R * (φ b - φ a) ^ μ *
          ∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hw_int_bd (μ + δ i) (by linarith [hδ i]) (τ i) (hτ i)
      have hpow : (φ (τ i) - φ a) ^ (μ + δ i) ≤ (φ b - φ a) ^ μ * (φ b - φ a) ^ (δ i) :=
        (Real.rpow_le_rpow (sub_nonneg.mpr ((hφ.strictMonoOn hab.le).monotoneOn
          ⟨le_rfl, hab.le⟩ (hτ i) (hτ i).1))
          (sub_le_sub_right ((hφ.strictMonoOn hab.le).monotoneOn (hτ i) ⟨hab.le, le_rfl⟩
            (hτ i).2) _) (by linarith [hδ i])).trans_eq (Real.rpow_add hba _ _)
      have hGi := Real.Gamma_pos_of_pos (by linarith [hδ i] : 0 < μ + δ i + 1)
      rw [abs_mul, add_assoc μ (δ i) 1]
      exact (mul_le_mul_of_nonneg_left (hi.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) hGi.le)) (abs_nonneg _)).trans_eq
        (by rw [add_assoc]; ring)
    have hb := hw_int_bd μ hμp b ⟨hab.le, le_rfl⟩
    rw [boundaryCoeff_def, abs_mul, abs_inv, abs_mul, abs_of_pos hGξ]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hsum hb))
      (by positivity)).trans_eq ?_
    ring
  have hPQ_diff : ‖Z - (operatorP μ ν hab hφ lam δ τ f Z +
      operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip Z)‖ ≤
      (φ b - φ a) ^ (μ + 2 - ξ) / (1 - L) *
        ((φ b - φ a) ^ (ξ - 1) / (Real.Gamma ξ * |nonlocalLambda μ ν a b φ lam δ τ|) *
          ((∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1)) +
            (Real.Gamma (μ + 1))⁻¹) + (Real.Gamma (μ + 1))⁻¹) * M_R := by
    have hsum_nn : 0 ≤ ∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1) :=
      Finset.sum_nonneg fun i _ ↦
        div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hba _).le)
          (Real.Gamma_pos_of_pos (by linarith [hδ i] : 0 < μ + δ i + 1)).le
    rw [PsiWeightedContinuousMap.norm_eq_psiWeightedContinuousNorm _ hab hφ]
    rw [psiWeightedContinuousNorm_le_iff hφ
      ((Z - (operatorP μ ν hab hφ lam δ τ f Z +
        operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip Z)).memPsiWeightedContinuousOn hφ)
      (by positivity)]
    intro t ht
    have hφt := hφ.sub_pos ht
    have heq_t : (Z - (operatorP μ ν hab hφ lam δ τ f Z +
        operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip Z)) t =
        (φ t - φ a) ^ (ξ - 1) * boundaryCoeff μ ν a b φ lam δ τ w +
          psiRiemannLiouvilleIntegral μ a φ w t := by
      rw [PsiWeightedContinuousMap.sub_apply,
        operatorP_add_operatorQ_apply_of_mem_Ioc hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip Z ht,
        hZz t ht, hz_lin t ht, linearIntegralSolution_apply, linearIntegralSolution_apply,
        boundaryCoeff_def, boundaryCoeff_def, boundaryCoeff_def]
      have hs1 : (∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ D (τ i)) -
          (∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ g_z (τ i)) =
          ∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ w (τ i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_sub, hint_eq (μ + δ i) (by linarith [hδ i]) (τ i) (hτ i)]
      have hsb := hint_eq μ hμp b ⟨hab.le, le_rfl⟩
      have hst := hint_eq μ hμp t (Ioc_subset_Icc_self ht)
      change (φ t - φ a) ^ (ξ - 1) * ((nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma ξ)⁻¹ * _) +
          psiRiemannLiouvilleIntegral μ a φ D t - ((φ t - φ a) ^ (ξ - 1) *
          ((nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma ξ)⁻¹ * _) +
          psiRiemannLiouvilleIntegral μ a φ g_z t) = _
      linear_combination hst + (φ t - φ a) ^ (ξ - 1) *
        (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma ξ)⁻¹ * (hs1 - hsb)
    rw [heq_t, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hφt _)]
    have hpow1 : (φ t - φ a) ^ (2 - ξ) * (φ t - φ a) ^ (ξ - 1) = φ t - φ a := by
      rw [← Real.rpow_add hφt, show 2 - ξ + (ξ - 1) = (1 : ℝ) by ring, Real.rpow_one]
    have hpow2 : (φ t - φ a) ^ (2 - ξ) ≤ (φ b - φ a) ^ (2 - ξ) :=
      Real.rpow_le_rpow hφt.le (sub_le_sub_right ((hφ.strictMonoOn hab.le).monotoneOn
        (Ioc_subset_Icc_self ht) ⟨hab.le, le_rfl⟩ ht.2) _) h2ξ_nn
    have hpow_b : (φ t - φ a) ≤ φ b - φ a :=
      sub_le_sub_right ((hφ.strictMonoOn hab.le).monotoneOn (Ioc_subset_Icc_self ht)
        ⟨hab.le, le_rfl⟩ ht.2) _
    have hpow_mu : (φ t - φ a) ^ μ ≤ (φ b - φ a) ^ μ :=
      Real.rpow_le_rpow hφt.le hpow_b hμp.le
    have htri : (φ t - φ a) ^ (2 - ξ) *
        |(φ t - φ a) ^ (ξ - 1) * boundaryCoeff μ ν a b φ lam δ τ w +
          psiRiemannLiouvilleIntegral μ a φ w t| ≤
        (φ t - φ a) * |boundaryCoeff μ ν a b φ lam δ τ w| +
          (φ t - φ a) ^ (2 - ξ) * |psiRiemannLiouvilleIntegral μ a φ w t| := by
      have hsub : |(φ t - φ a) ^ (ξ - 1) * boundaryCoeff μ ν a b φ lam δ τ w| =
          (φ t - φ a) ^ (ξ - 1) * |boundaryCoeff μ ν a b φ lam δ τ w| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hφt _)]
      calc (φ t - φ a) ^ (2 - ξ) *
              |(φ t - φ a) ^ (ξ - 1) * boundaryCoeff μ ν a b φ lam δ τ w +
                psiRiemannLiouvilleIntegral μ a φ w t|
          ≤ (φ t - φ a) ^ (2 - ξ) *
              ((φ t - φ a) ^ (ξ - 1) * |boundaryCoeff μ ν a b φ lam δ τ w| +
                |psiRiemannLiouvilleIntegral μ a φ w t|) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hsub.le le_rfl))
              (Real.rpow_nonneg hφt.le _)
        _ = _ := by rw [mul_add, ← mul_assoc, hpow1]
    have h1 := htri.trans (add_le_add
      (mul_le_mul hpow_b hbc_sub (abs_nonneg _) hba.le)
      (mul_le_mul hpow2 (hw_int_bd μ hμp t (Ioc_subset_Icc_self ht)) (abs_nonneg _)
        (Real.rpow_pos_of_pos hba _).le))
    have h2 : (φ b - φ a) ^ (2 - ξ) * ((1 - L)⁻¹ * M_R * (φ t - φ a) ^ μ / Real.Gamma (μ + 1)) ≤
        (φ b - φ a) ^ (2 - ξ) * ((1 - L)⁻¹ * M_R * (φ b - φ a) ^ μ / Real.Gamma (μ + 1)) := by
      gcongr
    have hexp : (φ b - φ a) ^ (2 - ξ) * (φ b - φ a) ^ μ = (φ b - φ a) ^ (μ + 2 - ξ) := by
      rw [← Real.rpow_add hba]; congr 1; ring
    have hexp2 : (φ b - φ a) ^ (ξ - 1) * (φ b - φ a) ^ (μ + 2 - ξ) =
        (φ b - φ a) ^ (μ + 1) := by
      rw [← Real.rpow_add hba]; congr 1; ring
    have hexp3 : (φ b - φ a) * (φ b - φ a) ^ μ = (φ b - φ a) ^ (μ + 1) := by
      nth_rw 1 [← Real.rpow_one (φ b - φ a)]; rw [← Real.rpow_add hba]; congr 1; ring
    refine h1.trans ((add_le_add le_rfl h2).trans_eq ?_)
    linear_combination (Real.Gamma ξ * |nonlocalLambda μ ν a b φ lam δ τ|)⁻¹ *
      ((∑ i : Fin m, |lam i| * (φ b - φ a) ^ (δ i) / Real.Gamma (μ + δ i + 1)) +
        (Real.Gamma (μ + 1))⁻¹) * M_R / (1 - L) * (hexp3 - hexp2) +
      (Real.Gamma (μ + 1))⁻¹ * M_R / (1 - L) * hexp
  have hc := contractingWith_operatorSum hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
  let Y := hc.fixedPoint _
  have hY_fp := hc.fixedPoint_isFixedPt
  have hZY : ‖Z - Y‖ ≤ bvpUlamHyersConst μ ν a b K L φ lam δ τ * M_R := by
    let T := fun x ↦ operatorP μ ν hab hφ lam δ τ f x +
      operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip x
    have hTY : T Y = Y := hY_fp.eq
    have htri : ‖Z - Y‖ ≤ ‖Z - T Z‖ + ‖T Z - T Y‖ := by
      calc ‖Z - Y‖ = ‖(Z - T Z) + (T Z - T Y)‖ := by congr 1; rw [hTY]; abel
        _ ≤ ‖Z - T Z‖ + ‖T Z - T Y‖ := norm_add_le _ _
    have hcontr : ‖T Z - T Y‖ ≤ contractionSigmaAbs μ ν a b K L φ lam δ τ * ‖Z - Y‖ :=
      norm_operatorSum_sub_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip Z Y
    have hmul : (1 - contractionSigmaAbs μ ν a b K L φ lam δ τ) * ‖Z - Y‖ ≤ ‖Z - T Z‖ := by
      linarith
    rw [bvpUlamHyersConst_def, mul_assoc]
    exact ((le_inv_mul_iff₀ (sub_pos.mpr hσ)).mpr hmul).trans
      (mul_le_mul_of_nonneg_left hPQ_diff (inv_nonneg.mpr (sub_pos.mpr hσ).le))
  refine ⟨Y, (isImplicitIntegralBVPSolution_of_fixedPoint hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁
    hMap hLip hY_fp).1, ?_⟩
  have hZY_n := (Z - Y).norm_eq_psiWeightedContinuousNorm hab hφ
  rw [hZY_n] at hZY
  have hEq : EqOn (fun t ↦ (Z - Y) t) (z - Y) (Ioc a b) := fun t ht ↦ by
    dsimp only; rw [PsiWeightedContinuousMap.sub_apply, Pi.sub_apply, hZz t ht]
  dsimp only [ξ]
  rw [← psiWeightedContinuousNorm_congr hEq]; exact hZY

/-- **Repaired matched-boundary BVP Ulam–Hyers stability**: under $(H1)$, $\Lambda \ne 0$, and
$\sigma_{\mathrm{abs}} < 1$, any approximate solution in `MemHilferDomain` satisfying the
nonlocal boundary conditions `\eqref{eq2}`–`\eqref{eq3}` lies within `bvpUlamHyersConst * ε`
of the unique BVP solution in $C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$. -/
theorem isBVPUlamHyersStable_of_contractionSigmaAbs {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1) :
    IsBVPUlamHyersStable μ ν a b φ lam δ τ f := by
  rw [isBVPUlamHyersStable_def]
  exact ⟨bvpUlamHyersConst μ ν a b K L φ lam δ τ,
    bvpUlamHyersConst_pos hab hφ hμ_lo hμ_hi hν₀ hδ hΛ hL₁ hσ,
    fun ε hε z hz_dom hz_lim _ hz_b hres ↦
      bvp_ulam_norm_bound_aux hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ hε.le
        hz_dom hz_lim hz_b hres⟩

/-- **Repaired matched-boundary BVP Ulam–Hyers stability** under `\eqref{41}` ($\sigma < 1$)
with $\Lambda > 0$ and $\lambda_i \ge 0$. -/
theorem isBVPUlamHyersStable_of_contractionSigma_pos {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : 0 < nonlocalLambda μ ν a b φ lam δ τ)
    (hlam : ∀ i, 0 ≤ lam i) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigma μ ν a b K L φ lam δ τ < 1) :
    IsBVPUlamHyersStable μ ν a b φ lam δ τ f := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ ν a b K L φ hΛ hlam] at hσ
  exact isBVPUlamHyersStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ.ne' hK hL₀
    hL₁ hMap hLip hσ

/-- **Repaired matched-boundary BVP Ulam–Hyers–Rassias stability** for a nondecreasing comparison
function $\chi$ with $\chi(a) > 0$. -/
theorem isBVPUlamHyersRassiasStable_of_contractionSigmaAbs {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hχa : 0 < χ a) :
    IsBVPUlamHyersRassiasStable μ ν a b φ lam δ τ f χ := by
  have hχb : 0 < χ b := hχa.trans_le (hχ_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)
  have hC := bvpUlamHyersConst_pos hab hφ hμ_lo hμ_hi hν₀ hδ hΛ hL₁ hσ
  rw [isBVPUlamHyersRassiasStable_def]
  refine ⟨bvpUlamHyersConst μ ν a b K L φ lam δ τ * (χ b / χ a),
    mul_pos hC (div_pos hχb hχa), fun ε hε z hz_dom hz_lim _ hz_b hres ↦ ?_⟩
  obtain ⟨y, hy_sol, hy_norm⟩ := bvp_ulam_norm_bound_aux hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hK
    hL₀ hL₁ hMap hLip hσ (mul_pos hε hχb).le hz_dom hz_lim hz_b fun t ht ↦
      (hres t ht).trans (mul_le_mul_of_nonneg_left
        (hχ_mono (Ioo_subset_Icc_self ht) ⟨hab.le, le_rfl⟩ ht.2.le) hε.le)
  obtain ⟨g, hg_mem, _, hy_eq⟩ :=
    (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f y).mp hy_sol
  have hy_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y :=
    ((memPsiWeightedContinuousOn_sub_rpow_smul (γ := 2 - hilferXi μ ν)
      (δ := hilferXi μ ν) hφ (by linarith) (boundaryCoeff μ ν a b φ lam δ τ g)).add
      (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral (zero_lt_one.trans hμ_lo)
        (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hab hφ hg_mem)).congr
      fun t ht ↦ by
        dsimp only
        rw [hy_eq (Ioc_subset_Icc_self ht), linearIntegralSolution_apply, smul_eq_mul]
  have hz_mem := ((memHilferDomain_def μ ν a b φ z).mp hz_dom).1
  refine ⟨y, hy_sol, fun t ht ↦ ?_⟩
  have hpt := (norm_rpow_smul_le_psiWeightedContinuousNorm hφ (hz_mem.sub hy_mem) ht).trans hy_norm
  rw [smul_eq_mul, Real.norm_eq_abs] at hpt
  have hχt : χ a ≤ χ t := hχ_mono ⟨le_rfl, hab.le⟩ (Ioc_subset_Icc_self ht) ht.1.le
  calc |(φ t - φ a) ^ (2 - hilferXi μ ν) * (z t - y t)|
      ≤ bvpUlamHyersConst μ ν a b K L φ lam δ τ * (ε * χ b) := hpt
    _ = ε * (bvpUlamHyersConst μ ν a b K L φ lam δ τ * (χ b / χ a)) * χ a := by
          field_simp [hχa.ne']
    _ ≤ ε * (bvpUlamHyersConst μ ν a b K L φ lam δ τ * (χ b / χ a)) * χ t :=
          mul_le_mul_of_nonneg_left hχt (mul_nonneg hε.le (mul_pos hC (div_pos hχb hχa)).le)

/-- **Repaired matched-boundary BVP Ulam–Hyers–Rassias stability** under `\eqref{41}`
($\sigma < 1$) with $\Lambda > 0$, $\lambda_i \ge 0$, and $\chi(a) > 0$. -/
theorem isBVPUlamHyersRassiasStable_of_contractionSigma_pos {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : 0 < nonlocalLambda μ ν a b φ lam δ τ) (hlam : ∀ i, 0 ≤ lam i) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hσ : contractionSigma μ ν a b K L φ lam δ τ < 1)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hχa : 0 < χ a) :
    IsBVPUlamHyersRassiasStable μ ν a b φ lam δ τ f χ := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ ν a b K L φ hΛ hlam] at hσ
  exact isBVPUlamHyersRassiasStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ.ne'
    hK hL₀ hL₁ hMap hLip hσ hχ_mono hχa

end Papers.arxiv_2001_08479
