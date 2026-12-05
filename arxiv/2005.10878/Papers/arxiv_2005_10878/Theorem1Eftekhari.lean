module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_10878.NullSpaceProperty

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Repaired Theorem 1 (Eftekhari Uniform-Weight and Unweighted Recovery)

This module formalizes the complete rank-general (`0 < r`, `r ≤ n`, without `2 r ≤ n` or
`\mathrm{rank}(X_r) = r`) and full-threshold (`\delta \le \mathrm{eftekhariRIPBound}(\alpha_1,
\alpha_2)`, `\delta < 1` or nonzero parameter tuple) proof of Theorem 1 (Eqs. (6), (10)–(12)) from
Section II of Hamideh Sadat Fazael Ardakani, Sajad Daei, and Farzan Haddadi, *Multi-weight Nuclear
Norm Minimization for Low-rank Matrix Recovery in Presence of Subspace Prior Information*
(`arXiv:2005.10878v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2005_10878.exists_superSubspace_finrank_eq_of_le`
- `Papers.arxiv_2005_10878.deltaDiag_sq_add_d1Term`
- `Papers.arxiv_2005_10878.eftekhariEdgeQuad_mono_angle`
- `Papers.arxiv_2005_10878.eftekhariSharpRatio_lt_of_ne_zero`
- `Papers.arxiv_2005_10878.eftekhariRIPBound_lt_multiWeightRIPBound_sharp`
- `Papers.arxiv_2005_10878.eftekhariRIPBound_le_multiWeightRIPBound_sharp`
- `Papers.arxiv_2005_10878.not_theorem1_uniform_at_delta_one_fin_two`
- `Papers.arxiv_2005_10878.theorem1_unweighted_repaired`
- `Papers.arxiv_2005_10878.theorem1_uniform_repaired` (Theorem 1)
- `Papers.arxiv_2005_10878.theorem1_uniform_repaired_of_ne_zero`
- `Papers.arxiv_2005_10878.theorem1_uniform_exact_repaired` (Eq. (6))
- `Papers.arxiv_2005_10878.theorem1_uniform_exact_repaired_of_ne_zero`

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Section I-B (Eq. (6), L242–245) and Section II (Theorem 1, Eqs. (10)–(12), L295–311;
    Remark 1, L313–315).
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Super-Subspace Extension Preserving Principal Angles -/

section SuperSubspaceExtension

/-- Given `U` of dimension `≤ r` and `U_tilde` of dimension `r` in `\mathbb{R}^n`, there exists
an `r`-dimensional super-subspace `U' ≥ U` having the exact same principal angles with `U_tilde` as
`U` (constructed by adjoining `r - \dim U` basis vectors of `U_tilde ⊓ Uᗮ`). -/
theorem exists_superSubspace_finrank_eq_of_le {n r : ℕ}
    (U U_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hU : Module.finrank ℝ U ≤ r) (hUt : Module.finrank ℝ U_tilde = r) :
    ∃ U' : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      U ≤ U' ∧ Module.finrank ℝ U' = r ∧
        U'.principalAngles U_tilde = U.principalAngles U_tilde := by
  let E := EuclideanSpace ℝ (Fin n)
  let W : Submodule ℝ E := U_tilde ⊓ Uᗮ
  let T : U_tilde →ₗ[ℝ] U :=
    { toFun := fun x ↦ ⟨U.starProjection x, U.starProjection_apply_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add U.starProjection (x : E) (y : E))
      map_smul' := fun c x ↦ Subtype.ext (map_smul U.starProjection c (x : E)) }
  have hker_map : (LinearMap.ker T).map U_tilde.subtype = W := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.ext_iff,
      ZeroMemClass.coe_zero, T, LinearMap.coe_mk, AddHom.coe_mk, W, Submodule.mem_inf,
      Submodule.starProjection_apply_eq_zero_iff]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      exact ⟨x.2, hx0⟩
    · rintro ⟨hyU, hyO⟩
      exact ⟨⟨y, hyU⟩, hyO, rfl⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker T) = Module.finrank ℝ W := by
    rw [← hker_map]
    exact (Submodule.equivMapOfInjective U_tilde.subtype U_tilde.injective_subtype
      (LinearMap.ker T)).finrank_eq
  have hrng_dim : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ U :=
    Submodule.finrank_le (LinearMap.range T)
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [hker_dim, hUt] at hrk
  have hk_le : r - Module.finrank ℝ U ≤ Module.finrank ℝ W := by omega
  let k : ℕ := r - Module.finrank ℝ U
  let bW := Module.finBasis ℝ W
  let v : Fin k → E := fun i ↦ (bW ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩ : E)
  have hv_lin : LinearIndependent ℝ v := by
    have hli : LinearIndependent ℝ (fun i : Fin k ↦ bW ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩) :=
      bW.linearIndependent.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)
    exact hli.map' W.subtype (Submodule.ker_subtype W)
  let W₁ : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hW1_le : W₁ ≤ W := Submodule.span_le.mpr (by
    rintro y ⟨i, rfl⟩
    exact (bW ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩).2)
  have hW1_dim : Module.finrank ℝ W₁ = k := by
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hdisj : Disjoint U W₁ := by
    refine (Submodule.isOrtho_orthogonal_right U).mono_right ?_ |>.disjoint
    exact hW1_le.trans inf_le_right
  let U' : Submodule ℝ E := U ⊔ W₁
  have hU'_dim : Module.finrank ℝ U' = r := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W₁
    have hinf_bot : (U ⊓ W₁ : Submodule ℝ E) = ⊥ := disjoint_iff.mp hdisj
    have hinf0 : Module.finrank ℝ ↥(U ⊓ W₁) = 0 := by rw [hinf_bot, finrank_bot]
    rw [hinf0, add_zero, hW1_dim] at hsup
    change Module.finrank ℝ ↥(U ⊔ W₁) = r
    dsimp only [k] at hsup
    omega
  have hproj_eq : ∀ x : E, U'.starProjection x = U.starProjection x + W₁.starProjection x := by
    intro x
    let p : E := U.starProjection x + W₁.starProjection x
    have hp_mem : p ∈ U' :=
      Submodule.add_mem _ (Submodule.mem_sup_left (U.starProjection_apply_mem x))
        (Submodule.mem_sup_right (W₁.starProjection_apply_mem x))
    have hxp_orth : x - p ∈ U'ᗮ := by
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, w, hw, rfl⟩
      have h1 : ⟪u, x - U.starProjection x⟫_ℝ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal x u hu
      have h2 : ⟪u, W₁.starProjection x⟫_ℝ = 0 :=
        (hW1_le.trans inf_le_right) (W₁.starProjection_apply_mem x) u hu
      have h3 : ⟪w, x - W₁.starProjection x⟫_ℝ = 0 :=
        Submodule.sub_starProjection_mem_orthogonal x w hw
      have h4 : ⟪w, U.starProjection x⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (hW1_le.trans inf_le_right) hw (U.starProjection x) (U.starProjection_apply_mem x)
      have hsplit : x - p = (x - U.starProjection x) - W₁.starProjection x := by
        dsimp [p]; abel
      have hsplit2 : x - p = (x - W₁.starProjection x) - U.starProjection x := by
        dsimp [p]; abel
      rw [inner_add_left]
      calc ⟪u, x - p⟫_ℝ + ⟪w, x - p⟫_ℝ
          = (⟪u, x - U.starProjection x⟫_ℝ - ⟪u, W₁.starProjection x⟫_ℝ) +
              (⟪w, x - W₁.starProjection x⟫_ℝ - ⟪w, U.starProjection x⟫_ℝ) := by
            conv_lhs =>
              lhs; rw [hsplit, inner_sub_right]
            conv_lhs =>
              rhs; rw [hsplit2, inner_sub_right]
        _ = 0 := by rw [h1, h2, h3, h4]; norm_num
    have hsplit_x : x = p + (x - p) := by abel
    conv_lhs => rw [hsplit_x]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem,
      (Submodule.starProjection_apply_eq_zero_iff U').mpr hxp_orth, add_zero]
  have hsin_eq : U'.sinThetaMap U_tilde = U.sinThetaMap U_tilde := by
    ext x
    rw [Submodule.sinThetaMap_apply, Submodule.sinThetaMap_apply, hproj_eq, map_add]
    have hw_mem : W₁.starProjection x ∈ U_tilde :=
      (hW1_le.trans inf_le_left) (W₁.starProjection_apply_mem x)
    have hw_zero : U_tildeᗮ.starProjection (W₁.starProjection x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff U_tildeᗮ).mpr
        (by simpa [Submodule.orthogonal_orthogonal] using hw_mem)
    rw [hw_zero, add_zero]
  refine ⟨U', le_sup_left, hU'_dim, ?_⟩
  rw [Submodule.principalAngles_def, Submodule.principalAngles_def,
    Submodule.principalSines_def, Submodule.principalSines_def,
    show (U'.sinThetaMap U_tilde : E →ₗ[ℝ] E) = (U.sinThetaMap U_tilde : E →ₗ[ℝ] E) by
      rw [hsin_eq]]

end SuperSubspaceExtension

/-! ### 2. 1D Identities and Sharp Eftekhari Ratio Inequality -/

section SharpRatioInequality

/-- Exact 1D identity `\Delta_L(c, \theta)^2 + d_1(c, \theta) = \mathrm{eftekhariEdgeQuad}(c,
\theta)` governing the row/column rank-1 bound in Theorem 1. -/
theorem deltaDiag_sq_add_d1Term (c θ : ℝ) :
    deltaDiag (fun _ : Fin 1 ↦ θ) (fun _ : Fin 1 ↦ c) 0 ^ 2 + d1Term c θ =
      eftekhariEdgeQuad c θ := by
  rw [deltaDiag_sq, d1Term_def, eftekhariEdgeQuad_def]
  set D := c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
  by_cases hD : D = 0
  · simp [hD]
  · have hD_pos : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD)
    have hs_ne : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hs_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    simp only [hD, ↓reduceIte]
    field_simp [hs_ne, hD]
    rw [sub_sq]
    have hrhs : D * Real.sqrt D * (Real.sqrt D * (2 + c ^ 2) - c * 2) =
        D * Real.sqrt D ^ 2 * (2 + c ^ 2) - 2 * c * D * Real.sqrt D := by ring
    rw [hrhs, hs_sq]
    have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
    have hD_eq : D = c ^ 2 + (1 - c ^ 2) * Real.sin θ ^ 2 := by
      rw [show D = c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 from rfl, hcos]; ring
    rw [hcos, hD_eq]
    ring

/-- Angle monotonicity of `eftekhariEdgeQuad c θ` on `[0, \pi / 2]` for `c \in [0, 1]`. -/
theorem eftekhariEdgeQuad_mono_angle {c θ₁ θ₂ : ℝ} (hc : c ∈ Set.Icc 0 1)
    (h0 : 0 ≤ θ₁) (h12 : θ₁ ≤ θ₂) (hpi : θ₂ ≤ Real.pi / 2) :
    eftekhariEdgeQuad c θ₁ ≤ eftekhariEdgeQuad c θ₂ := by
  set D₁ := c ^ 2 * Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2
  set D₂ := c ^ 2 * Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2
  by_cases hD1 : D₁ = 0
  · have hD1' : c ^ 2 * Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 0 := hD1
    rw [eftekhariEdgeQuad_def]
    simp only [hD1', ↓reduceIte]
    rw [← deltaDiag_sq_add_d1Term c θ₂]
    exact add_nonneg (sq_nonneg _) (d1Term_nonneg c θ₂)
  · have hD1_pos : 0 < D₁ := lt_of_le_of_ne (by positivity) (Ne.symm hD1)
    have hD1' : c ^ 2 * Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 ≠ 0 := hD1
    have hs1 : 0 ≤ Real.sin θ₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (h12.trans (hpi.trans (by linarith [Real.pi_pos])))
    have hs12 : Real.sin θ₁ ≤ Real.sin θ₂ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi h12
    have hss : Real.sin θ₁ ^ 2 ≤ Real.sin θ₂ ^ 2 := pow_le_pow_left₀ hs1 hs12 2
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have hD1_eq : D₁ = c ^ 2 + (1 - c ^ 2) * Real.sin θ₁ ^ 2 := by
      linear_combination c ^ 2 * Real.cos_sq_add_sin_sq θ₁
    have hD2_eq : D₂ = c ^ 2 + (1 - c ^ 2) * Real.sin θ₂ ^ 2 := by
      linear_combination c ^ 2 * Real.cos_sq_add_sin_sq θ₂
    have hD12 : D₁ ≤ D₂ := by
      rw [hD1_eq, hD2_eq]
      nlinarith [hc2, hss]
    have hD2_pos : 0 < D₂ := hD1_pos.trans_le hD12
    have hD2' : c ^ 2 * Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 ≠ 0 := hD2_pos.ne'
    have hsD1_pos : 0 < Real.sqrt D₁ := Real.sqrt_pos.mpr hD1_pos
    have hsD12 : Real.sqrt D₁ ≤ Real.sqrt D₂ := Real.sqrt_le_sqrt hD12
    rw [eftekhariEdgeQuad_def, eftekhariEdgeQuad_def]
    simp only [hD1', hD2', ↓reduceIte]
    have hdiv : 2 * c / Real.sqrt D₂ ≤ 2 * c / Real.sqrt D₁ :=
      div_le_div_of_nonneg_left (by linarith [hc.1]) hsD1_pos hsD12
    linarith

private lemma single_var_quad_le (c t : ℝ) (hc0 : 0 ≤ c) (hct : c ≤ t) (ht1 : t ≤ 1) :
    81 * (2 - 2 * t + c ^ 2) ≤ 88 * max (1 - t ^ 2 + c ^ 2) (2 * (1 - t ^ 2)) ∧
      (¬ (c = 0 ∧ t = 1) →
        81 * (2 - 2 * t + c ^ 2) < 88 * max (1 - t ^ 2 + c ^ 2) (2 * (1 - t ^ 2))) := by
  by_cases hct1 : c ^ 2 + t ^ 2 ≤ 1
  · have hmax : max (1 - t ^ 2 + c ^ 2) (2 * (1 - t ^ 2)) = 2 * (1 - t ^ 2) :=
      max_eq_right (by linarith)
    rw [hmax]
    by_cases ht12 : t ≤ 12 / 17
    · have ht0 : 0 ≤ t := hc0.trans hct
      have hc2_le : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc0 hct 2
      have hpoly : 88 * (2 * (1 - t ^ 2)) - 81 * (2 - 2 * t + c ^ 2) =
          81 * (t ^ 2 - c ^ 2) + 257 * t * (12 / 17 - t) +
            (330 / 17) * (12 / 17 - t) + 86 / 289 := by ring
      have hstrict : 0 < 88 * (2 * (1 - t ^ 2)) - 81 * (2 - 2 * t + c ^ 2) := by
        nlinarith [sub_nonneg.mpr hc2_le, sub_nonneg.mpr ht12, ht0]
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · push Not at ht12
      have hdiff : 88 * (2 * (1 - t ^ 2)) - 81 * (2 - 2 * t + c ^ 2) =
          81 * (1 - t ^ 2 - c ^ 2) + (1 - t) * (95 * t - 67) := by ring
      have h95 : 0 < 95 * t - 67 := by linarith
      have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hrem : 0 ≤ 1 - t ^ 2 - c ^ 2 := by linarith
      refine ⟨by nlinarith, fun hne ↦ ?_⟩
      by_cases ht_eq : t = 1
      · subst ht_eq
        have hc0' : c = 0 := by
          have hc2 : c ^ 2 ≤ 0 := by linarith
          nlinarith [sq_nonneg c]
        exact absurd ⟨hc0', rfl⟩ hne
      · have h1mt_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_eq)
        have hstrict : 0 < (1 - t) * (95 * t - 67) := mul_pos h1mt_pos h95
        nlinarith
  · push Not at hct1
    have hmax : max (1 - t ^ 2 + c ^ 2) (2 * (1 - t ^ 2)) = 1 - t ^ 2 + c ^ 2 :=
      max_eq_left (by linarith)
    rw [hmax]
    have ht0 : 0 ≤ t := hc0.trans hct
    have hc2_le : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc0 hct 2
    have ht2_ge : (1 / 2 : ℝ) < t ^ 2 := by linarith
    have ht12 : (12 / 17 : ℝ) < t := by nlinarith
    have h95 : 0 < 95 * t - 67 := by linarith
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hdiff : 88 * (1 - t ^ 2 + c ^ 2) - 81 * (2 - 2 * t + c ^ 2) =
        7 * (c ^ 2 + t ^ 2 - 1) + (1 - t) * (95 * t - 67) := by ring
    have hstrict : 0 < 88 * (1 - t ^ 2 + c ^ 2) - 81 * (2 - 2 * t + c ^ 2) := by
      nlinarith [mul_nonneg h1mt h95.le]
    exact ⟨by linarith, fun _ ↦ by linarith⟩

private lemma two_var_sharp_ineq {c₁ t₁ c₂ t₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hct₁ : c₁ ≤ t₁) (ht₁ : t₁ ≤ 1)
    (hc₂ : 0 ≤ c₂) (hct₂ : c₂ ≤ t₂) (ht₂ : t₂ ≤ 1)
    (hne : ¬ ((c₁ = 0 ∧ t₁ = 1) ∧ (c₂ = 0 ∧ t₂ = 1))) :
    let Q₁ := 2 - 2 * t₁ + c₁ ^ 2
    let Q₂ := 2 - 2 * t₂ + c₂ ^ 2
    let A₁ := Real.sqrt (1 - t₁ ^ 2 + c₁ ^ 2)
    let A₂ := Real.sqrt (1 - t₂ ^ 2 + c₂ ^ 2)
    let E₁ := Real.sqrt (2 * (1 - t₁ ^ 2))
    let E₂ := Real.sqrt (2 * (1 - t₂ ^ 2))
    81 * (Q₁ + Q₂ + 2 * E₁ * E₂) < 100 * max ((A₁ + A₂) ^ 2) ((E₁ + E₂) ^ 2) := by
  intro Q₁ Q₂ A₁ A₂ E₁ E₂
  have h1t₁ : 0 ≤ 1 - t₁ ^ 2 := by nlinarith [hc₁.trans hct₁]
  have h1t₂ : 0 ≤ 1 - t₂ ^ 2 := by nlinarith [hc₂.trans hct₂]
  have hA₁_sq : A₁ ^ 2 = 1 - t₁ ^ 2 + c₁ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg c₁])
  have hA₂_sq : A₂ ^ 2 = 1 - t₂ ^ 2 + c₂ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg c₂])
  have hE₁_sq : E₁ ^ 2 = 2 * (1 - t₁ ^ 2) := Real.sq_sqrt (by linarith)
  have hE₂_sq : E₂ ^ 2 = 2 * (1 - t₂ ^ 2) := Real.sq_sqrt (by linarith)
  have hA₁_nn : 0 ≤ A₁ := Real.sqrt_nonneg _
  have hA₂_nn : 0 ≤ A₂ := Real.sqrt_nonneg _
  have hE₁_nn : 0 ≤ E₁ := Real.sqrt_nonneg _
  have hE₂_nn : 0 ≤ E₂ := Real.sqrt_nonneg _
  have hs₁ := single_var_quad_le c₁ t₁ hc₁ hct₁ ht₁
  have hs₂ := single_var_quad_le c₂ t₂ hc₂ hct₂ ht₂
  let M₁ := max A₁ E₁
  let M₂ := max A₂ E₂
  have hM₁_sq : M₁ ^ 2 = max (A₁ ^ 2) (E₁ ^ 2) := by
    dsimp only [M₁]
    rcases le_total A₁ E₁ with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hA₁_nn h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hE₁_nn h 2)]
  have hM₂_sq : M₂ ^ 2 = max (A₂ ^ 2) (E₂ ^ 2) := by
    dsimp only [M₂]
    rcases le_total A₂ E₂ with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hA₂_nn h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hE₂_nn h 2)]
  have hQ₁_le : 81 * Q₁ ≤ 88 * M₁ ^ 2 := by
    rw [hM₁_sq, hA₁_sq, hE₁_sq]; exact hs₁.1
  have hQ₂_le : 81 * Q₂ ≤ 88 * M₂ ^ 2 := by
    rw [hM₂_sq, hA₂_sq, hE₂_sq]; exact hs₂.1
  have hQ_sum : 81 * (Q₁ + Q₂) < 88 * (M₁ ^ 2 + M₂ ^ 2) := by
    by_cases h1 : c₁ = 0 ∧ t₁ = 1
    · have h2 : ¬ (c₂ = 0 ∧ t₂ = 1) := fun h ↦ hne ⟨h1, h⟩
      have hQ₂_lt : 81 * Q₂ < 88 * M₂ ^ 2 := by
        rw [hM₂_sq, hA₂_sq, hE₂_sq]; exact hs₂.2 h2
      linarith
    · have hQ₁_lt : 81 * Q₁ < 88 * M₁ ^ 2 := by
        rw [hM₁_sq, hA₁_sq, hE₁_sq]; exact hs₁.2 h1
      linarith
  have hmixed_aux : ∀ {a₁ e₁ a₂ e₂ : ℝ}, 0 ≤ a₁ → 0 ≤ e₁ → 0 ≤ a₂ → 0 ≤ e₂ →
      (12 / 17) * e₁ ≤ a₁ → e₁ ≥ a₁ → a₂ ≥ e₂ →
      88 * e₁ ^ 2 + 88 * a₂ ^ 2 + 162 * e₁ * e₂ ≤ 100 * max ((a₁ + a₂) ^ 2) ((e₁ + e₂) ^ 2) := by
    intro a₁ e₁ a₂ e₂ ha₁ he₁ ha₂ he₂ hratio hEA₁ hAE₂
    rcases le_total (a₁ + a₂) (e₁ + e₂) with hsum | hsum
    · have ha2_le : a₂ ≤ (5 / 17) * e₁ + e₂ := by linarith
      have ha2_sq : a₂ ^ 2 ≤ ((5 / 17) * e₁ + e₂) ^ 2 :=
        pow_le_pow_left₀ ha₂ ha2_le 2
      have hsos : 100 * (e₁ + e₂) ^ 2 -
          (88 * e₁ ^ 2 + 88 * ((5 / 17) * e₁ + e₂) ^ 2 + 162 * e₁ * e₂) =
          12 * (e₂ - (39 / 68) * e₁) ^ 2 + (509 / 1156) * e₁ ^ 2 := by ring
      have hnn : 0 ≤ 12 * (e₂ - (39 / 68) * e₁) ^ 2 + (509 / 1156) * e₁ ^ 2 := by positivity
      have hle : 88 * e₁ ^ 2 + 88 * a₂ ^ 2 + 162 * e₁ * e₂ ≤ 100 * (e₁ + e₂) ^ 2 := by
        nlinarith [ha2_sq, hsos, hnn]
      exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    · have he2_le : e₂ ≤ a₁ + a₂ - e₁ := by linarith
      have hpoly : 100 * (a₁ + a₂) ^ 2 - (88 * e₁ ^ 2 + 88 * a₂ ^ 2 + 162 * e₁ * e₂) ≥
          12 * a₂ ^ 2 + (200 * a₁ - 162 * e₁) * a₂ +
            (100 * a₁ ^ 2 - 162 * a₁ * e₁ + 74 * e₁ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left he2_le he₁]
      have hquad_nn : 0 ≤ 12 * a₂ ^ 2 + (200 * a₁ - 162 * e₁) * a₂ +
          (100 * a₁ ^ 2 - 162 * a₁ * e₁ + 74 * e₁ ^ 2) := by
        by_cases hlin : 0 ≤ 200 * a₁ - 162 * e₁
        · have hsos1 : 100 * a₁ ^ 2 - 162 * a₁ * e₁ + 74 * e₁ ^ 2 =
              (10 * a₁ - (81 / 10) * e₁) ^ 2 + (839 / 100) * e₁ ^ 2 := by ring
          have hnn1 : 0 ≤ 100 * a₁ ^ 2 - 162 * a₁ * e₁ + 74 * e₁ ^ 2 := by
            rw [hsos1]; positivity
          nlinarith [sq_nonneg a₂, mul_nonneg hlin ha₂]
        · push Not at hlin
          have hsos2 :
              12 * (12 * a₂ ^ 2 + (200 * a₁ - 162 * e₁) * a₂ +
                (100 * a₁ ^ 2 - 162 * a₁ * e₁ + 74 * e₁ ^ 2)) =
              (12 * a₂ + 100 * a₁ - 81 * e₁) ^ 2 +
                8800 * (a₁ - (12 / 17) * e₁) * ((81 / 100) * e₁ - a₁) +
                (15576 / 17) * e₁ * (a₁ - (12 / 17) * e₁) + (1527 / 289) * e₁ ^ 2 := by ring
          have h1 : 0 ≤ a₁ - (12 / 17) * e₁ := sub_nonneg.mpr hratio
          have h2 : 0 ≤ (81 / 100) * e₁ - a₁ := by linarith
          have h12 : 0 ≤ 12 * (12 * a₂ ^ 2 + (200 * a₁ - 162 * e₁) * a₂ +
              (100 * a₁ ^ 2 - 162 * a₁ * e₁ + 74 * e₁ ^ 2)) := by
            rw [hsos2]; positivity
          linarith
      have hle : 88 * e₁ ^ 2 + 88 * a₂ ^ 2 + 162 * e₁ * e₂ ≤ 100 * (a₁ + a₂) ^ 2 := by linarith
      exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  rcases le_total A₁ E₁ with h1 | h1 <;> rcases le_total A₂ E₂ with h2 | h2
  · dsimp only [M₁, M₂] at hQ_sum; rw [max_eq_right h1, max_eq_right h2] at hQ_sum
    have hid : 100 * (E₁ + E₂) ^ 2 - (88 * (E₁ ^ 2 + E₂ ^ 2) + 162 * E₁ * E₂) =
        12 * E₁ ^ 2 + 38 * E₁ * E₂ + 12 * E₂ ^ 2 := by ring
    have hnn : 0 ≤ 12 * E₁ ^ 2 + 38 * E₁ * E₂ + 12 * E₂ ^ 2 := by positivity
    have hle : 88 * (E₁ ^ 2 + E₂ ^ 2) + 162 * E₁ * E₂ ≤ 100 * (E₁ + E₂) ^ 2 := by linarith
    have hmax := hle.trans (mul_le_mul_of_nonneg_left
      (le_max_right ((A₁ + A₂) ^ 2) ((E₁ + E₂) ^ 2)) (by norm_num))
    linarith only [hQ_sum, hmax]
  · have hM₁ : M₁ = E₁ := max_eq_right h1; have hM₂ : M₂ = A₂ := max_eq_left h2
    have hratio₁ : (12 / 17) * E₁ ≤ A₁ := by
      refine (sq_le_sq₀ (mul_nonneg (by norm_num) hE₁_nn) hA₁_nn).mp ?_
      rw [mul_pow, hE₁_sq, hA₁_sq]
      have hc0 : (12 / 17 : ℝ) ^ 2 * (2 * (1 - t₁ ^ 2)) ≤ 1 - t₁ ^ 2 := by nlinarith only [h1t₁]
      linarith only [hc0, sq_nonneg c₁]
    have hsum_le := hmixed_aux hA₁_nn hE₁_nn hA₂_nn hE₂_nn hratio₁ h1 h2
    rw [hM₁, hM₂] at hQ_sum; linarith only [hQ_sum, hsum_le]
  · have hM₁ : M₁ = A₁ := max_eq_left h1; have hM₂ : M₂ = E₂ := max_eq_right h2
    have hratio₂ : (12 / 17) * E₂ ≤ A₂ := by
      refine (sq_le_sq₀ (mul_nonneg (by norm_num) hE₂_nn) hA₂_nn).mp ?_
      rw [mul_pow, hE₂_sq, hA₂_sq]
      have hc0 : (12 / 17 : ℝ) ^ 2 * (2 * (1 - t₂ ^ 2)) ≤ 1 - t₂ ^ 2 := by nlinarith only [h1t₂]
      linarith only [hc0, sq_nonneg c₂]
    have hsum_le := hmixed_aux hA₂_nn hE₂_nn hA₁_nn hE₁_nn hratio₂ h2 h1
    rw [hM₁, hM₂] at hQ_sum; rw [add_comm A₂ A₁, add_comm E₂ E₁] at hsum_le
    linarith only [hQ_sum, hsum_le]
  · dsimp only [M₁, M₂] at hQ_sum; rw [max_eq_left h1, max_eq_left h2] at hQ_sum
    have hprod : 162 * E₁ * E₂ ≤ 162 * A₁ * A₂ := by
      have hmul := mul_le_mul h1 h2 hE₂_nn hA₁_nn; linarith only [hmul]
    have hid : 100 * (A₁ + A₂) ^ 2 - (88 * (A₁ ^ 2 + A₂ ^ 2) + 162 * A₁ * A₂) =
        12 * A₁ ^ 2 + 38 * A₁ * A₂ + 12 * A₂ ^ 2 := by ring
    have hnn : 0 ≤ 12 * A₁ ^ 2 + 38 * A₁ * A₂ + 12 * A₂ ^ 2 := by positivity
    have hle : 88 * (A₁ ^ 2 + A₂ ^ 2) + 162 * E₁ * E₂ ≤ 100 * (A₁ + A₂) ^ 2 := by
      linarith only [hprod, hid, hnn]
    have hmax := hle.trans (mul_le_mul_of_nonneg_left
      (le_max_left ((A₁ + A₂) ^ 2) ((E₁ + E₂) ^ 2)) (by norm_num))
    linarith only [hQ_sum, hmax]

private lemma trig_param_elim {c θ : ℝ} (hc : c ∈ Set.Icc 0 1)
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    ∃ t : ℝ, c ≤ t ∧ t ≤ 1 ∧
      ((c = 0 ∧ t = 1) ↔ (c = 0 ∧ θ = 0)) ∧
      eftekhariEdgeQuad c θ = 2 - 2 * t + c ^ 2 ∧
      alpha3Term c θ = Real.sqrt (1 - t ^ 2 + c ^ 2) ∧
      eftekhariAlpha2Term c θ = Real.sqrt (2 * (1 - t ^ 2)) := by
  set D := c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
  set d := Real.sqrt D
  have hD_eq : D = c ^ 2 + (1 - c ^ 2) * Real.sin θ ^ 2 := by
    linear_combination c ^ 2 * Real.cos_sq_add_sin_sq θ
  have hc2_le : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have hs2_le : Real.sin θ ^ 2 ≤ 1 := by
    linarith [sq_nonneg (Real.cos θ), Real.cos_sq_add_sin_sq θ]
  have hD_ge : c ^ 2 ≤ D := by rw [hD_eq]; nlinarith [sub_nonneg.mpr hc2_le, sq_nonneg (Real.sin θ)]
  have hD_le : D ≤ 1 := by rw [hD_eq]; nlinarith [sub_nonneg.mpr hc2_le, hs2_le]
  have hD_nn : 0 ≤ D := by positivity
  by_cases hD0 : D = 0
  · have hc0 : c = 0 := by nlinarith [sq_nonneg c, hD_ge, hD0]
    have hs0 : Real.sin θ = 0 := by
      have hs2 : Real.sin θ ^ 2 = 0 := by nlinarith [sq_nonneg (Real.sin θ), hD_eq, hD0, hc0]
      exact sq_eq_zero_iff.mp hs2
    have hθ0 : θ = 0 := by
      by_contra hne0
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm hne0))
        (by linarith [hθ.2, Real.pi_pos])).ne' hs0
    refine ⟨1, hc.2, le_rfl, by simp [hc0, hθ0], ?_, ?_, ?_⟩
    · rw [eftekhariEdgeQuad_def]; simp [hc0, hs0]
    · rw [alpha3Term_def]; simp [hc0, hs0]
    · rw [eftekhariAlpha2Term_def]; simp [hc0, hs0]
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    have hD_ne' : c ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := hD0
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
    have hc_le_d : c ≤ d := (Real.sqrt_sq hc.1).symm.trans_le (Real.sqrt_le_sqrt hD_ge)
    have hd_le_1 : d ≤ 1 := Real.sqrt_le_one.mpr hD_le
    let t := c / d
    refine ⟨t, le_div_self hc.1 hd_pos hd_le_1, (div_le_one hd_pos).mpr hc_le_d, ?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨rfl, ht_eq⟩; exfalso; have : t = 0 := by simp [t]
        linarith
      · rintro ⟨rfl, rfl⟩; exfalso; simp [D] at hD0
    · rw [eftekhariEdgeQuad_def]; simp only [hD_ne', ↓reduceIte]; dsimp [t, d]; ring
    · rw [alpha3Term_def]; simp only [hD_ne', ↓reduceIte]; congr 1
      have hd_sq : d ^ 2 = D := Real.sq_sqrt hD_nn
      have hnum : c ^ 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2 = (1 + c ^ 2) * D - c ^ 2 := by
        have h1 : c ^ 4 * Real.cos θ ^ 2 + Real.sin θ ^ 2 =
            c ^ 4 + (1 - c ^ 4) * Real.sin θ ^ 2 := by
          linear_combination c ^ 4 * Real.cos_sq_add_sin_sq θ
        rw [h1, hD_eq]; ring
      rw [hnum]; dsimp [t]; field_simp [hd_pos.ne']; rw [hd_sq]; ring
    · rw [eftekhariAlpha2Term_def]; simp only [hD_ne', ↓reduceIte]; congr 1
      have hd_sq : d ^ 2 = D := Real.sq_sqrt hD_nn
      have hnum : (1 - c ^ 2) * Real.sin θ ^ 2 = D - c ^ 2 := by rw [hD_eq]; ring
      rw [mul_assoc, hnum]; dsimp [t]; field_simp [hd_pos.ne']; rw [hd_sq]; ring

/-- **Strict sharpness of the rank-1 ratio over Eftekhari's `0.9` threshold**: for
`c₁, c₂ ∈ [0, 1]`, `\theta₁, \theta₂ ∈ [0, \pi / 2]` not all zero,
`eftekhariSharpRatio c₁ c₂ \theta₁ \theta₂ < (\max(\alpha₁, \alpha₂) / \sqrt{30}) / 0.9`. -/
theorem eftekhariSharpRatio_lt_of_ne_zero {c₁ c₂ θ₁ θ₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hθ₁ : θ₁ ∈ Set.Icc 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Icc 0 (Real.pi / 2))
    (hne : ¬ (c₁ = 0 ∧ c₂ = 0 ∧ θ₁ = 0 ∧ θ₂ = 0)) :
    eftekhariSharpRatio c₁ c₂ θ₁ θ₂ <
      (max (eftekhariAlpha1 c₁ c₂ θ₁ θ₂) (eftekhariAlpha2 c₁ c₂ θ₁ θ₂) / Real.sqrt 30) /
        (9 / 10) := by
  obtain ⟨t₁, hct₁, ht₁, hiff₁, hQ₁, hA₁, hE₁⟩ := trig_param_elim hc₁ hθ₁
  obtain ⟨t₂, hct₂, ht₂, hiff₂, hQ₂, hA₂, hE₂⟩ := trig_param_elim hc₂ hθ₂
  have hne_t : ¬ ((c₁ = 0 ∧ t₁ = 1) ∧ (c₂ = 0 ∧ t₂ = 1)) := by
    rintro ⟨h1, h2⟩
    exact hne ⟨(hiff₁.mp h1).1, (hiff₂.mp h2).1, (hiff₁.mp h1).2, (hiff₂.mp h2).2⟩
  have htwo := two_var_sharp_ineq hc₁.1 hct₁ ht₁ hc₂.1 hct₂ ht₂ hne_t
  dsimp only at htwo
  rw [← hQ₁, ← hQ₂, ← hA₁, ← hA₂, ← hE₁, ← hE₂] at htwo
  have hs30_pos : 0 < Real.sqrt 30 := Real.sqrt_pos.mpr (by norm_num)
  rw [eftekhariSharpRatio_def, div_div, mul_comm (Real.sqrt 30) (9 / 10), ← div_div,
    div_lt_div_iff_of_pos_right hs30_pos, eftekhariAlpha1_def, eftekhariAlpha2_def]
  set A₁ := alpha3Term c₁ θ₁; set A₂ := alpha3Term c₂ θ₂
  set E₁ := eftekhariAlpha2Term c₁ θ₁; set E₂ := eftekhariAlpha2Term c₂ θ₂
  have hrhs_pos : 0 < max (A₁ + A₂) (E₁ + E₂) / (9 / 10) := by
    have hsq_pos : 0 < max ((A₁ + A₂) ^ 2) ((E₁ + E₂) ^ 2) := by
      have hrad_nn : 0 ≤ eftekhariEdgeQuad c₁ θ₁ + eftekhariEdgeQuad c₂ θ₂ + 2 * E₁ * E₂ := by
        rw [← deltaDiag_sq_add_d1Term c₁ θ₁, ← deltaDiag_sq_add_d1Term c₂ θ₂]
        have := eftekhariAlpha2Term_nonneg c₁ θ₁; have := eftekhariAlpha2Term_nonneg c₂ θ₂
        have := d1Term_nonneg c₁ θ₁; have := d1Term_nonneg c₂ θ₂; positivity
      linarith
    have hpos_m : 0 < max (A₁ + A₂) (E₁ + E₂) := by
      rcases lt_max_iff.mp hsq_pos with h | h
      · exact lt_max_of_lt_left (lt_of_le_of_ne
          (add_nonneg (alpha3Term_nonneg _ _) (alpha3Term_nonneg _ _)) (sq_pos_iff.mp h).symm)
      · exact lt_max_of_lt_right (lt_of_le_of_ne
          (add_nonneg (eftekhariAlpha2Term_nonneg _ _) (eftekhariAlpha2Term_nonneg _ _))
          (sq_pos_iff.mp h).symm)
    exact div_pos hpos_m (by norm_num)
  refine (Real.sqrt_lt' hrhs_pos).mpr ?_
  have hmax_sq : (max (A₁ + A₂) (E₁ + E₂)) ^ 2 = max ((A₁ + A₂) ^ 2) ((E₁ + E₂) ^ 2) := by
    have ha : 0 ≤ A₁ + A₂ := add_nonneg (alpha3Term_nonneg _ _) (alpha3Term_nonneg _ _)
    have he : 0 ≤ E₁ + E₂ :=
      add_nonneg (eftekhariAlpha2Term_nonneg _ _) (eftekhariAlpha2Term_nonneg _ _)
    rcases le_total (A₁ + A₂) (E₁ + E₂) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ he h 2)]
  rw [div_pow, hmax_sq, show max ((A₁ + A₂) ^ 2) ((E₁ + E₂) ^ 2) / ((9 / 10 : ℝ) ^ 2) =
    (100 / 81) * max ((A₁ + A₂) ^ 2) ((E₁ + E₂) ^ 2) by ring]
  linarith

private lemma multiWeightRIPBound_strictAnti {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) :
    multiWeightRIPBound ρ₂ < multiWeightRIPBound ρ₁ := by
  rw [multiWeightRIPBound_def, multiWeightRIPBound_def,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Strict RIP threshold comparison: for `c₁, c₂ ∈ [0, 1]` and `\theta₁, \theta₂ ∈ [0, \pi / 2]`
not all zero, Eftekhari's RIP threshold is strictly tighter than `multiWeightRIPBound` evaluated at
`eftekhariSharpRatio`. -/
theorem eftekhariRIPBound_lt_multiWeightRIPBound_sharp {c₁ c₂ θ₁ θ₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hθ₁ : θ₁ ∈ Set.Icc 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Icc 0 (Real.pi / 2))
    (hne : ¬ (c₁ = 0 ∧ c₂ = 0 ∧ θ₁ = 0 ∧ θ₂ = 0)) :
    eftekhariRIPBound (eftekhariAlpha1 c₁ c₂ θ₁ θ₂) (eftekhariAlpha2 c₁ c₂ θ₁ θ₂) <
      multiWeightRIPBound (eftekhariSharpRatio c₁ c₂ θ₁ θ₂) := by
  rw [eftekhariRIPBound_eq_multiWeightRIPBound]
  exact multiWeightRIPBound_strictAnti (eftekhariSharpRatio_nonneg _ _ _ _)
    (eftekhariSharpRatio_lt_of_ne_zero hc₁ hc₂ hθ₁ hθ₂ hne)

/-- Weak RIP threshold comparison for all `c₁, c₂ ∈ [0, 1]` and `\theta₁, \theta₂ ∈ [0, \pi / 2]`
(equality holds at `(0, 0, 0, 0)`, where both bounds equal `1`). -/
theorem eftekhariRIPBound_le_multiWeightRIPBound_sharp {c₁ c₂ θ₁ θ₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hθ₁ : θ₁ ∈ Set.Icc 0 (Real.pi / 2)) (hθ₂ : θ₂ ∈ Set.Icc 0 (Real.pi / 2)) :
    eftekhariRIPBound (eftekhariAlpha1 c₁ c₂ θ₁ θ₂) (eftekhariAlpha2 c₁ c₂ θ₁ θ₂) ≤
      multiWeightRIPBound (eftekhariSharpRatio c₁ c₂ θ₁ θ₂) := by
  by_cases hne : ¬ (c₁ = 0 ∧ c₂ = 0 ∧ θ₁ = 0 ∧ θ₂ = 0)
  · exact (eftekhariRIPBound_lt_multiWeightRIPBound_sharp hc₁ hc₂ hθ₁ hθ₂ hne).le
  · push Not at hne
    rcases hne with ⟨rfl, rfl, rfl, rfl⟩
    have ha1 : eftekhariAlpha1 0 0 0 0 = 0 := by simp [eftekhariAlpha1_def, alpha3Term_def]
    have ha2 : eftekhariAlpha2 0 0 0 0 = 0 := by
      simp [eftekhariAlpha2_def, eftekhariAlpha2Term_def]
    have hsr : eftekhariSharpRatio 0 0 0 0 = 0 := by
      simp [eftekhariSharpRatio_def, eftekhariEdgeQuad_def, eftekhariAlpha2Term_def]
    rw [ha1, ha2, hsr, eftekhariRIPBound_eq_multiWeightRIPBound]
    simp

end SharpRatioInequality

/-! ### 3. Rank-1 Row/Column Direct Frobenius Bound (`2 r ≤ n`) -/

section RankOneDirectBound

private lemma nuclearNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    nuclearNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nuclearNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.nuclearNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.nuclearNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma diagL12Entry_sq_add_diagL22Entry_sub_one_sq {r : ℕ}
    (θ lam1 : Fin r → ℝ) (i : Fin r) :
    diagL12Entry θ lam1 i ^ 2 + (diagL22Entry θ lam1 i - 1) ^ 2 =
      d1Term (lam1 i) (θ i) := by
  rw [diagL12Entry_def, diagL22Entry_def, d1Term_def, ← deltaDiag_sq]
  set d := deltaDiag θ lam1 i
  by_cases hd : d = 0
  · simp [hd]
  · have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hsq : √(d ^ 2) = d := Real.sqrt_sq (deltaDiag_nonneg θ lam1 i)
    simp only [hd, hd2, ↓reduceIte]
    rw [hsq]
    ring

private lemma matrixFrobNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : Mᵀ.matrixFrobNorm = M.matrixFrobNorm := by
  rw [matrixFrobNorm_def, matrixFrobNorm_def, Finset.sum_comm]
  simp [Matrix.transpose_apply]

private lemma norm_toLp_mul_transpose_row_le {n : ℕ}
    (M Q : Matrix (Fin n) (Fin n) ℝ) (hQ : ‖Q‖ ≤ 1) (k : Fin n) :
    ‖WithLp.toLp 2 (fun b ↦ (M * Qᵀ) k b)‖ ≤ ‖WithLp.toLp 2 (M k)‖ := by
  have hrow : (fun b ↦ (M * Qᵀ) k b) = Q *ᵥ M k := by
    ext b; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hrow]
  have hlin := ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Q) (WithLp.toLp 2 (M k))
  rw [← Matrix.l2_opNorm_def] at hlin
  change ‖Matrix.toLpLin 2 2 Q (WithLp.toLp 2 (M k))‖ ≤ ‖Q‖ * ‖WithLp.toLp 2 (M k)‖ at hlin
  rw [Matrix.toLpLin_apply] at hlin
  exact hlin.trans (mul_le_of_le_one_left (norm_nonneg _) hQ)

private lemma norm_toLp_single_eq {n : ℕ} (k : Fin n) (d : ℝ) :
    ‖WithLp.toLp 2 (fun a : Fin n ↦ if a.1 = k.1 then d else 0)‖ = |d| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ a : Fin n, ‖if a.1 = k.1 then d else 0‖ ^ 2) = d ^ 2 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [Fin.val_ne_of_ne hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma norm_toLp_two_entries_eq {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) (d₁ d₂ : ℝ) :
    ‖WithLp.toLp 2 (fun a : Fin n ↦
        if a.1 = k₁.1 then d₁ else if a.1 = k₂.1 then d₂ else 0)‖ = √(d₁ ^ 2 + d₂ ^ 2) := by
  rw [EuclideanSpace.norm_eq]; congr 1
  have hne1 : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩),
    Finset.sum_eq_zero]
  · simp [hne1.symm, Real.norm_eq_abs, sq_abs]
  · intro a ha
    have h2 : a ≠ k₂ := (Finset.mem_erase.mp ha).1
    have h1 : a ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp [Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2]

private lemma sum_row_norm_sq_le {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin r → Fin n) (hf : Function.Injective f) :
    ∑ s : Fin r, ‖WithLp.toLp 2 (M (f s))‖ ^ 2 ≤ M.matrixFrobNorm ^ 2 := by
  have hrow : ∀ s : Fin r, ‖WithLp.toLp 2 (M (f s))‖ ^ 2 = ∑ j : Fin n, M (f s) j ^ 2 := fun s ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have himg : (∑ s : Fin r, ∑ j : Fin n, M (f s) j ^ 2) =
      ∑ i ∈ Finset.univ.image f, ∑ j : Fin n, M i j ^ 2 :=
    (Finset.sum_image (f := fun i ↦ ∑ j : Fin n, M i j ^ 2) fun x _ y _ hxy ↦ hf hxy).symm
  simp_rw [hrow]
  rw [himg, matrixFrobNorm_sq]
  simpa [Real.norm_eq_abs, sq_abs] using Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma cauchy_schwarz_row_sum {r : ℕ} (w x : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) {B : ℝ} (hB : 0 ≤ B) (hxB : ∑ i : Fin r, x i ^ 2 ≤ B ^ 2) :
    ∑ i : Fin r, w i * x i ≤ √(∑ i : Fin r, w i ^ 2) * B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
  have hsq : (∑ i : Fin r, w i * x i) ^ 2 ≤ (√(∑ i : Fin r, w i ^ 2) * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i))]
    exact hcs.trans (mul_le_mul_of_nonneg_left hxB (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)))
  exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hx i))
    (mul_nonneg (Real.sqrt_nonneg _) hB)).mp hsq

private lemma three_term_cauchy_schwarz {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    a * x + b * y + c * z ≤ √(a ^ 2 + b ^ 2 + c ^ 2) * √(x ^ 2 + y ^ 2 + z ^ 2) := by
  have hsq : (a * x + b * y + c * z) ^ 2 ≤
      (√(a ^ 2 + b ^ 2 + c ^ 2) * √(x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x),
      sq_nonneg (b * z - c * y)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private lemma nuclearNorm_upperFactorL_mul_topRows_mul_transpose {n r : ℕ} (hrn : r ≤ n)
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r - r) → ℝ)
    (M Q : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j : Fin n, ¬ (i.1 < r) → M i j = 0) (hQ : ‖Q‖ ≤ 1) :
    (upperFactorL n r r θ lam1 lam2 * M * Qᵀ).nuclearNorm ≤
      √(∑ i : Fin r, deltaDiag θ lam1 i ^ 2) * M.matrixFrobNorm := by
  set L := upperFactorL n r r θ lam1 lam2
  have hMQ0 : ∀ k b : Fin n, ¬ (k.1 < r) → (M * Qᵀ) k b = 0 := fun k b hk ↦ by
    simp [Matrix.mul_apply, hM k _ hk]
  have hdecomp : L * M * Qᵀ = ∑ i : Fin r,
      Matrix.vecMulVec (fun a : Fin n ↦ if a.1 = i.1 then deltaDiag θ lam1 i else 0)
        (fun b : Fin n ↦ (M * Qᵀ) ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ b) := by
    ext a b; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply]
    by_cases ha : a.1 < r
    · rw [Finset.sum_eq_single a, Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp [L, upperFactorL_apply, ha]
      · intro i _ hi; simp [show a.1 ≠ i.1 from fun h ↦ hi (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro k _ hka
        by_cases hk : k.1 < r
        · have hne : k.1 ≠ a.1 := fun h ↦ hka (Fin.ext h)
          have hne2 : k.1 ≠ r + a.1 := by omega
          simp [L, upperFactorL_apply, ha, hne, hne2]
        · simp [hMQ0 k b hk]
      · exact fun h ↦ absurd (Finset.mem_univ a) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro i _; simp [show a.1 ≠ i.1 by omega]
      · intro k _
        by_cases hk : k.1 < r
        · have hne : k.1 ≠ a.1 := by omega
          simp [L, upperFactorL_apply, ha, hne]
        · simp [hMQ0 k b hk]
  rw [hdecomp]
  refine (nuclearNorm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ i : Fin r, (Matrix.vecMulVec (fun a : Fin n ↦
        if a.1 = i.1 then deltaDiag θ lam1 i else 0)
        (fun b : Fin n ↦ (M * Qᵀ) ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ b)).nuclearNorm ≤
      deltaDiag θ lam1 i * ‖WithLp.toLp 2 (M ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩)‖ := fun i ↦ by
    rw [Matrix.nuclearNorm_vecMulVec,
      norm_toLp_single_eq ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ (deltaDiag θ lam1 i),
      abs_of_nonneg (deltaDiag_nonneg θ lam1 i)]
    exact mul_le_mul_of_nonneg_left
      (norm_toLp_mul_transpose_row_le M Q hQ ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩)
      (deltaDiag_nonneg θ lam1 i)
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  exact cauchy_schwarz_row_sum (deltaDiag θ lam1)
    (fun i ↦ ‖WithLp.toLp 2 (M ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩)‖)
    (deltaDiag_nonneg θ lam1) (fun _ ↦ norm_nonneg _) (matrixFrobNorm_nonneg M)
    (sum_row_norm_sq_le M _ fun i j hij ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij))

private lemma nuclearNorm_upperFactorLPrime_mul_transpose {n r : ℕ} (h2rn : 2 * r ≤ n)
    (θ lam1 : Fin r → ℝ) (lam2 : Fin (r - r) → ℝ)
    (M Q : Matrix (Fin n) (Fin n) ℝ) (hQ : ‖Q‖ ≤ 1) :
    (upperFactorLPrime n r r θ lam1 lam2 * M * Qᵀ).nuclearNorm ≤
      √(∑ s : Fin r, d1Term (lam1 s) (θ s)) * M.matrixFrobNorm := by
  set P := upperFactorLPrime n r r θ lam1 lam2
  have hdecomp : P * M * Qᵀ = ∑ s : Fin r, Matrix.vecMulVec
      (fun a : Fin n ↦ if a.1 = s.1 then diagL12Entry θ lam1 s
        else if a.1 = r + s.1 then diagL22Entry θ lam1 s - 1 else 0)
      (fun b : Fin n ↦ (M * Qᵀ) ⟨r + s.1, by omega⟩ b) := by
    ext a b; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply]
    by_cases ha1 : a.1 < r
    · rw [Finset.sum_eq_single ⟨r + a.1, by omega⟩, Finset.sum_eq_single ⟨a.1, ha1⟩]
      · simp [P, upperFactorLPrime_apply, ha1]
      · intro s _ hs
        simp [show a.1 ≠ s.1 from fun h ↦ hs (Fin.ext h.symm), show a.1 ≠ r + s.1 by omega]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro k _ hk
        simp [P, upperFactorLPrime_apply, ha1, show k.1 ≠ r + a.1 from fun h ↦ hk (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · by_cases ha2 : a.1 < 2 * r
      · rw [Finset.sum_eq_single a, Finset.sum_eq_single ⟨a.1 - r, by omega⟩]
        · have hPa : P a a = diagL22Entry θ lam1 ⟨a.1 - r, by omega⟩ - 1 := by
            simp [P, upperFactorLPrime_apply, ha1, ha2]
          simp [hPa, show a.1 ≠ a.1 - r by omega, (show a.1 = r + (a.1 - r) by omega).symm]
        · intro s _ hs
          simp [show a.1 ≠ s.1 by omega,
            show a.1 ≠ r + s.1 from fun h ↦ hs (Fin.ext (by dsimp; omega))]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
        · intro k _ hk
          simp [P, upperFactorLPrime_apply, ha1, ha2, show k.1 ≠ a.1 from fun h ↦ hk (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro s _; simp [show a.1 ≠ s.1 by omega, show a.1 ≠ r + s.1 by omega]
        · intro k _; simp [P, upperFactorLPrime_apply, ha1, ha2, show ¬ (a.1 < r + r) by omega]
  rw [hdecomp]
  refine (nuclearNorm_sum_le Finset.univ _).trans ?_
  have hterm : ∀ s : Fin r, (Matrix.vecMulVec (fun a : Fin n ↦
        if a.1 = s.1 then diagL12Entry θ lam1 s
        else if a.1 = r + s.1 then diagL22Entry θ lam1 s - 1 else 0)
        (fun b : Fin n ↦ (M * Qᵀ) ⟨r + s.1, by omega⟩ b)).nuclearNorm ≤
      √(d1Term (lam1 s) (θ s)) * ‖WithLp.toLp 2 (M ⟨r + s.1, by omega⟩)‖ := fun s ↦ by
    have hne : (⟨s.1, by omega⟩ : Fin n) ≠ ⟨r + s.1, by omega⟩ := fun h ↦ by
      have hv := congrArg (Fin.val : Fin n → ℕ) h; dsimp at hv; omega
    rw [Matrix.nuclearNorm_vecMulVec,
      norm_toLp_two_entries_eq hne (diagL12Entry θ lam1 s) (diagL22Entry θ lam1 s - 1),
      diagL12Entry_sq_add_diagL22Entry_sub_one_sq]
    exact mul_le_mul_of_nonneg_left
      (norm_toLp_mul_transpose_row_le M Q hQ ⟨r + s.1, by omega⟩) (Real.sqrt_nonneg _)
  refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans ?_
  have hinj : Function.Injective (fun s : Fin r ↦ (⟨r + s.1, by omega⟩ : Fin n)) :=
    fun s t hst ↦ Fin.ext (by have hv := congrArg (Fin.val : Fin n → ℕ) hst; dsimp at hv; omega)
  have hcs := cauchy_schwarz_row_sum (fun s ↦ √(d1Term (lam1 s) (θ s)))
    (fun s ↦ ‖WithLp.toLp 2 (M ⟨r + s.1, by omega⟩)‖)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ norm_nonneg _) (matrixFrobNorm_nonneg M)
    (sum_row_norm_sq_le M _ hinj)
  simpa only [Real.sq_sqrt (d1Term_nonneg _ _)] using hcs

private lemma upperFactorLHeadI_mul_coordTildeProj_mul_head_eq {n r : ℕ}
    (θ_u θ_v : Fin r → ℝ) (lam1 gam1 : Fin r → ℝ) (H_bar : Matrix (Fin n) (Fin n) ℝ) :
    upperFactorLHeadI n r θ_u lam1 * coordTildeProj r r H_bar *
        (upperFactorLHeadI n r θ_v gam1)ᵀ =
      coordTildeProj r r H_bar := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hright : ∀ k b : Fin n,
      (coordTildeProj r r H_bar * (upperFactorLHeadI n r θ_v gam1)ᵀ) k b =
        (if hb : b.1 < r then deltaDiag θ_v gam1 ⟨b.1, hb⟩ else 1) *
          coordTildeProj r r H_bar k b := fun k b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.transpose_apply, upperFactorLHeadI_apply]; simp [mul_comm]
    · intro c _ hcb; rw [Matrix.transpose_apply, upperFactorLHeadI_apply]; simp [hcb.symm]
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb
  rw [Finset.sum_eq_single i]
  · rw [upperFactorLHeadI_apply, hright i j]; simp only [↓reduceIte, coordTildeProj_apply]
    by_cases hi : i.1 < r
    · simp [Nat.not_le_of_lt hi]
    · by_cases hj : j.1 < r
      · simp [Nat.not_le_of_lt hj]
      · simp [hi, hj]
  · intro k _ hki; rw [upperFactorLHeadI_apply]; simp [hki.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma sum_deltaDiag_sq_add_d1Term_le {r : ℕ} {c θ₀ : ℝ} (hc : c ∈ Set.Icc 0 1)
    (θ : Fin r → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc 0 θ₀) (hpi : θ₀ ≤ Real.pi / 2) :
    √(∑ i : Fin r, deltaDiag θ (fun _ ↦ c) i ^ 2) ^ 2 + √(∑ i : Fin r, d1Term c (θ i)) ^ 2 ≤
      (r : ℝ) * eftekhariEdgeQuad c θ₀ := by
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ d1Term_nonneg _ _), ← Finset.sum_add_distrib]
  calc ∑ i : Fin r, (deltaDiag θ (fun _ ↦ c) i ^ 2 + d1Term c (θ i))
      = ∑ i : Fin r, eftekhariEdgeQuad c (θ i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [← deltaDiag_sq_add_d1Term c (θ i), deltaDiag_sq, deltaDiag_sq]
    _ ≤ ∑ _i : Fin r, eftekhariEdgeQuad c θ₀ :=
        Finset.sum_le_sum fun i _ ↦ eftekhariEdgeQuad_mono_angle hc (hθ i).1 (hθ i).2 hpi
    _ = (r : ℝ) * eftekhariEdgeQuad c θ₀ := by simp

private lemma sqrt_sum_d1Term_le {r : ℕ} {c θ₀ : ℝ} (hc : c ∈ Set.Icc 0 1)
    (θ : Fin r → ℝ) (hθ : ∀ i, θ i ∈ Set.Icc 0 θ₀) (hpi : θ₀ ≤ Real.pi / 2) :
    √(∑ i : Fin r, d1Term c (θ i)) ≤ √(r : ℝ) * eftekhariAlpha2Term c θ₀ := by
  have hsum : ∑ i : Fin r, d1Term c (θ i) ≤ (r : ℝ) * eftekhariAlpha2Term c θ₀ ^ 2 :=
    calc ∑ i : Fin r, d1Term c (θ i)
        ≤ ∑ i : Fin r, eftekhariAlpha2Term c (θ i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ d1Term_le_eftekhariAlpha2Term_sq hc (θ i)
      _ ≤ ∑ _i : Fin r, eftekhariAlpha2Term c θ₀ ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (eftekhariAlpha2Term_nonneg _ _)
            (eftekhariAlpha2Term_mono_angle hc (hθ i).1 (hθ i).2 hpi) 2
      _ = (r : ℝ) * eftekhariAlpha2Term c θ₀ ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
    rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq (eftekhariAlpha2Term_nonneg _ _)]

private lemma theorem1_uniform_ge_two_r {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) (h2rn : 2 * r ≤ n)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (hopt_nuc :
      (uniformWeightMatrix U_tilde c₁ * X_hat * uniformWeightMatrix V_tilde c₂).nuclearNorm ≤
        (uniformWeightMatrix U_tilde c₁ * X * uniformWeightMatrix V_tilde c₂).nuclearNorm) :
    let X_r := X.truncatedSVD r
    let θ_u0 := (colSubspace X_r).principalAngles U_tilde 0
    let θ_v0 := (rowSubspace X_r).principalAngles V_tilde 0
    let ρ_sharp := eftekhariSharpRatio c₁ c₂ θ_u0 θ_v0
    δ < multiWeightRIPBound ρ_sharp →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ_sharp * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ ρ_sharp * e := by
  intro X_r θ_u0 θ_v0 ρ_sharp hδ
  set U := colSubspace X_r
  set V := rowSubspace X_r
  have hU_dim : Module.finrank ℝ U ≤ r := by
    rw [finrank_colSubspace]; exact Matrix.rank_truncatedSVD_le X r
  have hV_dim : Module.finrank ℝ V ≤ r := by
    rw [finrank_rowSubspace]; exact Matrix.rank_truncatedSVD_le X r
  obtain ⟨U', hU_le, hU'_dim, hU'_ang⟩ := exists_superSubspace_finrank_eq_of_le U U_tilde hU_dim hUt
  obtain ⟨V', hV_le, hV'_dim, hV'_ang⟩ := exists_superSubspace_finrank_eq_of_le V V_tilde hV_dim hVt
  obtain ⟨U_prior, B_L, hU_alg, hBL, hBL', hU'_span, hUp_span, hUp_eq⟩ :=
    exists_principalBasis_of_subspaces U' U_tilde hU'_dim hUt le_rfl (by omega : r + r ≤ n)
  obtain ⟨V_prior, B_R, hV_alg, hBR, hBR', hV'_span, hVp_span, hVp_eq⟩ :=
    exists_principalBasis_of_subspaces V' V_tilde hV'_dim hVt le_rfl (by omega : r + r ≤ n)
  let θ_u : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
  let θ_v : Fin r → ℝ := fun i ↦ V.principalAngles V_tilde i.1
  have hUp_eq' : U_prior = B_L * priorCoordMatrix n r r θ_u := by
    simpa only [θ_u, hU'_ang] using hUp_eq
  have hVp_eq' : V_prior = B_R * priorCoordMatrix n r r θ_v := by
    simpa only [θ_v, hV'_ang] using hVp_eq
  have hU_orth : U_prior.IsOrthonormalCols :=
    ((isPrincipalAlignedBasis_def r U' U_tilde U_prior).mp hU_alg).2.1
  have hV_orth : V_prior.IsOrthonormalCols :=
    ((isPrincipalAlignedBasis_def r V' V_tilde V_prior).mp hV_alg).2.1
  have hopt_mw :
      (multiWeightMatrix U_prior (fun _ ↦ c₁) * X_hat *
          multiWeightMatrix V_prior (fun _ ↦ c₂)).nuclearNorm ≤
        (multiWeightMatrix U_prior (fun _ ↦ c₁) * X *
          multiWeightMatrix V_prior (fun _ ↦ c₂)).nuclearNorm := by
    rw [multiWeightMatrix_const hU_orth, multiWeightMatrix_const hV_orth, hUp_span, hVp_span]
    exact hopt_nuc
  have hnsp := weighted_nsp_block_split_of_bases_super le_rfl (by omega : r + r ≤ n) hU_le hV_le
    hBL hBR hU'_span hV'_span hUp_eq' hVp_eq' (fun _ ↦ hc₁) (fun _ ↦ hc₂) hopt_mw
  dsimp only at hnsp
  set H := X_hat - X
  set H_bar := B_Lᵀ * H * B_R
  set lam1 := splitWeights1 (le_refl r) (fun _ : Fin r ↦ c₁)
  set lam2 := splitWeights2 r (fun _ : Fin r ↦ c₁)
  set gam1 := splitWeights1 (le_refl r) (fun _ : Fin r ↦ c₂)
  set gam2 := splitWeights2 r (fun _ : Fin r ↦ c₂)
  set L := upperFactorL n r r θ_u lam1 lam2
  set R := upperFactorL n r r θ_v gam1 gam2
  have hlam1_eq : lam1 = fun _ ↦ c₁ := funext fun i ↦ splitWeights1_apply le_rfl _ i
  have hgam1_eq : gam1 = fun _ ↦ c₂ := funext fun i ↦ splitWeights1_apply le_rfl _ i
  have hL_norm : ‖L‖ ≤ 1 := l2_opNorm_upperFactorL_le_one le_rfl (by omega) θ_u lam1 lam2
    (fun i ↦ by rw [hlam1_eq]; exact hc₁) (fun k ↦ by have := k.2; omega)
  have hR_norm : ‖R‖ ≤ 1 := l2_opNorm_upperFactorL_le_one le_rfl (by omega) θ_v gam1 gam2
    (fun i ↦ by rw [hgam1_eq]; exact hc₂) (fun k ↦ by have := k.2; omega)
  set HT := coordSupportProj r H_bar
  let HT_top : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i.1 < r then H_bar i j else 0
  let HT_low : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if r ≤ i.1 ∧ j.1 < r then H_bar i j else 0
  have hHT_split : HT = HT_top + HT_low := by
    ext i j
    simp only [HT, coordSupportProj_apply, Matrix.add_apply, HT_top, HT_low, Matrix.of_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp [hi, hj]
  have hHT_frob_sq : HT.matrixFrobNorm ^ 2 =
      HT_top.matrixFrobNorm ^ 2 + HT_low.matrixFrobNorm ^ 2 := by
    rw [hHT_split, matrixFrobNorm_sq, matrixFrobNorm_sq, matrixFrobNorm_sq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, HT_top, HT_low, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
    by_cases hi : i.1 < r
    · simp [hi, Nat.not_le_of_lt hi]
    · by_cases hj : j.1 < r <;> simp [hi, hj, Nat.le_of_not_lt hi]
  have hHT_top_nuc : (L * HT_top * Rᵀ).nuclearNorm ≤
      √(∑ i : Fin r, deltaDiag θ_u lam1 i ^ 2) * HT_top.matrixFrobNorm :=
    nuclearNorm_upperFactorL_mul_topRows_mul_transpose hrn θ_u lam1 lam2 HT_top R
      (fun i j hi ↦ by simp [HT_top, hi]) hR_norm
  have hHT_low_nuc : (L * HT_low * Rᵀ).nuclearNorm ≤
      √(∑ j : Fin r, deltaDiag θ_v gam1 j ^ 2) * HT_low.matrixFrobNorm := by
    have htr : (L * HT_low * Rᵀ).nuclearNorm = (R * HT_lowᵀ * Lᵀ).nuclearNorm := by
      rw [← Matrix.nuclearNorm_transpose]; simp [Matrix.mul_assoc]
    rw [htr, ← matrixFrobNorm_transpose_eq HT_low]
    exact nuclearNorm_upperFactorL_mul_topRows_mul_transpose hrn θ_v gam1 gam2 HT_lowᵀ L
      (fun i j hi ↦ by simp [HT_low, Matrix.transpose_apply, hi]) hL_norm
  have hHT_nuc : (L * HT * Rᵀ).nuclearNorm ≤
      √(∑ i : Fin r, deltaDiag θ_u lam1 i ^ 2) * HT_top.matrixFrobNorm +
        √(∑ j : Fin r, deltaDiag θ_v gam1 j ^ 2) * HT_low.matrixFrobNorm := by
    rw [hHT_split, Matrix.mul_add, Matrix.add_mul]
    exact (Matrix.nuclearNorm_add_le _ _).trans (add_le_add hHT_top_nuc hHT_low_nuc)
  set Hp := coordTildeProj r r H_bar
  set L_head := upperFactorLHeadI n r θ_u lam1
  set R_head := upperFactorLHeadI n r θ_v gam1
  set L_prime := upperFactorLPrime n r r θ_u lam1 lam2
  set R_prime := upperFactorLPrime n r r θ_v gam1 gam2
  have hL_split : L = L_head + L_prime := by
    dsimp only [L, L_head, L_prime]
    rw [← upperFactorL_sub_headI_eq_prime n r r θ_u lam1 lam2]; abel
  have hR_split : R = R_head + R_prime := by
    dsimp only [R, R_head, R_prime]
    rw [← upperFactorL_sub_headI_eq_prime n r r θ_v gam1 gam2]; abel
  have hHp_eq : L * Hp * Rᵀ - Hp = L_prime * Hp * Rᵀ + L_head * Hp * R_primeᵀ := by
    have h1 : L * Hp * Rᵀ =
        L_head * Hp * R_headᵀ + L_head * Hp * R_primeᵀ + L_prime * Hp * Rᵀ := by
      rw [hL_split, Matrix.add_mul, Matrix.add_mul]
      conv_lhs => lhs; rw [hR_split, Matrix.transpose_add, Matrix.mul_add]
    rw [h1, upperFactorLHeadI_mul_coordTildeProj_mul_head_eq θ_u θ_v lam1 gam1 H_bar]; abel
  have hHp_L : (L_prime * Hp * Rᵀ).nuclearNorm ≤
      √(∑ i : Fin r, d1Term c₁ (θ_u i)) * Hp.matrixFrobNorm := by
    have h := nuclearNorm_upperFactorLPrime_mul_transpose h2rn θ_u lam1 lam2 Hp R hR_norm
    rwa [show (∑ s : Fin r, d1Term (lam1 s) (θ_u s)) = ∑ s : Fin r, d1Term c₁ (θ_u s) by
      simp [hlam1_eq]] at h
  have hHp_R : (L_head * Hp * R_primeᵀ).nuclearNorm ≤
      √(∑ j : Fin r, d1Term c₂ (θ_v j)) * Hp.matrixFrobNorm := by
    have htr : (L_head * Hp * R_primeᵀ).nuclearNorm = (R_prime * Hpᵀ * L_headᵀ).nuclearNorm := by
      rw [← Matrix.nuclearNorm_transpose]; simp [Matrix.mul_assoc]
    have h := nuclearNorm_upperFactorLPrime_mul_transpose h2rn θ_v gam1 gam2 Hpᵀ L_head
      (l2_opNorm_upperFactorLHeadI_le_one θ_u lam1 (fun i ↦ by rw [hlam1_eq]; exact hc₁))
    rw [htr, ← matrixFrobNorm_transpose_eq Hp]
    rwa [show (∑ s : Fin r, d1Term (gam1 s) (θ_v s)) = ∑ s : Fin r, d1Term c₂ (θ_v s) by
      simp [hgam1_eq]] at h
  have hHp_nuc : (L * Hp * Rᵀ - Hp).nuclearNorm ≤
      (√(∑ i : Fin r, d1Term c₁ (θ_u i)) + √(∑ j : Fin r, d1Term c₂ (θ_v j))) *
        Hp.matrixFrobNorm := by
    rw [hHp_eq, add_mul]; exact (Matrix.nuclearNorm_add_le _ _).trans (add_le_add hHp_L hHp_R)
  set A := √(∑ i : Fin r, deltaDiag θ_u lam1 i ^ 2)
  set B := √(∑ j : Fin r, deltaDiag θ_v gam1 j ^ 2)
  set C₁ := √(∑ i : Fin r, d1Term c₁ (θ_u i))
  set C₂ := √(∑ j : Fin r, d1Term c₂ (θ_v j))
  have h_three_cs := three_term_cauchy_schwarz (a := A) (b := B) (c := C₁ + C₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (matrixFrobNorm_nonneg HT_top)
    (matrixFrobNorm_nonneg HT_low) (matrixFrobNorm_nonneg Hp)
  have hθu_le : ∀ i : Fin r, θ_u i ∈ Set.Icc 0 θ_u0 := fun i ↦
    ⟨Submodule.principalAngles_nonneg U U_tilde i.1,
      Submodule.principalAngles_antitone U U_tilde (Nat.zero_le i.1)⟩
  have hθv_le : ∀ j : Fin r, θ_v j ∈ Set.Icc 0 θ_v0 := fun j ↦
    ⟨Submodule.principalAngles_nonneg V V_tilde j.1,
      Submodule.principalAngles_antitone V V_tilde (Nat.zero_le j.1)⟩
  have hθu0_pi : θ_u0 ≤ Real.pi / 2 := Submodule.principalAngles_le_pi_div_two U U_tilde 0
  have hθv0_pi : θ_v0 ≤ Real.pi / 2 := Submodule.principalAngles_le_pi_div_two V V_tilde 0
  have hA_sq : A ^ 2 + C₁ ^ 2 ≤ (r : ℝ) * eftekhariEdgeQuad c₁ θ_u0 := by
    simpa only [A, C₁, hlam1_eq] using sum_deltaDiag_sq_add_d1Term_le hc₁ θ_u hθu_le hθu0_pi
  have hB_sq : B ^ 2 + C₂ ^ 2 ≤ (r : ℝ) * eftekhariEdgeQuad c₂ θ_v0 := by
    simpa only [B, C₂, hgam1_eq] using sum_deltaDiag_sq_add_d1Term_le hc₂ θ_v hθv_le hθv0_pi
  have hC12_le : 2 * C₁ * C₂ ≤
      2 * (r : ℝ) * eftekhariAlpha2Term c₁ θ_u0 * eftekhariAlpha2Term c₂ θ_v0 := by
    have hmul := mul_le_mul (sqrt_sum_d1Term_le hc₁ θ_u hθu_le hθu0_pi)
      (sqrt_sum_d1Term_le hc₂ θ_v hθv_le hθv0_pi) (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (eftekhariAlpha2Term_nonneg _ _))
    have hr_sq : √(r : ℝ) * √(r : ℝ) = r := Real.mul_self_sqrt (Nat.cast_nonneg r)
    have heq : (√(r : ℝ) * eftekhariAlpha2Term c₁ θ_u0) *
        (√(r : ℝ) * eftekhariAlpha2Term c₂ θ_v0) =
        (r : ℝ) * eftekhariAlpha2Term c₁ θ_u0 * eftekhariAlpha2Term c₂ θ_v0 := by
      linear_combination (eftekhariAlpha2Term c₁ θ_u0 * eftekhariAlpha2Term c₂ θ_v0) * hr_sq
    linarith
  set c_frob := √(30 * (r : ℝ)) * ρ_sharp
  have hc_frob_nn : 0 ≤ c_frob :=
    mul_nonneg (Real.sqrt_nonneg _) (eftekhariSharpRatio_nonneg _ _ _ _)
  have hc_frob_sq : c_frob ^ 2 = (r : ℝ) * (eftekhariEdgeQuad c₁ θ_u0 +
      eftekhariEdgeQuad c₂ θ_v0 +
      2 * eftekhariAlpha2Term c₁ θ_u0 * eftekhariAlpha2Term c₂ θ_v0) := by
    have hrad_nn : 0 ≤ eftekhariEdgeQuad c₁ θ_u0 + eftekhariEdgeQuad c₂ θ_v0 +
        2 * eftekhariAlpha2Term c₁ θ_u0 * eftekhariAlpha2Term c₂ θ_v0 := by
      rw [← deltaDiag_sq_add_d1Term c₁ θ_u0, ← deltaDiag_sq_add_d1Term c₂ θ_v0]
      have := d1Term_nonneg c₁ θ_u0; have := d1Term_nonneg c₂ θ_v0
      have := eftekhariAlpha2Term_nonneg c₁ θ_u0; have := eftekhariAlpha2Term_nonneg c₂ θ_v0
      positivity
    dsimp [c_frob, ρ_sharp]
    rw [eftekhariSharpRatio_def, mul_div_assoc', div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hrad_nn, Real.sq_sqrt (by norm_num)]; ring
  have hleft_le : √(A ^ 2 + B ^ 2 + (C₁ + C₂) ^ 2) ≤ c_frob :=
    Real.sqrt_le_iff.mpr ⟨hc_frob_nn, by rw [hc_frob_sq]; linarith⟩
  have hPU := subspaceProjMatrix_eq_basis_diag hrn hBL hU'_span
  have hPV := subspaceProjMatrix_eq_basis_diag hrn hBR hV'_span
  have hHT_frob_eq : HT.matrixFrobNorm = (supportProj U' V' H).matrixFrobNorm := by
    have hH_eq : H = B_L * H_bar * B_Rᵀ := by
      simp only [H_bar, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B_L B_Lᵀ, hBL', Matrix.one_mul, hBR', Matrix.mul_one]
    have hsp := (congrArg (supportProj U' V') hH_eq).trans
      (supportProj_conj_orthogonal hBL hBR hPU hPV H_bar)
    rw [hsp, matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm,
      Matrix.frobenius_norm_mul_transpose_of_transpose_mul_self hBR,
      Matrix.frobenius_norm_mul_left_of_transpose_mul_self hBL]
  have hHp_frob_le : Hp.matrixFrobNorm ≤
      (svdBlock (30 * r) (supportOrthProj U' V' H) 0).matrixFrobNorm := by
    have hfrob : Hp.matrixFrobNorm = (tildeProj B_L B_R r r H).matrixFrobNorm := by
      rw [tildeProj_def, matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm,
        Matrix.frobenius_norm_mul_transpose_of_transpose_mul_self hBR,
        Matrix.frobenius_norm_mul_left_of_transpose_mul_self hBL]
    rw [hfrob]
    exact matrixFrobNorm_le_svdBlock_zero_of_trace_eq
      (trace_transpose_supportOrthProj_mul_tildeProj hBL hBR hPU hPV H)
      ((rank_tildeProj_le hBL hBR r r H).trans (by omega))
  set Z_blk := supportProj U' V' H + svdBlock (30 * r) (supportOrthProj U' V' H) 0
  have hright_le :
      √(HT_top.matrixFrobNorm ^ 2 + HT_low.matrixFrobNorm ^ 2 + Hp.matrixFrobNorm ^ 2) ≤
        Z_blk.matrixFrobNorm := by
    refine Real.sqrt_le_iff.mpr ⟨matrixFrobNorm_nonneg _, ?_⟩
    rw [matrixFrobNorm_supportProj_add_svdBlock_sq, ← hHT_frob_eq, ← hHT_frob_sq]
    linarith [pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hHp_frob_le 2]
  have hnsp_direct : (supportOrthProj U' V' H).nuclearNorm ≤
      c_frob * Z_blk.matrixFrobNorm + 2 * (truncatedSVDResidual X r).nuclearNorm := by
    linarith [mul_le_mul hleft_le hright_le (Real.sqrt_nonneg _) hc_frob_nn]
  have hratio_eq : c_frob / √↑(30 * r) = ρ_sharp := by
    dsimp [c_frob]; push_cast
    exact mul_div_cancel_left₀ ρ_sharp (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcond : (1 + δ) * (c_frob / √↑(30 * r)) < 1 - δ := by
    rw [hratio_eq]
    have := eftekhariSharpRatio_nonneg c₁ c₂ θ_u0 θ_v0
    exact (lt_multiWeightRIPBound_iff (by linarith)).mp hδ
  have hrec := frobenius_error_le_of_direct_frob_nsp hU'_dim.le hV'_dim.le (by omega) (by omega)
    hRIP hX hX_hat hc_frob_nn hnsp_direct hcond
  dsimp only at hrec; rwa [hratio_eq, recoveryC0General_thirty_mul] at hrec

end RankOneDirectBound

/-! ### 4. Small-Dimension Direct Recovery (`n < 2 r`) -/

section SmallDimensionRecovery

private lemma recovery_of_lt_two_mul {n r : ℕ} (hr : 0 < r) (hn : n < 2 * r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ ρ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (hδ1 : δ < 1) (hρ : 0 ≤ ρ) (hcond : (1 + δ) / (1 - δ) * ρ < 1) :
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ * nuclearNorm (truncatedSVDResidual X r) + recoveryC1 δ ρ * e := by
  have hrank : (X_hat - X).rank ≤ 32 * r := by
    have h1 := Matrix.rank_le_card_height (X_hat - X); rw [Fintype.card_fin] at h1; omega
  have hlow := hRIP.lower_bound hrank
  have hmeas := norm_measurement_sub_le_two_mul hX hX_hat
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfrob : matrixFrobNorm (X_hat - X) ≤ 2 / (1 - δ) * e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mδ_pos]; linarith
  have he_nn : 0 ≤ e := (norm_nonneg _).trans (isFeasibleMeasurement_iff.mp hX)
  have hδ0 : 0 ≤ δ := hRIP.delta_pos.le
  have hden_pos : 0 < 1 - (1 + δ) / (1 - δ) * ρ := sub_pos.mpr hcond
  have hden_le : 1 - (1 + δ) / (1 - δ) * ρ ≤ 1 := sub_le_self 1 (by positivity)
  have hc0_nn : 0 ≤ recoveryC0 r δ ρ := by
    rw [recoveryC0_def]
    have : 0 < √(30 * (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hc1_ge : 2 / (1 - δ) ≤ recoveryC1 δ ρ := by
    rw [recoveryC1_def]
    exact (le_mul_of_one_le_right (by positivity) (by linarith)).trans
      (le_div_self (by positivity) hden_pos hden_le)
  linarith [mul_nonneg hc0_nn (Matrix.nuclearNorm_nonneg (truncatedSVDResidual X r)),
    mul_le_mul_of_nonneg_right hc1_ge he_nn]

end SmallDimensionRecovery

/-! ### 5. Top-Level Repaired Theorem 1 and Boundary Counterexample -/

section TopLevelTheorem1

private lemma theorem1_uniform_core_repaired {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (hopt_nuc :
      (uniformWeightMatrix U_tilde c₁ * X_hat * uniformWeightMatrix V_tilde c₂).nuclearNorm ≤
        (uniformWeightMatrix U_tilde c₁ * X * uniformWeightMatrix V_tilde c₂).nuclearNorm) :
    let θu0 := (colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0
    let θv0 := (rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0
    δ ≤ eftekhariRIPBound (eftekhariAlpha1 c₁ c₂ θu0 θv0) (eftekhariAlpha2 c₁ c₂ θu0 θv0) →
    δ < 1 →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ (eftekhariSharpRatio c₁ c₂ θu0 θv0) *
        nuclearNorm (truncatedSVDResidual X r) +
      recoveryC1 δ (eftekhariSharpRatio c₁ c₂ θu0 θv0) * e := by
  intro θu0 θv0 hδ hδ1
  set ρ_sharp := eftekhariSharpRatio c₁ c₂ θu0 θv0
  have hθu0 : θu0 ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Submodule.principalAngles_nonneg _ _ 0, Submodule.principalAngles_le_pi_div_two _ _ 0⟩
  have hθv0 : θv0 ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨Submodule.principalAngles_nonneg _ _ 0, Submodule.principalAngles_le_pi_div_two _ _ 0⟩
  have hδ_lt : δ < multiWeightRIPBound ρ_sharp := by
    by_cases hne : ¬ (c₁ = 0 ∧ c₂ = 0 ∧ θu0 = 0 ∧ θv0 = 0)
    · exact hδ.trans_lt (eftekhariRIPBound_lt_multiWeightRIPBound_sharp hc₁ hc₂ hθu0 hθv0 hne)
    · push Not at hne; rcases hne with ⟨rfl, rfl, htu0, htv0⟩
      have hsr : ρ_sharp = 0 := by
        dsimp [ρ_sharp]; rw [htu0, htv0]
        simp [eftekhariSharpRatio_def, eftekhariEdgeQuad_def, eftekhariAlpha2Term_def]
      rw [hsr, multiWeightRIPBound_def]; simpa using hδ1
  by_cases h2rn : 2 * r ≤ n
  · exact theorem1_uniform_ge_two_r hr hrn h2rn U_tilde V_tilde hUt hVt hc₁ hc₂ hRIP hX
      hX_hat hopt_nuc hδ_lt
  · push Not at h2rn
    have hρ_nn := eftekhariSharpRatio_nonneg c₁ c₂ θu0 θv0
    have hcond : (1 + δ) / (1 - δ) * ρ_sharp < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (sub_pos.mpr hδ1)]
      exact (lt_multiWeightRIPBound_iff (by linarith)).mp hδ_lt
    exact recovery_of_lt_two_mul hr h2rn hRIP hX hX_hat hδ1 hρ_nn hcond

private lemma delta_lt_one_of_ne_zero {n r : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ}
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {c₁ c₂ δ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hne : ¬ (c₁ = 0 ∧ c₂ = 0 ∧
      (colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0 = 0 ∧
      (rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0 = 0))
    (hδ : δ ≤ eftekhariRIPBound
      (eftekhariAlpha1 c₁ c₂ ((colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0)
        ((rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0))
      (eftekhariAlpha2 c₁ c₂ ((colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0)
        ((rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0))) :
    δ < 1 := by
  have hθu0 : (colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0 ∈
      Set.Icc 0 (Real.pi / 2) :=
    ⟨Submodule.principalAngles_nonneg _ _ 0, Submodule.principalAngles_le_pi_div_two _ _ 0⟩
  have hθv0 : (rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0 ∈
      Set.Icc 0 (Real.pi / 2) :=
    ⟨Submodule.principalAngles_nonneg _ _ 0, Submodule.principalAngles_le_pi_div_two _ _ 0⟩
  have hδ_lt := hδ.trans_lt (eftekhariRIPBound_lt_multiWeightRIPBound_sharp hc₁ hc₂ hθu0 hθv0 hne)
  have hρ_nn := eftekhariSharpRatio_nonneg c₁ c₂
    ((colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0)
    ((rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0)
  exact hδ_lt.trans_le (by rw [multiWeightRIPBound_def, div_le_one (by linarith)]; linarith)

/-- Boundary counterexample at `n = 2`, `r = 1`, `\delta = 1`: when `(c_1, c_2, \theta_{u,0},`
`\theta_{v,0}) = (0, 0, 0, 0)`, Eftekhari's RIP threshold equals `1`, yet `\delta = 1` admits a
nonzero linear operator `\mathcal{A}`, rank-`1` `X` (`X_{1+} = 0`), exact subspace alignment, and an
exact `0`-weight minimizer `\widehat{X} = 0 \neq X` with `\|\widehat{X} - X\|_F = 1`, refuting
recovery for any finite constants `(C_0, C_1)` as well as Theorem 1's unscaled bound. -/
theorem not_theorem1_uniform_at_delta_one_fin_two :
    ∃ (𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (X X_hat : Matrix (Fin 2) (Fin 2) ℝ)
      (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      𝒜 ≠ 0 ∧
      Module.finrank ℝ U_tilde = 1 ∧
      Module.finrank ℝ V_tilde = 1 ∧
      X.rank = 1 ∧
      X.truncatedSVD 1 = X ∧
      truncatedSVDResidual X 1 = 0 ∧
      (X.truncatedSVD 1).rank = 1 ∧
      (colSubspace (X.truncatedSVD 1)).principalAngles U_tilde 0 = 0 ∧
      (rowSubspace (X.truncatedSVD 1)).principalAngles V_tilde 0 = 0 ∧
      HasUnsquaredRankRIP 𝒜 (32 * 1) 1 ∧
      1 ≤ eftekhariRIPBound (eftekhariAlpha1 0 0 0 0) (eftekhariAlpha2 0 0 0 0) ∧
      IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X ∧
      IsExactUniformWeightedMinSolution 𝒜 (𝒜 X) U_tilde V_tilde 0 0 X_hat ∧
      IsUniformWeightedMinSolution 𝒜 (𝒜 X) 0 U_tilde V_tilde 0 0 X_hat ∧
      X_hat ≠ X ∧
      0 < matrixFrobNorm (X_hat - X) ∧
      nuclearNorm (truncatedSVDResidual X 1) / Real.sqrt (1 : ℝ) + 0 <
        matrixFrobNorm (X_hat - X) ∧
      ∀ C₀ C₁ : ℝ,
        C₀ * nuclearNorm (truncatedSVDResidual X 1) + C₁ * 0 < matrixFrobNorm (X_hat - X) := by
  let 𝒜 : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun Z ↦ WithLp.toLp 2 ![Z 0 1, Z 1 0, Z 1 1]
      map_add' := fun A B ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c A ↦ by ext i; fin_cases i <;> simp }
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let X_hat : Matrix (Fin 2) (Fin 2) ℝ := 0
  let U_tilde := colSubspace X
  let V_tilde := rowSubspace X
  have h𝒜_ne : 𝒜 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      (f (Matrix.of ![![0, 1], ![0, 0]])).ofLp 0) h0
    simp [𝒜] at hval
  have hX_rank : X.rank = 1 := by
    dsimp [X]; rw [Matrix.rank_diagonal, Fintype.card_eq_one_iff]
    exact ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp at hi ⊢⟩
  have hX_svd : X.truncatedSVD 1 = X := by
    have hfin : Module.finrank ℝ (Matrix.toEuclideanLin X).range ≤ 1 := by
      rw [← colSubspace_def, finrank_colSubspace, hX_rank]
    have hnorm : ‖X - X.truncatedSVD 1‖ = 0 := by
      rw [Matrix.l2_opNorm_sub_truncatedSVD,
        (LinearMap.singularValues_eq_zero_iff_le_finrank_range (Matrix.toEuclideanLin X)).mpr hfin]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm
  have hX_res : truncatedSVDResidual X 1 = 0 := by
    rw [truncatedSVDResidual_def, hX_svd, sub_self]
  have hUt : Module.finrank ℝ U_tilde = 1 := by dsimp [U_tilde]; rw [finrank_colSubspace, hX_rank]
  have hVt : Module.finrank ℝ V_tilde = 1 := by dsimp [V_tilde]; rw [finrank_rowSubspace, hX_rank]
  have hX_T : Xᵀ = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hB1 : basisBlock1 1 (by decide) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1], ![0]] := by
    rw [basisBlock1_def]; ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.one_apply]
  have hspan_col : colSubspace (basisBlock1 1 (by decide) (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      U_tilde := by
    dsimp [U_tilde]; rw [hB1, colSubspace_def, colSubspace_def]; apply le_antisymm
    · rintro y ⟨v, rfl⟩; refine ⟨WithLp.toLp 2 ![v.ofLp 0, 0], ?_⟩
      ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, X, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · rintro y ⟨v, rfl⟩; refine ⟨WithLp.toLp 2 ![v.ofLp 0], ?_⟩
      ext i; fin_cases i <;> simp [Matrix.toLpLin_apply, X, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hPU : subspaceProjMatrix U_tilde = Matrix.diagonal ![1, 0] := by
    rw [subspaceProjMatrix_eq_basis_diag (by decide)
      (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1) hspan_col]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hPV : subspaceProjMatrix V_tilde = Matrix.diagonal ![1, 0] := by
    have hV_eq : V_tilde = U_tilde := by
      dsimp [V_tilde, U_tilde]; rw [rowSubspace_def, colSubspace_def, hX_T]
    rw [hV_eq, hPU]
  have hWU : uniformWeightMatrix U_tilde 0 = Matrix.diagonal ![0, 1] := by
    rw [uniformWeightMatrix_def, zero_smul, zero_add, subspaceOrthProjMatrix_def, hPU]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hWV : uniformWeightMatrix V_tilde 0 = Matrix.diagonal ![0, 1] := by
    rw [uniformWeightMatrix_def, zero_smul, zero_add, subspaceOrthProjMatrix_def, hPV]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hRIP : HasUnsquaredRankRIP 𝒜 (32 * 1) 1 := by
    rw [hasUnsquaredRankRIP_iff]
    refine ⟨⟨by norm_num, le_rfl⟩, fun Z _ ↦ ⟨by simp [norm_nonneg], ?_⟩⟩
    have hsq : ‖𝒜 Z‖ ^ 2 ≤ ((1 + 1) * Z.matrixFrobNorm) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        mul_pow, matrixFrobNorm_sq]
      simp [𝒜, Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith only [sq_nonneg (Z 0 0), sq_nonneg (Z 0 1), sq_nonneg (Z 1 0), sq_nonneg (Z 1 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (matrixFrobNorm_nonneg _))).mp hsq
  have hAX : 𝒜 X = 0 := by ext i; fin_cases i <;> simp [𝒜, X]
  have hW_zero : ∀ Z : Matrix (Fin 2) (Fin 2) ℝ, 𝒜 Z = 𝒜 X →
      uniformWeightMatrix U_tilde 0 * Z * uniformWeightMatrix V_tilde 0 = 0 := fun Z hZ ↦ by
    rw [hAX] at hZ
    have h11 : Z 1 1 = 0 := by
      simpa [𝒜] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hZ
    rw [hWU, hWV]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
  have hexact : IsExactUniformWeightedMinSolution 𝒜 (𝒜 X) U_tilde V_tilde 0 0 X_hat := by
    rw [isExactUniformWeightedMinSolution_def]
    refine ⟨by simp [X_hat, hAX], fun Z hZ ↦ ?_⟩; rw [hW_zero Z hZ]; simp [X_hat]
  have hunif : IsUniformWeightedMinSolution 𝒜 (𝒜 X) 0 U_tilde V_tilde 0 0 X_hat := by
    rw [isUniformWeightedMinSolution_def]
    refine ⟨by simp [isFeasibleMeasurement_iff, X_hat, hAX], fun Z hZ ↦ ?_⟩
    rw [isFeasibleMeasurement_iff, norm_le_zero_iff, sub_eq_zero] at hZ
    rw [hW_zero Z hZ.symm]; simp [X_hat]
  have hX_ne : X_hat ≠ X := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [X_hat, X] at h00
  have hrhs : matrixFrobNorm (X_hat - X) = 1 := by
    rw [matrixFrobNorm_def]; simp [X_hat, X, Fin.sum_univ_two]
  refine ⟨𝒜, X, X_hat, U_tilde, V_tilde, h𝒜_ne, hUt, hVt, hX_rank, hX_svd, hX_res, ?_, ?_, ?_,
    hRIP, ?_, ?_, hexact, hunif, hX_ne, by linarith, ?_, ?_⟩
  · rw [hX_svd]; exact hX_rank
  · rw [hX_svd]; simp [U_tilde]
  · rw [hX_svd]; simp [V_tilde]
  · simp [eftekhariAlpha1_def, alpha3Term_def, eftekhariAlpha2_def, eftekhariAlpha2Term_def,
      eftekhariRIPBound_eq_multiWeightRIPBound, multiWeightRIPBound_def]
  · rw [isFeasibleMeasurement_iff, sub_self, norm_zero]
  · rw [hX_res, Matrix.nuclearNorm_zero]; simp [hrhs]
  · intro C₀ C₁; rw [hX_res, Matrix.nuclearNorm_zero]; simp [hrhs]

/-- **Theorem 1 (Repaired unweighted form, `\lambda = \gamma = 1`)**: for any `0 < r` (without
assuming `2 r \le n` or `\mathrm{rank}(X_r) = r`), under Eftekhari's RIP threshold
`\delta_{32 r}(\mathcal{A}) \le \mathrm{eftekhariRIPBound}(2, 0)`, any unweighted nuclear-norm
minimizer `\widehat{X}` satisfies the scaled Frobenius error bound with `C_0(r, \delta,
1/\sqrt{30})` and `C_1(\delta, 1/\sqrt{30})`. -/
theorem theorem1_unweighted_repaired {n r : ℕ} (hr : 0 < r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsUnweightedNuclearMinSolution 𝒜 y e X_hat) :
    δ ≤ eftekhariRIPBound 2 0 →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ (ripRatio 1 0) * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ (ripRatio 1 0) * e := by
  intro hδ
  have hδ_lt : δ < multiWeightRIPBound (ripRatio 1 0) :=
    hδ.trans_lt eftekhariRIPBound_two_zero_lt_unweighted
  have hopt_def := (isUnweightedNuclearMinSolution_def 𝒜 y e X_hat).mp hopt
  have hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat := hopt_def.1
  by_cases h2rn : 2 * r ≤ n
  · set X_r := X.truncatedSVD r
    have hU_dim : Module.finrank ℝ (colSubspace X_r) ≤ r := by
      rw [finrank_colSubspace]; exact Matrix.rank_truncatedSVD_le X r
    have hV_dim : Module.finrank ℝ (rowSubspace X_r) ≤ r := by
      rw [finrank_rowSubspace]; exact Matrix.rank_truncatedSVD_le X r
    have hnsp0 : nuclearNorm (supportOrthProj (colSubspace X_r) (rowSubspace X_r) (X_hat - X)) ≤
        1 * nuclearNorm (supportProj (colSubspace X_r) (rowSubspace X_r) (X_hat - X)) +
          0 * nuclearNorm (0 : Matrix (Fin n) (Fin n) ℝ) +
          2 * nuclearNorm (truncatedSVDResidual X r) := by
      simpa only [one_mul, zero_mul, add_zero] using unweighted_nsp r (hopt_def.2 X hX)
    exact frobenius_error_le_of_weighted_nsp_thirtyTwo hr hU_dim hV_dim hRIP hX hX_hat
      (by simp) (by simp) zero_le_one le_rfl hnsp0 hδ_lt
  · push Not at h2rn
    have hρ_nn : 0 ≤ ripRatio 1 0 := by rw [ripRatio_def]; positivity
    have hδ1 : δ < 1 :=
      hδ_lt.trans_le (by rw [multiWeightRIPBound_def, div_le_one (by linarith)]; linarith)
    have hcond : (1 + δ) / (1 - δ) * ripRatio 1 0 < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (sub_pos.mpr hδ1)]
      exact (lt_multiWeightRIPBound_iff (by linarith)).mp hδ_lt
    exact recovery_of_lt_two_mul hr h2rn hRIP hX hX_hat hδ1 hρ_nn hcond

/-- **Theorem 1 (Repaired uniform-weight form, Eqs. (10)–(12))**: for any `0 < r` and
`r \le n` (without `2 r \le n` or `\mathrm{rank}(X_r) = r`), `r`-dimensional prior subspaces
`\widetilde{\mathcal{U}}_r` and `\widetilde{\mathcal{V}}_r`, uniform weights `c_1, c_2 \in [0, 1]`,
`\delta_{32 r}(\mathcal{A}) \le \mathrm{eftekhariRIPBound}(\alpha_1, \alpha_2)`, and `\delta < 1`,
any uniform-weight minimizer `\widehat{X}` satisfies the scaled Frobenius error bound with sharp
ratio `eftekhariSharpRatio`. -/
theorem theorem1_uniform_repaired {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsUniformWeightedMinSolution 𝒜 y e U_tilde V_tilde c₁ c₂ X_hat) :
    let X_r := X.truncatedSVD r
    let θ_u : Fin r → ℝ := fun i ↦ (colSubspace X_r).principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ (rowSubspace X_r).principalAngles V_tilde i.1
    let α₁ := eftekhariAlpha1 c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩)
    let α₂ := eftekhariAlpha2 c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩)
    let ρ_sharp := eftekhariSharpRatio c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩)
    δ ≤ eftekhariRIPBound α₁ α₂ →
    δ < 1 →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ_sharp * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ ρ_sharp * e := by
  have hopt_def := (isUniformWeightedMinSolution_def 𝒜 y e U_tilde V_tilde c₁ c₂ X_hat).mp hopt
  exact theorem1_uniform_core_repaired hr hrn U_tilde V_tilde hUt hVt hc₁ hc₂ hRIP hX
    hopt_def.1 (hopt_def.2 X hX)

/-- **Theorem 1 (Nonzero-parameter variant without `\delta < 1`)**: when `(c_1, c_2, \theta_{u,0},`
`\theta_{v,0}) \neq (0, 0, 0, 0)`, Eftekhari's RIP bound strictly precedes `1`, so `\delta < 1`
is automatic. -/
theorem theorem1_uniform_repaired_of_ne_zero {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsUniformWeightedMinSolution 𝒜 y e U_tilde V_tilde c₁ c₂ X_hat)
    (hne : ¬ (c₁ = 0 ∧ c₂ = 0 ∧
      (colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0 = 0 ∧
      (rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0 = 0)) :
    let X_r := X.truncatedSVD r
    let α₁ := eftekhariAlpha1 c₁ c₂
      ((colSubspace X_r).principalAngles U_tilde 0) ((rowSubspace X_r).principalAngles V_tilde 0)
    let α₂ := eftekhariAlpha2 c₁ c₂
      ((colSubspace X_r).principalAngles U_tilde 0) ((rowSubspace X_r).principalAngles V_tilde 0)
    let ρ_sharp := eftekhariSharpRatio c₁ c₂
      ((colSubspace X_r).principalAngles U_tilde 0) ((rowSubspace X_r).principalAngles V_tilde 0)
    δ ≤ eftekhariRIPBound α₁ α₂ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ_sharp * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ ρ_sharp * e :=
  fun hδ ↦ theorem1_uniform_repaired hr hrn U_tilde V_tilde hUt hVt hc₁ hc₂ hRIP hX hopt hδ
    (delta_lt_one_of_ne_zero hc₁ hc₂ hne hδ)

/-- **Theorem 1 (Exact equality-constrained program, Eq. (6))**: specialization of
`theorem1_uniform_repaired` to `IsExactUniformWeightedMinSolution` with `y = \mathcal{A}(X)` and
`e = 0`. -/
theorem theorem1_uniform_exact_repaired {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hopt : IsExactUniformWeightedMinSolution 𝒜 (𝒜 X) U_tilde V_tilde c₁ c₂ X_hat) :
    let X_r := X.truncatedSVD r
    let θ_u : Fin r → ℝ := fun i ↦ (colSubspace X_r).principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ (rowSubspace X_r).principalAngles V_tilde i.1
    let ρ_sharp := eftekhariSharpRatio c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩)
    δ ≤ eftekhariRIPBound (eftekhariAlpha1 c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩))
      (eftekhariAlpha2 c₁ c₂ (θ_u ⟨0, hr⟩) (θ_v ⟨0, hr⟩)) →
    δ < 1 →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ_sharp * nuclearNorm (truncatedSVDResidual X r) := by
  intro X_r θ_u θ_v ρ_sharp hδ hδ1
  rw [isExactUniformWeightedMinSolution_def] at hopt
  have hX : IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X := by
    rw [isFeasibleMeasurement_iff, sub_self, norm_zero]
  have hX_hat : IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X_hat := by
    rw [isFeasibleMeasurement_iff, hopt.1, sub_self, norm_zero]
  have hres := theorem1_uniform_core_repaired hr hrn U_tilde V_tilde hUt hVt hc₁ hc₂ hRIP hX
    hX_hat (hopt.2 X rfl) hδ hδ1
  simpa only [mul_zero, add_zero] using hres

/-- **Theorem 1 (Exact equality-constrained program, nonzero-parameter variant)**: removes
`\delta < 1` when `(c_1, c_2, \theta_{u,0}, \theta_{v,0}) \neq (0, 0, 0, 0)`. -/
theorem theorem1_uniform_exact_repaired_of_ne_zero {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hopt : IsExactUniformWeightedMinSolution 𝒜 (𝒜 X) U_tilde V_tilde c₁ c₂ X_hat)
    (hne : ¬ (c₁ = 0 ∧ c₂ = 0 ∧
      (colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0 = 0 ∧
      (rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0 = 0)) :
    δ ≤ eftekhariRIPBound
      (eftekhariAlpha1 c₁ c₂ ((colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0)
        ((rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0))
      (eftekhariAlpha2 c₁ c₂ ((colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0)
        ((rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0)) →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ (eftekhariSharpRatio c₁ c₂
        ((colSubspace (X.truncatedSVD r)).principalAngles U_tilde 0)
        ((rowSubspace (X.truncatedSVD r)).principalAngles V_tilde 0)) *
        nuclearNorm (truncatedSVDResidual X r) :=
  fun hδ ↦ theorem1_uniform_exact_repaired hr hrn U_tilde V_tilde hUt hVt hc₁ hc₂ hRIP hopt hδ
    (delta_lt_one_of_ne_zero hc₁ hc₂ hne hδ)

end TopLevelTheorem1

end Papers.arxiv_2005_10878

end
