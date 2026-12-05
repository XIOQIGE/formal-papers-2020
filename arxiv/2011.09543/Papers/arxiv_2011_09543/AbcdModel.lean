module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09543.AbcdSymbols
public import Papers.arxiv_2011_09543.MainTheorem

import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Solitary and Travelling Waves in `(a, b, c, d)`-Boussinesq Systems (Section 5.1)

This module formalizes Section 5.1 of Evgueni Dinvay, *Travelling waves in the Boussinesq type
systems* (`arXiv:2011.09543v2`, `draft_03.tex:1615-1710`), verifying Assumptions 1 and 2 for the
`(a, b, c, d)`-Boussinesq family under conditions Eqs. (5.1)–(5.4), establishing existence, local
uniqueness, and KdV approximation via Theorem 1, and connecting solutions of Eq. (1.3) back to
the coupled travelling-wave system Eq. (1.2).

Note on the sign of `T` (see `README.md#formalization-notes`): eliminating
`η = ω K_c⁻¹ K_d v - K_c⁻¹(v^2 / 2)` from Eq. (1.2) yields `T(v, v, v) = -(1/2) G(v K_c⁻¹(v^2))`
(`abcdT`), whereas `draft_03.tex:309, 1688` displays `+(1/2) G(v K_c⁻¹(v^2))` (`abcdT_pos`).
Both operators satisfy `IsAdmissibleTrilinearOp γ 0`; `abcd_travelling_wave_existence` proves the
coupled Eq. (1.2) existence theorem with `abcdT`, and `abcd_solitary_existence_pos` records
Eq. (1.3) solvability for `abcdT_pos`.

## Main declarations

- `Papers.arxiv_2011_09543.IsAbcdAdmissible`: conditions Eqs. (5.1)–(5.4).
- `Papers.arxiv_2011_09543.exists_isAdmissibleSymbolQuadruple_abcd`: verification of Assumption 1
  for `(abcdM a b c d, abcdF d, abcdG b c d, abcdH c d)` with `β = 0` and `sₕ = 0`.
- `Papers.arxiv_2011_09543.abcdKcInvOp`, `abcdKcInvEpsOp`, `abcdT`, `abcdT_pos`: the resolvent
  operator `K_c⁻¹` and the cubic trilinear operators (`abcdT` matching Eq. (1.2), and `abcdT_pos`
  matching the displayed formula at `draft_03.tex:1688`), both satisfying Assumption 2 with `sₜ
  = 0`.
- `Papers.arxiv_2011_09543.SolvesAbcdTravellingSys`, `abcdEta`,
  `solvesAbcdTravellingSys_iff_solvesSolitaryEq`: exact equivalence between Eq. (1.2) and
  Eq. (1.3) with `abcdT`.
- `Papers.arxiv_2011_09543.abcd_travelling_wave_existence`, `abcd_solitary_existence_pos`:
  existence, uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation of solitary and coupled
  travelling waves for `s ≥ 1`.

## Source correspondence

- Eqs. (5.1)–(5.4): `Papers.arxiv_2011_09543.IsAbcdAdmissible`
- Eq. (1.2) (Section 5.1): `Papers.arxiv_2011_09543.SolvesAbcdTravellingSys`
- Section 5.1 application of Theorem 1:
  `Papers.arxiv_2011_09543.abcd_travelling_wave_existence`,
  `Papers.arxiv_2011_09543.abcd_solitary_existence_pos`
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

/-! ### Parameter admissibility `(5.1)`–`(5.4)` and Assumption 1 for `(a, b, c, d)`-Boussinesq -/

section AbcdAssumptions

/-- Admissibility conditions Eqs. (5.1)–(5.4)
on the `(a, b, c, d)`-Boussinesq parameters: `a, c ≤ 0`, `b, d ≥ 0`, `a + b + c + d > 0`,
`bd > ac` or `bd = ac = 0`, and `c < 0` or `d = 0`. -/
def IsAbcdAdmissible (a b c d : ℝ) : Prop :=
  a ≤ 0 ∧ 0 ≤ b ∧ c ≤ 0 ∧ 0 ≤ d ∧ 0 < a + b + c + d ∧
    (a * c < b * d ∨ (b * d = 0 ∧ a * c = 0)) ∧ (c < 0 ∨ d = 0)

theorem isAbcdAdmissible_iff (a b c d : ℝ) :
    IsAbcdAdmissible a b c d ↔
      a ≤ 0 ∧ 0 ≤ b ∧ c ≤ 0 ∧ 0 ≤ d ∧ 0 < a + b + c + d ∧
        (a * c < b * d ∨ (b * d = 0 ∧ a * c = 0)) ∧ (c < 0 ∨ d = 0) :=
  Iff.rfl

theorem IsAbcdAdmissible.a_nonpos {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) : a ≤ 0 := h.1
theorem IsAbcdAdmissible.b_nonneg {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) : 0 ≤ b := h.2.1
theorem IsAbcdAdmissible.c_nonpos {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) : c ≤ 0 := h.2.2.1
theorem IsAbcdAdmissible.d_nonneg {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) : 0 ≤ d := h.2.2.2.1
theorem IsAbcdAdmissible.sum_pos {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) :
    0 < a + b + c + d := h.2.2.2.2.1
theorem IsAbcdAdmissible.prod_cond {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) :
    a * c < b * d ∨ (b * d = 0 ∧ a * c = 0) := h.2.2.2.2.2.1
theorem IsAbcdAdmissible.cd_cond {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) :
    c < 0 ∨ d = 0 := h.2.2.2.2.2.2

/-- Exact KdV nonlinearity coefficient for `(a, b, c, d)`-Boussinesq:
`γ = (3 / 2) / (a + b + c + d)`. -/
theorem abcd_gamma_eq {a b c d : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d) :
    gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) =
      (3 / 2 : ℝ) / (a + b + c + d) := by
  rw [gamma_def, abcdF_zero, abcdG_zero, abcdH_zero, iteratedDeriv_two_abcdM_zero ha hb hc hd,
    show -(1 / 2 + 1 * 1 : ℝ) = -(3 / 2 : ℝ) by norm_num, neg_div_neg_eq]

private lemma contDiff_top_lipschitz_iteratedDeriv_three {M : ℝ → ℝ} (hM : ContDiff ℝ ⊤ M)
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) :
    ∃ L₃ : NNReal,
      LipschitzOnWith L₃ (iteratedDerivWithin 3 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁) := by
  have hu : UniqueDiffOn ℝ (Icc (-ξ₁) ξ₁) := uniqueDiffOn_Icc (by linarith)
  have hdiff3 : Differentiable ℝ (iteratedDeriv 3 M) :=
    hM.differentiable_iteratedDeriv 3 (WithTop.coe_lt_top (3 : ℕ∞))
  have hcont4 : Continuous (iteratedDeriv 4 M) :=
    hM.continuous_iteratedDeriv 4 (by simp)
  have hne : (Icc (-ξ₁) ξ₁).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont4.continuousOn.norm
  have hlip_amb : LipschitzOnWith ‖iteratedDeriv 4 M ξ₀‖₊ (iteratedDeriv 3 M) (Icc (-ξ₁) ξ₁) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hdiff3 x) fun x hx ↦ by
      change ‖deriv (iteratedDeriv 3 M) x‖ ≤ ‖iteratedDeriv 4 M ξ₀‖
      rw [← iteratedDeriv_succ]
      exact hmax hx
  refine ⟨‖iteratedDeriv 4 M ξ₀‖₊, fun x hx y hy ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hu (hM.contDiffAt.of_le le_top) hx,
    iteratedDerivWithin_eq_iteratedDeriv hu (hM.contDiffAt.of_le le_top) hy]
  exact hlip_amb hx hy

private lemma contDiff_top_second_deriv_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    {ξ₁ : ℝ} (hξ₁ : 0 < ξ₁) :
    ∃ C ≥ 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁, |derivWithin (deriv φ) (Icc (-ξ₁) ξ₁) ξ| ≤ C := by
  have hu : UniqueDiffOn ℝ (Icc (-ξ₁) ξ₁) := uniqueDiffOn_Icc (by linarith)
  have hcont2 : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 (by simp)
  have hdiff1 : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞))
  have hne : (Icc (-ξ₁) ξ₁).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont2.continuousOn.abs
  refine ⟨|iteratedDeriv 2 φ ξ₀|, abs_nonneg _, fun ξ hξ ↦ ?_⟩
  rw [(hdiff1 ξ).derivWithin (hu ξ hξ),
    show deriv (deriv φ) ξ = iteratedDeriv 2 φ ξ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  exact hmax hξ

/-- Verification of Assumption 1 for the `(a, b, c, d)`-Boussinesq
symbols under conditions `(5.1)`–`(5.4)`, with `β = 0` and `sₕ = 0`. -/
theorem exists_isAdmissibleSymbolQuadruple_abcd {a b c d : ℝ} (h : IsAbcdAdmissible a b c d) :
    ∃ ξ₁ > 0, IsAdmissibleSymbolQuadruple
      (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) ξ₁ 0 0 := by
  have ha := h.a_nonpos
  have hb := h.b_nonneg
  have hc := h.c_nonpos
  have hd := h.d_nonneg
  have hsum := h.sum_pos
  have hprod := h.prod_cond
  have hcd := h.cd_cond
  obtain ⟨ξ₁, hξ₁, m₂, hm₂, hM2_le⟩ := exists_abcdM_iteratedDeriv_two_neg ha hb hc hd hsum
  have hu : UniqueDiffOn ℝ (Icc (-ξ₁) ξ₁) := uniqueDiffOn_Icc (by linarith)
  obtain ⟨m₁, hm₁, hM_outer⟩ := exists_abcdM_le_lt_one ha hb hc hd hsum hprod hξ₁
  have hM_cd : ContDiff ℝ ⊤ (abcdM a b c d) := contDiff_abcdM ha hb hc hd
  have hF_cd : ContDiff ℝ ⊤ (abcdF d) := contDiff_abcdF hd
  have hG_cd : ContDiff ℝ ⊤ (abcdG b c d) := contDiff_abcdG hb hd
  have hH_cd : ContDiff ℝ ⊤ (abcdH c d) := contDiff_abcdH hc
  obtain ⟨L₃, hLip⟩ := contDiff_top_lipschitz_iteratedDeriv_three hM_cd hξ₁
  obtain ⟨CM', hCM', hderivM⟩ := exists_abs_deriv_abcdM_le ha hb hc hd hsum hprod
  obtain ⟨CF', hCF', hderivF⟩ := exists_abs_deriv_abcdF_le hd
  obtain ⟨CG', hCG', hderivG⟩ := exists_abs_deriv_abcdG_le ha hb hc hd hsum
  obtain ⟨CH', hCH', hderivH⟩ := exists_abs_deriv_abcdH_le hc hd hcd
  obtain ⟨CF2, hCF2, hF2⟩ := contDiff_top_second_deriv_bound hF_cd hξ₁
  obtain ⟨CG2, hCG2, hG2⟩ := contDiff_top_second_deriv_bound hG_cd hξ₁
  obtain ⟨CH2, hCH2, hH2⟩ := contDiff_top_second_deriv_bound hH_cd hξ₁
  obtain ⟨CF, hCF, hFbd⟩ := exists_abs_abcdF_le hd
  obtain ⟨CG, hCG, hGbd⟩ := exists_abs_abcdG_le ha hb hc hd hsum
  obtain ⟨CH, hCH, hHbd⟩ := exists_abs_abcdH_le hc hd hcd
  refine ⟨ξ₁, hξ₁, ?_⟩
  rw [isAdmissibleSymbolQuadruple_iff]
  refine ⟨abcdM_even a b c d, abcdF_even d, abcdG_even b c d, abcdH_even c d,
    hξ₁, by norm_num, le_rfl, (hM_cd.of_le le_top).contDiffOn, ⟨L₃, hLip⟩,
    ⟨m₁, by simpa only [abcdM_zero] using hm₁, hM_outer⟩,
    ⟨m₂, hm₂, fun ξ hξ ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hM_cd.contDiffAt.of_le le_top) hξ]
      exact hM2_le ξ hξ⟩,
    ⟨1, one_pos, fun ξ ↦ by rw [abcdM_zero]; linarith [abcdM_pos ha hb hc hd ξ]⟩,
    hM_cd.differentiable (by simp), hF_cd.differentiable (by simp),
    hG_cd.differentiable (by simp), hH_cd.differentiable (by simp),
    ⟨max (max CM' CF') (max CG' CH'), by positivity, fun ξ ↦ ?_⟩,
    fun ξ _ ↦ ?_,
    ⟨max CF2 (max CG2 CH2), by positivity, fun ξ hξ ↦ ?_⟩,
    ⟨CF, hCF.le, hFbd⟩, ⟨max CG CH, by positivity, fun ξ ↦ ?_⟩, ?_⟩
  · simp only [zero_div, Real.rpow_zero, mul_one]
    exact ⟨(hderivM ξ).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hderivF ξ).trans (le_trans (le_max_right _ _) (le_max_left _ _)),
      (hderivG ξ).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
      (hderivH ξ).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  · exact
      ⟨((by simpa [iteratedDeriv_one] using
          hF_cd.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞)) ξ :
          DifferentiableAt ℝ (deriv (abcdF d)) ξ)).differentiableWithinAt,
        ((by simpa [iteratedDeriv_one] using
          hG_cd.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞)) ξ :
          DifferentiableAt ℝ (deriv (abcdG b c d)) ξ)).differentiableWithinAt,
        ((by simpa [iteratedDeriv_one] using
          hH_cd.differentiable_iteratedDeriv 1 (WithTop.coe_lt_top (1 : ℕ∞)) ξ :
          DifferentiableAt ℝ (deriv (abcdH c d)) ξ)).differentiableWithinAt⟩
  · exact ⟨(hF2 ξ hξ).trans (le_max_left _ _),
      (hG2 ξ hξ).trans (le_trans (le_max_left _ _) (le_max_right _ _)),
      (hH2 ξ hξ).trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  · simp only [neg_zero, zero_div, Real.rpow_zero, mul_one]
    exact ⟨(hGbd ξ).trans (le_max_left _ _), (hHbd ξ).trans (le_max_right _ _)⟩
  · rw [abcd_gamma_eq ha hb hc hd]
    exact div_ne_zero (by norm_num) hsum.ne'

end AbcdAssumptions

/-! ### Concrete `(a, b, c, d)` operators, Assumption 2, and Eq. (1.2) bridge -/

section AbcdOperatorsAndBridge

private lemma one_le_one_sub_c_sq {c : ℝ} (hc : c ≤ 0) (k : ℝ) : 1 ≤ 1 - c * k ^ 2 := by
  nlinarith [sq_nonneg k]

private lemma one_le_one_add_p_sq {p : ℝ} (hp : 0 ≤ p) (k : ℝ) : 1 ≤ 1 + p * k ^ 2 := by
  nlinarith [sq_nonneg k]

private lemma inv_one_sub_c_sq_continuous {c : ℝ} (hc : c ≤ 0) :
    Continuous (fun k : ℝ ↦ (1 - c * k ^ 2)⁻¹) :=
  (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).inv₀
    (fun k ↦ (by linarith [one_le_one_sub_c_sq hc k] : 1 - c * k ^ 2 ≠ 0))

private lemma inv_one_sub_c_sq_even (c : ℝ) :
    Function.Even (fun k : ℝ ↦ (1 - c * k ^ 2)⁻¹) := fun k ↦ by simp

private lemma abs_inv_one_sub_c_sq_le_one {c : ℝ} (hc : c ≤ 0) (k : ℝ) :
    |(1 - c * k ^ 2)⁻¹| ≤ 1 := by
  have h1 : 1 ≤ 1 - c * k ^ 2 := one_le_one_sub_c_sq hc k
  rw [abs_of_pos (inv_pos.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ h1

/-- The bounded Fourier multiplier `K_c⁻¹ = (1 - c D^2)⁻¹ : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)` for `c ≤ 0`.
-/
def abcdKcInvOp (c s : ℝ) (hc : c ≤ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s (inv_one_sub_c_sq_continuous hc).aestronglyMeasurable
    (inv_one_sub_c_sq_even c) zero_le_one (abs_inv_one_sub_c_sq_le_one hc)

theorem weightedFourierEquiv_abcdKcInvOp (c s : ℝ) (hc : c ≤ 0) (u : EvenRealBesselSpace s) :
    𝓕 ((abcdKcInvOp c s hc u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 - c * (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- The frequency-rescaled resolvent multiplier `(1 - c ε^2 D^2)⁻¹ : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`
for `c ≤ 0`. -/
def abcdKcInvEpsOp (c s ε : ℝ) (hc : c ≤ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s (continuous_rescaleSymbol (inv_one_sub_c_sq_continuous hc) ε).aestronglyMeasurable
    (rescaleSymbol_even (inv_one_sub_c_sq_even c) ε) zero_le_one
    (fun k ↦ by rw [rescaleSymbol_def]; exact abs_inv_one_sub_c_sq_le_one hc (ε * k))

private lemma evenRealDilation_inv_abcdKcInvOp (c s : ℝ) (hc : c ≤ 0)
    {ε : ℝ} (hε : ε ≠ 0) (u : EvenRealBesselSpace s) :
    evenRealDilation s (inv_ne_zero hε) (abcdKcInvOp c s hc (evenRealDilation s hε u)) =
      abcdKcInvEpsOp c s ε hc u :=
  evenRealDilation_inv_physMultOp_evenRealDilation s
    (inv_one_sub_c_sq_continuous hc).aestronglyMeasurable (inv_one_sub_c_sq_even c)
    zero_le_one (abs_inv_one_sub_c_sq_le_one hc) hε
    (continuous_rescaleSymbol (inv_one_sub_c_sq_continuous hc) ε).aestronglyMeasurable
    (fun k ↦ by rw [rescaleSymbol_def]; exact abs_inv_one_sub_c_sq_le_one hc (ε * k)) u

private lemma evenRealDilation_inv_opG0 {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (u : EvenRealBesselSpace s) :
    evenRealDilation s (inv_ne_zero hε) (opG0 hA s (evenRealDilation s hε u)) =
      opGEps0 hA s ε u := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ ε * ξ) volume volume := by
    have h := QuasiMeasurePreserving.of_map_le_smul (measurable_const_smul ε)
      (Measure.map_addHaar_smul (volume : Measure ℝ) hε).le
    simpa only [smul_eq_mul] using h
  filter_upwards [weightedFourierEquiv_evenRealDilation s (inv_ne_zero hε)
      (opG0 hA s (evenRealDilation s hε u)),
    hqmp.ae_eq_comp (weightedFourierEquiv_opG0 hA s (evenRealDilation s hε u)),
    hqmp.ae_eq_comp (weightedFourierEquiv_evenRealDilation s hε u),
    weightedFourierEquiv_opGEps0 hA s ε u] with ξ h1 h2 h3 h4
  simp only [weightedFourierEquiv_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
  rw [h1, div_inv_eq_mul, mul_comm ξ ε, h2, h3, h4, rescaleSymbol_def]
  have h_ex : ε * ξ / ε = ξ := by field_simp [hε]
  rw [h_ex, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hε_abs : |ε⁻¹|⁻¹ * |ε|⁻¹ = 1 := by
    rw [abs_inv, inv_inv]; exact mul_inv_cancel₀ (abs_pos.mpr hε).ne'
  have ha : (1 + ξ ^ 2) ^ (s / 2) ≠ 0 := by positivity
  have hb : (1 + (ε * ξ) ^ 2) ^ (s / 2) ≠ 0 := by positivity
  calc |ε⁻¹|⁻¹ * ((1 + ξ ^ 2) ^ (s / 2) / (1 + (ε * ξ) ^ 2) ^ (s / 2)) *
        G (2 * Real.pi * ε * ξ) *
        (|ε|⁻¹ * ((1 + (ε * ξ) ^ 2) ^ (s / 2) / (1 + ξ ^ 2) ^ (s / 2)))
      = (|ε⁻¹|⁻¹ * |ε|⁻¹) *
          (((1 + ξ ^ 2) ^ (s / 2) / (1 + (ε * ξ) ^ 2) ^ (s / 2)) *
            ((1 + (ε * ξ) ^ 2) ^ (s / 2) / (1 + ξ ^ 2) ^ (s / 2))) *
          G (2 * Real.pi * ε * ξ) := by ring
    _ = 1 * 1 * G (ε * (2 * Real.pi * ξ)) := by
        rw [hε_abs]; congr 1
        · field_simp [ha, hb]
        · congr 1; ring
    _ = G (ε * (2 * Real.pi * ξ)) := by ring

/-- Source-displayed cubic operator `(f, g, h) ↦ (1 / 2) G (f · K_c⁻¹ (g · h))`
(`draft_03.tex:1688`) on `H_e^s(ℝ)` for `s > 1 / 2` and `c ≤ 0`. -/
def abcdT_pos {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  let kcMul : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
      (EvenRealBesselSpace s) (abcdKcInvOp c s hc)).comp (evenRealAlgMul hs)
  let leftMul : EvenRealBesselSpace s →L[ℝ] (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
      (EvenRealBesselSpace s) (opG0 hA s)).comp (evenRealAlgMul hs)
  let wrap : (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) →L[ℝ]
      (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :=
    ((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s)
        (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
        (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)).flip kcMul).comp
      (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
        (EvenRealBesselSpace s))
  (1 / 2 : ℝ) • (wrap.comp leftMul)

@[simp]
theorem abcdT_pos_apply {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) (f g h : EvenRealBesselSpace s) :
    abcdT_pos hA c hs hc f g h =
      (1 / 2 : ℝ) • opG0 hA s (evenRealAlgMul hs f (abcdKcInvOp c s hc (evenRealAlgMul hs g h))) :=
  by rfl

/-- Sign-corrected cubic operator `(f, g, h) ↦ -(1 / 2) G (f · K_c⁻¹ (g · h))` matching the
reduction of Eq. (1.2) to Eq. (1.3). -/
def abcdT {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  -(abcdT_pos hA c hs hc)

@[simp]
theorem abcdT_apply {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) (f g h : EvenRealBesselSpace s) :
    abcdT hA c hs hc f g h =
      -(1 / 2 : ℝ) • opG0 hA s
        (evenRealAlgMul hs f (abcdKcInvOp c s hc (evenRealAlgMul hs g h))) := by
  simp only [abcdT, neg_apply, abcdT_pos_apply, neg_smul]

theorem rescaleTrilinear_abcdT_pos {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear (abcdT_pos hA c hs hc) hε f g h =
      (1 / 2 : ℝ) • opGEps0 hA s ε
        (evenRealAlgMul hs f (abcdKcInvEpsOp c s ε hc (evenRealAlgMul hs g h))) := by
  rw [rescaleTrilinear_apply, abcdT_pos_apply, map_smul,
    ← evenRealAlgMul_evenRealDilation hs hε g h]
  have h1 : abcdKcInvOp c s hc (evenRealDilation s hε (evenRealAlgMul hs g h)) =
      evenRealDilation s hε (abcdKcInvEpsOp c s ε hc (evenRealAlgMul hs g h)) := by
    have hinv := evenRealDilation_inv_abcdKcInvOp c s hc hε (evenRealAlgMul hs g h)
    have hcongr := congrArg (evenRealDilation s hε) hinv
    rwa [← evenRealDilation_symm s hε, ContinuousLinearEquiv.apply_symm_apply] at hcongr
  rw [h1, ← evenRealAlgMul_evenRealDilation hs hε f, evenRealDilation_inv_opG0]

theorem rescaleTrilinear_abcdT {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear (abcdT hA c hs hc) hε f g h =
      -(1 / 2 : ℝ) • opGEps0 hA s ε
        (evenRealAlgMul hs f (abcdKcInvEpsOp c s ε hc (evenRealAlgMul hs g h))) := by
  rw [rescaleTrilinear_apply, abcdT_apply, map_smul, ← evenRealAlgMul_evenRealDilation hs hε g h]
  have h1 : abcdKcInvOp c s hc (evenRealDilation s hε (evenRealAlgMul hs g h)) =
      evenRealDilation s hε (abcdKcInvEpsOp c s ε hc (evenRealAlgMul hs g h)) := by
    have hinv := evenRealDilation_inv_abcdKcInvOp c s hc hε (evenRealAlgMul hs g h)
    have hcongr := congrArg (evenRealDilation s hε) hinv
    rwa [← evenRealDilation_symm s hε, ContinuousLinearEquiv.apply_symm_apply] at hcongr
  rw [h1, ← evenRealAlgMul_evenRealDilation hs hε f, evenRealDilation_inv_opG0, neg_smul]

theorem exists_uniform_bound_rescaleTrilinear_abcdT_pos {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → ‖rescaleTrilinear (abcdT_pos hA c hs hc) hε‖ ≤ C := by
  obtain ⟨C_G, hC_G, hG⟩ := exists_norm_opGEps0_le hA s
  set K_alg : ℝ := selbergTesfahunConst s s (-s)
  have hK_alg : 0 ≤ K_alg := selbergTesfahunConst_nonneg _ _ _
  refine ⟨(1 / 2 : ℝ) * C_G * K_alg ^ 2, by positivity, fun ε hε ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [rescaleTrilinear_abcdT_pos, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hKc : ‖abcdKcInvEpsOp c s ε hc‖ ≤ 1 := norm_physMultOp_le s _ _ _ _
  have h1 := (opGEps0 hA s ε).le_of_opNorm_le (hG ε)
    (evenRealAlgMul hs f (abcdKcInvEpsOp c s ε hc (evenRealAlgMul hs g h)))
  have h2 := norm_evenRealAlgMul_le hs f (abcdKcInvEpsOp c s ε hc (evenRealAlgMul hs g h))
  have h3 := (abcdKcInvEpsOp c s ε hc).le_of_opNorm_le hKc (evenRealAlgMul hs g h)
  have h4 := norm_evenRealAlgMul_le hs g h
  calc (1 / 2 : ℝ) * ‖opGEps0 hA s ε _‖
      ≤ (1 / 2 : ℝ) * (C_G * ‖evenRealAlgMul hs f _‖) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * ‖f‖ * ‖abcdKcInvEpsOp c s ε hc _‖)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * ‖f‖ * (1 * ‖evenRealAlgMul hs g h‖))) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * ‖f‖ * (1 * (K_alg * ‖g‖ * ‖h‖)))) := by gcongr
    _ = (1 / 2 : ℝ) * C_G * K_alg ^ 2 * ‖f‖ * ‖g‖ * ‖h‖ := by ring

theorem exists_uniform_bound_rescaleTrilinear_abcdT {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → ‖rescaleTrilinear (abcdT hA c hs hc) hε‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_uniform_bound_rescaleTrilinear_abcdT_pos hA c hs hc
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [rescaleTrilinear_abcdT, neg_smul, norm_neg,
    show (1 / 2 : ℝ) • opGEps0 hA s ε
        (evenRealAlgMul hs f (abcdKcInvEpsOp c s ε hc (evenRealAlgMul hs g h))) =
      rescaleTrilinear (abcdT_pos hA c hs hc) hε f g h from
      (rescaleTrilinear_abcdT_pos hA c hs hc hε f g h).symm]
  have h1 := norm_rescaleTrilinear_le (abcdT_pos hA c hs hc) hε f g h
  have h2 := hbd ε hε
  calc ‖rescaleTrilinear (abcdT_pos hA c hs hc) hε f g h‖
      ≤ ‖rescaleTrilinear (abcdT_pos hA c hs hc) hε‖ * ‖f‖ * ‖g‖ * ‖h‖ := h1
    _ ≤ C * ‖f‖ * ‖g‖ * ‖h‖ := by gcongr

private theorem isAdmissibleTrilinearOp_of_uniform_bound {s : ℝ} (γ : ℝ)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (hbd : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → ‖rescaleTrilinear T hε‖ ≤ C) :
    IsAdmissibleTrilinearOp γ 0 T := by
  obtain ⟨C, hC, hnorm⟩ := hbd
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨by norm_num, ⟨C, hC, fun ε hε _ ↦ by simpa using hnorm ε hε⟩, ?_⟩
  set σ := kdvSoliton γ s
  have hlim : Tendsto (fun ε : ℝ ↦ |ε| * (C * ‖σ‖ ^ 3)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ |ε|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h0.mul_const (C * ‖σ‖ ^ 3)
  refine squeeze_zero' (Eventually.of_forall fun ε ↦ ?_) ?_ hlim
  · split_ifs <;> positivity
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp only [dite_eq_left hε]
    have hT := norm_rescaleTrilinear_le T hε σ σ σ
    calc |ε| * ‖rescaleTrilinear T hε σ σ σ‖
        ≤ |ε| * (‖rescaleTrilinear T hε‖ * ‖σ‖ * ‖σ‖ * ‖σ‖) :=
          mul_le_mul_of_nonneg_left hT (abs_nonneg ε)
      _ ≤ |ε| * (C * ‖σ‖ * ‖σ‖ * ‖σ‖) := by gcongr; exact hnorm ε hε
      _ = |ε| * (C * ‖σ‖ ^ 3) := by ring

/-- Verification of Assumption 2 with `sₜ = 0` for `abcdT`. -/
theorem isAdmissibleTrilinearOp_abcdT {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 0 (abcdT hA c hs hc) :=
  isAdmissibleTrilinearOp_of_uniform_bound γ _
    (exists_uniform_bound_rescaleTrilinear_abcdT hA c hs hc)

/-- Verification of Assumption 2 with `sₜ = 0` for `abcdT_pos`. -/
theorem isAdmissibleTrilinearOp_abcdT_pos {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (c : ℝ) {s : ℝ} (hs : 1 / 2 < s)
    (hc : c ≤ 0) (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 0 (abcdT_pos hA c hs hc) :=
  isAdmissibleTrilinearOp_of_uniform_bound γ _
    (exists_uniform_bound_rescaleTrilinear_abcdT_pos hA c hs hc)

private lemma poly_two_pos_symbol_bound {p : ℝ} (hp : 0 ≤ p) (k : ℝ) :
    |1 + p * k ^ 2| ≤ max 1 p * (1 + k ^ 2) ^ ((2 : ℝ) / 2) := by
  have h1 : 1 ≤ 1 + p * k ^ 2 := one_le_one_add_p_sq hp k
  rw [abs_of_pos (by linarith), show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hm1 : 1 ≤ max 1 p := le_max_left _ _
  have hmp : p ≤ max 1 p := le_max_right _ _
  nlinarith [sq_nonneg k]

private lemma poly_two_nonpos_symbol_bound {a : ℝ} (ha : a ≤ 0) (k : ℝ) :
    |1 - a * k ^ 2| ≤ max 1 (-a) * (1 + k ^ 2) ^ ((2 : ℝ) / 2) := by
  simpa [sub_eq_add_neg, neg_mul] using poly_two_pos_symbol_bound (neg_nonneg.mpr ha) k

/-- Differential operator `K_a = 1 + a ∂_x^2 : H_e^s(ℝ) →L[ℝ] H_e^{s - 2}(ℝ)` for `a ≤ 0`. -/
def abcdKaOp (a s : ℝ) (ha : a ≤ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 2) :=
  physMultiplierOfBound s 2
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable)
    (fun k ↦ by simp) (by positivity : (0 : ℝ) ≤ max 1 (-a)) (poly_two_nonpos_symbol_bound ha)

/-- Differential operator `K_b = 1 - b ∂_x^2 : H_e^s(ℝ) →L[ℝ] H_e^{s - 2}(ℝ)` for `0 ≤ b`. -/
def abcdKbOp (b s : ℝ) (hb : 0 ≤ b) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 2) :=
  physMultiplierOfBound s 2
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable)
    (fun k ↦ by simp) (by positivity : (0 : ℝ) ≤ max 1 b) (poly_two_pos_symbol_bound hb)

/-- Differential operator `K_c = 1 + c ∂_x^2 : H_e^s(ℝ) →L[ℝ] H_e^{s - 2}(ℝ)` for `c ≤ 0`. -/
def abcdKcOp (c s : ℝ) (hc : c ≤ 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 2) :=
  physMultiplierOfBound s 2
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable)
    (fun k ↦ by simp) (by positivity : (0 : ℝ) ≤ max 1 (-c)) (poly_two_nonpos_symbol_bound hc)

/-- Differential operator `K_d = 1 - d ∂_x^2 : H_e^s(ℝ) →L[ℝ] H_e^{s - 2}(ℝ)` for `0 ≤ d`. -/
def abcdKdOp (d s : ℝ) (hd : 0 ≤ d) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace (s - 2) :=
  physMultiplierOfBound s 2
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable)
    (fun k ↦ by simp) (by positivity : (0 : ℝ) ≤ max 1 d) (poly_two_pos_symbol_bound hd)

/-- Direct bounded multiplier `K_c⁻¹ K_d : H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)` under `(5.4)`. -/
def abcdHOp (c d s : ℝ) (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < 0 ∨ d = 0) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  physMultOp s (contDiff_abcdH hc).continuous.aestronglyMeasurable (abcdH_even c d)
    (exists_abs_abcdH_le hc hd hcd).choose_spec.1.le
    (exists_abs_abcdH_le hc hd hcd).choose_spec.2

private lemma weightedFourierEquiv_abcdHOp (c d s : ℝ) (hc : c ≤ 0) (hd : 0 ≤ d)
    (hcd : c < 0 ∨ d = 0) (u : EvenRealBesselSpace s) :
    𝓕 ((abcdHOp c d s hc hd hcd u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((abcdH c d (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultOp s _ _ _ _ u

/-- Surface elevation `η = ω K_c⁻¹ K_d v - K_c⁻¹(v^2 / 2) ∈ H_e^s(ℝ)` reconstructed from `v`. -/
def abcdEta {c d s : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < 0 ∨ d = 0) (hs : 1 / 2 < s)
    (ω : ℝ) (v : EvenRealBesselSpace s) : EvenRealBesselSpace s :=
  ω • abcdHOp c d s hc hd hcd v - (1 / 2 : ℝ) • abcdKcInvOp c s hc (evenRealAlgMul hs v v)

/-- The coupled `(a, b, c, d)`-Boussinesq travelling-wave system Eq. (1.2) in
`H_e^{s - 2}(ℝ)`:
`-ω K_b η + K_a v + η v = 0` and `-ω K_d v + K_c η + v^2 / 2 = 0`. -/
def SolvesAbcdTravellingSys {a b c d : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d)
    {s : ℝ} (hs : 1 / 2 < s) (ω : ℝ) (η v : EvenRealBesselSpace s) : Prop :=
  (-(ω) • abcdKbOp b s hb η + abcdKaOp a s ha v +
      evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs η v) = 0) ∧
    (-(ω) • abcdKdOp d s hd v + abcdKcOp c s hc η +
      (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v) = 0)

private lemma weightedFourierEquiv_abcdKaOp (a s : ℝ) (ha : a ≤ 0) (u : EvenRealBesselSpace s) :
    𝓕 ((abcdKaOp a s ha u : H^{s - 2}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (1 - a * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultiplierOfBound s 2 _ _ _ _ u

private lemma weightedFourierEquiv_abcdKbOp (b s : ℝ) (hb : 0 ≤ b) (u : EvenRealBesselSpace s) :
    𝓕 ((abcdKbOp b s hb u : H^{s - 2}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (1 + b * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultiplierOfBound s 2 _ _ _ _ u

private lemma weightedFourierEquiv_abcdKcOp (c s : ℝ) (hc : c ≤ 0) (u : EvenRealBesselSpace s) :
    𝓕 ((abcdKcOp c s hc u : H^{s - 2}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (1 - c * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultiplierOfBound s 2 _ _ _ _ u

private lemma weightedFourierEquiv_abcdKdOp (d s : ℝ) (hd : 0 ≤ d) (u : EvenRealBesselSpace s) :
    𝓕 ((abcdKdOp d s hd u : H^{s - 2}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (1 + d * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) *
        𝓕 (u : H^{s}(ℝ)).toLp ξ :=
  weightedFourierEquiv_physMultiplierOfBound s 2 _ _ _ _ u

private lemma coe_wf_add (s : ℝ) (u v : EvenRealBesselSpace s) :
    𝓕 ((u + v : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ 𝓕 (u : H^{s}(ℝ)).toLp ξ + 𝓕 (v : H^{s}(ℝ)).toLp ξ := by
  have h : 𝓕 ((u + v : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =
      𝓕 (u : H^{s}(ℝ)).toLp + 𝓕 (v : H^{s}(ℝ)).toLp := by
    rw [← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply, ← weightedFourierEquiv_apply,
      Submodule.coe_add, map_add]
  rw [h]
  exact (Lp.coeFn_add (𝓕 (u : H^{s}(ℝ)).toLp) (𝓕 (v : H^{s}(ℝ)).toLp)).mono fun ξ hξ ↦ by
    simpa only [Pi.add_apply] using hξ

private lemma coe_wf_sub (s : ℝ) (u v : EvenRealBesselSpace s) :
    𝓕 ((u - v : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ 𝓕 (u : H^{s}(ℝ)).toLp ξ - 𝓕 (v : H^{s}(ℝ)).toLp ξ := by
  rw [wf_sub]
  exact (Lp.coeFn_sub (𝓕 (u : H^{s}(ℝ)).toLp) (𝓕 (v : H^{s}(ℝ)).toLp)).mono fun ξ hξ ↦ by
    simpa only [Pi.sub_apply] using hξ

private lemma coe_wf_smul (s : ℝ) (c : ℝ) (u : EvenRealBesselSpace s) :
    𝓕 ((c • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦ (c : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ := by
  rw [wf_smul]
  exact (Lp.coeFn_smul (c : ℂ) (𝓕 (u : H^{s}(ℝ)).toLp)).mono fun ξ hξ ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using hξ

private lemma coe_wf_zero (s : ℝ) :
    ((𝓕 ((0 : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      fun _ : ℝ ↦ (0 : ℂ) := by
  have h : 𝓕 ((0 : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp = (0 : Lp ℂ 2 volume) := by
    rw [← weightedFourierEquiv_apply, Submodule.coe_zero, map_zero]
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) h),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h1 h2
  exact h1.trans h2

private lemma weightedFourierEquiv_abcdEta {c d s : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d)
    (hcd : c < 0 ∨ d = 0) (hs : 1 / 2 < s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    𝓕 ((abcdEta hc hd hcd hs ω v : H^{s}(ℝ)).toLp) =ᵐ[volume] fun ξ : ℝ ↦
      ((ω * abcdH c d (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (v : H^{s}(ℝ)).toLp ξ -
        (((1 / 2 : ℝ) * (1 - c * (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) *
          𝓕 (evenRealAlgMul hs v v : H^{s}(ℝ)).toLp ξ := by
  filter_upwards [coe_wf_sub s (ω • abcdHOp c d s hc hd hcd v)
      ((1 / 2 : ℝ) • abcdKcInvOp c s hc (evenRealAlgMul hs v v)),
    coe_wf_smul s ω (abcdHOp c d s hc hd hcd v),
    coe_wf_smul s (1 / 2 : ℝ) (abcdKcInvOp c s hc (evenRealAlgMul hs v v)),
    weightedFourierEquiv_abcdHOp c d s hc hd hcd v,
    weightedFourierEquiv_abcdKcInvOp c s hc (evenRealAlgMul hs v v)] with ξ hsub hs1 hs2 hH hKc
  rw [abcdEta, hsub, hs1, hs2, hH, hKc]
  push_cast
  ring

private lemma abcd_eq2_holds_id {w_r ω P_d P_c Hval k2inv c_half : ℝ} (V V2 : ℂ)
    (h1 : P_c * Hval = P_d) (h2 : P_c * k2inv = 1) :
    ((-ω : ℝ) : ℂ) * (((w_r * P_d : ℝ) : ℂ) * V) +
      ((w_r * P_c : ℝ) : ℂ) *
        (((ω * Hval : ℝ) : ℂ) * V - ((c_half * k2inv : ℝ) : ℂ) * V2) +
      (c_half : ℂ) * ((w_r : ℝ) : ℂ) * V2 = 0 := by
  have hC1 := congrArg Complex.ofReal h1
  have hC2 := congrArg Complex.ofReal h2
  push_cast at hC1 hC2 ⊢
  linear_combination (w_r : ℂ) * (ω : ℂ) * V * hC1 - (c_half : ℂ) * (w_r : ℂ) * V2 * hC2

private lemma abcd_eq2_iff_id {w_r ω P_d P_c Hval k2inv c_half : ℝ} (E V V2 : ℂ)
    (hw_ne : (w_r : ℂ) ≠ 0) (hPc_ne : (P_c : ℂ) ≠ 0)
    (h1 : P_c * Hval = P_d) (h2 : P_c * k2inv = 1)
    (h0 : ((-ω : ℝ) : ℂ) * (((w_r * P_d : ℝ) : ℂ) * V) +
      ((w_r * P_c : ℝ) : ℂ) * E + (c_half : ℂ) * ((w_r : ℝ) : ℂ) * V2 = 0) :
    E = ((ω * Hval : ℝ) : ℂ) * V - ((c_half * k2inv : ℝ) : ℂ) * V2 := by
  have hlin0 : (w_r : ℂ) * ((P_c : ℂ) * E - (ω : ℂ) * (P_d : ℂ) * V + (c_half : ℂ) * V2) = 0 := by
    push_cast at h0 ⊢; linear_combination h0
  have hlin := (mul_eq_zero.mp hlin0).resolve_left hw_ne
  apply mul_left_cancel₀ hPc_ne
  have hC1 := congrArg Complex.ofReal h1
  have hC2 := congrArg Complex.ofReal h2
  push_cast at hC1 hC2 ⊢
  linear_combination hlin - (ω : ℂ) * V * hC1 + (c_half : ℂ) * V2 * hC2

private lemma abcd_travelling_eq2_holds {c d s : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d)
    (hcd : c < 0 ∨ d = 0) (hs : 1 / 2 < s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    -(ω) • abcdKdOp d s hd v + abcdKcOp c s hc (abcdEta hc hd hcd hs ω v) +
      (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v) = 0 := by
  apply Subtype.ext; apply (weightedFourierEquiv (s - 2)).injective; refine Lp.ext ?_
  set η := abcdEta hc hd hcd hs ω v
  filter_upwards [coe_wf_add (s - 2) (-(ω) • abcdKdOp d s hd v + abcdKcOp c s hc η)
      ((1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v)),
    coe_wf_add (s - 2) (-(ω) • abcdKdOp d s hd v) (abcdKcOp c s hc η),
    coe_wf_smul (s - 2) (-ω) (abcdKdOp d s hd v),
    coe_wf_smul (s - 2) (1 / 2 : ℝ)
      (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v)),
    weightedFourierEquiv_abcdKdOp d s hd v,
    weightedFourierEquiv_abcdKcOp c s hc η,
    weightedFourierEquiv_abcdEta hc hd hcd hs ω v,
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v),
    coe_wf_zero (s - 2)] with ξ ha1 ha2 hs1 hs2 hKd hKc hEta hInc hz
  simp only [weightedFourierEquiv_apply] at ha1 ha2 hs1 hs2 hKd hKc hEta hInc hz ⊢
  rw [ha1, ha2, hs1, hs2, hKd, hKc, hEta, hInc, hz]
  have hpow : (1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) = (1 + ξ ^ 2) ^ ((s - 2 - s) / 2) := by
    congr 1; ring
  have hkc_ne : 1 - c * (2 * Real.pi * ξ) ^ 2 ≠ 0 := by
    linarith [one_le_one_sub_c_sq hc (2 * Real.pi * ξ)]
  have hreal1 : (1 - c * (2 * Real.pi * ξ) ^ 2) * abcdH c d (2 * Real.pi * ξ) =
      1 + d * (2 * Real.pi * ξ) ^ 2 := by
    rw [abcdH_def, mul_div_cancel₀ _ hkc_ne]
  have hreal2 : (1 - c * (2 * Real.pi * ξ) ^ 2) * (1 - c * (2 * Real.pi * ξ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ hkc_ne
  rw [← hpow, ← mul_assoc ((1 / 2 : ℝ) : ℂ)]
  exact abcd_eq2_holds_id (c_half := (1 / 2 : ℝ))
    (𝓕 (v : H^{s}(ℝ)).toLp ξ) (𝓕 (evenRealAlgMul hs v v : H^{s}(ℝ)).toLp ξ) hreal1 hreal2

private lemma abcd_travelling_eq2_iff {c d s : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d)
    (hcd : c < 0 ∨ d = 0) (hs : 1 / 2 < s) (ω : ℝ) (η v : EvenRealBesselSpace s) :
    (-(ω) • abcdKdOp d s hd v + abcdKcOp c s hc η +
        (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v) = 0) ↔
      η = abcdEta hc hd hcd hs ω v := by
  constructor
  · intro h2
    apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    have h2_0 :
        𝓕 ((-(ω) • abcdKdOp d s hd v + abcdKcOp c s hc η +
          (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 2 ≤ s)
            (evenRealAlgMul hs v v) : EvenRealBesselSpace (s - 2)) : H^{s - 2}(ℝ)).toLp =
          𝓕 ((0 : EvenRealBesselSpace (s - 2)) : H^{s - 2}(ℝ)).toLp := by
      simp only [h2]
    filter_upwards
      [Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) h2_0),
      coe_wf_add (s - 2) (-(ω) • abcdKdOp d s hd v + abcdKcOp c s hc η)
        ((1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v)),
      coe_wf_add (s - 2) (-(ω) • abcdKdOp d s hd v) (abcdKcOp c s hc η),
      coe_wf_smul (s - 2) (-ω) (abcdKdOp d s hd v),
      coe_wf_smul (s - 2) (1 / 2 : ℝ)
        (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v)),
      weightedFourierEquiv_abcdKdOp d s hd v,
      weightedFourierEquiv_abcdKcOp c s hc η,
      weightedFourierEquiv_abcdEta hc hd hcd hs ω v,
      weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs v v),
      coe_wf_zero (s - 2)] with ξ h0 ha1 ha2 hs1 hs2 hKd hKc hEta hInc hz
    simp only [weightedFourierEquiv_apply] at h0 ha1 ha2 hs1 hs2 hKd hKc hEta hInc hz ⊢
    rw [ha1, ha2, hs1, hs2, hKd, hKc, hInc, hz] at h0
    rw [hEta]
    have hpow : (1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) = (1 + ξ ^ 2) ^ ((s - 2 - s) / 2) := by
      congr 1; ring
    have hw_ne : (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hkc_ne : (1 - c * (2 * Real.pi * ξ) ^ 2) ≠ 0 := by
      linarith [one_le_one_sub_c_sq hc (2 * Real.pi * ξ)]
    have hkcC_ne : ((1 - c * (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hkc_ne
    rw [← hpow, ← mul_assoc ((1 / 2 : ℝ) : ℂ)] at h0
    have h1 : (1 - c * (2 * Real.pi * ξ) ^ 2) * abcdH c d (2 * Real.pi * ξ) =
        1 + d * (2 * Real.pi * ξ) ^ 2 := by
      rw [abcdH_def, mul_div_cancel₀ _ hkc_ne]
    have h2 : (1 - c * (2 * Real.pi * ξ) ^ 2) * (1 - c * (2 * Real.pi * ξ) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ hkc_ne
    exact abcd_eq2_iff_id (c_half := (1 / 2 : ℝ))
      (𝓕 (η : H^{s}(ℝ)).toLp ξ) (𝓕 (v : H^{s}(ℝ)).toLp ξ)
      (𝓕 (evenRealAlgMul hs v v : H^{s}(ℝ)).toLp ξ) hw_ne hkcC_ne h1 h2 h0
  · rintro rfl; exact abcd_travelling_eq2_holds hc hd hcd hs ω v

private lemma abcd_pointwise_fourier_id {a b c d k w_r ω M_val F_val G_val H_val : ℝ}
    (V V2 EV : ℂ)
    (hid1 : ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) * (M_val * M_val) = 1 - a * k ^ 2)
    (hid2 : ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) * F_val =
      (1 / 2 : ℝ) * (1 + b * k ^ 2) * (1 - c * k ^ 2)⁻¹)
    (hid3 : ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) * G_val = 1)
    (hid4 : (1 + b * k ^ 2) * H_val = ((1 + b * k ^ 2) * (1 + d * k ^ 2)) / (1 - c * k ^ 2)) :
    (((-ω : ℝ) : ℂ) * ((w_r * (1 + b * k ^ 2) : ℝ) : ℂ) *
          (((ω * H_val : ℝ) : ℂ) * V -
            (((1 / 2 : ℝ) * (1 - c * k ^ 2)⁻¹ : ℝ) : ℂ) * V2) +
        ((w_r * (1 - a * k ^ 2) : ℝ) : ℂ) * V) +
      ((w_r : ℝ) : ℂ) * EV =
      -((w_r * (((1 + b * k ^ 2) * (1 + d * k ^ 2)) / (1 - c * k ^ 2)) : ℝ) : ℂ) *
        ((((ω ^ 2 : ℝ) : ℂ) * V - (M_val : ℂ) * ((M_val : ℂ) * V)) -
          ((ω : ℂ) * ((F_val : ℂ) * V2) + (G_val : ℂ) * EV)) := by
  have hC1 := congrArg Complex.ofReal hid1
  have hC2 := congrArg Complex.ofReal hid2
  have hC3 := congrArg Complex.ofReal hid3
  have hC4 := congrArg Complex.ofReal hid4
  push_cast at hC1 hC2 hC3 hC4 ⊢
  linear_combination -(w_r : ℂ) * (ω : ℂ) * (ω : ℂ) * V * hC4 - (w_r : ℂ) * V * hC1 -
    (w_r : ℂ) * (ω : ℂ) * V2 * hC2 - (w_r : ℂ) * EV * hC3

private lemma weightedFourierEquiv_abcd_lhs1 {a b c d s : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < 0 ∨ d = 0)
    (hs : 1 / 2 < s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    let η₀ := abcdEta hc hd hcd hs ω v
    𝓕 ((-(ω) • abcdKbOp b s hb η₀ + abcdKaOp a s ha v +
        evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs η₀ v) :
          EvenRealBesselSpace (s - 2)) : H^{s - 2}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦
        (((-ω : ℝ) : ℂ) *
            ((((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (1 + b * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) *
            (((ω * abcdH c d (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (v : H^{s}(ℝ)).toLp ξ -
              (((1 / 2 : ℝ) * (1 - c * (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) *
                𝓕 (evenRealAlgMul hs v v : H^{s}(ℝ)).toLp ξ) +
          ((((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) * (1 - a * (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) *
            𝓕 (v : H^{s}(ℝ)).toLp ξ) +
        (((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) : ℝ) : ℂ) *
          𝓕 (evenRealAlgMul hs η₀ v : H^{s}(ℝ)).toLp ξ := by
  intro η₀
  filter_upwards [coe_wf_add (s - 2) (-(ω) • abcdKbOp b s hb η₀ + abcdKaOp a s ha v)
      (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs η₀ v)),
    coe_wf_add (s - 2) (-(ω) • abcdKbOp b s hb η₀) (abcdKaOp a s ha v),
    coe_wf_smul (s - 2) (-ω) (abcdKbOp b s hb η₀),
    weightedFourierEquiv_abcdKbOp b s hb η₀,
    weightedFourierEquiv_abcdKaOp a s ha v,
    weightedFourierEquiv_abcdEta hc hd hcd hs ω v,
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs η₀ v)]
    with ξ ha1 ha2 hs1 hKb hKa hEta hInc
  rw [ha1, ha2, hs1, hKb, hKa, hEta, hInc, show (s - 2 - s) / 2 = -(2 : ℝ) / 2 by ring]
  ring

private lemma weightedFourierEquiv_abcd_resS {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs : 1 / 2 < s)
    (ω : ℝ) (η₀ v : EvenRealBesselSpace s) :
    𝓕 ((((ω ^ 2) • v - opM hA s (opM hA s v)) -
        (ω • opF hA s (evenRealAlgMul hs v v) + opG0 hA s (evenRealAlgMul hs η₀ v)) :
          EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =ᵐ[volume]
      fun ξ : ℝ ↦
        ((((ω ^ 2 : ℝ) : ℂ) * 𝓕 (v : H^{s}(ℝ)).toLp ξ -
            (M (2 * Real.pi * ξ) : ℂ) *
              ((M (2 * Real.pi * ξ) : ℂ) * 𝓕 (v : H^{s}(ℝ)).toLp ξ)) -
          ((ω : ℂ) * ((F (2 * Real.pi * ξ) : ℂ) * 𝓕 (evenRealAlgMul hs v v : H^{s}(ℝ)).toLp ξ) +
            (G (2 * Real.pi * ξ) : ℂ) * 𝓕 (evenRealAlgMul hs η₀ v : H^{s}(ℝ)).toLp ξ)) := by
  filter_upwards [coe_wf_sub s ((ω ^ 2) • v - opM hA s (opM hA s v))
      (ω • opF hA s (evenRealAlgMul hs v v) + opG0 hA s (evenRealAlgMul hs η₀ v)),
    coe_wf_sub s ((ω ^ 2) • v) (opM hA s (opM hA s v)),
    coe_wf_add s (ω • opF hA s (evenRealAlgMul hs v v))
      (opG0 hA s (evenRealAlgMul hs η₀ v)),
    coe_wf_smul s (ω ^ 2) v,
    coe_wf_smul s ω (opF hA s (evenRealAlgMul hs v v)),
    weightedFourierEquiv_opM hA s (opM hA s v),
    weightedFourierEquiv_opM hA s v,
    weightedFourierEquiv_opF hA s (evenRealAlgMul hs v v),
    weightedFourierEquiv_opG0 hA s (evenRealAlgMul hs η₀ v)]
    with ξ hb1 hb2 hb3 hs2 hs3 hM2 hM1 hF hG0
  rw [hb1, hb2, hb3, hs2, hs3, hM2, hM1, hF, hG0]

private lemma abcd_opG0_eta_v
    {a b c d ξ₁ β sₕ : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < 0 ∨ d = 0)
    (hA : IsAdmissibleSymbolQuadruple
      (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) ξ₁ β sₕ)
    {s : ℝ} (hs : 1 / 2 < s) (hs_sh : sₕ / 2 ≤ s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    let η₀ := abcdEta hc hd hcd hs ω v
    opG0 hA s (evenRealAlgMul hs η₀ v) =
      ω • bilinearGH hA hs hs_sh v v + abcdT hA c hs hc v v v := by
  intro η₀
  have hmul_split : evenRealAlgMul hs η₀ v =
      ω • evenRealAlgMul hs (abcdHOp c d s hc hd hcd v) v -
        (1 / 2 : ℝ) • evenRealAlgMul hs (abcdKcInvOp c s hc (evenRealAlgMul hs v v)) v := by
    dsimp only [η₀, abcdEta]
    rw [map_sub, sub_apply, map_smul, smul_apply, map_smul, smul_apply]
  have hH_eq : opH hA s v =
      evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) (abcdHOp c d s hc hd hcd v) := by
    apply Subtype.ext; apply (weightedFourierEquiv (s - sₕ)).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opH hA s v,
      weightedFourierEquiv_evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s)
        (abcdHOp c d s hc hd hcd v),
      weightedFourierEquiv_abcdHOp c d s hc hd hcd v] with ξ h_1 h_2 h_3
    simp only [weightedFourierEquiv_apply] at h_1 h_2 h_3 ⊢
    rw [h_1, h_2, h_3, show (s - sₕ - s) / 2 = -sₕ / 2 by ring]; push_cast; ring
  have hmul_eq : evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - sₕ))
        (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ)) v (opH hA s v) =
      evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s)
        (evenRealAlgMul hs v (abcdHOp c d s hc hd hcd v)) := by
    rw [hH_eq, evenRealMul_evenRealInclusion_right, evenRealAlgMul_def,
      evenRealInclusion_evenRealMul]
  have hopG_inc : ∀ z : EvenRealBesselSpace s,
      opG hA s (evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) z) =
        opG0 hA s z := by
    intro z
    apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opG hA s
        (evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) z),
      weightedFourierEquiv_evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) z,
      weightedFourierEquiv_opG0 hA s z] with ξ a1 a2 a3
    simp only [weightedFourierEquiv_apply] at a1 a2 a3 ⊢
    rw [a1, a2, a3, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1
    have hpow : (1 + ξ ^ 2) ^ (-(-sₕ) / 2) * (1 + ξ ^ 2) ^ ((s - sₕ - s) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2),
        show -(-sₕ) / 2 + (s - sₕ - s) / 2 = 0 by ring, Real.rpow_zero]
    linear_combination abcdG b c d (2 * Real.pi * ξ) * hpow
  have hB : bilinearGH hA hs hs_sh v v =
      opG0 hA s (evenRealAlgMul hs v (abcdHOp c d s hc hd hcd v)) := by
    rw [bilinearGH_apply, hmul_eq, hopG_inc]
  rw [hB, abcdT_apply, hmul_split, map_sub, map_smul, map_smul,
    evenRealAlgMul_comm hs (abcdHOp c d s hc hd hcd v) v,
    evenRealAlgMul_comm hs (abcdKcInvOp c s hc (evenRealAlgMul hs v v)) v,
    neg_smul, sub_eq_add_neg]

private lemma abcd_travelling_eq1_fourier
    {a b c d ξ₁ β sₕ : ℝ} (h : IsAbcdAdmissible a b c d)
    (hA : IsAdmissibleSymbolQuadruple
      (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) ξ₁ β sₕ)
    {s : ℝ} (hs : 1 / 2 < s) (hs_sh : sₕ / 2 ≤ s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    let η₀ := abcdEta h.c_nonpos h.d_nonneg h.cd_cond hs ω v
    let lhs₁ : EvenRealBesselSpace (s - 2) :=
      -(ω) • abcdKbOp b s h.b_nonneg η₀ + abcdKaOp a s h.a_nonpos v +
        evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs η₀ v)
    let resS : EvenRealBesselSpace s :=
      ((ω ^ 2) • v - opM hA s (opM hA s v)) -
        (ω • opF hA s (evenRealAlgMul hs v v) + ω • bilinearGH hA hs hs_sh v v +
          abcdT hA c hs h.c_nonpos v v v)
    ∀ᵐ ξ ∂volume,
      𝓕 ((lhs₁ : H^{s - 2}(ℝ)).toLp) ξ =
        -((((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) *
            (((1 + b * (2 * Real.pi * ξ) ^ 2) * (1 + d * (2 * Real.pi * ξ) ^ 2)) /
              (1 - c * (2 * Real.pi * ξ) ^ 2)) : ℝ) : ℂ)) *
          𝓕 ((resS : H^{s}(ℝ)).toLp) ξ := by
  intro η₀ lhs₁ resS
  have ha := h.a_nonpos
  have hb := h.b_nonneg
  have hc := h.c_nonpos
  have hd := h.d_nonneg
  have hcd := h.cd_cond
  have hGηv : opG0 hA s (evenRealAlgMul hs η₀ v) =
      ω • bilinearGH hA hs hs_sh v v + abcdT hA c hs hc v v v :=
    abcd_opG0_eta_v hc hd hcd hA hs hs_sh ω v
  have hresS_eq : resS =
      ((ω ^ 2) • v - opM hA s (opM hA s v)) -
        (ω • opF hA s (evenRealAlgMul hs v v) + opG0 hA s (evenRealAlgMul hs η₀ v)) := by
    dsimp only [resS]; rw [add_assoc (ω • opF hA s (evenRealAlgMul hs v v)), hGηv]
  filter_upwards [weightedFourierEquiv_abcd_lhs1 ha hb hc hd hcd hs ω v,
    weightedFourierEquiv_abcd_resS hA hs ω η₀ v] with ξ hL hR
  dsimp only [lhs₁]
  rw [hL, hresS_eq, hR]
  set k : ℝ := 2 * Real.pi * ξ
  have hka_pos : 0 < 1 - a * k ^ 2 := by linarith [one_le_one_sub_c_sq ha k]
  have hkb_ne : 1 + b * k ^ 2 ≠ 0 := by linarith [one_le_one_add_p_sq hb k]
  have hkc_ne : 1 - c * k ^ 2 ≠ 0 := by linarith [one_le_one_sub_c_sq hc k]
  have hkd_ne : 1 + d * k ^ 2 ≠ 0 := by linarith [one_le_one_add_p_sq hd k]
  have hkc_pos : 0 < 1 - c * k ^ 2 := by linarith [one_le_one_sub_c_sq hc k]
  have hkb_pos : 0 < 1 + b * k ^ 2 := by linarith [one_le_one_add_p_sq hb k]
  have hkd_pos : 0 < 1 + d * k ^ 2 := by linarith [one_le_one_add_p_sq hd k]
  have hMsq : abcdM a b c d k * abcdM a b c d k =
      ((1 - a * k ^ 2) * (1 - c * k ^ 2)) / ((1 + b * k ^ 2) * (1 + d * k ^ 2)) := by
    rw [abcdM_def]
    exact Real.mul_self_sqrt (div_nonneg (mul_nonneg hka_pos.le hkc_pos.le)
      (mul_nonneg hkb_pos.le hkd_pos.le))
  have hid1 : ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) *
      (abcdM a b c d k * abcdM a b c d k) = 1 - a * k ^ 2 := by
    rw [hMsq]
    calc ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) *
          (((1 - a * k ^ 2) * (1 - c * k ^ 2)) / ((1 + b * k ^ 2) * (1 + d * k ^ 2)))
        = (((1 + b * k ^ 2) * (1 + d * k ^ 2)) / ((1 + b * k ^ 2) * (1 + d * k ^ 2))) *
            (((1 - c * k ^ 2) / (1 - c * k ^ 2)) * (1 - a * k ^ 2)) := by ring
      _ = 1 * (1 * (1 - a * k ^ 2)) := by
            rw [div_self (mul_ne_zero hkb_ne hkd_ne), div_self hkc_ne]
      _ = 1 - a * k ^ 2 := by ring
  have hid2 : ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) * abcdF d k =
      (1 / 2 : ℝ) * (1 + b * k ^ 2) * (1 - c * k ^ 2)⁻¹ := by
    rw [abcdF_def, one_div, mul_inv_rev, ← one_div (2 : ℝ)]
    calc ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) *
          ((1 + d * k ^ 2)⁻¹ * (1 / 2 : ℝ))
        = ((1 + d * k ^ 2) * (1 + d * k ^ 2)⁻¹) *
            ((1 / 2 : ℝ) * (1 + b * k ^ 2) * (1 - c * k ^ 2)⁻¹) := by ring
      _ = (1 / 2 : ℝ) * (1 + b * k ^ 2) * (1 - c * k ^ 2)⁻¹ := by
            rw [mul_inv_cancel₀ hkd_ne, one_mul]
  have hid3 : ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) * abcdG b c d k = 1 := by
    rw [abcdG_def]
    calc ((1 + b * k ^ 2) * (1 + d * k ^ 2) / (1 - c * k ^ 2)) *
          ((1 - c * k ^ 2) / ((1 + b * k ^ 2) * (1 + d * k ^ 2)))
        = (((1 + b * k ^ 2) * (1 + d * k ^ 2)) / ((1 + b * k ^ 2) * (1 + d * k ^ 2))) *
            ((1 - c * k ^ 2) / (1 - c * k ^ 2)) := by ring
      _ = 1 := by rw [div_self (mul_ne_zero hkb_ne hkd_ne), div_self hkc_ne, mul_one]
  have hid4 : (1 + b * k ^ 2) * abcdH c d k =
      ((1 + b * k ^ 2) * (1 + d * k ^ 2)) / (1 - c * k ^ 2) := by
    rw [abcdH_def]; ring
  exact abcd_pointwise_fourier_id
    (𝓕 (v : H^{s}(ℝ)).toLp ξ)
    (𝓕 (evenRealAlgMul hs v v : H^{s}(ℝ)).toLp ξ)
    (𝓕 (evenRealAlgMul hs η₀ v : H^{s}(ℝ)).toLp ξ) hid1 hid2 hid3 hid4

private lemma abcd_travelling_eq1_iff
    {a b c d ξ₁ β sₕ : ℝ} (h : IsAbcdAdmissible a b c d)
    (hA : IsAdmissibleSymbolQuadruple
      (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) ξ₁ β sₕ)
    {s : ℝ} (hs : 1 / 2 < s) (hs_sh : sₕ / 2 ≤ s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    let η₀ := abcdEta h.c_nonpos h.d_nonneg h.cd_cond hs ω v
    (-(ω) • abcdKbOp b s h.b_nonneg η₀ + abcdKaOp a s h.a_nonpos v +
        evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs η₀ v) = 0) ↔
      ((ω ^ 2) • v - opM hA s (opM hA s v) =
        ω • opF hA s (evenRealAlgMul hs v v) + ω • bilinearGH hA hs hs_sh v v +
          abcdT hA c hs h.c_nonpos v v v) := by
  intro η₀
  set lhs₁ : EvenRealBesselSpace (s - 2) :=
    -(ω) • abcdKbOp b s h.b_nonneg η₀ + abcdKaOp a s h.a_nonpos v +
      evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs η₀ v)
  set resS : EvenRealBesselSpace s :=
    ((ω ^ 2) • v - opM hA s (opM hA s v)) -
      (ω • opF hA s (evenRealAlgMul hs v v) + ω • bilinearGH hA hs hs_sh v v +
        abcdT hA c hs h.c_nonpos v v v)
  have hFourier := abcd_travelling_eq1_fourier h hA hs hs_sh ω v
  have hcoeff_ne : ∀ ξ : ℝ,
      -((((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) *
          (((1 + b * (2 * Real.pi * ξ) ^ 2) * (1 + d * (2 * Real.pi * ξ) ^ 2)) /
            (1 - c * (2 * Real.pi * ξ) ^ 2)) : ℝ) : ℂ)) ≠ 0 := by
    intro ξ
    have h1 : (0 : ℝ) < (1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) := by positivity
    have h2 : (0 : ℝ) < 1 + b * (2 * Real.pi * ξ) ^ 2 := by
      linarith [one_le_one_add_p_sq h.b_nonneg (2 * Real.pi * ξ)]
    have h3 : (0 : ℝ) < 1 + d * (2 * Real.pi * ξ) ^ 2 := by
      linarith [one_le_one_add_p_sq h.d_nonneg (2 * Real.pi * ξ)]
    have h4 : (0 : ℝ) < 1 - c * (2 * Real.pi * ξ) ^ 2 := by
      linarith [one_le_one_sub_c_sq h.c_nonpos (2 * Real.pi * ξ)]
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (mul_pos h1 (div_pos (mul_pos h2 h3) h4)).ne')
  have hlhs_iff : lhs₁ = 0 ↔ resS = 0 := by
    constructor
    · intro hlhs
      apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
      have hl0 : 𝓕 ((lhs₁ : H^{s - 2}(ℝ)).toLp) = (0 : Lp ℂ 2 volume) := by
        rw [← weightedFourierEquiv_apply,
          show (lhs₁ : H^{s - 2}(ℝ)) = 0 from congrArg Subtype.val hlhs, map_zero]
      filter_upwards [hFourier,
        (Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) hl0)).trans
          (Lp.coeFn_zero ℂ 2 volume),
        coe_wf_zero s] with ξ hf h0 hz
      simp only [weightedFourierEquiv_apply] at hz ⊢
      simp only [Pi.zero_apply] at h0
      rw [h0] at hf
      rw [hz]
      exact (mul_eq_zero.mp hf.symm).resolve_left (hcoeff_ne ξ)
    · intro hres
      apply Subtype.ext; apply (weightedFourierEquiv (s - 2)).injective; refine Lp.ext ?_
      have hr0 : 𝓕 ((resS : H^{s}(ℝ)).toLp) = (0 : Lp ℂ 2 volume) := by
        rw [← weightedFourierEquiv_apply,
          show (resS : H^{s}(ℝ)) = 0 from congrArg Subtype.val hres, map_zero]
      filter_upwards [hFourier,
        (Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : ℝ → ℂ)) hr0)).trans
          (Lp.coeFn_zero ℂ 2 volume),
        coe_wf_zero (s - 2)] with ξ hf h0 hz
      simp only [weightedFourierEquiv_apply] at hz ⊢
      simp only [Pi.zero_apply] at h0
      rw [hf, h0, hz]
      exact mul_zero _
  rw [← sub_eq_zero (a := (ω ^ 2) • v - opM hA s (opM hA s v))]
  exact hlhs_iff

/-- Exact equivalence between the coupled `(a, b, c, d)`-Boussinesq travelling-wave system
Eq. (1.2) and Eq. (1.3) with sign-corrected `abcdT`. -/
theorem solvesAbcdTravellingSys_iff_solvesSolitaryEq
    {a b c d ξ₁ β sₕ : ℝ} (h : IsAbcdAdmissible a b c d)
    (hA : IsAdmissibleSymbolQuadruple
      (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) ξ₁ β sₕ)
    {s : ℝ} (hs : 1 / 2 < s) (hs_sh : sₕ / 2 ≤ s) (ω : ℝ)
    (η v : EvenRealBesselSpace s) :
    SolvesAbcdTravellingSys h.a_nonpos h.b_nonneg h.c_nonpos h.d_nonneg hs ω η v ↔
      η = abcdEta h.c_nonpos h.d_nonneg h.cd_cond hs ω v ∧
        SolvesSolitaryEq hA hs hs_sh (abcdT hA c hs h.c_nonpos) ω v := by
  rw [SolvesAbcdTravellingSys,
    abcd_travelling_eq2_iff h.c_nonpos h.d_nonneg h.cd_cond hs ω η v]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨rfl, (solvesSolitaryEq_iff ..).mpr
      ((abcd_travelling_eq1_iff h hA hs hs_sh ω v).mp h1)⟩
  · rintro ⟨rfl, hsol⟩
    exact ⟨(abcd_travelling_eq1_iff h hA hs hs_sh ω v).mpr
      ((solvesSolitaryEq_iff ..).mp hsol), rfl⟩

/-- Existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation of solitary and
coupled travelling waves for the `(a, b, c, d)`-Boussinesq system Eq. (1.2) under conditions
Eqs. (5.1)–(5.4) for any `s ≥ 1`. -/
theorem abcd_travelling_wave_existence {a b c d : ℝ} (h : IsAbcdAdmissible a b c d)
    {s : ℝ} (hs1 : 1 ≤ s) :
    let M := abcdM a b c d
    let γ := (3 / 2 : ℝ) / (a + b + c + d)
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton γ s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        let v := (ε ^ 2) • evenRealDilation s hε (V ε)
        let η := abcdEta h.c_nonpos h.d_nonneg h.cd_cond (by linarith) (waveSpeed M ε) v
        SolvesAbcdTravellingSys h.a_nonpos h.b_nonneg h.c_nonpos h.d_nonneg (by linarith)
          (waveSpeed M ε) η v ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton γ s) r, ∀ η' : EvenRealBesselSpace s,
          SolvesAbcdTravellingSys h.a_nonpos h.b_nonneg h.c_nonpos h.d_nonneg (by linarith)
            (waveSpeed M ε) η' ((ε ^ 2) • evenRealDilation s hε V') →
          V' = V ε ∧ η' = η) ∧
        ‖V ε - kdvSoliton γ s‖ ≤ C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, _hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_abcd h
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hγ_eq : gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) =
      (3 / 2 : ℝ) / (a + b + c + d) :=
    abcd_gamma_eq h.a_nonpos h.b_nonneg h.c_nonpos h.d_nonneg
  have hT := isAdmissibleTrilinearOp_abcdT hA c hs12 h.c_nonpos
    (gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d))
  obtain ⟨C_T, hC_T, hTbd⟩ := exists_uniform_bound_rescaleTrilinear_abcdT hA c hs12 h.c_nonpos
  set σ := kdvSoliton (gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d)) s
  have hT_sol : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (abcdT hA c hs12 h.c_nonpos) hε σ σ σ‖ ≤ C :=
    ⟨C_T * ‖σ‖ ^ 3, by positivity, fun ε hε _ ↦
      (norm_rescaleTrilinear_le _ hε σ σ σ).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hTbd ε hε) (norm_nonneg σ))
          (norm_nonneg σ)) (norm_nonneg σ)).trans_eq (by ring)⟩
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, ?_, hVcont, fun ε hε_mem hε ↦ ?_⟩
  · simpa only [hγ_eq] using hV0
  · obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
    have hsol' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
      (abcdT hA c hs12 h.c_nonpos) (waveSpeed (abcdM a b c d) ε)
      ((ε ^ 2) • evenRealDilation s hε (V ε))).mp hsol
    refine ⟨?_, ?_, ?_⟩
    · exact (solvesAbcdTravellingSys_iff_solvesSolitaryEq h hA hs12 (by linarith)
        (waveSpeed (abcdM a b c d) ε) _ _).mpr ⟨rfl, hsol'⟩
    · intro V' hV' η' hsys'
      rw [hγ_eq] at huniq
      have ⟨hη', hsol''⟩ := (solvesAbcdTravellingSys_iff_solvesSolitaryEq h hA hs12 (by linarith)
        (waveSpeed (abcdM a b c d) ε) η' ((ε ^ 2) • evenRealDilation s hε V')).mp hsys'
      have hsolG'' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
        (abcdT hA c hs12 h.c_nonpos) (waveSpeed (abcdM a b c d) ε)
        ((ε ^ 2) • evenRealDilation s hε V')).mpr hsol''
      have hVeq : V' = V ε := huniq V' hV' hsolG''
      exact ⟨hVeq, hη'.trans (congrArg (fun u ↦ abcdEta h.c_nonpos h.d_nonneg h.cd_cond hs12
        (waveSpeed (abcdM a b c d) ε) ((ε ^ 2) • evenRealDilation s hε u)) hVeq)⟩
    · simpa only [hγ_eq, show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using hrate

/-- Solitary-wave existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation for
Eq. (1.3) with the source-displayed positive-sign cubic term `abcdT_pos` (`draft_03.tex:1688`)
under Eqs. (5.1)–(5.4) for `s ≥ 1`. -/
theorem abcd_solitary_existence_pos {a b c d : ℝ} (h : IsAbcdAdmissible a b c d)
    {s : ℝ} (hs1 : 1 ≤ s) :
    ∃ ξ₁ > 0, ∃ hA : IsAdmissibleSymbolQuadruple
        (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d) ξ₁ 0 0,
      ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
        0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
        V 0 = kdvSoliton (gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d)) s ∧
        ContinuousAt V 0 ∧
        (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
          SolvesSolitaryEq hA (by linarith) (by linarith)
            (abcdT_pos hA c (by linarith) h.c_nonpos) (waveSpeed (abcdM a b c d) ε)
            ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
          (∀ V' ∈ Metric.closedBall
              (kdvSoliton (gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d)) s) r,
            SolvesSolitaryEq hA (by linarith) (by linarith)
              (abcdT_pos hA c (by linarith) h.c_nonpos) (waveSpeed (abcdM a b c d) ε)
              ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
          ‖V ε - kdvSoliton (gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d)) s‖ ≤
            C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_abcd h
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hT := isAdmissibleTrilinearOp_abcdT_pos hA c hs12 h.c_nonpos
    (gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d))
  obtain ⟨C_T, hC_T, hTbd⟩ := exists_uniform_bound_rescaleTrilinear_abcdT_pos hA c hs12 h.c_nonpos
  set σ := kdvSoliton (gamma (abcdM a b c d) (abcdF d) (abcdG b c d) (abcdH c d)) s
  have hT_sol : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (abcdT_pos hA c hs12 h.c_nonpos) hε σ σ σ‖ ≤ C :=
    ⟨C_T * ‖σ‖ ^ 3, by positivity, fun ε hε _ ↦
      (norm_rescaleTrilinear_le _ hε σ σ σ).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hTbd ε hε) (norm_nonneg σ))
          (norm_nonneg σ)) (norm_nonneg σ)).trans_eq (by ring)⟩
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ξ₁, hξ₁, hA, ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, fun ε hε_mem hε ↦ ?_⟩
  obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
  refine ⟨(solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mp hsol,
    fun V' hV' hsol' ↦ huniq V' hV'
      ((solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mpr hsol'),
    ?_⟩
  simpa only [show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using hrate

/-- Non-vacuity witness for `(5.1)`–`(5.4)`: the classical regularized Boussinesq parameters
`(a, b, c, d) = (0, 1, 0, 0)` satisfy `IsAbcdAdmissible`. -/
theorem exists_isAbcdAdmissible : ∃ a b c d : ℝ, IsAbcdAdmissible a b c d :=
  ⟨0, 1, 0, 0, by norm_num [IsAbcdAdmissible]⟩

end AbcdOperatorsAndBridge

end Papers.arxiv_2011_09543

end
