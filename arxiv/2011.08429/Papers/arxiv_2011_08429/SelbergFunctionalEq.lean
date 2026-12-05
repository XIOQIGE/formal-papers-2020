module

/- Source paper attribution (adapted work):
   Creators: Shin-ya Koyama and Nobushige Kurokawa
   Title: Functional equations for Selberg zeta functions with Tate motives
   Source: arXiv:2011.08429 (v1) (https://arxiv.org/abs/2011.08429),
   DOI https://doi.org/10.1016/j.jnt.2021.05.012
   Copyright: Copyright © 2020 Shin-ya Koyama and Nobushige Kurokawa (retained under license)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: As set forth in Section 5 of CC BY 4.0, the licensed material is
   provided as-is without warranties of any kind.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor any affiliated institution endorse this adaptation. -/

public import PaperLib.NumberTheory.SelbergZeta.CompactSurfacePillar
public import PaperLib.NumberTheory.SelbergZeta.Defs

/-!
# Functional Equations of Selberg Zeta Functions (`arXiv:2011.08429v1`)

This module formalizes the Introduction `S_M` factor identities, equation `(1.1)`, and
Theorem `1(1)`–`(2)` of Koyama and Kurokawa, *Functional equations for Selberg zeta functions with
Tate motives* (`arXiv:2011.08429v1`, <https://arxiv.org/abs/2011.08429>), directly on
`PaperLib.NumberTheory.SelbergZeta` (`selbergZeta`, `simpleSelbergZeta`, `surfaceGenus`,
`IsCocompactTorsionFree`, and Selberg's phase-integral functional equation
`selbergZeta_one_sub_eq_exp_phase`) and `PaperLib.Analysis.SpecialFunctions.MultipleSine`
(`Complex.normGammaTwo`, `Complex.normSineTwo`, `Complex.selbergPhaseIntegral`).

## Main declarations

* `Papers.arxiv_2011_08429.selbergGammaFactor`, `Papers.arxiv_2011_08429.selbergGammaFactor_def`:
  the Selberg gamma factor `\Gamma_M(s) = (\Gamma_2(s) \Gamma_2(s + 1))^{2g - 2}`.
* `Papers.arxiv_2011_08429.completedSelbergZeta`,
  `Papers.arxiv_2011_08429.completedSelbergZeta_def`:
  the completed Selberg zeta function `\hat{Z}_M(s) = Z_M(s) \Gamma_M(s)`.
* `Papers.arxiv_2011_08429.selbergSineFactor`, `Papers.arxiv_2011_08429.selbergSineFactor_def`:
  the Selberg sine factor `S_M(s) = \Gamma_M(s) / \Gamma_M(1 - s)`.
* `Papers.arxiv_2011_08429.compl_int_mem_codiscreteWithin`,
  `Papers.arxiv_2011_08429.selbergGammaFactor_ne_zero`,
  `Papers.arxiv_2011_08429.analyticAt_selbergGammaFactor`,
  `Papers.arxiv_2011_08429.meromorphic_selbergGammaFactor`,
  `Papers.arxiv_2011_08429.analyticAt_completedSelbergZeta`,
  `Papers.arxiv_2011_08429.selbergSineFactor_ne_zero`: codiscreteness of `ℂ \ ℤ` and nonvanishing,
  analyticity away from `ℤ`, and global meromorphy of `\Gamma_M`, `\hat{Z}_M`, and `S_M`.
* `Papers.arxiv_2011_08429.exp_selbergPhaseIntegral_eq_normSineTwo`,
  `Papers.arxiv_2011_08429.exp_selbergPhaseIntegral_eq_selbergGammaFactor_div`,
  `Papers.arxiv_2011_08429.selbergSineFactor_eq_normSineTwo_pow`: equation `(1.1)` and the
  double-sine / gamma-ratio factorizations.
* `Papers.arxiv_2011_08429.selbergSineFactor_div_add_one`,
  `Papers.arxiv_2011_08429.selbergSineFactor_add_one_div`,
  `Papers.arxiv_2011_08429.selbergGammaFactor_div_mul_neg`,
  `Papers.arxiv_2011_08429.normSineTwo_three_halves_eq_inv_normSineTwo_half`,
  `Papers.arxiv_2011_08429.selbergSineFactor_half`: shift-ratio trigonometric identities, symmetry
  at `s = 1 / 2`, and `S_2(3 / 2) = S_2(1 / 2)⁻¹`.
* `Papers.arxiv_2011_08429.completedSelbergZeta_one_sub`,
  `Papers.arxiv_2011_08429.completedSelbergZeta_one_sub_codiscrete`,
  `Papers.arxiv_2011_08429.selbergZeta_one_sub_eq_mul_selbergGammaFactor_div`,
  `Papers.arxiv_2011_08429.selbergZeta_one_sub_eq_mul_selbergSineFactor`: symmetric functional
  equation `\hat{Z}_M(1 - s) = \hat{Z}_M(s)` (for `s ∉ ℤ` and globally along
  `Filter.codiscreteWithin Set.univ`) and `Z_M(1 - s) = Z_M(s) S_M(s)` for all `s ∉ ℤ`.
* `Papers.arxiv_2011_08429.simpleSelbergZeta_neg`,
  `Papers.arxiv_2011_08429.simpleSelbergZeta_neg_codiscrete`,
  `Papers.arxiv_2011_08429.simpleSelbergZeta_neg_mul`,
  `Papers.arxiv_2011_08429.simpleSelbergZeta_neg_mul_real`: functional equation
  `\zeta_M(-s) = \zeta_M(s)⁻¹ (2 \sin(\pi s))^{4 - 4g}` (for `s ∉ ℤ` and globally along
  `Filter.codiscreteWithin Set.univ`).
* `Papers.arxiv_2011_08429.selbergSineFactor_shift_erratum_counterexample`,
  `Papers.arxiv_2011_08429.selbergSineFactor_erratum_counterexample`: concrete genus-`2`
  counterexamples witnessing the `s + D` shift discrepancy and the exponent-sign discrepancy in the
  Introduction's `S_M(s)` and `S_{M(f)}(s)` formulas.

## Source correspondence

`arXiv:2011.08429v1` (`main.tex`):

* Introduction, `\Gamma_M`, `\hat{Z}_M`, `S_M`, and `S_{M(f)}` for `f(x) = x⁻¹ - 1` (ll. 89–101,
  204–223): `selbergGammaFactor`, `completedSelbergZeta`, `selbergSineFactor`,
  `selbergSineFactor_eq_normSineTwo_pow`, `selbergSineFactor_shift_erratum_counterexample`,
  `selbergSineFactor_add_one_div`, `selbergSineFactor_div_add_one`,
  `selbergSineFactor_erratum_counterexample`.
* Section 1, Theorem 1(1), equation `(1.1)`, and value at `s = 1 / 2` (ll. 254–267, 276–325):
  `compl_int_mem_codiscreteWithin`, `exp_selbergPhaseIntegral_eq_normSineTwo`,
  `exp_selbergPhaseIntegral_eq_selbergGammaFactor_div`,
  `normSineTwo_three_halves_eq_inv_normSineTwo_half`, `selbergSineFactor_half`,
  `completedSelbergZeta_one_sub`, `completedSelbergZeta_one_sub_codiscrete`,
  `selbergZeta_one_sub_eq_mul_selbergGammaFactor_div`,
  `selbergZeta_one_sub_eq_mul_selbergSineFactor`.
* Section 1, Theorem 1(2) (ll. 268–272, 327–365): `selbergGammaFactor_div_mul_neg`,
  `simpleSelbergZeta_neg`, `simpleSelbergZeta_neg_codiscrete`,
  `simpleSelbergZeta_neg_mul`, `simpleSelbergZeta_neg_mul_real`.

## Formalization Notes

* In `arXiv:2011.08429v1` (`main.tex`, Introduction, l. 205), the preprint prints
  `(S_2(s) S_2(s + D))^{2 - 2g}` for `S_M(s)` (where the shift is `1`, not the general motive
  degree `D`); `selbergSineFactor_eq_normSineTwo_pow` uses the exact shift `s + 1`, and
  `selbergSineFactor_shift_erratum_counterexample` witnesses the discrepancy on a genus-`2`
  compact hyperbolic surface at `D = -1`, `s = 1 / 2`.
* In `arXiv:2011.08429v1` (`main.tex`, Introduction, l. 222), the preprint prints
  `S_{M(f)}(s) = S_M(s + 1) / S_M(s) = (S_2(s + 2) / S_2(s))^{2 - 2g} = (2 \sin(\pi s))^{4 - 4g}`
  for `f(x) = x⁻¹ - 1`, whereas `S_M(s + 1) / S_M(s)` equals `(2 \sin(\pi s))^{4g - 4}` and its
  reciprocal `S_M(s) / S_M(s + 1) = S_M(s) S_M(-s)` (used in Section 1, ll. 340–342) equals
  `(2 \sin(\pi s))^{4 - 4g}`. This discrepancy is documented by `selbergSineFactor_add_one_div`,
  `selbergSineFactor_div_add_one`, and `selbergSineFactor_erratum_counterexample`.
-/

public section

open Filter Set Topology TauCeti.Fuchsian PaperLib.NumberTheory.SelbergZeta
open scoped MatrixGroups

namespace Papers.arxiv_2011_08429

private lemma isConnected_compl_int : IsConnected {z : ℂ | ∀ k : ℤ, z ≠ (k : ℂ)} := by
  have hcompl : {z : ℂ | ∀ k : ℤ, z ≠ (k : ℂ)} = (Set.range ((↑) : ℤ → ℂ))ᶜ := by
    ext z
    simp [Set.mem_range, eq_comm]
  rw [hcompl]
  exact (Set.countable_range _).isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])

private lemma not_int_add_one {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    ∀ k : ℤ, s + 1 ≠ (k : ℂ) := fun k hk ↦
  hs (k - 1) (by push_cast; linear_combination hk)

private lemma not_int_one_sub {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    ∀ k : ℤ, 1 - s ≠ (k : ℂ) := fun k hk ↦
  hs (1 - k) (by push_cast; linear_combination -hk)

private lemma not_int_neg {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    ∀ k : ℤ, -s ≠ (k : ℂ) := fun k hk ↦
  hs (-k) (by push_cast; linear_combination -hk)

private lemma not_int_two_sub {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    ∀ k : ℤ, 2 - s ≠ (k : ℂ) := fun k hk ↦
  hs (2 - k) (by push_cast; linear_combination -hk)

private lemma not_int_ne_neg_nat {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) (n : ℕ) :
    s ≠ -(n : ℂ) := fun h ↦ hs (-n) (by push_cast; exact h)

private lemma not_int_of_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∀ k : ℤ, s ≠ (k : ℂ) := fun k hk ↦ by
  have hre := congrArg Complex.re hk
  simp only [Complex.intCast_re] at hre
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

private lemma two_mul_sin_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    2 * Complex.sin (Real.pi * s) ≠ 0 := by
  refine mul_ne_zero two_ne_zero fun h0 ↦ ?_
  rw [Complex.sin_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hs k (mul_left_cancel₀ hpi (by linear_combination -hk.symm))

private lemma normSineTwo_ne_zero_of_not_int {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    Complex.normSineTwo s ≠ 0 :=
  Complex.normSineTwo_ne_zero fun k ↦ Or.inl (hs k)

section FactorsAndRegularity

/-- The complement `{s : ℂ | ∀ k : ℤ, s ≠ (k : ℂ)}` of the integers in `ℂ` is codiscrete on `ℂ`
(`∈ Filter.codiscreteWithin Set.univ`). -/
theorem compl_int_mem_codiscreteWithin :
    {s : ℂ | ∀ k : ℤ, s ≠ (k : ℂ)} ∈ Filter.codiscreteWithin Set.univ := by
  rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
  intro z _
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, ?_⟩
  refine ((Set.finite_Icc ⌊z.re⌋ (⌊z.re⌋ + 1)).image ((↑) : ℤ → ℂ)).subset ?_
  rintro s ⟨hsb, -, hnot⟩
  simp only [Set.mem_ofPred_eq, not_forall, not_ne_iff] at hnot
  obtain ⟨k, rfl⟩ := hnot
  have hdist : |(k : ℝ) - z.re| < 1 := by
    have hre : ((k : ℂ) - z).re = (k : ℝ) - z.re := by simp
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans_lt (by simpa [Complex.dist_eq] using hsb)
  rw [abs_lt] at hdist
  have hfl_le : (⌊z.re⌋ : ℝ) ≤ z.re := Int.floor_le z.re
  have hlt_fl : z.re < (⌊z.re⌋ : ℝ) + 1 := Int.lt_floor_add_one z.re
  have hk_lo : ⌊z.re⌋ - 1 < k := by
    exact_mod_cast (show ((⌊z.re⌋ - 1 : ℤ) : ℝ) < (k : ℝ) by push_cast; linarith)
  have hk_hi : k < ⌊z.re⌋ + 2 := by
    exact_mod_cast (show (k : ℝ) < ((⌊z.re⌋ + 2 : ℤ) : ℝ) by push_cast; linarith)
  exact ⟨k, ⟨by omega, by omega⟩, rfl⟩

/-- The Selberg gamma factor
`\Gamma_M(s) = (\Gamma_2(s) \Gamma_2(s + 1))^{2g - 2}` attached to a cocompact Fuchsian
surface group `Γ ≤ PSL(2, ℝ)` of genus `g = surfaceGenus Γ`. -/
@[expose] noncomputable def selbergGammaFactor (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℂ :=
  (Complex.normGammaTwo s * Complex.normGammaTwo (s + 1)) ^ (2 * (surfaceGenus Γ : ℤ) - 2)

/-- Definitional unfolding of `Papers.arxiv_2011_08429.selbergGammaFactor`. -/
theorem selbergGammaFactor_def (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergGammaFactor Γ s =
      (Complex.normGammaTwo s * Complex.normGammaTwo (s + 1)) ^ (2 * (surfaceGenus Γ : ℤ) - 2) :=
  rfl

/-- The completed Selberg zeta function `\hat{Z}_M(s) = Z_M(s) \Gamma_M(s)`. -/
@[expose] noncomputable def completedSelbergZeta (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℂ :=
  selbergZeta Γ s * selbergGammaFactor Γ s

/-- Definitional unfolding of `Papers.arxiv_2011_08429.completedSelbergZeta`. -/
theorem completedSelbergZeta_def (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    completedSelbergZeta Γ s = selbergZeta Γ s * selbergGammaFactor Γ s := rfl

/-- The Selberg sine factor `S_M(s) = \Gamma_M(s) / \Gamma_M(1 - s)`. -/
@[expose] noncomputable def selbergSineFactor (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) : ℂ :=
  selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s)

/-- Definitional unfolding of `Papers.arxiv_2011_08429.selbergSineFactor`. -/
theorem selbergSineFactor_def (Γ : Subgroup PSL(2, ℝ)) (s : ℂ) :
    selbergSineFactor Γ s = selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s) := rfl

/-- Nonvanishing of `selbergGammaFactor Γ s` for every `s ∉ ℤ`. -/
theorem selbergGammaFactor_ne_zero {Γ : Subgroup PSL(2, ℝ)} {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) : selbergGammaFactor Γ s ≠ 0 := by
  rw [selbergGammaFactor_def]
  exact zpow_ne_zero _ (mul_ne_zero
    (Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat hs))
    (Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat (not_int_add_one hs))))

/-- Analyticity of `selbergGammaFactor Γ` away from `ℤ`. -/
theorem analyticAt_selbergGammaFactor {Γ : Subgroup PSL(2, ℝ)} {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) : AnalyticAt ℂ (selbergGammaFactor Γ) s := by
  have heq : selbergGammaFactor Γ =
      fun z : ℂ ↦ (Complex.normGammaTwo z * Complex.normGammaTwo (z + 1)) ^
        (2 * (surfaceGenus Γ : ℤ) - 2) :=
    funext (selbergGammaFactor_def Γ)
  rw [heq]
  have h0 : AnalyticAt ℂ Complex.normGammaTwo s :=
    Complex.analyticAt_normGammaTwo (not_int_ne_neg_nat hs)
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ Complex.normGammaTwo (z + 1)) s := by
    have hadd : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) s := analyticAt_id.add analyticAt_const
    exact (Complex.analyticAt_normGammaTwo (not_int_ne_neg_nat (not_int_add_one hs))).comp
      (f := fun z : ℂ ↦ z + 1) hadd
  have hprod : AnalyticAt ℂ (fun z : ℂ ↦ Complex.normGammaTwo z * Complex.normGammaTwo (z + 1))
      s :=
    h0.mul h1
  have hne : Complex.normGammaTwo s * Complex.normGammaTwo (s + 1) ≠ 0 :=
    mul_ne_zero (Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat hs))
      (Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat (not_int_add_one hs)))
  exact hprod.zpow hne

/-- Global meromorphy of `selbergGammaFactor Γ` on `ℂ`. -/
theorem meromorphic_selbergGammaFactor (Γ : Subgroup PSL(2, ℝ)) :
    Meromorphic (selbergGammaFactor Γ) := by
  intro s
  have heq : selbergGammaFactor Γ =
      fun z : ℂ ↦ (Complex.normGammaTwo z * Complex.normGammaTwo (z + 1)) ^
        (2 * (surfaceGenus Γ : ℤ) - 2) :=
    funext (selbergGammaFactor_def Γ)
  rw [heq]
  have h0 : MeromorphicAt Complex.normGammaTwo s := Complex.meromorphic_normGammaTwo s
  have h1 : MeromorphicAt (fun z : ℂ ↦ Complex.normGammaTwo (z + 1)) s := by
    have hadd : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) s := analyticAt_id.add analyticAt_const
    exact MeromorphicAt.comp_analyticAt (f := Complex.normGammaTwo) (g := fun z : ℂ ↦ z + 1)
      (Complex.meromorphic_normGammaTwo (s + 1)) hadd
  exact (h0.mul h1).zpow _

/-- Analyticity of the completed Selberg zeta function `completedSelbergZeta Γ` away from `ℤ`. -/
theorem analyticAt_completedSelbergZeta (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    AnalyticAt ℂ (completedSelbergZeta Γ) s := by
  have heq : completedSelbergZeta Γ = fun z : ℂ ↦ selbergZeta Γ z * selbergGammaFactor Γ z :=
    funext (completedSelbergZeta_def Γ)
  rw [heq]
  exact ((differentiable_selbergZeta Γ).analyticAt s).mul (analyticAt_selbergGammaFactor hs)

/-- Nonvanishing of `selbergSineFactor Γ s` for every `s ∉ ℤ`. -/
theorem selbergSineFactor_ne_zero {Γ : Subgroup PSL(2, ℝ)} {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) : selbergSineFactor Γ s ≠ 0 := by
  rw [selbergSineFactor_def]
  exact div_ne_zero (selbergGammaFactor_ne_zero hs)
    (selbergGammaFactor_ne_zero (not_int_one_sub hs))

end FactorsAndRegularity

section PhaseAndSineIdentities

/-- Double-sine factorization of Selberg's phase exponential on the open critical strip
`0 < Re(s) < 1`:
`exp((4 - 4g) * selbergPhaseIntegral s) = (S_2(s) * S_2(s + 1)) ^ (2 - 2g)`. -/
theorem exp_selbergPhaseIntegral_eq_normSineTwo (Γ : Subgroup PSL(2, ℝ))
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    Complex.exp ((4 - 4 * (surfaceGenus Γ : ℂ)) * Complex.selbergPhaseIntegral s) =
      (Complex.normSineTwo s * Complex.normSineTwo (s + 1)) ^
        (2 - 2 * (surfaceGenus Γ : ℤ)) := by
  have hexp : (4 - 4 * (surfaceGenus Γ : ℂ)) =
      (-2 * ((2 * (surfaceGenus Γ : ℤ) - 2 : ℤ) : ℂ)) := by
    push_cast
    ring
  have hpow : -(2 * (surfaceGenus Γ : ℤ) - 2) = 2 - 2 * (surfaceGenus Γ : ℤ) := by ring
  rw [hexp, Complex.exp_mul_selbergPhaseIntegral_eq_normSineTwo (2 * (surfaceGenus Γ : ℤ) - 2) h0
    h1, hpow]

/-- Factorization of Selberg's phase exponential as `\Gamma_M(s) / \Gamma_M(1 - s)` on
`0 < Re(s) < 1`. -/
theorem exp_selbergPhaseIntegral_eq_selbergGammaFactor_div (Γ : Subgroup PSL(2, ℝ))
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    Complex.exp ((4 - 4 * (surfaceGenus Γ : ℂ)) * Complex.selbergPhaseIntegral s) =
      selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s) := by
  have hexp : (4 - 4 * (surfaceGenus Γ : ℂ)) =
      (-2 * ((2 * (surfaceGenus Γ : ℤ) - 2 : ℤ) : ℂ)) := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_selbergPhaseIntegral_eq_normGammaTwo_ratio
    (2 * (surfaceGenus Γ : ℤ) - 2) h0 h1, selbergGammaFactor_def, selbergGammaFactor_def,
    show (1 - s : ℂ) + 1 = 2 - s by ring]

/-- Double-sine factorization of `selbergSineFactor`:
`S_M(s) = (S_2(s) * S_2(s + 1)) ^ (2 - 2g)` for every `s ∉ ℤ`. -/
theorem selbergSineFactor_eq_normSineTwo_pow (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergSineFactor Γ s =
      (Complex.normSineTwo s * Complex.normSineTwo (s + 1)) ^
        (2 - 2 * (surfaceGenus Γ : ℤ)) := by
  have hGs : Complex.normGammaTwo s ≠ 0 :=
    Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat hs)
  have hGs1 : Complex.normGammaTwo (s + 1) ≠ 0 :=
    Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat (not_int_add_one hs))
  have hG1s : Complex.normGammaTwo (1 - s) ≠ 0 :=
    Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat (not_int_one_sub hs))
  have hG2s : Complex.normGammaTwo (2 - s) ≠ 0 :=
    Complex.normGammaTwo_ne_zero (not_int_ne_neg_nat (not_int_two_sub hs))
  rw [selbergSineFactor_def, selbergGammaFactor_def, selbergGammaFactor_def,
    Complex.normSineTwo_def, Complex.normSineTwo_def,
    show 2 - (s + 1) = 1 - s by ring,
    show (1 - s) + 1 = 2 - s by ring,
    show (2 - 2 * (surfaceGenus Γ : ℤ)) = -(2 * (surfaceGenus Γ : ℤ) - 2) by ring,
    zpow_neg, ← inv_zpow, ← div_zpow]
  congr 1
  field_simp [hGs, hGs1, hG1s, hG2s]

/-- Shift-ratio identity for `S_M`:
`S_M(s) / S_M(s + 1) = (2 * \sin(\pi s)) ^ (4 - 4g)` for every `s ∉ ℤ`. -/
theorem selbergSineFactor_div_add_one (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergSineFactor Γ s / selbergSineFactor Γ (s + 1) =
      (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  have hs1 : ∀ k : ℤ, s + 1 ≠ (k : ℂ) := not_int_add_one hs
  have hS0 : Complex.normSineTwo s ≠ 0 := normSineTwo_ne_zero_of_not_int hs
  have hS1 : Complex.normSineTwo (s + 1) ≠ 0 := normSineTwo_ne_zero_of_not_int hs1
  have hS2 : Complex.normSineTwo (s + 2) ≠ 0 := by
    refine normSineTwo_ne_zero_of_not_int fun k hk ↦ ?_
    exact hs (k - 2) (by push_cast; linear_combination hk)
  rw [selbergSineFactor_eq_normSineTwo_pow Γ hs,
    selbergSineFactor_eq_normSineTwo_pow Γ hs1,
    show (s + 1 : ℂ) + 1 = s + 2 by ring, ← div_zpow]
  have hratio : Complex.normSineTwo s * Complex.normSineTwo (s + 1) /
      (Complex.normSineTwo (s + 1) * Complex.normSineTwo (s + 2)) =
      -((2 * Complex.sin (Real.pi * s)) ^ (2 : ℤ)) := by
    have hdiv := Complex.normSineTwo_add_two_div hs
    have hinv : Complex.normSineTwo s / Complex.normSineTwo (s + 2) =
        -((2 * Complex.sin (Real.pi * s)) ^ 2) := by
      rw [← inv_div, hdiv, inv_neg, inv_inv]
    calc Complex.normSineTwo s * Complex.normSineTwo (s + 1) /
          (Complex.normSineTwo (s + 1) * Complex.normSineTwo (s + 2))
        = Complex.normSineTwo s / Complex.normSineTwo (s + 2) := by field_simp [hS1, hS2]
      _ = -((2 * Complex.sin (Real.pi * s)) ^ (2 : ℤ)) := by
          rw [hinv, zpow_two, sq]
  have heven : Even (2 - 2 * (surfaceGenus Γ : ℤ)) :=
    ⟨1 - (surfaceGenus Γ : ℤ), by ring⟩
  rw [hratio, heven.neg_zpow, ← zpow_mul]
  congr 1
  ring

/-- Reciprocal shift-ratio identity for `S_M`:
`S_M(s + 1) / S_M(s) = (2 * \sin(\pi s)) ^ (4g - 4)` for every `s ∉ ℤ`. -/
theorem selbergSineFactor_add_one_div (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergSineFactor Γ (s + 1) / selbergSineFactor Γ s =
      (2 * Complex.sin (Real.pi * s)) ^ (4 * (surfaceGenus Γ : ℤ) - 4) := by
  have hdiv := selbergSineFactor_div_add_one Γ hs
  rw [← inv_div, hdiv, ← zpow_neg]
  congr 1
  ring

/-- Product identity for `S_M(s)` and `S_M(-s)`:
`(\Gamma_M(s) / \Gamma_M(1 - s)) * (\Gamma_M(-s) / \Gamma_M(s + 1)) = (2 * \sin(\pi s)) ^ (4 - 4g)`
for every `s ∉ ℤ`. -/
theorem selbergGammaFactor_div_mul_neg (Γ : Subgroup PSL(2, ℝ)) {s : ℂ}
    (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    (selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s)) *
        (selbergGammaFactor Γ (-s) / selbergGammaFactor Γ (s + 1)) =
      (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  have h0 : selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s) = selbergSineFactor Γ s := rfl
  have h1 : selbergGammaFactor Γ (-s) / selbergGammaFactor Γ (s + 1) =
      (selbergSineFactor Γ (s + 1))⁻¹ := by
    rw [selbergSineFactor_def, show 1 - (s + 1) = -s by ring, inv_div]
  rw [h0, h1, ← div_eq_mul_inv, selbergSineFactor_div_add_one Γ hs]

/-- Reflection value `S_2(3 / 2) = S_2(1 / 2)⁻¹` of the normalized double sine function. -/
theorem normSineTwo_three_halves_eq_inv_normSineTwo_half :
    Complex.normSineTwo (3 / 2) = (Complex.normSineTwo (1 / 2))⁻¹ :=
  eq_inv_of_mul_eq_one_left Complex.normSineTwo_three_halves_mul_half

/-- Value of the Selberg sine factor at the symmetry center `s = 1 / 2`: `S_M(1 / 2) = 1`. -/
theorem selbergSineFactor_half (Γ : Subgroup PSL(2, ℝ)) :
    selbergSineFactor Γ (1 / 2) = 1 := by
  rw [selbergSineFactor_def, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, div_self]
  refine selbergGammaFactor_ne_zero fun k hk ↦ ?_
  have hre := congrArg Complex.re hk
  have hre' : (1 / 2 : ℝ) = (k : ℝ) := by simpa using hre
  have h2 : (2 : ℤ) * k = 1 := by
    have : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

end PhaseAndSineIdentities

section FunctionalEquations

/-- Symmetric functional equation for `completedSelbergZeta` away from `ℤ`: for every cocompact
torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)` and every `s ∉ ℤ`, `\hat{Z}_M(1 - s) = \hat{Z}_M(s)`. -/
theorem completedSelbergZeta_one_sub (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    completedSelbergZeta Γ (1 - s) = completedSelbergZeta Γ s := by
  let U : Set ℂ := {z : ℂ | ∀ k : ℤ, z ≠ (k : ℂ)}
  have hf_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ completedSelbergZeta Γ (1 - z)) U := by
    intro z hz
    have hcomp : (fun w : ℂ ↦ completedSelbergZeta Γ (1 - w)) =
        completedSelbergZeta Γ ∘ (fun w : ℂ ↦ 1 - w) := rfl
    rw [hcomp]
    exact (analyticAt_completedSelbergZeta Γ (not_int_one_sub hz)).comp
      (analyticAt_const.sub analyticAt_id)
  have hg_an : AnalyticOnNhd ℂ (completedSelbergZeta Γ) U :=
    fun z hz ↦ analyticAt_completedSelbergZeta Γ hz
  have hhalf_mem : (1 / 2 : ℂ) ∈ U := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    have hre' : (1 / 2 : ℝ) = (k : ℝ) := by simpa using hre
    have h2 : (2 : ℤ) * k = 1 := by
      have : (2 : ℝ) * (k : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega
  have hstrip_open : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hhalf_strip : (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    change 0 < ((1 / 2 : ℂ)).re ∧ ((1 / 2 : ℂ)).re < 1
    norm_num
  have hev : (fun z : ℂ ↦ completedSelbergZeta Γ (1 - z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      completedSelbergZeta Γ := by
    filter_upwards [hstrip_open.mem_nhds hhalf_strip] with z hz
    have hz_not_int := not_int_of_strip hz.1 hz.2
    have h1z_not_int := not_int_one_sub hz_not_int
    have hG1z : selbergGammaFactor Γ (1 - z) ≠ 0 := selbergGammaFactor_ne_zero h1z_not_int
    rw [completedSelbergZeta_def, completedSelbergZeta_def,
      selbergZeta_one_sub_eq_exp_phase Γ hz.1 hz.2,
      exp_selbergPhaseIntegral_eq_selbergGammaFactor_div Γ hz.1 hz.2,
      mul_assoc, div_mul_cancel₀ _ hG1z]
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an
    isConnected_compl_int.isPreconnected hhalf_mem hev hs

/-- Global meromorphic form of the symmetric functional equation for `completedSelbergZeta`:
for every cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`,
`\hat{Z}_M(1 - s) = \hat{Z}_M(s)` along `Filter.codiscreteWithin Set.univ`. -/
theorem completedSelbergZeta_one_sub_codiscrete (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    (fun s : ℂ ↦ completedSelbergZeta Γ (1 - s)) =ᶠ[Filter.codiscreteWithin Set.univ]
      completedSelbergZeta Γ :=
  Filter.eventually_of_mem compl_int_mem_codiscreteWithin fun _ hs ↦
    completedSelbergZeta_one_sub Γ hs

/-- Functional equation of `selbergZeta` in gamma-ratio form for all `s ∉ ℤ`:
`Z_M(1 - s) = Z_M(s) * (\Gamma_M(s) / \Gamma_M(1 - s))`. -/
theorem selbergZeta_one_sub_eq_mul_selbergGammaFactor_div (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergZeta Γ (1 - s) =
      selbergZeta Γ s * (selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s)) := by
  have h1s : selbergGammaFactor Γ (1 - s) ≠ 0 :=
    selbergGammaFactor_ne_zero (not_int_one_sub hs)
  have hcomp := completedSelbergZeta_one_sub Γ hs
  rw [completedSelbergZeta_def, completedSelbergZeta_def] at hcomp
  calc selbergZeta Γ (1 - s)
      = (selbergZeta Γ (1 - s) * selbergGammaFactor Γ (1 - s)) / selbergGammaFactor Γ (1 - s) := by
          rw [mul_div_cancel_right₀ _ h1s]
    _ = (selbergZeta Γ s * selbergGammaFactor Γ s) / selbergGammaFactor Γ (1 - s) := by
          rw [hcomp]
    _ = selbergZeta Γ s * (selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s)) := by
          rw [mul_div_assoc]

/-- Functional equation of `selbergZeta` in sine-factor form for all `s ∉ ℤ`:
`Z_M(1 - s) = Z_M(s) * S_M(s)`. -/
theorem selbergZeta_one_sub_eq_mul_selbergSineFactor (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    selbergZeta Γ (1 - s) = selbergZeta Γ s * selbergSineFactor Γ s :=
  selbergZeta_one_sub_eq_mul_selbergGammaFactor_div Γ hs

/-- Functional equation for `simpleSelbergZeta` away from `ℤ`: for every cocompact torsion-free
Fuchsian group `Γ ≤ PSL(2, ℝ)` and every `s ∉ ℤ`,
`\zeta_M(-s) = \zeta_M(s)⁻¹ * (2 * \sin(\pi s)) ^ (4 - 4g)`. -/
theorem simpleSelbergZeta_neg (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    simpleSelbergZeta Γ (-s) =
      (simpleSelbergZeta Γ s)⁻¹ *
        (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  have hs_neg : ∀ k : ℤ, -s ≠ (k : ℂ) := not_int_neg hs
  have h1 : selbergZeta Γ (1 - s) =
      selbergZeta Γ s * (selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s)) :=
    selbergZeta_one_sub_eq_mul_selbergGammaFactor_div Γ hs
  have h2 : selbergZeta Γ (s + 1) =
      selbergZeta Γ (-s) * (selbergGammaFactor Γ (-s) / selbergGammaFactor Γ (s + 1)) := by
    simpa only [sub_neg_eq_add, add_comm (1 : ℂ) s] using
      selbergZeta_one_sub_eq_mul_selbergGammaFactor_div Γ hs_neg
  have hsin_pow := selbergGammaFactor_div_mul_neg Γ hs
  have hG2 : selbergGammaFactor Γ (-s) / selbergGammaFactor Γ (s + 1) ≠ 0 :=
    div_ne_zero (selbergGammaFactor_ne_zero hs_neg)
      (selbergGammaFactor_ne_zero (not_int_add_one hs))
  rw [simpleSelbergZeta_def, simpleSelbergZeta_def, show -s + 1 = 1 - s by ring, inv_div]
  by_cases hZs : selbergZeta Γ s = 0
  · have hZ1s : selbergZeta Γ (1 - s) = 0 := by rw [h1, hZs, zero_mul]
    rw [hZs, hZ1s, zero_div, zero_div, zero_mul]
  · by_cases hZs1 : selbergZeta Γ (s + 1) = 0
    · have hZneg : selbergZeta Γ (-s) = 0 := by
        rw [h2] at hZs1
        exact (mul_eq_zero.mp hZs1).resolve_right hG2
      rw [hZs1, hZneg, div_zero, div_zero, zero_mul]
    · have hZneg : selbergZeta Γ (-s) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        exact hZs1 h2
      have hG1s : selbergGammaFactor Γ (1 - s) ≠ 0 :=
        selbergGammaFactor_ne_zero (not_int_one_sub hs)
      have hGneg : selbergGammaFactor Γ (-s) ≠ 0 := selbergGammaFactor_ne_zero hs_neg
      have hGs1 : selbergGammaFactor Γ (s + 1) ≠ 0 :=
        selbergGammaFactor_ne_zero (not_int_add_one hs)
      calc selbergZeta Γ (1 - s) / selbergZeta Γ (-s)
          = (selbergZeta Γ s * (selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s))) /
              selbergZeta Γ (-s) := by rw [h1]
        _ = (selbergZeta Γ s / selbergZeta Γ (s + 1)) *
              ((selbergGammaFactor Γ s / selbergGammaFactor Γ (1 - s)) *
                (selbergGammaFactor Γ (-s) / selbergGammaFactor Γ (s + 1))) := by
              rw [h2]
              field_simp [hZs1, hZneg, hG1s, hGneg, hGs1]
        _ = (selbergZeta Γ s / selbergZeta Γ (s + 1)) *
              (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
              rw [hsin_pow]

/-- Global meromorphic form of the functional equation for `simpleSelbergZeta`:
for every cocompact torsion-free Fuchsian group `Γ ≤ PSL(2, ℝ)`,
`\zeta_M(-s) = \zeta_M(s)⁻¹ * (2 * \sin(\pi s)) ^ (4 - 4g)` along
`Filter.codiscreteWithin Set.univ`. -/
theorem simpleSelbergZeta_neg_codiscrete (Γ : Subgroup PSL(2, ℝ))
    [IsCocompactTorsionFree Γ] :
    (fun s : ℂ ↦ simpleSelbergZeta Γ (-s)) =ᶠ[Filter.codiscreteWithin Set.univ]
      fun s : ℂ ↦ (simpleSelbergZeta Γ s)⁻¹ *
        (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) :=
  Filter.eventually_of_mem compl_int_mem_codiscreteWithin fun _ hs ↦
    simpleSelbergZeta_neg Γ hs

/-- Multiplicative functional equation for `simpleSelbergZeta` when `Z_M(s) ≠ 0` and
`Z_M(s + 1) ≠ 0`: `\zeta_M(-s) * \zeta_M(s) = (2 * \sin(\pi s)) ^ (4 - 4g)`. -/
theorem simpleSelbergZeta_neg_mul (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) (hs0 : selbergZeta Γ s ≠ 0)
    (hs1 : selbergZeta Γ (s + 1) ≠ 0) :
    simpleSelbergZeta Γ (-s) * simpleSelbergZeta Γ s =
      (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  have hne : simpleSelbergZeta Γ s ≠ 0 := by
    rw [simpleSelbergZeta_def]
    exact div_ne_zero hs1 hs0
  rw [simpleSelbergZeta_neg Γ hs, mul_comm, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Multiplicative functional equation for `simpleSelbergZeta` on the open half-plane `Re(s) > 1`:
`\zeta_M(-s) * \zeta_M(s) = (2 * \sin(\pi s)) ^ (4 - 4g)` whenever `s ∉ ℤ` and `1 < Re(s)`. -/
theorem simpleSelbergZeta_neg_mul_real (Γ : Subgroup PSL(2, ℝ)) [IsCocompactTorsionFree Γ]
    {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) (hre : 1 < s.re) :
    simpleSelbergZeta Γ (-s) * simpleSelbergZeta Γ s =
      (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  have hre1 : 1 < (s + 1).re := by simp; linarith
  exact simpleSelbergZeta_neg_mul Γ hs
    (selbergZeta_ne_zero_of_one_lt_re Γ hre)
    (selbergZeta_ne_zero_of_one_lt_re Γ hre1)

/-- On the genus-`2` surface group `Γ = hyperbolicSurfaceGroup (g := 2) le_rfl` at `D = -1` and
`s = 1 / 2`, `S_M(1 / 2) = 1`, whereas `(S_2(1 / 2) * S_2(1 / 2 + D)) ^ (2 - 2g) = 1 / 16`, so
`(S_2(s) * S_2(s + D)) ^ (2 - 2g)` disagrees with `S_M(s)`. -/
theorem selbergSineFactor_shift_erratum_counterexample :
    let Γ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
    let D : ℤ := -1
    let s : ℂ := 1 / 2
    selbergSineFactor Γ s = 1 ∧
      (Complex.normSineTwo s * Complex.normSineTwo (s + (D : ℂ))) ^
          (2 - 2 * (surfaceGenus Γ : ℤ)) = (1 / 16 : ℂ) ∧
      selbergSineFactor Γ s ≠
        (Complex.normSineTwo s * Complex.normSineTwo (s + (D : ℂ))) ^
          (2 - 2 * (surfaceGenus Γ : ℤ)) := by
  intro Γ D s
  have h1 : selbergSineFactor Γ s = 1 := selbergSineFactor_half Γ
  have hg : surfaceGenus Γ = 2 := surfaceGenus_hyperbolicSurfaceGroup (g := 2) le_rfl
  have hneg_half : ∀ k : ℤ, (-1 / 2 : ℂ) ≠ (k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    have hre' : (-1 / 2 : ℝ) = (k : ℝ) := by simpa using hre
    have h2 : (2 : ℤ) * k = -1 := by
      have : (2 : ℝ) * (k : ℝ) = -1 := by linarith
      exact_mod_cast this
    omega
  have hsin : 2 * Complex.sin ((Real.pi : ℂ) * (-1 / 2)) = (-2 : ℂ) := by
    have harg : (Real.pi : ℂ) * (-1 / 2) = -((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.sin_neg, ← Complex.ofReal_sin, Real.sin_pi_div_two]
    norm_num
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hshift : s + (D : ℂ) = (-1 / 2 : ℂ) := by
    simp only [s, D, Int.cast_neg, Int.cast_one]
    norm_num
  have hprod : Complex.normSineTwo s * Complex.normSineTwo (s + (D : ℂ)) = (-4 : ℂ) := by
    rw [hshift, Complex.normSineTwo_eq_shift_mul hneg_half,
      show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, hsin, show s = (1 / 2 : ℂ) from rfl,
      Complex.normSineTwo_half]
    calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (-2 : ℂ))
        = (Real.sqrt 2 : ℂ) ^ 2 * (-2 : ℂ) := by ring
      _ = 2 * (-2 : ℂ) := by rw [hsq]
      _ = (-4 : ℂ) := by norm_num
  have hrhs : (Complex.normSineTwo s * Complex.normSineTwo (s + (D : ℂ))) ^
      (2 - 2 * (surfaceGenus Γ : ℤ)) = (1 / 16 : ℂ) := by
    rw [hprod, hg]
    norm_num
  refine ⟨h1, hrhs, ?_⟩
  rw [h1, hrhs]
  norm_num

/-- On the genus-`2` surface group `Γ = hyperbolicSurfaceGroup (g := 2) le_rfl` at `s = 1 / 4`,
`S_M(1 / 4 + 1) / S_M(1 / 4) = 4`, whereas `(2 * \sin(\pi / 4)) ^ (4 - 4g) = 1 / 4`, separating
the exponents `4g - 4` and `4 - 4g`. -/
theorem selbergSineFactor_erratum_counterexample :
    let Γ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
    let s : ℂ := 1 / 4
    selbergSineFactor Γ (s + 1) / selbergSineFactor Γ s = (4 : ℂ) ∧
      (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) = (1 / 4 : ℂ) ∧
      selbergSineFactor Γ (s + 1) / selbergSineFactor Γ s ≠
        (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) := by
  intro Γ s
  have hg : surfaceGenus Γ = 2 := surfaceGenus_hyperbolicSurfaceGroup (g := 2) le_rfl
  have hs : ∀ k : ℤ, s ≠ (k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    have hre' : (1 / 4 : ℝ) = (k : ℝ) := by simpa [s] using hre
    have h4 : (4 : ℤ) * k = 1 := by
      have : (4 : ℝ) * (k : ℝ) = 1 := by linarith
      exact_mod_cast this
    omega
  have hsin : 2 * Complex.sin (Real.pi * s) = (Real.sqrt 2 : ℂ) := by
    have harg : (Real.pi : ℂ) * s = ((Real.pi / 4 : ℝ) : ℂ) := by
      simp [s]
      ring
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_four]
    push_cast
    ring
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h4 : (Real.sqrt 2 : ℂ) ^ (4 : ℤ) = 4 := by
    calc (Real.sqrt 2 : ℂ) ^ (4 : ℤ)
        = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by
            rw [show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      _ = (2 : ℂ) ^ 2 := by rw [hsq]
      _ = 4 := by norm_num
  have hneg4 : (Real.sqrt 2 : ℂ) ^ (-4 : ℤ) = 1 / 4 := by
    rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, zpow_neg, h4, one_div]
  have hadd : selbergSineFactor Γ (s + 1) / selbergSineFactor Γ s = (4 : ℂ) := by
    rw [selbergSineFactor_add_one_div Γ hs, hg, hsin]
    norm_num
    exact h4
  have hrhs : (2 * Complex.sin (Real.pi * s)) ^ (4 - 4 * (surfaceGenus Γ : ℤ)) = (1 / 4 : ℂ) := by
    rw [hg, hsin]
    norm_num
    exact hneg4
  refine ⟨hadd, hrhs, ?_⟩
  rw [hadd, hrhs]
  norm_num

end FunctionalEquations

end Papers.arxiv_2011_08429
