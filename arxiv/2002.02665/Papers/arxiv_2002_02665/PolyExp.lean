module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   polyexponential functions and degenerate Bell polynomials", arXiv:2002.02665,
   https://arxiv.org/abs/2002.02665, DOI: https://doi.org/10.1016/j.jmaa.2020.124017. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2002_02665.Defs
public import PaperLib.Analysis.Contour.HankelGamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Polyexponential Functions, Gamma/Ein Integrals, and Hankel Representations

Formalizes Section 2 (`main.tex` lines 135–320, eqs. (15)–(34),
Theorem 1, Lemma 2, and Theorems 3–5) of Kim and Kim (`arXiv:2002.02665`), proving all results
under standard Lean axioms.

## Main declarations

- `degGamma`, `degGamma_zero_left`: degenerate gamma function $\Gamma_\lambda(s)$ (eq. (16)) and
  its $\lambda = 0$ reduction to `Complex.Gamma`.
- `incompleteDegGamma`, `incompleteDegGamma_eq_mul_degPolyExp`, `tendsto_incompleteDegGamma_atTop`,
  `hasDerivAt_mul_degPolyExp_neg`: incomplete degenerate gamma function (eq. (17)), Theorem 1,
  its $x \to \infty$ limit, and eq. (18).
- `degEin`, `hasSum_degEin`, `degPolyExp_one_two_eq_degEin`, `degEin_eq_degPolyExp_one_two`,
  `degPolyExp_one_two_eq`: degenerate exponential integral $\mathrm{Ein}_\lambda(x)$ (eqs.
  (19)–(23)) and Lemma 2.
- `eulerOp`, `eulerOp_mul_degPolyExp_succ`, `degPolyExp_succ_eq_integral`,
  `degPolyExp_one_succ_eq_integral`, `iterate_eulerOp_mul_degPolyExp`,
  `hasSum_degPolyExp_mul_pow`: Euler operator recurrences and Theorem 3 (eqs. (24)–(25)).
- `iteratedDeriv_degPolyExp_sub`, `hasSum_degPolyExp_sub`, `hasSum_degPolyExp_sub_nat`:
  $z$-derivatives and Theorem 4 Taylor expansion (eqs. (26)–(29)).
- `degPolyExp_eq_hankelBranchIntegral`, `exists_pos_degPolyExp_eq_hankelBranchIntegral`,
  `degPolyExp_nat_eq_hankelBranchIntegral`: Theorem 5 Hankel contour representations (eqs.
  (30)–(34)).

## Source correspondence

- `main.tex` (`arXiv:2002.02665`):
  - Eq. (15) & line 146: `mul_degPolyExp_one_one`, `degPolyExp_one_one`,
    `tendsto_degPolyExp_one_one_zero`, `tendsto_degPolyExp_one_one_zero_of_ne_zero`.
  - Eq. (16): `degGamma`, `degGamma_zero_left`.
  - Eq. (17), line 157, Theorem 1 & Eq. (18): `incompleteDegGamma`,
    `incompleteDegGamma_eq_mul_degPolyExp`, `tendsto_incompleteDegGamma_atTop`,
    `hasDerivAt_mul_degPolyExp_neg`.
  - Eqs. (19)–(23), line 209 & Lemma 2: `degEin`, `hasSum_degEin`, `degPolyExp_one_two_eq_degEin`,
    `degEin_eq_degPolyExp_one_two`, `degPolyExp_one_two_eq`.
  - Lines 213–225 (repaired) & Theorem 3 (Eqs. (24)–(25)): `eulerOp`,
    `eulerOp_mul_degPolyExp_succ`, `degPolyExp_one_succ_eq_integral`,
    `degPolyExp_succ_eq_integral`, `iterate_eulerOp_mul_degPolyExp`, `hasSum_degPolyExp_mul_pow`.
  - Eqs. (26)–(29) & Theorem 4: `iteratedDeriv_degPolyExp_sub`, `hasSum_degPolyExp_sub`,
    `hasSum_degPolyExp_sub_nat`.
  - Eqs. (30)–(34) & Theorem 5: `degPolyExp_eq_hankelBranchIntegral`,
    `exists_pos_degPolyExp_eq_hankelBranchIntegral`, `degPolyExp_nat_eq_hankelBranchIntegral`.

## Formalization Notes

- Convergence restrictions `lam = 0 ∨ ‖lam * x‖ < 1` (or `lam = 1 / m`), pole guards `1 + lam ≠ 0`,
  $x \neq 0$ for `1 / x` divisions, `lam ≤ 0` and `lam < 0 → δ.re < (-lam)⁻¹` for line 157,
  `‖z‖ < ‖δ‖` for Theorem 4, `‖lam * x‖ * Real.exp κ < 1` for Theorem 5, and the line 225
  integrand repair (`t` instead of `x`) are documented in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Complex Interval

namespace Papers.arxiv_2002_02665

/-! ### Helper lemmas on series convergence, integration, and domain guards -/

private lemma fac_ne_zero (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h ↦ by simp [h] at hz

private lemma conv_of_norm_le {lam x w : ℂ} (hle : ‖w‖ ≤ ‖x‖)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    (lam = 0 ∨ ‖lam * w‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹ :=
  hx.elim (fun h ↦ .inl (h.imp_right fun hlt ↦
    (by rw [norm_mul, norm_mul]; gcongr : ‖lam * w‖ ≤ ‖lam * x‖).trans_lt hlt)) .inr

private lemma hasSum_cDegExp_one_of_conv {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam 1 k * x ^ k / (k.factorial : ℂ))
      (cDegExp lam 1 x) :=
  hx.elim hasSum_cDegExp fun ⟨_, hm, h⟩ ↦ h ▸ hasSum_cDegExp_one_of_inv_nat hm x

private lemma hasSum_cDegExp_one_sub_one {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam 1 (k + 1) * x ^ (k + 1) /
        ((k + 1).factorial : ℂ)) (cDegExp lam 1 x - 1) := by
  simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (hasSum_cDegExp_one_of_conv hx)

private lemma summable_norm_degExpTerm {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    Summable (fun n : ℕ ↦ ‖degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)‖) := by
  rcases hx with hx0 | ⟨m, hm, rfl⟩
  · simpa using summable_pow_mul_norm_degExpTerm hx0 0
  · refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn; simp [degenerateDescFactorial_inv_nat_one_eq_zero hm hn]

private lemma exists_radius_conv {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    ∃ R : ℝ, 0 < R ∧ ‖x‖ < R ∧ ∀ w : ℂ, ‖w‖ < R →
      (lam = 0 ∨ ‖lam * w‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹ := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · exact ⟨‖x‖ + 1, by positivity, by linarith, fun _ _ ↦ .inl (.inl rfl)⟩
  rcases hx with (h0 | hlt) | ⟨m, hm, rfl⟩
  · exact (hlam h0).elim
  · have hp : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    exact ⟨1 / ‖lam‖, one_div_pos.mpr hp, (lt_div_iff₀ hp).mpr (by rwa [mul_comm, ← norm_mul]),
      fun w hw ↦ .inl (.inr <| by rw [norm_mul]; exact
        (mul_lt_mul_of_pos_left hw hp).trans_eq (mul_one_div_cancel hp.ne'))⟩
  · exact ⟨‖x‖ + 1, by positivity, by linarith, fun _ _ ↦ .inr ⟨m, hm, rfl⟩⟩

private lemma norm_le_natCast_add {δ : ℂ} (hδ : 0 ≤ δ.re) (n : ℕ) : ‖δ‖ ≤ ‖(n : ℂ) + δ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, zero_add]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma add_sub_mem_slitPlane {δ z : ℂ} (hδ : 0 < δ.re) (hz : ‖z‖ < ‖δ‖) (n : ℕ) :
    (n : ℂ) + δ - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.sub_im,
    Complex.add_im, Complex.natCast_im, zero_add] at hnot
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
    (show z.im = δ.im by linarith [hnot.2])] at hz
  nlinarith [hδ, (show δ.re ≤ z.re by linarith [hnot.1, Nat.cast_nonneg (α := ℝ) n])]

private lemma forall_add_sub_ne_zero {δ z : ℂ} (hδ : 0 < δ.re) (hz : ‖z‖ < ‖δ‖) (n : ℕ) :
    (n : ℂ) + (δ - z) ≠ 0 := by
  rw [← add_sub_assoc]; exact Complex.slitPlane_ne_zero (add_sub_mem_slitPlane hδ hz n)

private lemma integral_tsum_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : Set ℝ} {F : ℕ → ℝ → E} {g : ℝ → ℝ} {u : ℕ → ℝ}
    (hg : IntegrableOn g s) (hu : Summable u)
    (hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict s))
    (hF_bd : ∀ n : ℕ, (fun r ↦ ‖F n r‖) ≤ᵐ[volume.restrict s] fun r ↦ u n * g r) :
    (∫ r in s, ∑' n : ℕ, F n r) = (∑' n : ℕ, ∫ r in s, F n r) ∧
      Summable (fun n : ℕ ↦ ∫ r in s, F n r) :=
  have hF_sum : Summable fun n ↦ ∫ r in s, ‖F n r‖ := .of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ (integral_mono_ae
      (hF_int n).norm (hg.const_mul _) (hF_bd n)).trans_eq (integral_const_mul _ _))
    (hu.mul_right _)
  ⟨(MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm,
    .of_norm_bounded hF_sum fun _ ↦ norm_integral_le_integral_norm _⟩

private lemma integral_mul_cDegExp_eq_tsum {lam M : ℂ} {s : Set ℝ} {g w : ℝ → ℂ}
    (hs : MeasurableSet s) (hg : IntegrableOn g s)
    (hconv : (lam = 0 ∨ ‖lam * M‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)
    (hw_cont : ContinuousOn w s) (hw_bd : ∀ r ∈ s, ‖w r‖ ≤ ‖M‖) :
    (∫ r in s, g r * cDegExp lam 1 (w r)) = (∑' n : ℕ, (degenerateDescFactorial lam 1 n /
      (n.factorial : ℂ)) * ∫ r in s, g r * w r ^ n) ∧ Summable (fun n : ℕ ↦
      (degenerateDescFactorial lam 1 n / (n.factorial : ℂ)) * ∫ r in s, g r * w r ^ n) := by
  let c : ℕ → ℂ := fun n ↦ degenerateDescFactorial lam 1 n / (n.factorial : ℂ)
  have hF_bd (n : ℕ) : (fun r ↦ ‖c n * (g r * w r ^ n)‖) ≤ᵐ[volume.restrict s]
      fun r ↦ ‖c n * M ^ n‖ * ‖g r‖ := (ae_restrict_mem hs).mono fun r hr ↦ by
    dsimp only; have := pow_le_pow_left₀ (norm_nonneg (w r)) (hw_bd r hr) n
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, mul_comm ‖g r‖, ← mul_assoc]; gcongr
  have h := integral_tsum_of_norm_le hg.norm ((summable_norm_degExpTerm hconv).congr fun n ↦ by
      simp only [c, div_mul_eq_mul_div]) (fun n ↦ (hg.norm.const_mul _).mono'
    ((hg.aestronglyMeasurable.mul ((hw_cont.pow n).aestronglyMeasurable hs)).const_mul (c n))
    (hF_bd n)) hF_bd
  simp_rw [integral_const_mul] at h
  refine ⟨(setIntegral_congr_fun hs fun r hr ↦ ?_).trans h.1, h.2⟩
  rw [← (hasSum_cDegExp_one_of_conv (conv_of_norm_le (hw_bd r hr) hconv)).tsum_eq,
    ← tsum_mul_left]
  exact tsum_congr fun n ↦ by simp only [Pi.mul_apply, Pi.pow_apply, c]; ring

/-! ### 1. Degenerate gamma and exponential integral -/

section DegGammaAndEin

/-- Degenerate gamma function $\Gamma_\lambda(s)$ (eq. (16)). -/
noncomputable def degGamma (lam s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cDegExp lam (-1) (t : ℂ)

theorem degGamma_def (lam s : ℂ) : degGamma lam s =
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cDegExp lam (-1) (t : ℂ) := by
  unfold degGamma; rfl

/-- At $\lambda = 0$ and $\mathrm{Re}(s) > 0$, `degGamma 0 s` reduces to `Complex.Gamma s`. -/
theorem degGamma_zero_left {s : ℂ} (hs : 0 < s.re) : degGamma 0 s = Complex.Gamma s := by
  simpa [degGamma_def, cDegExp_zero_left, neg_one_mul, Complex.one_cpow] using
    LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex hs
      (by norm_num : (0 : ℝ) < (1 : ℂ).re)

/-- Incomplete degenerate gamma function $d_\lambda(\delta, x)$ (eq. (17)). -/
noncomputable def incompleteDegGamma (lam δ : ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (δ - 1) * cDegExp lam 1 (-t : ℂ)

theorem incompleteDegGamma_def (lam δ : ℂ) (x : ℝ) : incompleteDegGamma lam δ x =
    ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (δ - 1) * cDegExp lam 1 (-t : ℂ) := by
  unfold incompleteDegGamma; rfl

@[simp] theorem incompleteDegGamma_zero_right (lam δ : ℂ) : incompleteDegGamma lam δ 0 = 0 := by
  simp [incompleteDegGamma_def]

/-- Degenerate exponential integral $\mathrm{Ein}_\lambda(x)$ (eq. (21)). -/
noncomputable def degEin (lam x : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (1 - cDegExp lam 1 (-((u : ℂ) * x))) / (u : ℂ)

theorem degEin_def (lam x : ℂ) : degEin lam x =
    ∫ u in (0 : ℝ)..1, (1 - cDegExp lam 1 (-((u : ℂ) * x))) / (u : ℂ) := by unfold degEin; rfl

@[simp] theorem degEin_zero_right (lam : ℂ) : degEin lam 0 = 0 := by simp [degEin_def]

/-- Interval integral change-of-variables expression for `degEin` on real $x \in \mathbb{R}$. -/
theorem degEin_eq_intervalIntegral (lam : ℂ) (x : ℝ) :
    degEin lam (x : ℂ) = ∫ t in (0 : ℝ)..x, (1 - cDegExp lam 1 (-t : ℂ)) / (t : ℂ) := by
  by_cases hx0 : x = 0; · subst hx0; simp
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  rw [degEin_def, intervalIntegral.integral_congr (g := fun u : ℝ ↦ (x : ℂ) *
      ((1 - cDegExp lam 1 (-(u * x : ℝ) : ℂ)) / ((u * x : ℝ) : ℂ))) fun u _ ↦ by
    rcases eq_or_ne u 0 with rfl | hu0 <;>
      [simp; (push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu0, hxC])],
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right
      (fun t : ℝ ↦ (1 - cDegExp lam 1 (-t : ℂ)) / (t : ℂ)) hx0, zero_mul, one_mul,
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hxC, one_mul]

end DegGammaAndEin

/-! ### 2. Eq. (15) part 2 and classical $\lambda \to 0$ limit -/

section Eq15

/-- Cleared-denominator form of eq. (15):
$x (1 + \lambda) e_\lambda(x, 1 \mid 1) = e_\lambda(x) - 1 + \lambda x e_\lambda(x)$. -/
theorem mul_degPolyExp_one_one {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    x * (1 + lam) * degPolyExp lam x 1 1 = cDegExp lam 1 x - 1 + lam * x * cDegExp lam 1 x := by
  have hsub := ((hasSum_degPolyExp forall_add_ne_zero_one hx (s := 1)).mul_left
    (x * (1 + lam))).sub ((hasSum_cDegExp_one_of_conv hx).mul_left (lam * x))
  linear_combination hsub.unique ((hasSum_cDegExp_one_sub_one hx).congr_fun fun n ↦ by
    rw [Complex.cpow_one, degenerateDescFactorial_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [(by exact_mod_cast Nat.succ_ne_zero n : ((n : ℂ) + 1) ≠ 0), fac_ne_zero n]; ring)

/-- Eq. (15), part 2:
$e_\lambda(x, 1 \mid 1) = \frac{1}{x(1+\lambda)}(e_\lambda(x) - 1) +
\frac{\lambda}{1+\lambda} e_\lambda(x)$ for $x \neq 0$, $1 + \lambda \neq 0$. -/
theorem degPolyExp_one_one {lam x : ℂ} (hx0 : x ≠ 0) (hlam1 : 1 + lam ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    degPolyExp lam x 1 1 =
      1 / (x * (1 + lam)) * (cDegExp lam 1 x - 1) + lam / (1 + lam) * cDegExp lam 1 x := by
  have h := mul_degPolyExp_one_one hx; field_simp [hx0, hlam1] at h ⊢; linear_combination h

/-- Classical limit (`main.tex:146`): $\lim_{\lambda \to 0} e_\lambda(x, 1 \mid 1) = e(x, 1 \mid 1)$
for all $x \in \mathbb{C}$. -/
theorem tendsto_degPolyExp_one_one_zero (x : ℂ) :
    Tendsto (fun lam : ℂ ↦ degPolyExp lam x 1 1) (𝓝 0) (𝓝 (polyExp x 1 1)) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [degPolyExp_zero_arg _ forall_add_ne_zero_one, ← degPolyExp_zero_left 0 1 1]
  have hval : 1 / (x * (1 + (0 : ℂ))) * (Complex.exp (1 * x) - 1) + (0 : ℂ) / (1 + 0) *
      Complex.exp (1 * x) = polyExp x 1 1 := by
    have := mul_polyExp_one_one x; field_simp [hx0]; linear_combination -this
  refine (hval ▸ ((tendsto_const_nhds.div ((tendsto_const_nhds.add tendsto_id).const_mul x)
    (by simp [hx0])).mul ((tendsto_cDegExp_zero 1 x).sub tendsto_const_nhds)).add
    ((tendsto_id.div (tendsto_const_nhds.add tendsto_id) (by norm_num)).mul
      (tendsto_cDegExp_zero 1 x))).congr' ?_
  filter_upwards [(tendsto_norm.comp (tendsto_id.mul_const x)).eventually_lt tendsto_const_nhds
    (by simp : ‖(0 : ℂ) * x‖ < 1), (tendsto_const_nhds.add tendsto_id).eventually_ne
    (by norm_num : (1 : ℂ) + 0 ≠ 0)] with lam ha hb
  exact (degPolyExp_one_one hx0 hb (.inl (.inr ha))).symm

/-- Classical limit (`main.tex:146`) for $x \neq 0$:
$\lim_{\lambda \to 0} e_\lambda(x, 1 \mid 1) = \frac{e^x - 1}{x}$. -/
theorem tendsto_degPolyExp_one_one_zero_of_ne_zero {x : ℂ} (hx0 : x ≠ 0) :
    Tendsto (fun lam : ℂ ↦ degPolyExp lam x 1 1) (𝓝 0) (𝓝 ((Complex.exp x - 1) / x)) :=
  (by have := mul_polyExp_one_one x; field_simp [hx0]; linear_combination this :
    polyExp x 1 1 = (Complex.exp x - 1) / x) ▸ tendsto_degPolyExp_one_one_zero x

end Eq15

/-! ### 3. Theorem 1, $x \to \infty$ limit, and eq. (18) -/

section Theorem1

/-- Theorem 1 (eq. (17)): $x^\delta e_\lambda(-x, \delta \mid 1) = d_\lambda(\delta, x)$
for $\mathrm{Re}(\delta) > 0$, $x \ge 0$ in the convergence/truncation domain. -/
theorem incompleteDegGamma_eq_mul_degPolyExp {lam : ℂ} {x : ℝ} (hx : 0 ≤ x) {δ : ℂ}
    (hδ : 0 < δ.re)
    (hconv : (lam = 0 ∨ ‖lam * (x : ℂ)‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    (x : ℂ) ^ δ * degPolyExp lam (-x : ℂ) δ 1 = incompleteDegGamma lam δ x := by
  by_cases hx0 : x = 0; · subst hx0; simp [Complex.zero_cpow (ne_zero_of_re_pos hδ)]
  have hint (n : ℕ) : (∫ t in Set.Ioc 0 x, (t : ℂ) ^ (δ - 1) * (-t : ℂ) ^ n) =
      (x : ℂ) ^ δ * ((-x : ℂ) ^ n / ((n : ℂ) + δ)) := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_congr_ae (g := fun t : ℝ ↦
        (-1 : ℂ) ^ n * (t : ℂ) ^ ((n : ℂ) + δ - 1)) (ae_of_all _ fun t ht ↦ by
        rw [uIoc_of_le hx] at ht
        rw [← neg_one_mul (t : ℂ), mul_pow, ← Complex.cpow_natCast (t : ℂ) n, mul_left_comm,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'),
          show δ - 1 + (n : ℂ) = (n : ℂ) + δ - 1 by ring]),
      intervalIntegral.integral_const_mul, integral_cpow (.inl (by
        simp; linarith [Nat.cast_nonneg (α := ℝ) n])), sub_add_cancel, Complex.ofReal_zero,
      Complex.zero_cpow (forall_add_ne_zero_of_re_pos hδ n), sub_zero, ← neg_one_mul (x : ℂ),
      mul_pow, ← Complex.cpow_natCast (x : ℂ) n, add_comm (n : ℂ) δ,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0)]; ring
  have hpe := ((hasSum_degPolyExp (forall_add_ne_zero_of_re_pos hδ)
    (conv_of_norm_le (norm_neg (x : ℂ)).le hconv) (s := 1)).mul_left ((x : ℂ) ^ δ)).congr_fun
    (g := fun n ↦ (degenerateDescFactorial lam 1 n / (n.factorial : ℂ)) *
      ∫ t in Set.Ioc 0 x, (t : ℂ) ^ (δ - 1) * (-t : ℂ) ^ n) fun n ↦ by
    rw [hint n, Complex.cpow_one]; field_simp [fac_ne_zero n, forall_add_ne_zero_of_re_pos hδ n]
  rw [incompleteDegGamma_def, intervalIntegral.integral_of_le hx, (integral_mul_cDegExp_eq_tsum
    (g := fun t : ℝ ↦ (t : ℂ) ^ (δ - 1)) (w := fun t : ℝ ↦ (-t : ℂ)) (M := (x : ℂ))
    measurableSet_Ioc ((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := x)
      (by simp [hδ] : -1 < (δ - 1).re)).1) hconv (by fun_prop) fun t ht ↦ by
      simpa [Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hx] using ht.2).1, hpe.tsum_eq]

/-- Limit (`main.tex:157`): $\lim_{x \to \infty} d_\lambda(\delta, x) = \Gamma_{-\lambda}(\delta)$
for $\lambda \le 0$, $\mathrm{Re}(\delta) > 0$, and (when $\lambda < 0$)
$\mathrm{Re}(\delta) < (-\lambda)^{-1}$. -/
theorem tendsto_incompleteDegGamma_atTop {lam : ℝ} (hlam : lam ≤ 0) {δ : ℂ} (hδ : 0 < δ.re)
    (hupper : lam < 0 → δ.re < (-lam)⁻¹) :
    Tendsto (fun x : ℝ ↦ incompleteDegGamma (lam : ℂ) δ x) atTop (𝓝 (degGamma (-lam : ℂ) δ)) := by
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (δ - 1) * cDegExp (-lam : ℂ) (-1) (t : ℂ)
  have heq (x : ℝ) : incompleteDegGamma (lam : ℂ) δ x = ∫ t in (0 : ℝ)..x, g t :=
    incompleteDegGamma_def _ _ _ ▸ intervalIntegral.integral_congr fun t _ ↦ by
      rcases eq_or_ne lam 0 with rfl | h0; · simp [g]
      simp [g, cDegExp_of_ne_zero (Complex.ofReal_ne_zero.mpr h0),
        cDegExp_of_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h0)), neg_div_neg_eq]
  have hc_cpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (δ - 1)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun _ ↦ Complex.ofReal_mem_slitPlane.mpr
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_lt
    · have hmeas0 : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := ((hc_cpow.mul
        (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ))).continuousOn).congr
          fun _ _ ↦ by simp [g]).aestronglyMeasurable measurableSet_Ioi
      exact (by simpa [mul_comm] using Real.GammaIntegral_convergent hδ : IntegrableOn
        (fun t : ℝ ↦ t ^ (δ.re - 1) * Real.exp (-t)) (Set.Ioi 0)).mono' hmeas0
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
          simp [g, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp])
    · set μ : ℝ := -lam; have hμ : 0 < μ := neg_pos.mpr hlam_lt
      let r : ℝ → ℝ := fun t ↦ (1 + μ * t) ^ (-μ⁻¹)
      have hg_eq : Set.EqOn g (fun t : ℝ ↦ (t : ℂ) ^ (δ - 1) * (r t : ℂ)) (Set.Ioi 0) :=
        fun t (ht : 0 < t) ↦ by
          dsimp only [g, r]; rw [show (-lam : ℂ) = (μ : ℂ) by simp [μ],
            show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, cDegExp_ofReal (by
              simpa using (by positivity : 0 < 1 + μ * t)),
            Real.degenerateExp_of_ne_zero hμ.ne', neg_div, one_div]
      have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := ((hc_cpow.mul
        (Complex.continuous_ofReal.continuousOn.comp ((by fun_prop : Continuous fun t : ℝ ↦
          1 + μ * t).continuousOn.rpow_const fun t (ht : 0 < t) ↦ .inl (by positivity))
          fun _ _ ↦ Set.mem_univ _)).congr hg_eq).aestronglyMeasurable measurableSet_Ioi
      have hnorm {t : ℝ} (ht : 0 < t) : ‖g t‖ = t ^ (δ.re - 1) * r t := by
        simp [hg_eq ht, Complex.norm_cpow_eq_rpow_re_of_pos ht,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + μ * t) _), r]
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
      refine IntegrableOn.union ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : (-1 : ℝ) < δ.re - 1)).1.mono' (hmeas.mono_set Ioc_subset_Ioi_self)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_))
        (((integrableOn_Ioi_rpow_of_lt (by linarith [hupper hlam_lt] : δ.re - 1 - μ⁻¹ < -1)
          zero_lt_one).const_mul (μ ^ (-μ⁻¹))).mono' (hmeas.mono_set
            (Set.Ioi_subset_Ioi zero_le_one))
          ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦ ?_))
      · rw [hnorm ht.1]; exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [ht.1, hμ])
            (neg_nonpos.mpr (by positivity)))
      · have ht0 : 0 < t := zero_lt_one.trans ht; rw [hnorm ht0]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hμ ht0)
          (by linarith) (neg_nonpos.mpr (by positivity))) (Real.rpow_nonneg ht0.le _)).trans_eq
          (by rw [Real.mul_rpow hμ.le ht0.le, sub_eq_add_neg (δ.re - 1), Real.rpow_add ht0]; ring)
  simp_rw [heq]; rw [degGamma_def]
  exact intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id

/-- Eq. (18): $\frac{d}{dx}[x^\delta e_\lambda(-x, \delta \mid 1)] = x^{\delta - 1} e_\lambda(-x)$
for $x > 0$ and $\mathrm{Re}(\delta) > 0$. -/
theorem hasDerivAt_mul_degPolyExp_neg {lam : ℂ} {x : ℝ} (hx : 0 < x) {δ : ℂ} (hδ : 0 < δ.re)
    (hconv : (lam = 0 ∨ ‖lam * (x : ℂ)‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ δ * degPolyExp lam (-t : ℂ) δ 1)
      ((x : ℂ) ^ (δ - 1) * cDegExp lam 1 (-x : ℂ)) x := by
  obtain ⟨R, _, hxR, hconvR⟩ := exists_radius_conv hconv
  set b : ℝ := (x + R) / 2 with hb
  have hxb : x < b := by
    linarith [hb, (by simpa [Complex.norm_real, Real.norm_of_nonneg hx.le] using hxR : x < R)]
  have hb0 : 0 ≤ b := by linarith [hb]
  have hb_conv : ∀ t ∈ Set.Icc 0 b, (lam = 0 ∨ ‖lam * (t : ℂ)‖ < 1) ∨
      ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹ := fun t ht ↦
    hconvR (t : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; linarith [hb, ht.2])
  have hc_Icc : ContinuousOn (fun t : ℝ ↦ cDegExp lam 1 (-t : ℂ)) (Set.Icc 0 b) := by
    rcases eq_or_ne lam 0 with rfl | hlam
    · exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (1 * -(t : ℂ))
        ).continuousOn.congr fun _ _ ↦ by simp
    rcases hb_conv b ⟨hb0, le_rfl⟩ with (h0 | hlt) | ⟨m, _, rfl⟩
    · exact (hlam h0).elim
    · refine ((by fun_prop : Continuous fun t : ℝ ↦ 1 + lam * (-t : ℂ)).continuousOn.cpow_const
        fun t ht ↦ one_add_mul_mem_slitPlane_of_norm_lt_one ?_).congr
        fun _ _ ↦ cDegExp_of_ne_zero hlam 1 _
      rw [mul_neg, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)).trans_lt
        (by simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0] using hlt)
    · exact (by fun_prop : Continuous fun t : ℝ ↦ (1 + (m : ℂ)⁻¹ * (-t : ℂ)) ^ m
        ).continuousOn.congr fun _ _ ↦ by
        rw [cDegExp_of_ne_zero hlam, one_div, inv_inv, Complex.cpow_natCast]
  have hc_Ioo : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (δ - 1) * cDegExp lam 1 (-t : ℂ))
      (Set.Ioo 0 b) := (Complex.continuous_ofReal.continuousOn.cpow_const fun t
    (ht : t ∈ Set.Ioo 0 b) ↦ Complex.ofReal_mem_slitPlane.mpr ht.1).mul
    (hc_Icc.mono Ioo_subset_Icc_self)
  refine (intervalIntegral.integral_hasDerivAt_right (((intervalIntegral.intervalIntegrable_cpow'
    (a := 0) (b := b) (by simp [hδ] : -1 < (δ - 1).re)).mul_continuousOn (by
      rw [uIcc_of_le hb0]; exact hc_Icc)).mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc_of_le hx.le hxb.le))) (hc_Ioo.stronglyMeasurableAtFilter isOpen_Ioo x
      ⟨hx, hxb⟩) (hc_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨hx, hxb⟩))).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hx, hxb⟩) fun t ht ↦ by
      simpa [incompleteDegGamma_def] using
        incompleteDegGamma_eq_mul_degPolyExp ht.1.le hδ (hb_conv t ⟨ht.1.le, ht.2.le⟩))

end Theorem1

/-! ### 4. Lemma 2 and eqs. (19)–(23) -/

section Lemma2

/-- Power series expansion of $\mathrm{Ein}_\lambda(x)$ (eq. (21)). -/
theorem hasSum_degEin (lam x : ℂ)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * degenerateDescFactorial lam 1 (k + 1) * x ^ (k + 1) /
      (((k + 1).factorial : ℂ) * ((k + 1 : ℕ) : ℂ))) (degEin lam x) := by
  let a : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * degenerateDescFactorial lam 1 (k + 1) *
    x ^ (k + 1) / ((k + 1).factorial : ℂ)
  have hF_bd (k : ℕ) : (fun u : ℝ ↦ ‖a k * (u : ℂ) ^ k‖) ≤ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun _ ↦ ‖a k‖ * 1 := (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
    dsimp only; rw [mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hu.1.le hu.2)
  obtain ⟨h_tsum, h_sum⟩ := integral_tsum_of_norm_le (integrableOn_const measure_Ioc_lt_top.ne)
    (((summable_nat_add_iff 1).mpr (summable_norm_degExpTerm hx)).congr fun k ↦ by simp [a])
    (fun k ↦ (Continuous.continuousOn (by fun_prop : Continuous
      fun u : ℝ ↦ a k * (u : ℂ) ^ k)).intervalIntegrable.1) hF_bd
  rw [degEin_def, intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun
    measurableSet_Ioc (g := fun u : ℝ ↦ ∑' k, a k * (u : ℂ) ^ k) (fun u hu ↦ ?_), h_tsum]
  · refine h_sum.hasSum.congr_fun fun k ↦ ?_
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      (by simp_rw [← Complex.ofReal_pow]; rw [intervalIntegral.integral_ofReal, integral_pow]
          norm_num : (∫ u in (0 : ℝ)..1, (u : ℂ) ^ k) = 1 / ((k + 1 : ℕ) : ℂ))]
    dsimp only [a]; ring
  · have hneg := ((hasSum_cDegExp_one_sub_one (conv_of_norm_le (w := -((u : ℂ) * x)) (by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2) hx)).neg.div_const (u : ℂ)).congr_fun
      (g := fun k ↦ a k * (u : ℂ) ^ k) fun k ↦ by
        dsimp only [a]; rw [show (-((u : ℂ) * x)) = (-1 : ℂ) * (u : ℂ) * x by ring, mul_pow,
          mul_pow, pow_succ (-1 : ℂ), pow_succ (u : ℂ)]
        field_simp [Complex.ofReal_ne_zero.mpr hu.1.ne']
    rw [show (1 - cDegExp lam 1 (-((u : ℂ) * x))) / (u : ℂ) =
      -(cDegExp lam 1 (-((u : ℂ) * x)) - 1) / (u : ℂ) by ring, ← hneg.tsum_eq]

/-- Eq. (23): relation between $e_\lambda(-x, 1 \mid 2)$ and $\mathrm{Ein}_\lambda(x)$. -/
theorem degPolyExp_one_two_eq_degEin {lam x : ℂ} (hlam1 : 1 + lam ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    x * (1 + lam) * degPolyExp lam (-x) 1 2 = degEin lam x -
      lam / (1 + lam) * (cDegExp lam 1 (-x) - 1) +
        x * (lam ^ 2 / (1 + lam)) * cDegExp lam 1 (-x) := by
  have hx' := conv_of_norm_le (norm_neg x).le hx
  have hEin := (((hasSum_degPolyExp forall_add_ne_zero_one hx' (s := 2)).mul_left
    (x * (1 + lam))).sub ((hasSum_degPolyExp forall_add_ne_zero_one hx' (s := 1)).mul_left
    (x * lam))).unique ((hasSum_degEin lam x hx).congr_fun fun k ↦ by
      rw [Complex.cpow_one, show (2 : ℂ) = (2 : ℕ) by norm_num, Complex.cpow_natCast,
        degenerateDescFactorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, show (-x) ^ k = (-1 : ℂ) ^ k * x ^ k by rw [← mul_pow, neg_one_mul],
        pow_succ x]
      field_simp [fac_ne_zero k,
        (by exact_mod_cast Nat.succ_ne_zero k : ((k : ℂ) + 1) ≠ 0)]; ring)
  field_simp [hlam1]; linear_combination (1 + lam) * hEin - lam * mul_degPolyExp_one_one hx'

/-- Equivalent rearrangement of eq. (23) (`main.tex:209`) solving for $\mathrm{Ein}_\lambda(x)$. -/
theorem degEin_eq_degPolyExp_one_two {lam x : ℂ} (hlam1 : 1 + lam ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    degEin lam x = x * (1 + lam) * degPolyExp lam (-x) 1 2 +
      lam / (1 + lam) * (cDegExp lam 1 (-x) - 1) -
        x * (lam ^ 2 / (1 + lam)) * cDegExp lam 1 (-x) := by
  linear_combination -(degPolyExp_one_two_eq_degEin hlam1 hx)

/-- Lemma 2 (eq. (20)): integral representation of $e_\lambda(x, 1 \mid 2)$ for real $x \neq 0$
and $1 + \lambda \neq 0$ in the convergence/truncation domain. -/
theorem degPolyExp_one_two_eq {lam : ℂ} {x : ℝ} (hx0 : x ≠ 0) (hlam1 : 1 + lam ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * (x : ℂ)‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    degPolyExp lam (x : ℂ) 1 2 =
      1 / (1 + lam) * ((x : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, (cDegExp lam 1 (t : ℂ) - 1) / (t : ℂ)) +
        1 / (x : ℂ) * (lam / (1 + lam) ^ 2) * (cDegExp lam 1 (x : ℂ) - 1) +
        (lam / (1 + lam)) ^ 2 * cDegExp lam 1 (x : ℂ) := by
  have h23 := degPolyExp_one_two_eq_degEin hlam1 (conv_of_norm_le (norm_neg (x : ℂ)).le hx)
  have h_neg := intervalIntegral.integral_comp_neg (fun t : ℝ ↦
    (1 - cDegExp lam 1 (-t : ℂ)) / (t : ℂ)) (a := 0) (b := x)
  simp only [neg_zero, Complex.ofReal_neg, neg_neg] at h_neg h23
  rw [show (-x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl, degEin_eq_intervalIntegral,
    intervalIntegral.integral_symm (-x) 0, ← h_neg, intervalIntegral.integral_congr
      (g := fun t : ℝ ↦ (cDegExp lam 1 (t : ℂ) - 1) / (t : ℂ)) fun t _ ↦ by ring,
    Complex.ofReal_neg] at h23
  field_simp [Complex.ofReal_ne_zero.mpr hx0, hlam1] at h23 ⊢; linear_combination -h23

end Lemma2

/-! ### 5. Theorem 3: Euler operator iteration and generating series -/

section Theorem3

/-- The Euler differential operator $(\frac{d}{dx} x)[f](x) = \frac{d}{dx}(x f(x))$. -/
noncomputable def eulerOp (f : ℂ → ℂ) (x : ℂ) : ℂ := deriv (fun t : ℂ ↦ t * f t) x

theorem eulerOp_def :
    eulerOp = fun (f : ℂ → ℂ) (x : ℂ) ↦ deriv (fun t : ℂ ↦ t * f t) x := by unfold eulerOp; rfl

@[simp] theorem eulerOp_apply (f : ℂ → ℂ) (x : ℂ) :
    eulerOp f x = deriv (fun t : ℂ ↦ t * f t) x := by rw [eulerOp_def]

private lemma iterate_eulerOp_congr_nhds (p : ℕ) {f₁ f₂ : ℂ → ℂ} {x : ℂ} (h : f₁ =ᶠ[𝓝 x] f₂) :
    (eulerOp^[p]) f₁ =ᶠ[𝓝 x] (eulerOp^[p]) f₂ := by
  induction p with
  | zero => exact h
  | succ p ih =>
    exact ih.eventually_nhds.mono fun y hy ↦ by
      simpa only [Function.iterate_succ_apply', eulerOp_apply] using
        Filter.EventuallyEq.deriv_eq (hy.mono fun t ht ↦ congrArg (t * ·) ht)

/-- One-step Euler operator recurrence (`main.tex:221`):
$(\frac{d}{dx} x)[x^{\delta - 1} e_\lambda(x, \delta \mid p + 1)] =
x^{\delta - 1} e_\lambda(x, \delta \mid p)$. -/
theorem eulerOp_mul_degPolyExp_succ (p : ℕ) {lam x δ : ℂ} (hx_sp : x ∈ Complex.slitPlane)
    (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    eulerOp (fun t : ℂ ↦ t ^ (δ - 1) * degPolyExp lam t δ ((p + 1 : ℕ) : ℂ)) x =
      x ^ (δ - 1) * degPolyExp lam x δ (p : ℂ) := by
  obtain ⟨R, hR0, hxR, hconvR⟩ := exists_radius_conv hx
  have hs := Complex.hasSum_iteratedDeriv_cpow_mul_powerSeries hR0 δ 1
    (c := fun k ↦ degenerateDescFactorial lam 1 k /
      ((k.factorial : ℂ) * ((k : ℂ) + δ) ^ ((p + 1 : ℕ) : ℂ)))
    (g := fun t ↦ degPolyExp lam t δ ((p + 1 : ℕ) : ℂ)) (fun t ht ↦ (hasSum_degPolyExp hδ
      (hconvR t ht) (s := ((p + 1 : ℕ) : ℂ))).congr_fun fun k ↦ by ring) hx_sp hxR
  rw [iteratedDeriv_one] at hs
  have hmul := congrArg (x ^ (δ - 1) * ·) ((hs.congr_fun fun k ↦ by
    rw [descPochhammer_one, Polynomial.eval_X, Complex.cpow_natCast, Complex.cpow_natCast,
      pow_succ]; field_simp [fac_ne_zero k, hδ k]; ring).unique
    (hasSum_degPolyExp hδ (hconvR x hxR) (s := (p : ℂ))))
  rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hx_sp),
    show δ - 1 + -(δ - (1 : ℕ)) = 0 by simp, Complex.cpow_zero, one_mul] at hmul
  have hcongr_x : (fun t : ℂ ↦ t * (t ^ (δ - 1) * degPolyExp lam t δ ((p + 1 : ℕ) : ℂ)))
      =ᶠ[𝓝 x] fun t : ℂ ↦ t ^ δ * degPolyExp lam t δ ((p + 1 : ℕ) : ℂ) :=
    Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hx_sp) fun t ht ↦ by
      dsimp only; rw [← mul_assoc]; nth_rw 1 [← Complex.cpow_one t]
      rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero ht), show 1 + (δ - 1) = δ by ring]
  rw [eulerOp_apply, hcongr_x.deriv_eq, hmul]

/-- Integral recurrence (`main.tex:225`, repaired integrand):
$e_\lambda(x, \delta \mid p + 1) = x^{-\delta} \int_0^x t^{\delta - 1}
e_\lambda(t, \delta \mid p)\,dt$ for $x > 0$ and $\mathrm{Re}(\delta) > 0$. -/
theorem degPolyExp_succ_eq_integral {lam : ℂ} {x : ℝ} (hx : 0 < x) {δ : ℂ} (hδ : 0 < δ.re)
    (p : ℕ)
    (hconv : (lam = 0 ∨ ‖lam * (x : ℂ)‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    degPolyExp lam (x : ℂ) δ ((p + 1 : ℕ) : ℂ) = (x : ℂ) ^ (-δ) *
      ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (δ - 1) * degPolyExp lam (t : ℂ) δ (p : ℂ) := by
  have hδ' := forall_add_ne_zero_of_re_pos hδ
  let c : ℕ → ℂ := fun n ↦
    degenerateDescFactorial lam 1 n / ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ (p : ℂ))
  let F : ℕ → ℝ → ℂ := fun n t ↦ c n * ((t : ℂ) ^ (δ - 1) * (t : ℂ) ^ n)
  have hu : Summable (fun n : ℕ ↦ ‖c n * (x : ℂ) ^ n‖) := by
    rcases hconv with hx0 | ⟨m, hm, rfl⟩
    · exact (summable_norm_degPolyExpTerm (δ := δ) (s := (p : ℂ)) hx0).congr fun n ↦ by
        dsimp [c]; ring
    · refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      simp [c, degenerateDescFactorial_inv_nat_one_eq_zero hm hn]
  have hg_int : IntegrableOn (fun t : ℝ ↦ t ^ (δ.re - 1)) (Set.Ioc 0 x) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x)
      (by linarith : (-1 : ℝ) < δ.re - 1)).1
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioc 0 x)) := fun n ↦ by
    have hpow := ((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := x)
      (by simp [hδ] : -1 < (δ - 1).re)).mul_continuousOn (by
      rw [uIcc_of_le hx.le]; exact (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ n).continuousOn
      )).const_mul (c n)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le] at hpow
    exact hpow
  have hF_bd : ∀ n : ℕ, (fun t ↦ ‖F n t‖) ≤ᵐ[volume.restrict (Set.Ioc 0 x)]
      fun t ↦ ‖c n * (x : ℂ) ^ n‖ * (t ^ (δ.re - 1)) := fun n ↦
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re,
        Complex.one_re, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
      have hpow : t ^ n ≤ x ^ n := pow_le_pow_left₀ ht.1.le ht.2 n
      calc ‖c n‖ * (t ^ (δ.re - 1) * t ^ n)
          ≤ ‖c n‖ * (t ^ (δ.re - 1) * x ^ n) := by gcongr; exact Real.rpow_nonneg ht.1.le _
        _ = ‖c n‖ * x ^ n * t ^ (δ.re - 1) := by ring
  have hint_swap := integral_tsum_of_norm_le hg_int hu hF_int hF_bd
  have hsum_F : (fun t : ℝ ↦ ∑' n : ℕ, F n t) =ᶠ[ae (volume.restrict (Set.Ioc 0 x))]
      fun t : ℝ ↦ (t : ℂ) ^ (δ - 1) * degPolyExp lam (t : ℂ) δ (p : ℂ) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      dsimp only
      have ht_conv := conv_of_norm_le (w := (t : ℂ)) (x := (x : ℂ)) (by
        simp [Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hx.le, ht.2]) hconv
      have hs := (hasSum_degPolyExp hδ' ht_conv (s := (p : ℂ))).mul_left ((t : ℂ) ^ (δ - 1))
      rw [← hs.tsum_eq]
      exact tsum_congr fun n ↦ by dsimp [F, c]; ring
  have hint_term (n : ℕ) : (∫ t in Set.Ioc 0 x, F n t) =
      (x : ℂ) ^ δ * (degenerateDescFactorial lam 1 n * (x : ℂ) ^ n /
        ((n.factorial : ℂ) * ((n : ℂ) + δ) ^ ((p + 1 : ℕ) : ℂ))) := by
    have hpow : (∫ t in Set.Ioc 0 x, (t : ℂ) ^ (δ - 1) * (t : ℂ) ^ n) =
        (x : ℂ) ^ δ * ((x : ℂ) ^ n / ((n : ℂ) + δ)) := by
      rw [← intervalIntegral.integral_of_le hx.le,
        intervalIntegral.integral_congr_ae (g := fun t : ℝ ↦ (t : ℂ) ^ ((n : ℂ) + δ - 1))
          (ae_of_all _ fun t ht ↦ by
            rw [uIoc_of_le hx.le] at ht
            rw [← Complex.cpow_natCast (t : ℂ) n,
              ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'),
              show δ - 1 + (n : ℂ) = (n : ℂ) + δ - 1 by ring]),
        integral_cpow (.inl (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])), sub_add_cancel,
        Complex.ofReal_zero, Complex.zero_cpow (hδ' n), sub_zero,
        ← Complex.cpow_natCast (x : ℂ) n, add_comm (n : ℂ) δ,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
      ring
    dsimp [F, c]
    rw [integral_const_mul, hpow, Complex.cpow_natCast, Complex.cpow_natCast, pow_succ]
    field_simp [fac_ne_zero n, hδ' n]
  have hpe := (hasSum_degPolyExp hδ' hconv (s := ((p + 1 : ℕ) : ℂ))).mul_left ((x : ℂ) ^ δ)
  have hint_eq :
      (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (δ - 1) * degPolyExp lam (t : ℂ) δ (p : ℂ)) =
        (x : ℂ) ^ δ * degPolyExp lam (x : ℂ) δ ((p + 1 : ℕ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hx.le, ← integral_congr_ae hsum_F, hint_swap.1]
    simp_rw [hint_term]
    exact hpe.tsum_eq
  rw [hint_eq, ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
    neg_add_cancel, Complex.cpow_zero, one_mul]

/-- Integral recurrence (`main.tex:217`, $\delta = 1$ case):
$e_\lambda(x, 1 \mid p + 1) = \frac{1}{x} \int_0^x e_\lambda(t, 1 \mid p)\,dt$ for $x > 0$. -/
theorem degPolyExp_one_succ_eq_integral {lam : ℂ} {x : ℝ} (hx : 0 < x) (p : ℕ)
    (hconv : (lam = 0 ∨ ‖lam * (x : ℂ)‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    degPolyExp lam (x : ℂ) 1 ((p + 1 : ℕ) : ℂ) =
      (x : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, degPolyExp lam (t : ℂ) 1 (p : ℂ) := by
  simpa [Complex.cpow_neg_one] using
    degPolyExp_succ_eq_integral hx (by norm_num : (0 : ℝ) < (1 : ℂ).re) p hconv

/-- Theorem 3 (part 1, eq. (24)): $(\frac{d}{dx} x)^p [x^{\delta - 1} e_\lambda(x, \delta \mid p)]
= x^{\delta - 1} e_\lambda(x)$. -/
theorem iterate_eulerOp_mul_degPolyExp (p : ℕ) {lam x δ : ℂ} (hx_sp : x ∈ Complex.slitPlane)
    (hδ : ∀ n : ℕ, (n : ℂ) + δ ≠ 0)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    (eulerOp^[p]) (fun t : ℂ ↦ t ^ (δ - 1) * degPolyExp lam t δ (p : ℂ)) x =
      x ^ (δ - 1) * cDegExp lam 1 x := by
  obtain ⟨R, hR0, hxR, hconvR⟩ := exists_radius_conv hx
  clear hx; revert hx_sp hxR; induction p generalizing x with
  | zero => intro hx_sp hxR; simp [degPolyExp_zero_exp hδ (hconvR x hxR)]
  | succ p ih =>
    intro hx_sp hxR
    have hev : eulerOp (fun t : ℂ ↦ t ^ (δ - 1) * degPolyExp lam t δ ((p + 1 : ℕ) : ℂ)) =ᶠ[𝓝 x]
        fun t : ℂ ↦ t ^ (δ - 1) * degPolyExp lam t δ (p : ℂ) := Filter.Eventually.mono
      ((Complex.isOpen_slitPlane.inter (Metric.isOpen_ball (x := (0 : ℂ)) (ε := R))).mem_nhds
        ⟨hx_sp, mem_ball_zero_iff.mpr hxR⟩) fun w ⟨hw_sp, hw_ball⟩ ↦
      eulerOp_mul_degPolyExp_succ p hw_sp hδ (hconvR w (mem_ball_zero_iff.mp hw_ball))
    rw [Function.iterate_succ_apply, (iterate_eulerOp_congr_nhds p hev).eq_of_nhds]
    exact ih hx_sp hxR

/-- Theorem 3 (part 2, eq. (25)): $\sum_{k=0}^{\infty} e_\lambda(x, \delta \mid k) z^k =
e_\lambda(x) + z e_\lambda(x, \delta - z \mid 1)$ for $\mathrm{Re}(\delta) > 0$,
$|z| < |\delta|$. -/
theorem hasSum_degPolyExp_mul_pow {lam x δ z : ℂ} (hδ : 0 < δ.re) (hz : ‖z‖ < ‖δ‖)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    HasSum (fun k : ℕ ↦ degPolyExp lam x δ (k : ℂ) * z ^ k)
      (cDegExp lam 1 x + z * degPolyExp lam x (δ - z) 1) := by
  have hδ0 : 0 < ‖δ‖ := norm_pos_iff.mpr (ne_zero_of_re_pos hδ)
  have hq1 : ‖z‖ / ‖δ‖ < 1 := (div_lt_one hδ0).mpr hz
  let a : ℕ → ℂ := fun n ↦ degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)
  let f : ℕ → ℕ → ℂ := fun n k ↦ a n * (z / ((n : ℂ) + δ)) ^ k
  have hq_n (n : ℕ) : ‖z / ((n : ℂ) + δ)‖ ≤ ‖z‖ / ‖δ‖ := (norm_div _ _).trans_le
    (div_le_div_of_nonneg_left (norm_nonneg z) hδ0 (norm_le_natCast_add hδ.le n))
  have hF_sum : Summable (Function.uncurry f) := .of_norm_bounded ((summable_norm_degExpTerm
      hx).mul_of_nonneg (summable_geometric_of_lt_one (by positivity) hq1)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)) fun p ↦ by
    dsimp only [Function.uncurry, f, a]; rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hq_n p.1) p.2) (by positivity)
  have h_col (k : ℕ) : (∑' n, f n k) = degPolyExp lam x δ (k : ℂ) * z ^ k := (((hasSum_degPolyExp
    (forall_add_ne_zero_of_re_pos hδ) hx (s := (k : ℂ))).mul_right (z ^ k)).unique
    ((hF_sum.prod_symm.prod_factor k).hasSum.congr_fun fun n ↦ by
      dsimp only [f, a, Function.uncurry, Prod.swap]
      rw [Complex.cpow_natCast, div_pow]; ring)).symm
  have h_row (n : ℕ) : (∑' k, f n k) = a n + z * (a n / ((n : ℂ) + (δ - z)) ^ (1 : ℂ)) := by
    have hnδ := forall_add_ne_zero_of_re_pos hδ n; have hnδz := forall_add_sub_ne_zero hδ hz n
    dsimp only [f]; rw [((hasSum_geometric_of_norm_lt_one ((hq_n n).trans_lt hq1)).mul_left
        _).tsum_eq, Complex.cpow_one, show 1 - z / ((n : ℂ) + δ) =
        ((n : ℂ) + δ - z) / ((n : ℂ) + δ) by field_simp [hnδ], inv_div]
    field_simp [hnδ, hnδz, (by rw [add_sub_assoc]; exact hnδz : (n : ℂ) + δ - z ≠ 0)]; ring
  have h_has := hF_sum.prod_symm.prod.hasSum; dsimp only [Function.uncurry, Prod.swap] at h_has
  rw [hF_sum.tsum_comm, show (∑' n, ∑' k, f n k) = cDegExp lam 1 x + z * degPolyExp lam x
    (δ - z) 1 from by simp_rw [h_row]; exact ((hasSum_cDegExp_one_of_conv hx).add
      ((hasSum_degPolyExp (forall_add_sub_ne_zero hδ hz) hx (s := 1)).congr_fun (fun n ↦ by
        dsimp only [a]; ring) |>.mul_left z)).tsum_eq] at h_has
  exact h_has.congr_fun fun k ↦ (h_col k).symm

end Theorem3

/-! ### 6. Theorem 4: $z$-derivatives and Taylor shift in $\delta$ -/

section Theorem4

private lemma hasDerivAt_degPolyExp_sub {lam x δ s : ℂ} (hδ : 0 < δ.re) (hs : 0 < s.re)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)
    {z : ℂ} (hz : ‖z‖ < ‖δ‖) :
    HasDerivAt (fun w : ℂ ↦ degPolyExp lam x (δ - w) s)
      (s * degPolyExp lam x (δ - z) (1 + s)) z := by
  obtain ⟨r, hzr, hrδ⟩ := exists_between hz
  have hδr : 0 < ‖δ‖ - r := sub_pos.mpr hrδ
  let c : ℕ → ℂ := fun n ↦ degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)
  let g : ℕ → ℂ → ℂ := fun n w ↦ c n * ((n : ℂ) + δ - w) ^ (-s)
  let g' : ℕ → ℂ → ℂ := fun n w ↦ s * (c n * ((n : ℂ) + δ - w) ^ (-(1 + s)))
  let B : ℝ := (‖δ‖ - r) ^ (-(1 + s.re)) * Real.exp (Real.pi * |-(1 + s).im|)
  have hg_bd (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) r) : ‖g' n w‖ ≤ ‖s‖ * B * ‖c n‖ := by
    have hζ : ‖δ‖ - r ≤ ‖(n : ℂ) + δ - w‖ := by
      linarith [norm_le_natCast_add hδ.le n, norm_sub_norm_le ((n : ℂ) + δ) w,
        mem_ball_zero_iff.mp hw]
    dsimp only [g', B]; rw [norm_mul, norm_mul, mul_comm ‖c n‖, ← mul_assoc]; gcongr
    rw [Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp (hδr.trans_le hζ)), Complex.neg_re,
      Complex.add_re, Complex.one_re, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hδr hζ (by linarith)) (Real.exp_le_exp.mpr
      ((neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right
        (Complex.abs_arg_le_pi _) (abs_nonneg _))))) (Real.exp_pos _).le (by positivity)
  have hd := hasDerivAt_tsum_of_isPreconnected ((summable_norm_degExpTerm hx).mul_left (‖s‖ * B))
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (fun n w hw ↦
      ((((hasDerivAt_id w).const_sub ((n : ℂ) + δ)).cpow_const (c := -s)
        (add_sub_mem_slitPlane hδ ((mem_ball_zero_iff.mp hw).trans hrδ) n)).const_mul
          (c n)).congr_deriv (by
            dsimp only [g', id_eq]; rw [show -s - 1 = -(1 + s) by ring]; ring))
    hg_bd (Metric.mem_ball_self ((norm_nonneg z).trans_lt hzr))
    ((hasSum_degPolyExp (forall_add_ne_zero_of_re_pos hδ) hx (s := s)).summable.congr fun n ↦ by
      dsimp only [g, c, id_eq]; rw [sub_zero, Complex.cpow_neg, div_eq_mul_inv, mul_inv]; ring)
    (mem_ball_zero_iff.mpr hzr)
  refine ((((hasSum_degPolyExp (forall_add_sub_ne_zero hδ hz) hx (s := 1 + s)).mul_left s
    ).congr_fun (g := fun n ↦ g' n z) fun n ↦ by
      dsimp only [g', c]; rw [← add_sub_assoc, Complex.cpow_neg, div_eq_mul_inv]; ring
    ).tsum_eq ▸ hd).congr_of_eventuallyEq
    (Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr)) fun w hw ↦
      ((hasSum_degPolyExp (forall_add_sub_ne_zero hδ ((mem_ball_zero_iff.mp hw).trans hrδ)) hx
        (s := s)).congr_fun fun n ↦ by
          dsimp only [g, c]; rw [← add_sub_assoc, Complex.cpow_neg]
          simp only [id_eq, div_eq_mul_inv, mul_inv]; ring).tsum_eq.symm)

/-- $m$-th $z$-derivative (eq. (28)):
$\frac{d^m}{dz^m} e_\lambda(x, \delta - z \mid s) =
\frac{\Gamma(s + m)}{\Gamma(s)} e_\lambda(x, \delta - z \mid m + s)$ for $|z| < |\delta|$. -/
theorem iteratedDeriv_degPolyExp_sub {lam x δ s : ℂ} (hδ : 0 < δ.re) (hs : 0 < s.re)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)
    {z : ℂ} (hz : ‖z‖ < ‖δ‖) (m : ℕ) :
    iteratedDeriv m (fun w : ℂ ↦ degPolyExp lam x (δ - w) s) z =
      Complex.Gamma (s + m) / Complex.Gamma s * degPolyExp lam x (δ - z) (m + s) := by
  induction m generalizing s with
  | zero => simp [div_self (Complex.Gamma_ne_zero_of_re_pos hs)]
  | succ m ih =>
    have hs0 := ne_zero_of_re_pos hs
    have hev : deriv (fun w : ℂ ↦ degPolyExp lam x (δ - w) s) =ᶠ[𝓝 z]
        fun w : ℂ ↦ s * degPolyExp lam x (δ - w) (1 + s) := Filter.Eventually.mono
      ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := ‖δ‖)).mem_nhds (mem_ball_zero_iff.mpr hz))
      fun w hw ↦ (hasDerivAt_degPolyExp_sub hδ hs hx (mem_ball_zero_iff.mp hw)).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      ih (by simp only [Complex.add_re, Complex.one_re]; linarith), add_comm 1 s,
      Complex.Gamma_add_one s hs0, show s + 1 + (m : ℂ) = s + ((m + 1 : ℕ) : ℂ) by
        push_cast; ring, show (m : ℂ) + (s + 1) = ((m + 1 : ℕ) : ℂ) + s by push_cast; ring]
    field_simp [hs0, Complex.Gamma_ne_zero_of_re_pos hs]

/-- Theorem 4 (part 1, eq. (29)): Taylor expansion
$e_\lambda(x, \delta - z \mid s) =
\sum_{m=0}^\infty \frac{\Gamma(s+m)}{\Gamma(s)m!} e_\lambda(x, \delta \mid m + s) z^m$
for $\mathrm{Re}(\delta) > 0$, $\mathrm{Re}(s) > 0$, and $|z| < |\delta|$. -/
theorem hasSum_degPolyExp_sub {lam x δ s : ℂ} (hδ : 0 < δ.re) (hs : 0 < s.re)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)
    {z : ℂ} (hz : ‖z‖ < ‖δ‖) :
    HasSum (fun m : ℕ ↦ Complex.Gamma (s + m) / (Complex.Gamma s * (m.factorial : ℂ)) *
      degPolyExp lam x δ (m + s) * z ^ m) (degPolyExp lam x (δ - z) s) := by
  refine (Complex.hasSum_taylorSeries_on_ball (fun w hw ↦ (hasDerivAt_degPolyExp_sub hδ hs hx
    (mem_ball_zero_iff.mp hw)).differentiableAt.differentiableWithinAt)
    (mem_ball_zero_iff.mpr hz)).congr_fun fun m ↦ ?_
  have hderiv := iteratedDeriv_degPolyExp_sub hδ hs hx (z := 0)
    (by simpa using norm_pos_iff.mpr (ne_zero_of_re_pos hδ)) m
  simp only [sub_zero, smul_eq_mul] at hderiv ⊢; rw [hderiv]; ring

/-- Theorem 4 (part 2, positive integer $s = k \ge 1$):
$e_\lambda(x, \delta - z \mid k) =
\sum_{m=0}^\infty \binom{k + m - 1}{k - 1} e_\lambda(x, \delta \mid m + k) z^m$
for $\mathrm{Re}(\delta) > 0$ and $|z| < |\delta|$. -/
theorem hasSum_degPolyExp_sub_nat {lam x δ : ℂ} (hδ : 0 < δ.re) {k : ℕ} (hk : 1 ≤ k)
    (hx : (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹)
    {z : ℂ} (hz : ‖z‖ < ‖δ‖) :
    HasSum (fun m : ℕ ↦ ((k + m - 1).choose (k - 1) : ℂ) * degPolyExp lam x δ (m + k) * z ^ m)
      (degPolyExp lam x (δ - z) k) := by
  refine (hasSum_degPolyExp_sub hδ (by simp; omega) hx hz).congr_fun fun m ↦ ?_
  have hk1 : (k : ℂ) = ((k - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (by omega : k = k - 1 + 1)
  have hch : ((k + m - 1).choose (k - 1) : ℂ) * ((k - 1).factorial : ℂ) * (m.factorial : ℂ) =
      ((k + m - 1).factorial : ℂ) := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ k + m - 1)
    rw [show k + m - 1 - (k - 1) = m by omega] at this; exact_mod_cast this
  rw [(by exact_mod_cast (by omega : k + m = k + m - 1 + 1) : (k : ℂ) + m =
      ((k + m - 1 : ℕ) : ℂ) + 1), Complex.Gamma_nat_eq_factorial, hk1,
    Complex.Gamma_nat_eq_factorial, ← hk1, ← hch]
  field_simp [fac_ne_zero (k - 1), fac_ne_zero m]

end Theorem4

/-! ### 7. Theorem 5: Hankel contour representations -/

section Theorem5

private lemma conv_of_mul_exp {κ : ℝ} (hκ : 0 ≤ κ) {lam x : ℂ}
    (hx : (lam = 0 ∨ ‖lam * x‖ * Real.exp κ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    (lam = 0 ∨ ‖lam * x‖ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹ :=
  hx.elim (fun h ↦ .inl (h.imp_right fun hlt ↦
    (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hκ)).trans_lt hlt)) .inr

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]

private lemma swap_tsum_hankelBranchIntegral {κ : ℝ} (hκ : 0 < κ) {lam x : ℂ}
    {B : ℂ → ℂ → ℂ} (hB : Complex.IsHankelBranchIntegrable κ B)
    (hx : (lam = 0 ∨ ‖lam * x‖ * Real.exp κ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    Complex.hankelBranchIntegral κ (fun t w : ℂ ↦ B t w * cDegExp lam 1 (x * Complex.exp t)) =
      ∑' n : ℕ, (degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)) *
        Complex.hankelBranchIntegral κ (fun t w : ℂ ↦ B t w * Complex.exp ((n : ℂ) * t)) := by
  have hx' : (lam = 0 ∨ ‖lam * (x * (Real.exp κ : ℂ))‖ < 1) ∨
      ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹ := hx.elim (fun h ↦ .inl (h.imp_right fun hlt ↦ by
    rwa [← mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos κ).le])) .inr
  let c : ℕ → ℂ := fun n ↦ degenerateDescFactorial lam 1 n * x ^ n / (n.factorial : ℂ)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have swap_set {s : Set ℝ} {g : ℝ → ℂ} (t : ℝ → ℂ) (hs : MeasurableSet s)
      (hg : IntegrableOn g s) (ht_le : ∀ r ∈ s, (t r).re ≤ κ) (ht_c : Continuous t) :
      ((∫ r in s, g r * cDegExp lam 1 (x * Complex.exp (t r))) =
        ∑' n, c n * ∫ r in s, g r * Complex.exp ((n : ℂ) * t r)) ∧
      Summable fun n ↦ c n * ∫ r in s, g r * Complex.exp ((n : ℂ) * t r) := by
    have h := integral_mul_cDegExp_eq_tsum (M := x * (Real.exp κ : ℂ))
      (w := fun r ↦ x * Complex.exp (t r)) hs hg hx' (by fun_prop : Continuous fun r ↦
        x * Complex.exp (t r)).continuousOn fun r hr ↦ by
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos κ).le]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ht_le r hr)) (norm_nonneg _)
    have hmul (n : ℕ) : (degenerateDescFactorial lam 1 n / (n.factorial : ℂ)) *
        ∫ r in s, g r * (x * Complex.exp (t r)) ^ n =
        c n * ∫ r in s, g r * Complex.exp ((n : ℂ) * t r) := by
      simp_rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_comm (g _) (x ^ n), mul_assoc,
        integral_const_mul]; dsimp only [c]; ring
    simpa only [hmul] using h
  obtain ⟨hB1, hB2, hB3⟩ := (Complex.isHankelBranchIntegrable_iff κ B).mp hB
  simp only [smul_eq_mul] at hB2 hB3
  have swap_ray {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ici κ)) := swap_set (fun r : ℝ ↦ (-r : ℂ))
    measurableSet_Ici hg (fun r (hr : κ ≤ r) ↦ by simp; linarith) (by fun_prop)
  have h1 := swap_ray hB1; have h3 := swap_ray hB3
  have h2 := swap_set (fun φ : ℝ ↦ (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
    measurableSet_Ioc ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hB2)
    (fun φ _ ↦ (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]))
    (by fun_prop)
  rw [Complex.hankelBranchIntegral_def, intervalIntegral.integral_of_le hpi]
  simp_rw [smul_eq_mul, ← mul_assoc]
  rw [h1.1, h2.1, h3.1, ← h1.2.tsum_add h2.2, ← (h1.2.add h2.2).tsum_add h3.2]
  exact tsum_congr fun n ↦ by
    rw [Complex.hankelBranchIntegral_def, intervalIntegral.integral_of_le hpi]
    simp_rw [smul_eq_mul, ← mul_assoc]; ring

/-- Theorem 5 (part 1, eq. (33)): Hankel contour representation for $s \notin \mathbb{N}_{\ge 1}$:
$e_\lambda(x, \delta \mid s) = \frac{\Gamma(1 - s)}{2\pi i}
\int_{\mathcal{H}(\kappa)} t^{s-1} e^{\delta t} e_\lambda(x e^t)\,dt$. -/
theorem degPolyExp_eq_hankelBranchIntegral {κ : ℝ} (hκ : 0 < κ) {lam x δ s : ℂ} (hδ : 0 < δ.re)
    (hs : ∀ m : ℕ, 1 ≤ m → s ≠ (m : ℂ))
    (hx : (lam = 0 ∨ ‖lam * x‖ * Real.exp κ < 1) ∨ ∃ m : ℕ, 1 ≤ m ∧ lam = (m : ℂ)⁻¹) :
    degPolyExp lam x δ s = Complex.Gamma (1 - s) / (2 * Real.pi * Complex.I) *
      Complex.hankelBranchIntegral κ (fun t w : ℂ ↦
        Complex.exp ((s - 1) * w) * Complex.exp (δ * t) * cDegExp lam 1 (x * Complex.exp t)) := by
  rw [swap_tsum_hankelBranchIntegral hκ (Complex.isHankelBranchIntegrable_cpow_mul_exp hκ hδ s)
      hx, ← tsum_mul_left, ← (hasSum_degPolyExp (forall_add_ne_zero_of_re_pos hδ)
      (conv_of_mul_exp hκ.le hx) (s := s)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hgam : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ hs (m + 1) (by omega)
    (by have : 1 - s = -(m : ℂ) := hm; push_cast; linear_combination -this)
  rw [show (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (δ * t) *
      Complex.exp ((n : ℂ) * t)) = (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) *
        Complex.exp ((δ + n) * t)) from by ext; rw [add_mul, Complex.exp_add]; ring,
    Complex.hankelBranchIntegral_cpow_mul_exp hκ (by
      simpa using add_pos_of_pos_of_nonneg hδ (Nat.cast_nonneg n) : 0 < (δ + (n : ℂ)).re) s,
    add_comm δ (n : ℂ), Complex.cpow_neg]
  field_simp [hgam, two_pi_I_ne_zero]

/-- Existence of a positive Hankel loop radius $\kappa > 0$ for Theorem 5 (part 1) across all
$(\lambda, x)$ with $\lambda = 0$ or $\|\lambda x\| < 1$. -/
theorem exists_pos_degPolyExp_eq_hankelBranchIntegral {lam x δ s : ℂ} (hδ : 0 < δ.re)
    (hs : ∀ m : ℕ, 1 ≤ m → s ≠ (m : ℂ)) (hx : lam = 0 ∨ ‖lam * x‖ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ degPolyExp lam x δ s =
      Complex.Gamma (1 - s) / (2 * Real.pi * Complex.I) * Complex.hankelBranchIntegral κ
        (fun t w : ℂ ↦ Complex.exp ((s - 1) * w) * Complex.exp (δ * t) *
          cDegExp lam 1 (x * Complex.exp t)) := by
  by_cases h0 : lam * x = 0
  · exact ⟨1, one_pos,
      degPolyExp_eq_hankelBranchIntegral one_pos hδ hs (.inl (.inr (by simp [h0])))⟩
  have hlt : ‖lam * x‖ < 1 := hx.resolve_left fun h ↦ h0 (by simp [h])
  have hgt1 : 1 < (1 + ‖lam * x‖) / (2 * ‖lam * x‖) :=
    (one_lt_div (by positivity)).mpr (by linarith)
  refine ⟨Real.log ((1 + ‖lam * x‖) / (2 * ‖lam * x‖)), Real.log_pos hgt1,
    degPolyExp_eq_hankelBranchIntegral (Real.log_pos hgt1) hδ hs (.inl (.inr ?_))⟩
  rw [Real.exp_log (zero_lt_one.trans hgt1), (by field_simp [(norm_pos_iff.mpr h0).ne'] :
    ‖lam * x‖ * ((1 + ‖lam * x‖) / (2 * ‖lam * x‖)) = (1 + ‖lam * x‖) / 2)]; linarith

/-- Theorem 5 (part 2, eq. (34)): Hankel contour representation for $s = m \in \mathbb{N}_{\ge 1}$:
$e_\lambda(x, \delta \mid m) = \frac{(-1)^m}{2\pi i (m - 1)!}
\int_{\mathcal{H}(\kappa)} t^{m-1} (\mathrm{Log}\,t) e^{\delta t} e_\lambda(x e^t)\,dt$. -/
theorem degPolyExp_nat_eq_hankelBranchIntegral {κ : ℝ} (hκ : 0 < κ) {lam x δ : ℂ}
    (hδ : 0 < δ.re) {m : ℕ} (hm : 1 ≤ m)
    (hx : (lam = 0 ∨ ‖lam * x‖ * Real.exp κ < 1) ∨ ∃ k : ℕ, 1 ≤ k ∧ lam = (k : ℂ)⁻¹) :
    degPolyExp lam x δ (m : ℂ) =
      (-1 : ℂ) ^ m / (2 * Real.pi * Complex.I * ((m - 1).factorial : ℂ)) *
        Complex.hankelBranchIntegral κ (fun t w : ℂ ↦ Complex.exp (((m : ℂ) - 1) * w) *
          Complex.exp (δ * t) * cDegExp lam 1 (x * Complex.exp t) * w) := by
  rw [show (fun t w : ℂ ↦ Complex.exp (((m : ℂ) - 1) * w) * Complex.exp (δ * t) *
      cDegExp lam 1 (x * Complex.exp t) * w) = (fun t w : ℂ ↦ (Complex.exp (((m : ℂ) - 1) * w) *
        Complex.exp (δ * t) * w) * cDegExp lam 1 (x * Complex.exp t)) from by ext; ring,
    swap_tsum_hankelBranchIntegral hκ (Complex.isHankelBranchIntegrable_cpow_mul_exp_log hκ hδ m)
      hx, ← tsum_mul_left, ← (hasSum_degPolyExp (forall_add_ne_zero_of_re_pos hδ)
      (conv_of_mul_exp hκ.le hx) (s := (m : ℂ))).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [show (fun t w : ℂ ↦ Complex.exp (((m : ℂ) - 1) * w) * Complex.exp (δ * t) * w *
      Complex.exp ((n : ℂ) * t)) = (fun t w : ℂ ↦ Complex.exp (((m : ℂ) - 1) * w) *
        Complex.exp ((δ + n) * t) * w) from by ext; rw [add_mul, Complex.exp_add]; ring,
    Complex.hankelBranchIntegral_cpow_mul_exp_log hκ (by
      simpa using add_pos_of_pos_of_nonneg hδ (Nat.cast_nonneg n) : 0 < (δ + (n : ℂ)).re) hm,
    add_comm δ (n : ℂ), Complex.cpow_neg]
  field_simp [two_pi_I_ne_zero, fac_ne_zero (m - 1), fac_ne_zero n,
    Complex.cpow_ne_zero_iff.mpr (Or.inl (forall_add_ne_zero_of_re_pos hδ n))]
  rw [← pow_mul, show (-1 : ℂ) ^ (m * 2) = 1 from by rw [mul_comm, pow_mul]; norm_num, mul_one]

end Theorem5

end Papers.arxiv_2002_02665
