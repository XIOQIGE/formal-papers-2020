module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Yanhui Lv, "Supercloseness of
   finite element method on a Bakhvalov-type mesh for a singularly perturbed problem with two
   parameters", arXiv:2011.05631, https://arxiv.org/abs/2011.05631. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05631.Defs
public import Papers.arxiv_2011_05631.Mesh
public import Papers.arxiv_2011_05631.FiniteElement
public import Papers.arxiv_2011_05631.ConvectionLeft

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary-Layer Convection Supercloseness Bounds (Lemmas 8 and 9)

Supercloseness bounds on the two-parameter Bakhvalov-type mesh for the left-layer convection
error `IV` (Lemma 8) and the right-layer convection error `V` (Lemma 9).

## Main declarations

- `termIV_leftLayer_convection_le`: left-layer convection error bound
  `|IV| ≤ C (√ε₂ N⁻² √(ln N) + N⁻³) ‖χ‖_E` (Lemma 8).
- `termV_rightLayer_convection_le`: right-layer convection error bound
  `|V| ≤ C √ε₂ N⁻² ‖χ‖_E` (Lemma 9).

## Source correspondence

Corresponds to Lemmas 8 and 9 of Jin Zhang and Yanhui Lv, *Supercloseness of finite element method
on a Bakhvalov-type mesh for a singularly perturbed problem with two parameters*, `arXiv:2011.05631`
(Lemma 8, Eqs. (27)–(34), Lemma 9, Eqs. (35)–(39)).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05631

open MeasureTheory Set

/-! ### 1. Lemma 8: Left-Layer Convection Error (Term `IV`) -/

private lemma rpow_neg_tau_le_neg_five_halves {x τ : ℝ} (hx : 1 ≤ x) (hτ : 5 / 2 ≤ τ) :
    x ^ (-τ) ≤ x ^ (-(5 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

private lemma exp_neg_left_mono {p μ₀ s t : ℝ} (hp : 0 < p) (hμ₀ : 0 < μ₀) (hst : s ≤ t) :
    Real.exp (-p * μ₀ * t) ≤ Real.exp (-p * μ₀ * s) :=
  Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hμ₀])

private lemma exp_neg_right_mono {p μ₁ s t : ℝ} (hp : 0 < p) (hμ₁ : 0 < μ₁) (hst : s ≤ t) :
    Real.exp (-p * μ₁ * (1 - s)) ≤ Real.exp (-p * μ₁ * (1 - t)) :=
  Real.exp_le_exp.mpr (by nlinarith [mul_pos hp hμ₁])

private lemma abs_integral_b_linearErr_mul_le {b g : ℝ → ℝ} {a b_end sl M_b C_1 μ₁ p : ℝ}
    (hab : a < b_end) (hp : 0 < p) (hμ₁ : 0 < μ₁)
    (hb : ContinuousOn b (Icc a b_end)) (hg : ContDiffOn ℝ 2 g (Icc a b_end))
    (hMb : 0 ≤ M_b) (hC1 : 0 ≤ C_1) (hb_bd : ∀ t ∈ Icc a b_end, |b t| ≤ M_b)
    (hg2 : ∀ t ∈ Ioo a b_end, |iteratedDeriv 2 g t| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - t))) :
    |∫ t in a..b_end, b t * ((g a + ((g b_end - g a) / (b_end - a)) * (t - a)) - g t) * sl| ≤
      M_b * ((1 / 8) * (b_end - a) ^ 2 * (C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - b_end)))) *
        |sl| * (b_end - a) := by
  have hM2 : ∀ t ∈ Ioo a b_end,
      |iteratedDeriv 2 g t| ≤ C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - b_end)) := fun t ht ↦
    (hg2 t ht).trans (mul_le_mul_of_nonneg_left (exp_neg_right_mono hp hμ₁ ht.2.le) (by positivity))
  refine (abs_integral_le_const_mul hab.le
    ((hb.mul ((by fun_prop : ContinuousOn (fun t ↦ g a + ((g b_end - g a) / (b_end - a)) *
      (t - a)) (Icc a b_end)).sub hg.continuousOn)).mul continuousOn_const)
    (C := M_b * ((1 / 8) * (b_end - a) ^ 2 *
      (C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - b_end)))) * |sl|) fun t ht ↦ ?_).trans_eq (by ring)
  simp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hb_bd t ht) (abs_sub_endpointLinearInterp_le hab hg hM2 ht)
      (abs_nonneg _) hMb) (abs_nonneg _)

private lemma leftLayer_A4_sum_le {τ p μ₀ μ₁ : ℝ} {N : ℕ}
    (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
    (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4)
    {χ : H10Unit} (hχ : χ ∈ feSpace
      (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
      (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN)) :
    ∑ i ∈ Finset.range (N / 4 - 2),
      (meshSize τ p μ₀ μ₁ N (i + 1) - meshSize τ p μ₀ μ₁ N i) *
        (meshSize τ p μ₀ μ₁ N (i + 1) + meshSize τ p μ₀ μ₁ N i) *
        (μ₀ ^ 2 * Real.exp (-p * μ₀ * bakhvalovNode τ p μ₀ μ₁ N (i + 1))) *
        |chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1))| ≤
      (128 * τ / p) * Real.sqrt (τ / p) * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) *
        Real.sqrt (Real.log (N : ℝ)) * l2Norm (χ : H1Unit) := by
  let xN := bakhvalovNode τ p μ₀ μ₁ N; set h := meshSize τ p μ₀ μ₁ N
  set cL2 := cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ; have hτ1 : 1 ≤ τ := by linarith
  have hterm : ∀ i ∈ Finset.range (N / 4 - 2),
      (h (i + 1) - h i) * (h (i + 1) + h i) *
        (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) * |chiVal χ (xN (i + 1))| ≤
      ((128 * τ / p) * μ₀ * (N : ℝ) ^ (-2 : ℤ)) *
        (Real.sqrt (h (i + 1)) * cL2 (i + 1)) := by
    intro i hi
    have hi_lt : i < N / 4 - 2 := Finset.mem_range.mp hi
    have hle := meshSize_mono_left (i := i) (μ₁ := μ₁) hp (by linarith : (0 : ℝ) ≤ τ) hN hμ₀ hinv₀
      (by omega)
    have hh1 : 0 < h (i + 1) :=
      meshSize_pos (i := i + 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    have hL4 := bakhvalov_meshSize_diff_mul_exp_le (i := i) (μ₁ := μ₁) hp hτ hN hdiv4 hμ₀ hinv₀
      (by omega : i ≤ N / 4 - 3)
    have hchi := (abs_chiVal_bakhvalov_le hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ
      (by omega : i + 1 < N)).1
    have h1 : (h (i + 1) - h i) * (h (i + 1) + h i) *
        (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) ≤
        (64 * τ / p) * μ₀ * (N : ℝ) ^ (-2 : ℤ) * h (i + 1) := by
      rw [show (h (i + 1) - h i) * (h (i + 1) + h i) *
          (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) =
        ((h (i + 1) - h i) * Real.exp (-p * μ₀ * xN (i + 1))) *
          (μ₀ ^ 2 * (h (i + 1) + h i)) by ring]
      refine (mul_le_mul hL4 (show μ₀ ^ 2 * (h (i + 1) + h i) ≤ μ₀ ^ 2 * (2 * h (i + 1)) by
        nlinarith [sq_nonneg μ₀])
        (mul_nonneg (sq_nonneg _) (add_nonneg hh1.le
          (meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁).le))
        (by positivity)).trans_eq ?_
      have hne : μ₀ ≠ 0 := hμ₀.ne'; field_simp [hne]; ring
    refine (mul_le_mul h1 hchi (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [h, cL2]
    have hne : Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1)) ≠ 0 := (Real.sqrt_pos.mpr hh1).ne'
    field_simp [hne]; rw [Real.sq_sqrt hh1.le]; ring
  have hcs := ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum ..).symm).trans
    (mul_le_mul_of_nonneg_left
      (sum_mul_le_sqrt_mul_sqrt (Finset.range (N / 4 - 2))
        (fun i ↦ Real.sqrt (h (i + 1))) (fun i ↦ cL2 (i + 1)))
      (by positivity : 0 ≤ (128 * τ / p) * μ₀ * (N : ℝ) ^ (-2 : ℤ)))
  have hsum_h : ∑ i ∈ Finset.range (N / 4 - 2), (Real.sqrt (h (i + 1))) ^ 2 ≤
      (τ / (p * μ₀)) * Real.log (N : ℝ) := by
    have heq : ∑ i ∈ Finset.range (N / 4 - 2), (Real.sqrt (h (i + 1))) ^ 2 =
        ∑ i ∈ Finset.range (N / 4 - 2), (xN (i + 2) - xN (i + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.sq_sqrt (meshSize_pos (i := i + 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀
          hσ₁).le, meshSize_def]
    rw [heq, Finset.sum_range_sub (fun i ↦ xN (i + 1)) (N / 4 - 2),
      show N / 4 - 2 + 1 = N / 4 - 1 by omega]
    have hx1_nn : 0 ≤ xN (0 + 1) :=
      (bakhvalovNode_mem_Icc (i := 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)).1
    have hxq := bakhvalovNode_quarter_sub_one_le (μ₁ := μ₁) hp (by linarith : (0 : ℝ) ≤ τ)
      hN hdiv4 hμ₀ hinv₀
    linarith
  have hsq1 : Real.sqrt (∑ i ∈ Finset.range (N / 4 - 2), (Real.sqrt (h (i + 1))) ^ 2) ≤
      Real.sqrt (τ / p) * (Real.sqrt μ₀)⁻¹ * Real.sqrt (Real.log (N : ℝ)) := by
    refine (Real.sqrt_le_sqrt hsum_h).trans_eq ?_
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    rw [show (τ / (p * μ₀)) * Real.log (N : ℝ) = ((τ / p) * μ₀⁻¹) * Real.log (N : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
  have hsq2 : Real.sqrt (∑ i ∈ Finset.range (N / 4 - 2), (cL2 (i + 1)) ^ 2) ≤
      l2Norm (χ : H1Unit) := by
    rw [← Finset.sum_image (f := fun j ↦ (cL2 j) ^ 2) (g := (· + 1))
      (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    refine sqrt_sum_cellChiL2_sq_le _ _ _ hχ fun j hj ↦ ?_
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  have hcancel : μ₀ * (Real.sqrt μ₀)⁻¹ = Real.sqrt μ₀ := by
    field_simp [(Real.sqrt_pos.mpr hμ₀).ne']; exact (Real.sq_sqrt hμ₀.le).symm
  refine hcs.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity))
    (by positivity : 0 ≤ (128 * τ / p) * μ₀ * (N : ℝ) ^ (-2 : ℤ))).trans_eq ?_)
  linear_combination (128 * τ / p) * Real.sqrt (τ / p) * (N : ℝ) ^ (-2 : ℤ) *
    Real.sqrt (Real.log (N : ℝ)) * l2Norm (χ : H1Unit) * hcancel

private noncomputable def leftCellInt (τ p μ₀ μ₁ : ℝ) (N : ℕ) (b E₀ : ℝ → ℝ)
    (χ : H10Unit) (i : ℕ) : ℝ :=
  ∫ t in bakhvalovNode τ p μ₀ μ₁ N i..bakhvalovNode τ p μ₀ μ₁ N (i + 1),
    b t * ((E₀ (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) - E₀ (bakhvalovNode τ p μ₀ μ₁ N i)) /
      (bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i) - deriv E₀ t) *
      (chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i) +
        ((chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) -
          chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i)) /
          (bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i)) *
          (t - bakhvalovNode τ p μ₀ μ₁ N i))

private lemma leftLayer_Delta1_le {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    {p τ C_0 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ}
      (hE₀ : ContDiffOn ℝ 3 E₀ (Icc (0 : ℝ) 1)) {χ : H10Unit}
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ k ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) x| ≤ C_0 * μ₀ ^ k * Real.exp (-p * μ₀ * x)) →
      χ ∈ feSpace
        (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
        (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) →
      |∑ i ∈ Finset.range (N / 4 - 1), leftCellInt τ p μ₀ μ₁ N b E₀ χ i| ≤
        C * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) *
          l2Norm (χ : H1Unit) := by
  obtain ⟨M_b, M_b', hMb, hMb', hb_bd, hb'_bd⟩ := exists_c1_bounds hb
  set K3 : ℝ := (8 * τ / p) ^ (5 / 2 : ℝ)
  set C_vol : ℝ := ((1 / 6) * M_b + (5 / 8) * M_b') * C_0 * K3
  set C_a5 : ℝ := (1 / 6) * M_b * C_0 * (τ / p) * Real.sqrt (τ / p) * (5 : ℝ) ^ τ
  set C_a4 : ℝ := (1 / 12) * M_b * C_0 * (128 * τ / p) * Real.sqrt (τ / p)
  set C_bd : ℝ := (1 / 12) * M_b' * C_0 * K3 * (1 / 8)
  refine ⟨C_vol + C_a5 + C_a4 + C_bd, by positivity, ?_⟩
  intro μ₀ μ₁ N E₀ hE₀ χ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₀_bd hχ
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h16 : 16 ≤ μ₀ := mu_ge_sixteen_of_inv_le hN hμ₀ hinv₀
  let xN := bakhvalovNode τ p μ₀ μ₁ N; let hM := meshSize τ p μ₀ μ₁ N
  set xF := bakhvalovFin τ p μ₀ μ₁ N
  set hx := bakhvalovFin_strictMono hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N; set hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  set Icell : ℕ → ℝ := leftCellInt τ p μ₀ μ₁ N b E₀ χ
  set d : ℕ → ℝ := fun i ↦ (hM i) ^ 2 * b (xN i)
  set f : ℕ → ℝ := fun j ↦
    iteratedDerivWithin 2 E₀ (Icc (0 : ℝ) 1) (xN j) * chiVal χ (xN j)
  set E : ℕ → ℝ := fun i ↦
    (((1 / 6) * M_b + (5 / 8) * M_b') * (C_0 * μ₀ ^ 3 * Real.exp (-p * μ₀ * xN i)) *
      (hM i) ^ 2 * Real.sqrt (hM i)) * cellChiL2 xF χ i
  have hcell_bd : ∀ i ≤ N / 4 - 2, |Icell i + (1 / 12) * d i * (f (i + 1) - f i)| ≤ E i := by
    intro i hi
    have hlt : xN i < xN (i + 1) := by
      have hm := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      rw [meshSize_def] at hm; linarith
    have hsub := bakhvalov_cell_subset_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      (by omega : i < N)
    have hlin := convection_element_linss_bound hlt hsub hb hE₀ hMb.le hMb'.le
      (by positivity : 0 ≤ C_0 * μ₀ ^ 3 * Real.exp (-p * μ₀ * xN i)) (by positivity)
      hb_bd hb'_bd
      (fun t ht ↦ (hE₀_bd 2 (by norm_num) t (hsub ht)).trans (by
        have hexp := exp_neg_left_mono hp hμ₀ ht.1
        have hμ23 : μ₀ ^ 2 ≤ μ₀ ^ 3 := by nlinarith [sq_nonneg μ₀]
        nlinarith [mul_le_mul hμ23 hexp (Real.exp_pos _).le (by positivity)]))
      (fun t ht ↦ (hE₀_bd 3 le_rfl t (hsub ht)).trans
        (mul_le_mul_of_nonneg_left (exp_neg_left_mono hp hμ₀ ht.1) (by positivity)))
      (chiVal χ (xN i)) (chiVal χ (xN (i + 1)))
    have hc : cellChiL2 xF χ i = Real.sqrt (∫ t in xN i..xN (i + 1),
        (chiVal χ (xN i) + ((chiVal χ (xN (i + 1)) - chiVal χ (xN i)) /
          (xN (i + 1) - xN i)) * (t - xN i)) ^ 2) := by
      rw [cellChiL2_def, dite_eq_left (by omega : i < N)]
      simp only [xF, bakhvalovFin_apply, xN]
    rw [show (1 / 12) * d i * (f (i + 1) - f i) =
      ((xN (i + 1) - xN i) ^ 2 / 12) * b (xN i) * (f (i + 1) - f i) by
        simp only [d, hM, meshSize_def]; ring]
    exact hlin.trans_eq (by simp only [E, hc, hM, xN, meshSize_def]; ring)
  have hsum_split : |∑ i ∈ Finset.range (N / 4 - 1), Icell i| ≤
      (∑ i ∈ Finset.range (N / 4 - 1), E i) +
        (1 / 12) * |d (N / 4 - 2) * f (N / 4 - 1) - d 0 * f 0 +
          ∑ i ∈ Finset.range (N / 4 - 2), (d i - d (i + 1)) * f (i + 1)| := by
    have h := abs_sum_linss_cells_le (M := N / 4 - 2) Icell d f E hcell_bd
    rwa [show N / 4 - 2 + 1 = N / 4 - 1 by omega] at h
  have hE_sum : ∑ i ∈ Finset.range (N / 4 - 1), E i ≤
      C_vol * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) := by
    set B := ((1 / 6) * M_b + (5 / 8) * M_b') * C_0 * K3 * Real.sqrt μ₀ *
      (N : ℝ) ^ (-(5 / 2 : ℝ))
    have hcs := sum_mul_le_const_sqrt_N (s := Finset.range (N / 4 - 1))
      (Finset.range_mono (by omega : N / 4 - 1 ≤ N)) (B := B) (by positivity : 0 ≤ B)
      (a := fun i ↦ ((1 / 6) * M_b + (5 / 8) * M_b') * (C_0 * μ₀ ^ 3 *
        Real.exp (-p * μ₀ * xN i)) * (hM i) ^ 2 * Real.sqrt (hM i))
      (b := cellChiL2 xF χ)
      (fun i hi ↦ by
        have hi_le : i ≤ N / 4 - 2 := by have := Finset.mem_range.mp hi; omega
        have hh_pos := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
        have hL3 := bakhvalov_meshSize_pow_mul_exp_left (i := i) (m := 5 / 2) (μ₁ := μ₁)
          hp hN hdiv4 hμ₀ hinv₀ (by norm_num) hτ hi_le
        refine ⟨by positivity, ?_⟩
        rw [show ((1 / 6) * M_b + (5 / 8) * M_b') * (C_0 * μ₀ ^ 3 *
              Real.exp (-p * μ₀ * xN i)) * (hM i) ^ 2 * Real.sqrt (hM i) =
            (((1 / 6) * M_b + (5 / 8) * M_b') * C_0 * μ₀ ^ 3) *
              ((hM i) ^ (5 / 2 : ℝ) * Real.exp (-p * μ₀ * xN i)) by
            rw [rpow_five_halves_eq hh_pos.le]; ring]
        refine (mul_le_mul_of_nonneg_left hL3 (by positivity)).trans_eq ?_
        have hμ_id : μ₀ ^ 3 * μ₀ ^ (-(5 / 2 : ℝ)) = Real.sqrt μ₀ := by
          rw [rpow_neg_five_halves_eq hμ₀, zpow_neg,
            show μ₀ ^ (2 : ℤ) = μ₀ ^ (2 : ℕ) from zpow_natCast μ₀ 2]
          have hne : μ₀ ≠ 0 := hμ₀.ne'; field_simp [hne]; rw [Real.sq_sqrt hμ₀.le]
        simp only [B, K3]
        linear_combination ((1 / 6) * M_b + (5 / 8) * M_b') * C_0 * K3 *
          (N : ℝ) ^ (-(5 / 2 : ℝ)) * hμ_id)
      (fun i _ ↦ cellChiL2_nonneg _ _ i)
    refine hcs.trans ((mul_le_mul_of_nonneg_left
      (sqrt_sum_cellChiL2_sq_le hx hx0 hx1 hχ (Finset.range_mono (by omega : N / 4 - 1 ≤ N)))
      (by positivity : 0 ≤ B * Real.sqrt (N : ℝ))).trans_eq ?_)
    have hBN : B * Real.sqrt (N : ℝ) = C_vol * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
      rw [show B * Real.sqrt (N : ℝ) = C_vol * Real.sqrt μ₀ *
        ((N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (N : ℝ)) by simp only [B, C_vol]; ring,
        rpow_neg_five_halves_mul_sqrt (by omega : 0 < N)]
    rw [hBN]
  have hf0 : f 0 = 0 := by simp [f, xN, bakhvalovNode_zero, chiVal_zero]
  have hA5 : (1 / 12) * |d (N / 4 - 2) * f (N / 4 - 1)| ≤
      C_a5 * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) := by
    set h2 := hM (N / 4 - 2)
    have hh2_pos := meshSize_pos (i := N / 4 - 2) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    obtain ⟨_, hh2_ub⟩ := meshSize_quarter_sub_two_bounds (μ₁ := μ₁) hp
      (by linarith : (0 : ℝ) ≤ τ) hN hdiv4 hμ₀ hinv₀
    have hb2 := hb_bd _ (bakhvalovNode_mem_Icc (i := N / 4 - 2) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀
      hinv₁ hσ₀ hσ₁ (by omega))
    have hE2 := (hE₀_bd 2 (by norm_num) _ (bakhvalovNode_mem_Icc (i := N / 4 - 1) hp hτ1 hN hdiv4
      hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega))).trans (mul_le_mul_of_nonneg_left
        (exp_neg_left_transition_prev hp (by linarith) hN hdiv4 hμ₀ hinv₀) (by positivity))
    have hchi2 : |chiVal χ (xN (N / 4 - 1))| ≤ (2 / Real.sqrt h2) * l2Norm (χ : H1Unit) := by
      have h := (abs_chiVal_bakhvalov_le hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ
        (by omega : N / 4 - 2 < N)).2
      rw [show N / 4 - 2 + 1 = N / 4 - 1 by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (cellChiL2_le_l2Norm hx hx0 hx1 hχ (by omega : N / 4 - 2 < N)) (by positivity))
    have hprod1 : |d (N / 4 - 2) * f (N / 4 - 1)| ≤
        2 * M_b * C_0 * (5 : ℝ) ^ τ * (h2 * Real.sqrt h2 * μ₀ ^ 2) * (N : ℝ) ^ (-τ) *
          l2Norm (χ : H1Unit) := by
      simp only [d, f, h2, abs_mul]
      rw [abs_of_nonneg (sq_nonneg (hM (N / 4 - 2)))]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hb2 (sq_nonneg (hM (N / 4 - 2))))
        (mul_le_mul hE2 hchi2 (abs_nonneg _) (by positivity))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq ?_
      have hne : Real.sqrt (meshSize τ p μ₀ μ₁ N (N / 4 - 2)) ≠ 0 := (Real.sqrt_pos.mpr hh2_pos).ne'
      dsimp only [h2, hM]; field_simp [hne]; rw [Real.sq_sqrt hh2_pos.le]
    have hh2_term : h2 * Real.sqrt h2 * μ₀ ^ 2 ≤ (τ / p) * Real.sqrt (τ / p) * Real.sqrt μ₀ := by
      have hsq2 : Real.sqrt h2 ≤ Real.sqrt (τ / p) * (Real.sqrt μ₀)⁻¹ := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hh2_ub
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul hh2_ub hsq2 (Real.sqrt_nonneg _) (by positivity)) (sq_nonneg μ₀)).trans_eq ?_
      have hne : μ₀ ≠ 0 := hμ₀.ne'; field_simp [hne]; exact (Real.sq_sqrt hμ₀.le).symm
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hstep := mul_le_mul
      (mul_le_mul_of_nonneg_left hh2_term (by positivity : 0 ≤ 2 * M_b * C_0 * (5 : ℝ) ^ τ))
      ((rpow_neg_tau_le_neg_five_halves h1N hτ).trans (rpow_neg_five_halves_le_zpow_neg_two h1N))
      (Real.rpow_nonneg hN_pos.le (-τ)) (by positivity)
    exact (mul_le_mul_of_nonneg_left
      (hprod1.trans (mul_le_mul_of_nonneg_right hstep (l2Norm_nonneg _)))
      (by norm_num : (0 : ℝ) ≤ 1 / 12)).trans_eq (by simp only [C_a5]; ring)
  have hA4_bd : (1 / 12) * |∑ i ∈ Finset.range (N / 4 - 2), (d i - d (i + 1)) * f (i + 1)| ≤
      (C_a4 + C_bd) * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) *
        l2Norm (χ : H1Unit) := by
    have hpt : ∀ i ∈ Finset.range (N / 4 - 2), |(d i - d (i + 1)) * f (i + 1)| ≤
        C_0 * (M_b * ((hM (i + 1) - hM i) * (hM (i + 1) + hM i) *
            (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) * |chiVal χ (xN (i + 1))|) +
          M_b' * (hM i * (hM (i + 1)) ^ 2 *
            (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) * |chiVal χ (xN (i + 1))|)) := by
      intro i hi
      have hi_lt : i < N / 4 - 2 := Finset.mem_range.mp hi
      have hbi := hb_bd _ (bakhvalovNode_mem_Icc (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁
        hσ₀ hσ₁ (by omega))
      have hblip : |b (xN i) - b (xN (i + 1))| ≤ M_b' * hM i := by
        rw [abs_sub_comm]
        have hl := abs_sub_le_of_derivWithin_le hb hb'_bd
          (bakhvalovNode_mem_Icc (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega))
          (bakhvalovNode_mem_Icc (i := i + 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
            (by omega))
        rwa [← meshSize_def,
          abs_of_pos (meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)] at hl
      have hle_m := meshSize_mono_left (i := i) (μ₁ := μ₁) hp (by linarith : (0 : ℝ) ≤ τ)
        hN hμ₀ hinv₀ (by omega : i + 1 ≤ N / 4 - 1)
      have hd_abs : |d i - d (i + 1)| ≤
          M_b * ((hM (i + 1) - hM i) * (hM (i + 1) + hM i)) + M_b' * hM i * (hM (i + 1)) ^ 2 := by
        rw [show d i - d (i + 1) = -(b (xN i) * ((hM (i + 1) - hM i) * (hM (i + 1) + hM i))) +
          (b (xN i) - b (xN (i + 1))) * (hM (i + 1)) ^ 2 by simp only [d]; ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · have hprod_nn : 0 ≤ (hM (i + 1) - hM i) * (hM (i + 1) + hM i) :=
            mul_nonneg (sub_nonneg.mpr hle_m) (add_nonneg
              (meshSize_pos (i := i + 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁).le
              (meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁).le)
          rw [abs_neg, abs_mul, abs_of_nonneg hprod_nn]
          exact mul_le_mul_of_nonneg_right hbi hprod_nn
        · rw [abs_mul, abs_of_nonneg (sq_nonneg (hM (i + 1)))]
          exact mul_le_mul_of_nonneg_right hblip (sq_nonneg _)
      have hf_abs : |f (i + 1)| ≤
          C_0 * (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) * |chiVal χ (xN (i + 1))| := by
        simp only [f, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hE₀_bd 2 (by norm_num) _
          (bakhvalovNode_mem_Icc (i := i + 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
            (by omega))) (abs_nonneg _)).trans_eq (by ring)
      rw [abs_mul]
      exact (mul_le_mul hd_abs hf_abs (abs_nonneg _) ((abs_nonneg _).trans hd_abs)).trans_eq
        (by ring)
    have hvarb : ∑ i ∈ Finset.range (N / 4 - 2),
        hM i * (hM (i + 1)) ^ 2 * (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) *
          |chiVal χ (xN (i + 1))| ≤
        K3 * (1 / 8) * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) := by
      set Bv := K3 * (1 / 8) * Real.sqrt μ₀ * (N : ℝ) ^ (-(5 / 2 : ℝ))
      set s_sh := (Finset.range (N / 4 - 2)).image (· + 1)
      have hs_sub : s_sh ⊆ Finset.range N := fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
      have hterm_v : ∀ i ∈ Finset.range (N / 4 - 2),
          hM i * (hM (i + 1)) ^ 2 * (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) *
            |chiVal χ (xN (i + 1))| ≤ Bv * cellChiL2 xF χ (i + 1) := by
        intro i hi
        have hi_lt : i < N / 4 - 2 := Finset.mem_range.mp hi
        have hh1_pos := meshSize_pos (i := i + 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
        have hhi_pos := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
        have hmono_i := meshSize_mono_left (i := i) (μ₁ := μ₁) hp (by linarith : (0 : ℝ) ≤ τ)
          hN hμ₀ hinv₀ (by omega : i + 1 ≤ N / 4 - 1)
        have hchi := (abs_chiVal_bakhvalov_le hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ χ
          (by omega : i + 1 < N)).1
        have hL3 := bakhvalov_meshSize_pow_mul_exp_left (m := 5 / 2) (μ₁ := μ₁) (i := i + 1)
          hp hN hdiv4 hμ₀ hinv₀ (by norm_num) hτ (by omega : i + 1 ≤ N / 4 - 2)
        have hstep1 : hM i * (hM (i + 1)) ^ 2 * (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) *
            ((2 / Real.sqrt (hM (i + 1))) * cellChiL2 xF χ (i + 1)) ≤
            2 * μ₀ ^ 2 * ((hM (i + 1)) ^ (5 / 2 : ℝ) * Real.exp (-p * μ₀ * xN (i + 1))) *
              cellChiL2 xF χ (i + 1) := by
          dsimp only [hM]
          rw [show meshSize τ p μ₀ μ₁ N i * (meshSize τ p μ₀ μ₁ N (i + 1)) ^ 2 *
              (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) *
              ((2 / Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1))) * cellChiL2 xF χ (i + 1)) =
            2 * μ₀ ^ 2 * (meshSize τ p μ₀ μ₁ N i * meshSize τ p μ₀ μ₁ N (i + 1) *
              Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1)) *
              Real.exp (-p * μ₀ * xN (i + 1))) * cellChiL2 xF χ (i + 1) by
              have hne : Real.sqrt (meshSize τ p μ₀ μ₁ N (i + 1)) ≠ 0 :=
                (Real.sqrt_pos.mpr hh1_pos).ne'
              field_simp [hne]; rw [Real.sq_sqrt hh1_pos.le], rpow_five_halves_eq hh1_pos.le]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2 * μ₀ ^ 2))
            (cellChiL2_nonneg _ _ _)
          exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmono_i hh1_pos.le) (Real.sqrt_nonneg _))
            (Real.exp_pos _).le).trans_eq (by ring))
        have hfac_nn : 0 ≤ hM i * (hM (i + 1)) ^ 2 * (μ₀ ^ 2 * Real.exp (-p * μ₀ * xN (i + 1))) :=
          mul_nonneg (mul_nonneg hhi_pos.le (sq_nonneg _)) (by positivity)
        refine (mul_le_mul_of_nonneg_left hchi hfac_nn).trans (hstep1.trans ?_)
        have hμ_id : 2 * μ₀ ^ 2 * (K3 * μ₀ ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(5 / 2 : ℝ))) ≤ Bv := by
          rw [show 2 * μ₀ ^ 2 * (K3 * μ₀ ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(5 / 2 : ℝ))) =
            K3 * (2 * (μ₀ ^ 2 * μ₀ ^ (-(5 / 2 : ℝ)))) * (N : ℝ) ^ (-(5 / 2 : ℝ)) by ring,
            sq_mul_rpow_neg_five_halves hμ₀]
          have h2inv : 2 * (Real.sqrt μ₀)⁻¹ ≤ (1 / 8) * Real.sqrt μ₀ := by
            rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hμ₀)]
            calc (2 : ℝ) ≤ (1 / 8) * μ₀ := by linarith
              _ = (1 / 8) * (Real.sqrt μ₀ * Real.sqrt μ₀) := by rw [Real.mul_self_sqrt hμ₀.le]
              _ = _ := by ring
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2inv (by positivity : 0 ≤ K3))
            (by positivity : 0 ≤ (N : ℝ) ^ (-(5 / 2 : ℝ)))).trans_eq (by simp only [Bv]; ring)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hL3 (by positivity)).trans hμ_id) (cellChiL2_nonneg _ _ _)
      have hreidx : ∑ i ∈ Finset.range (N / 4 - 2), Bv * cellChiL2 xF χ (i + 1) =
          ∑ j ∈ s_sh, Bv * cellChiL2 xF χ j :=
        (Finset.sum_image (f := fun j ↦ Bv * cellChiL2 xF χ j) (g := (· + 1))
          (fun _ _ _ _ h ↦ Nat.succ.inj h)).symm
      have hcs := ((Finset.sum_le_sum hterm_v).trans_eq hreidx).trans
        (sum_mul_le_const_sqrt_N hs_sub (B := Bv) (by positivity)
          (fun _ _ ↦ ⟨by positivity, le_rfl⟩) (fun j _ ↦ cellChiL2_nonneg _ _ j))
      refine hcs.trans ((mul_le_mul_of_nonneg_left
        (sqrt_sum_cellChiL2_sq_le hx hx0 hx1 hχ hs_sub)
        (by positivity : 0 ≤ Bv * Real.sqrt (N : ℝ))).trans_eq ?_)
      have hBN : Bv * Real.sqrt (N : ℝ) = K3 * (1 / 8) * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
        rw [show Bv * Real.sqrt (N : ℝ) = K3 * (1 / 8) * Real.sqrt μ₀ *
          ((N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (N : ℝ)) by simp only [Bv]; ring,
          rpow_neg_five_halves_mul_sqrt (by omega : 0 < N)]
      rw [hBN]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h1
    have hA4 := leftLayer_A4_sum_le hp hτ hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hχ
    have hvarb' := mul_le_mul_sqrt_log hN hvarb
      (mul_nonneg (by positivity) (l2Norm_nonneg _))
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hA4 hMb.le)
      (mul_le_mul_of_nonneg_left hvarb' hMb'.le)
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcomb hC0.le))
      (by norm_num : (0 : ℝ) ≤ 1 / 12)).trans_eq (by simp only [C_a4, C_bd]; ring)
  rw [hf0, mul_zero, sub_zero] at hsum_split
  have hE' := mul_le_mul_sqrt_log hN hE_sum (mul_nonneg (by positivity) (l2Norm_nonneg _))
  have hA5' := mul_le_mul_sqrt_log hN hA5 (mul_nonneg (by positivity) (l2Norm_nonneg _))
  calc |∑ i ∈ Finset.range (N / 4 - 1), Icell i|
    _ ≤ ∑ i ∈ Finset.range (N / 4 - 1), E i +
          (1 / 12) * |d (N / 4 - 2) * f (N / 4 - 1) +
            ∑ i ∈ Finset.range (N / 4 - 2), (d i - d (i + 1)) * f (i + 1)| := hsum_split
    _ ≤ ∑ i ∈ Finset.range (N / 4 - 1), E i +
          (1 / 12) * (|d (N / 4 - 2) * f (N / 4 - 1)| +
            |∑ i ∈ Finset.range (N / 4 - 2), (d i - d (i + 1)) * f (i + 1)|) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le _ _)
          (by norm_num : (0 : ℝ) ≤ 1 / 12))
    _ = ∑ i ∈ Finset.range (N / 4 - 1), E i + (1 / 12) * |d (N / 4 - 2) * f (N / 4 - 1)| +
          (1 / 12) * |∑ i ∈ Finset.range (N / 4 - 2), (d i - d (i + 1)) * f (i + 1)| := by ring
    _ ≤ C_vol * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) *
          Real.sqrt (Real.log (N : ℝ)) +
        C_a5 * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) *
          Real.sqrt (Real.log (N : ℝ)) +
        (C_a4 + C_bd) * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) *
          Real.sqrt (Real.log (N : ℝ)) * l2Norm (χ : H1Unit) :=
        add_le_add (add_le_add hE' hA5') hA4_bd
    _ = _ := by ring

private lemma leftLayer_Delta2_le {b : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    {p τ C_0 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ}, ContDiffOn ℝ 1 E₀ (Icc (0 : ℝ) 1) →
      ∀ {χ : H10Unit}, 0 < μ₀ → 0 < μ₁ → 16 ≤ N → 4 ∣ N →
      μ₀⁻¹ ≤ (N : ℝ)⁻¹ → μ₁⁻¹ ≤ (N : ℝ)⁻¹ →
      sigma τ p μ₀ ≤ 1 / 4 → sigma τ p μ₁ ≤ 1 / 4 →
      (∀ k ≤ 1, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) x| ≤ C_0 * μ₀ ^ k * Real.exp (-p * μ₀ * x)) →
      |leftCellInt τ p μ₀ μ₁ N b E₀ χ (N / 4 - 1)| ≤
        C * (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) + μ₀ * (N : ℝ) ^ (-3 : ℤ)) *
          cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ (N / 4 - 1) := by
  obtain ⟨M_b, hMb, hb_bd⟩ := exists_bound_pos_on_Icc hb
  set C1 : ℝ := 2 * M_b * C_0 * (5 : ℝ) ^ τ / Real.sqrt (τ / (2 * p))
  set C2 : ℝ := M_b * C_0 * (5 : ℝ) ^ τ * Real.sqrt (4 * τ / p)
  refine ⟨max C1 C2, by positivity, ?_⟩
  intro μ₀ μ₁ N E₀ hE₀ χ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₀_bd
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set j := N / 4 - 1
  have hj_succ : j + 1 = N / 4 := by omega
  simp only [leftCellInt]
  set a := bakhvalovNode τ p μ₀ μ₁ N j
  set b_end := bakhvalovNode τ p μ₀ μ₁ N (j + 1)
  set h := meshSize τ p μ₀ μ₁ N j
  have hh_def : b_end - a = h := (meshSize_def τ p μ₀ μ₁ N j).symm
  have hh_pos : 0 < h := meshSize_pos hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  have hab : a < b_end := by linarith
  have hsub : Icc a b_end ⊆ Icc (0 : ℝ) 1 :=
    bakhvalov_cell_subset_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)
  obtain ⟨hh_lb, hh_ub⟩ := meshSize_quarter_sub_one_bounds (μ₁ := μ₁) hp
    (by linarith : (0 : ℝ) ≤ τ) hN hdiv4 hμ₀ hinv₀
  set w : ℝ → ℝ := fun t ↦ chiVal χ a + ((chiVal χ b_end - chiVal χ a) / h) * (t - a)
  have hw_cont : ContinuousOn w (Icc a b_end) := by fun_prop
  set wL2 : ℝ := cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ j
  have hw_l1 : ∫ t in a..b_end, |w t| ≤ Real.sqrt h * wL2 := by
    have hc : wL2 = Real.sqrt (∫ t in a..b_end, (w t) ^ 2) := by
      rw [show wL2 = cellChiL2 (bakhvalovFin τ p μ₀ μ₁ N) χ j from rfl,
        cellChiL2_def, dite_eq_left (by omega : j < N)]
      simp only [bakhvalovFin_apply, a, b_end, w, hh_def]
    rw [hc, ← hh_def]; exact integral_abs_le_sqrt_mul_sqrt_sq hab.le hw_cont
  have hexp_a : Real.exp (-p * μ₀ * a) ≤ (5 : ℝ) ^ τ * (N : ℝ) ^ (-τ) := by
    simpa only [a, hj_succ] using exp_neg_left_transition_prev hp (by linarith) hN hdiv4 hμ₀ hinv₀
  have hE0_a : |E₀ a| ≤ C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ)) := by
    have h0 := hE₀_bd 0 (by norm_num) a (hsub (left_mem_Icc.mpr hab.le))
    simp only [iteratedDerivWithin_zero, pow_zero, mul_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left hexp_a hC0.le)
  have hE0_b : |E₀ b_end| ≤ C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ)) := by
    have h0 := hE₀_bd 0 (by norm_num) b_end (hsub (right_mem_Icc.mpr hab.le))
    simp only [iteratedDerivWithin_zero, pow_zero, mul_one] at h0
    exact h0.trans
      (mul_le_mul_of_nonneg_left ((exp_neg_left_mono hp hμ₀ hab.le).trans hexp_a) hC0.le)
  have hE1_bd : ∀ t ∈ Icc a b_end,
      |derivWithin E₀ (Icc a b_end) t| ≤ C_0 * μ₀ * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ)) := by
    intro t ht
    rw [← iteratedDerivWithin_one,
      iteratedDerivWithin_Icc_eq_unit (k := 1) hab hsub hE₀ le_rfl ht]
    have h1 := hE₀_bd 1 le_rfl t (hsub ht)
    simp only [pow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((exp_neg_left_mono hp hμ₀ ht.1).trans hexp_a)
      (by positivity))
  have hslope_bd : |(E₀ b_end - E₀ a) / h| ≤ (2 * C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ))) / h := by
    rw [abs_div, abs_of_pos hh_pos]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hh_pos.le
  have hd_cont : ContinuousOn (derivWithin E₀ (Icc a b_end)) (Icc a b_end) :=
    (hE₀.mono hsub).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hint := abs_integral_mul_le_const_l1 hab.le
    (show ContinuousOn (fun t ↦ b t * ((E₀ b_end - E₀ a) / h - derivWithin E₀ (Icc a b_end) t))
      (Icc a b_end) from (hb.mono hsub).mul (continuousOn_const.sub hd_cont))
    hw_cont
    (C := M_b * ((2 * C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ))) / h +
      C_0 * μ₀ * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ)))) fun t ht ↦ by
      rw [abs_mul]
      refine mul_le_mul (hb_bd t (hsub ht)) ((abs_sub _ _).trans (add_le_add hslope_bd
        (hE1_bd t ht))) (abs_nonneg _) hMb.le
  rw [hh_def, integral_mul_sub_deriv_eq_derivWithin hab.le]
  have h1 := hint.trans (mul_le_mul_of_nonneg_left hw_l1 (by positivity))
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNτ : (N : ℝ) ^ (-τ) ≤ (N : ℝ) ^ (-(5 / 2 : ℝ)) := rpow_neg_tau_le_neg_five_halves h1N hτ
  have hterm1 : M_b * ((2 * C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ))) / h) * Real.sqrt h ≤
      C1 * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
    have hsq_lb : Real.sqrt (τ / (2 * p)) * (Real.sqrt μ₀)⁻¹ ≤ Real.sqrt h := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hh_lb
    have hinv_sq : (Real.sqrt h)⁻¹ ≤ (Real.sqrt (τ / (2 * p)))⁻¹ * Real.sqrt μ₀ := by
      simpa only [mul_inv, inv_inv] using
        (inv_le_inv₀ (Real.sqrt_pos.mpr hh_pos) (by positivity)).mpr hsq_lb
    have hid : M_b * ((2 * C_0 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ))) / h) * Real.sqrt h =
        2 * M_b * C_0 * (5 : ℝ) ^ τ * (Real.sqrt h)⁻¹ * (N : ℝ) ^ (-τ) := by
      have hne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
      field_simp [hne]; exact Real.sq_sqrt hh_pos.le
    rw [hid]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hinv_sq (by positivity))
      (hNτ.trans (rpow_neg_five_halves_le_zpow_neg_two h1N))
      (Real.rpow_nonneg hN_pos.le (-τ)) (by positivity)).trans_eq ?_
    simp only [C1, div_eq_mul_inv]; ring
  have hterm2 : M_b * (C_0 * μ₀ * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ))) * Real.sqrt h ≤
      C2 * μ₀ * (N : ℝ) ^ (-3 : ℤ) := by
    have hsq_ub : Real.sqrt h ≤ Real.sqrt (4 * τ / p) * (Real.sqrt (N : ℝ))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hh_ub
    have hN3 : (N : ℝ) ^ (-(5 / 2 : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ) ^ (-3 : ℤ) := by
      rw [rpow_neg_five_halves_eq hN_pos, zpow_neg, zpow_neg,
        show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2,
        show (N : ℝ) ^ (3 : ℤ) = (N : ℝ) ^ (3 : ℕ) from zpow_natCast (N : ℝ) 3]
      have hne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp [hne]; exact (Real.sq_sqrt hN_pos.le).symm
    calc M_b * (C_0 * μ₀ * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ))) * Real.sqrt h
      _ = (M_b * C_0 * (5 : ℝ) ^ τ * μ₀ * (N : ℝ) ^ (-τ)) * Real.sqrt h := by ring
      _ ≤ (M_b * C_0 * (5 : ℝ) ^ τ * μ₀ * (N : ℝ) ^ (-(5 / 2 : ℝ))) *
            (Real.sqrt (4 * τ / p) * (Real.sqrt (N : ℝ))⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNτ (by positivity)) hsq_ub
            (Real.sqrt_nonneg _) (by positivity)
      _ = C2 * μ₀ * ((N : ℝ) ^ (-(5 / 2 : ℝ)) * (Real.sqrt (N : ℝ))⁻¹) := by simp only [C2]; ring
      _ = _ := by rw [hN3]
  have h1' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (Real.sqrt_nonneg μ₀))
    (zpow_nonneg hN_pos.le (-2))
  have h2' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hμ₀.le) (zpow_nonneg hN_pos.le (-3))
  refine (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    ((add_le_add hterm1 hterm2).trans (by linarith)) (cellChiL2_nonneg _ _ _))

private lemma abs_deriv_sub_slope_le_on_Icc {g : ℝ → ℝ} {a b M2 : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 2 g (Icc a b)) (hM2 : ∀ t ∈ Ioo a b, |iteratedDeriv 2 g t| ≤ M2)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |((g b - g a) / (b - a) - derivWithin g (Icc a b) t)| ≤ (b - a) * M2 := by
  have hd_cont : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
    (hg.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hcont_g : ContinuousWithinAt
      (fun s ↦ |(g b - g a) / (b - a) - derivWithin g (Icc a b) s|) (Ioo a b) t :=
    ((continuous_abs.comp_continuousOn (continuousOn_const.sub hd_cont)).continuousWithinAt
      ht).mono Ioo_subset_Icc_self
  refine hcont_g.closure_le (by rwa [closure_Ioo hab.ne]) continuousWithinAt_const fun s hs ↦ ?_
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), abs_sub_comm]
  exact abs_deriv_sub_endpointLinearInterp_le hab hg hM2 hs

private lemma leftLayer_Delta3_le {b : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    {p τ C_0 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ}
      (hE₀ : ContDiffOn ℝ 2 E₀ (Icc (0 : ℝ) 1)) {χ : H10Unit}
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin 2 E₀ (Icc (0 : ℝ) 1) x| ≤ C_0 * μ₀ ^ 2 * Real.exp (-p * μ₀ * x)) →
      χ ∈ feSpace
        (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
        (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) →
      |∑ i ∈ Finset.Ico (N / 4) N, leftCellInt τ p μ₀ μ₁ N b E₀ χ i| ≤
        C * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) := by
  obtain ⟨M_b, hMb, hb_bd⟩ := exists_bound_pos_on_Icc hb
  set M_h := max 2 (4 * τ / p)
  have hMh : 0 < M_h := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  refine ⟨M_b * C_0 * M_h * Real.sqrt M_h, by positivity, ?_⟩
  intro μ₀ μ₁ N E₀ hE₀ χ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₀2 hχ
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h16 : 16 ≤ μ₀ := mu_ge_sixteen_of_inv_le hN hμ₀ hinv₀
  let xN := bakhvalovNode τ p μ₀ μ₁ N; let hM := meshSize τ p μ₀ μ₁ N
  set xF := bakhvalovFin τ p μ₀ μ₁ N
  set hx := bakhvalovFin_strictMono hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N; set hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  set cL2 := cellChiL2 xF χ
  have hcell : ∀ i ∈ Finset.Ico (N / 4) N,
      |leftCellInt τ p μ₀ μ₁ N b E₀ χ i| ≤
      (M_b * C_0 * M_h * Real.sqrt M_h * (Real.sqrt μ₀)⁻¹ * (N : ℝ) ^ (-(3 / 2 : ℝ))) * cL2 i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    simp only [leftCellInt]
    set a := xN i; set b_end := xN (i + 1); set h := hM i
    have hh_def : b_end - a = h := (meshSize_def τ p μ₀ μ₁ N i).symm
    have hh_pos := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    have hab : a < b_end := by linarith
    have hsub : Icc a b_end ⊆ Icc (0 : ℝ) 1 :=
      bakhvalov_cell_subset_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hi.2
    have hmono_x : xN (N / 4) ≤ a := by
      simpa only [xN, xF, bakhvalovFin_apply] using hx.monotone
        (show (⟨N / 4, by omega⟩ : Fin (N + 1)) ≤ ⟨i, by omega⟩ from Fin.mk_le_mk.mpr hi.1)
    have hE2_bd : ∀ t ∈ Ioo a b_end, |iteratedDeriv 2 E₀ t| ≤ C_0 * μ₀ ^ 2 * μ₀ ^ (-τ) := by
      intro t ht
      rw [iteratedDeriv_eq_iteratedDerivWithin_unit (Ioo_subset_Icc_self.trans hsub) ht]
      refine (hE₀2 t (hsub (Ioo_subset_Icc_self ht))).trans ?_
      rw [← exp_neg_left_transition (μ₁ := μ₁) hp hN hdiv4 hμ₀ hinv₀]
      exact mul_le_mul_of_nonneg_left
        (exp_neg_left_mono hp hμ₀ (hmono_x.trans ht.1.le)) (by positivity)
    set w : ℝ → ℝ := fun t ↦ chiVal χ a + ((chiVal χ b_end - chiVal χ a) / h) * (t - a)
    have hw_cont : ContinuousOn w (Icc a b_end) := by fun_prop
    have hw_l1 : ∫ t in a..b_end, |w t| ≤ Real.sqrt h * cL2 i := by
      have hc : cL2 i = Real.sqrt (∫ t in a..b_end, (w t) ^ 2) := by
        rw [show cL2 i = cellChiL2 xF χ i from rfl, cellChiL2_def, dite_eq_left hi.2]
        simp only [xF, bakhvalovFin_apply, a, b_end, xN, w, hh_def]
      rw [hc, ← hh_def]; exact integral_abs_le_sqrt_mul_sqrt_sq hab.le hw_cont
    have hd_cont : ContinuousOn (derivWithin E₀ (Icc a b_end)) (Icc a b_end) :=
      ((hE₀.mono hsub).of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have hint := abs_integral_mul_le_const_l1 hab.le
      (show ContinuousOn (fun t ↦ b t * ((E₀ b_end - E₀ a) / h - derivWithin E₀ (Icc a b_end) t))
        (Icc a b_end) from (hb.mono hsub).mul (continuousOn_const.sub hd_cont))
      hw_cont
      (C := M_b * (h * (C_0 * μ₀ ^ 2 * μ₀ ^ (-τ)))) fun t ht ↦ by
        rw [abs_mul]
        refine mul_le_mul (hb_bd t (hsub ht)) ?_ (abs_nonneg _) hMb.le
        have hs := abs_deriv_sub_slope_le_on_Icc hab (hE₀.mono hsub) hE2_bd ht
        rwa [hh_def] at hs
    rw [hh_def, integral_mul_sub_deriv_eq_derivWithin hab.le]
    have h1 := hint.trans (mul_le_mul_of_nonneg_left hw_l1 (by positivity))
    have hh_ub := meshSize_le_inv_N (i := i) hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁
      hσ₀ hσ₁ hi.2
    have hμ_tau : μ₀ ^ 2 * μ₀ ^ (-τ) ≤ (Real.sqrt μ₀)⁻¹ :=
      (mul_le_mul_of_nonneg_left (rpow_neg_tau_le_neg_five_halves (by linarith) hτ)
        (sq_nonneg μ₀)).trans_eq (sq_mul_rpow_neg_five_halves hμ₀)
    have hh_pow : h * Real.sqrt h ≤ M_h * Real.sqrt M_h * (N : ℝ) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [h, hM]
      have hsq : Real.sqrt (meshSize τ p μ₀ μ₁ N i) ≤ Real.sqrt M_h * (Real.sqrt (N : ℝ))⁻¹ := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul hMh.le]; exact Real.sqrt_le_sqrt hh_ub
      refine (mul_le_mul hh_ub hsq (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      rw [Real.rpow_neg hN_pos.le, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add hN_pos, Real.rpow_one, mul_inv]
      simp only [Real.sqrt_eq_rpow, M_h]; ring
    have h1' : |∫ t in a..b_end,
        b t * ((E₀ b_end - E₀ a) / h - derivWithin E₀ (Icc a b_end) t) * w t| ≤
        (M_b * C_0 * (μ₀ ^ 2 * μ₀ ^ (-τ)) * (h * Real.sqrt h)) * cL2 i :=
      h1.trans_eq (by ring)
    refine h1'.trans (mul_le_mul_of_nonneg_right ?_ (cellChiL2_nonneg _ _ _))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hμ_tau (by positivity : 0 ≤ M_b * C_0))
      hh_pow (by positivity) (by positivity)).trans_eq (by ring)
  set B := M_b * C_0 * M_h * Real.sqrt M_h * (Real.sqrt μ₀)⁻¹ * (N : ℝ) ^ (-(3 / 2 : ℝ))
  have hs_sub : Finset.Ico (N / 4) N ⊆ Finset.range N := fun _ hx' ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hx').2
  have hcs := ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)).trans
    (sum_mul_le_const_sqrt_N hs_sub (B := B) (by positivity)
      (fun _ _ ↦ ⟨by positivity, le_rfl⟩) (fun i _ ↦ cellChiL2_nonneg _ _ i))
  have hinv_μ : (Real.sqrt μ₀)⁻¹ ≤ Real.sqrt μ₀ * (N : ℝ)⁻¹ := by
    have h1 : (Real.sqrt μ₀)⁻¹ = Real.sqrt μ₀ * μ₀⁻¹ := by
      have hne : Real.sqrt μ₀ ≠ 0 := (Real.sqrt_pos.mpr hμ₀).ne'
      field_simp [hne]; rw [Real.sq_sqrt hμ₀.le]
    rw [h1]; exact mul_le_mul_of_nonneg_left hinv₀ (Real.sqrt_nonneg _)
  have hN_pow : (N : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (-1 : ℤ) := by
    rw [Real.rpow_neg hN_pos.le, show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add hN_pos, Real.rpow_one, Real.sqrt_eq_rpow, mul_inv, zpow_neg_one]
    have hne : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    field_simp [hne]
  have hBN : B * Real.sqrt (N : ℝ) ≤
      M_b * C_0 * M_h * Real.sqrt M_h * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) := by
    calc B * Real.sqrt (N : ℝ)
      _ = M_b * C_0 * M_h * Real.sqrt M_h * (Real.sqrt μ₀)⁻¹ *
            ((N : ℝ) ^ (-(3 / 2 : ℝ)) * Real.sqrt (N : ℝ)) := by simp only [B]; ring
      _ ≤ M_b * C_0 * M_h * Real.sqrt M_h * (Real.sqrt μ₀ * (N : ℝ)⁻¹) * (N : ℝ) ^ (-1 : ℤ) := by
          rw [hN_pow]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_μ (by positivity : 0 ≤ M_b * C_0 * M_h * Real.sqrt M_h))
            (by positivity : 0 ≤ (N : ℝ) ^ (-1 : ℤ))
      _ = _ := by
          rw [zpow_neg_one, zpow_neg,
            show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2, sq, mul_inv]
          ring
  exact hcs.trans (mul_le_mul hBN
    (sqrt_sum_cellChiL2_sq_le hx hx0 hx1 hχ hs_sub) (Real.sqrt_nonneg _)
    (by positivity : 0 ≤ M_b * C_0 * M_h * Real.sqrt M_h * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ)))

/-- **Left-Layer Convection Error** (Lemma 8): under `τ ≥ 5/2`, `b ∈ C¹([0, 1])`,
`E₀ ∈ C³([0, 1])` with layer bounds `|E₀^{(k)}(x)| ≤ C_0 μ₀^k exp(-p μ₀ x)` (`k ≤ 3`), and
`ε₂ μ₀ ≤ C_e2mu0`, `|ε₂ ∫₀¹ b (E₀^I - E₀)' χ| ≤ C (√ε₂ N⁻² √(ln N) + N⁻³) ‖χ‖_E`
for all `χ ∈ V^N`. -/
theorem termIV_leftLayer_convection_le {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1))
    {p τ C_0 C_e2mu0 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC0 : 0 < C_0) (hCe2mu0 : 0 < C_e2mu0) :
    ∃ C > 0, ∀ {ε₁ ε₂ μ₀ μ₁ : ℝ} {N : ℕ} {E₀ : ℝ → ℝ}
      (hE₀ : ContDiffOn ℝ 3 E₀ (Icc (0 : ℝ) 1)) {χ : H10Unit},
      0 < ε₁ → 0 < ε₂ → ∀ (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
      (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hμ₁₀ : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      ε₂ * μ₀ ≤ C_e2mu0 →
      (∀ k ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k E₀ (Icc (0 : ℝ) 1) x| ≤ C_0 * μ₀ ^ k * Real.exp (-p * μ₀ * x)) →
      χ ∈ feSpace
        (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ₁₀.trans hinv₀)
          hσ₀ hσ₁)
        (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) →
      |ε₂ * ∫ t in (0 : ℝ)..1,
          b t * TauCeti.W1p.gradient
            (lagrangeInterpH1
              (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ₁₀.trans hinv₀)
                hσ₀ hσ₁)
              (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₀ -
              contDiffOn_toH1 (hE₀.of_le (by norm_num))) t *
            TauCeti.W1p.value (χ : H1Unit) t| ≤
        C * (Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
          (N : ℝ) ^ (-3 : ℤ)) * energyNorm ε₁ (χ : H1Unit) := by
  obtain ⟨C₁, hC₁, hD1⟩ := leftLayer_Delta1_le hb hp hτ hC0
  obtain ⟨C₂, hC₂, hD2⟩ := leftLayer_Delta2_le hb.continuousOn hp hτ hC0
  obtain ⟨C₃, hC₃, hD3⟩ := leftLayer_Delta3_le hb.continuousOn hp hτ hC0
  set C_tot := (C₁ + C₂ + C₃) * max (Real.sqrt C_e2mu0) C_e2mu0
  refine ⟨C_tot, by positivity, ?_⟩
  intro ε₁ ε₂ μ₀ μ₁ N E₀ hE₀ χ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hε₂μ₀ hE₀_bd hχ
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ₁₀.trans hinv₀
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set xF := bakhvalovFin τ p μ₀ μ₁ N
  set hx := bakhvalovFin_strictMono hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N; set hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  rw [convection_integral_eq_sum_cells hx hx0 hx1 hb.continuousOn (hE₀.of_le (by norm_num)) hχ]
  set f := leftCellInt τ p μ₀ μ₁ N b E₀ χ
  have hI_eq : (∑ i ∈ Finset.range N, if hi : i < N then
      ∫ t in xF ⟨i, by omega⟩..xF ⟨i + 1, by omega⟩,
        b t * ((E₀ (xF ⟨i + 1, by omega⟩) - E₀ (xF ⟨i, by omega⟩)) /
          (xF ⟨i + 1, by omega⟩ - xF ⟨i, by omega⟩) - deriv E₀ t) *
          (chiVal χ (xF ⟨i, by omega⟩) + ((chiVal χ (xF ⟨i + 1, by omega⟩) -
            chiVal χ (xF ⟨i, by omega⟩)) / (xF ⟨i + 1, by omega⟩ - xF ⟨i, by omega⟩)) *
            (t - xF ⟨i, by omega⟩)) else 0) = ∑ i ∈ Finset.range N, f i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [dite_eq_left (Finset.mem_range.mp hi)]; simp only [f, leftCellInt, xF, bakhvalovFin_apply]
  have hsplit : ∑ i ∈ Finset.range N, f i = (∑ i ∈ Finset.range (N / 4 - 1), f i) + f (N / 4 - 1) +
      ∑ i ∈ Finset.Ico (N / 4) N, f i := by
    have c1 := Finset.sum_Ico_consecutive f (by omega : 0 ≤ N / 4 - 1) (by omega : N / 4 - 1 ≤ N)
    have c2 := Finset.sum_eq_sum_Ico_succ_bot (by omega : N / 4 - 1 < N) f
    rw [show N / 4 - 1 + 1 = N / 4 by omega] at c2
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]; linarith
  have h1 := hD1 hE₀ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₀_bd hχ
  have h2 := hD2 (hE₀.of_le (by norm_num)) (χ := χ) hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁
    (fun k hk x hx' ↦ hE₀_bd k (by omega) x hx')
  have h3 := hD3 (hE₀.of_le (by norm_num)) hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁
    (fun x hx' ↦ hE₀_bd 2 (by norm_num) x hx') hχ
  have h2_norm := h2.trans (mul_le_mul_of_nonneg_left
    (cellChiL2_le_l2Norm hx hx0 hx1 hχ (by omega : N / 4 - 1 < N))
    (by positivity : 0 ≤ C₂ * (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) + μ₀ * (N : ℝ) ^ (-3 : ℤ))))
  have h3_log := mul_le_mul_sqrt_log hN h3 (mul_nonneg (by positivity) (l2Norm_nonneg _))
  have h2_log : |f (N / 4 - 1)| ≤
      C₂ * (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
        μ₀ * (N : ℝ) ^ (-3 : ℤ)) * l2Norm (χ : H1Unit) := by
    have h := mul_le_mul_sqrt_log hN
      (le_refl (C₂ * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit)))
      (mul_nonneg (by positivity) (l2Norm_nonneg _))
    calc |f (N / 4 - 1)|
      _ ≤ C₂ * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) +
            C₂ * μ₀ * (N : ℝ) ^ (-3 : ℤ) * l2Norm (χ : H1Unit) := by linarith [h2_norm]
      _ ≤ (C₂ * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit)) *
            Real.sqrt (Real.log (N : ℝ)) +
            C₂ * μ₀ * (N : ℝ) ^ (-3 : ℤ) * l2Norm (χ : H1Unit) :=
          add_le_add h le_rfl
      _ = _ := by ring
  have hsum_abs : |∑ i ∈ Finset.range N, f i| ≤
      (C₁ + C₂ + C₃) *
        (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
          μ₀ * (N : ℝ) ^ (-3 : ℤ)) * l2Norm (χ : H1Unit) := by
    rw [hsplit]
    have htri1 := abs_add_le ((∑ i ∈ Finset.range (N / 4 - 1), f i) + f (N / 4 - 1))
      (∑ i ∈ Finset.Ico (N / 4) N, f i)
    have htri2 := abs_add_le (∑ i ∈ Finset.range (N / 4 - 1), f i) (f (N / 4 - 1))
    calc |∑ i ∈ Finset.range (N / 4 - 1), f i + f (N / 4 - 1) + ∑ i ∈ Finset.Ico (N / 4) N, f i|
      _ ≤ |∑ i ∈ Finset.range (N / 4 - 1), f i| + |f (N / 4 - 1)| +
            |∑ i ∈ Finset.Ico (N / 4) N, f i| := by linarith
      _ ≤ C₁ * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) *
            l2Norm (χ : H1Unit) +
          C₂ * (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
            μ₀ * (N : ℝ) ^ (-3 : ℤ)) * l2Norm (χ : H1Unit) +
          C₃ * Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * l2Norm (χ : H1Unit) *
            Real.sqrt (Real.log (N : ℝ)) := add_le_add (add_le_add h1 h2_log) h3_log
      _ ≤ _ := by
          have hmu_nn : 0 ≤ (C₁ + C₃) * (μ₀ * (N : ℝ) ^ (-3 : ℤ)) * l2Norm (χ : H1Unit) :=
            mul_nonneg (by positivity) (l2Norm_nonneg _)
          linarith
  have heps2_sqrt : ε₂ * Real.sqrt μ₀ ≤ max (Real.sqrt C_e2mu0) C_e2mu0 * Real.sqrt ε₂ := by
    have h1 := Real.sqrt_le_sqrt hε₂μ₀
    rw [Real.sqrt_mul hε₂.le] at h1
    calc ε₂ * Real.sqrt μ₀
      _ = Real.sqrt ε₂ * (Real.sqrt ε₂ * Real.sqrt μ₀) := by
          rw [← mul_assoc, Real.mul_self_sqrt hε₂.le]
      _ ≤ Real.sqrt ε₂ * max (Real.sqrt C_e2mu0) C_e2mu0 :=
          mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (Real.sqrt_nonneg ε₂)
      _ = _ := by ring
  rw [hI_eq, abs_mul, abs_of_pos hε₂]
  have ha := mul_le_mul_of_nonneg_right heps2_sqrt
    (by positivity : 0 ≤ (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)))
  have hb' := mul_le_mul_of_nonneg_right (hε₂μ₀.trans (le_max_right (Real.sqrt C_e2mu0) C_e2mu0))
    (zpow_nonneg hN_pos.le (-3))
  have h1 : ε₂ * (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
      μ₀ * (N : ℝ) ^ (-3 : ℤ)) ≤
      max (Real.sqrt C_e2mu0) C_e2mu0 * (Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) *
        Real.sqrt (Real.log (N : ℝ)) + (N : ℝ) ^ (-3 : ℤ)) := by linarith [ha, hb']
  have hprod : ε₂ * ((C₁ + C₂ + C₃) *
      (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
        μ₀ * (N : ℝ) ^ (-3 : ℤ)) * l2Norm (χ : H1Unit)) ≤
      C_tot * (Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
        (N : ℝ) ^ (-3 : ℤ)) * l2Norm (χ : H1Unit) := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₁ + C₂ + C₃)) (l2Norm_nonneg (χ : H1Unit))
    calc ε₂ * ((C₁ + C₂ + C₃) *
          (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) * Real.sqrt (Real.log (N : ℝ)) +
            μ₀ * (N : ℝ) ^ (-3 : ℤ)) * l2Norm (χ : H1Unit))
      _ = (C₁ + C₂ + C₃) * (ε₂ * (Real.sqrt μ₀ * (N : ℝ) ^ (-2 : ℤ) *
            Real.sqrt (Real.log (N : ℝ)) + μ₀ * (N : ℝ) ^ (-3 : ℤ))) * l2Norm (χ : H1Unit) := by
          ring
      _ ≤ (C₁ + C₂ + C₃) * (max (Real.sqrt C_e2mu0) C_e2mu0 * (Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) *
            Real.sqrt (Real.log (N : ℝ)) + (N : ℝ) ^ (-3 : ℤ))) * l2Norm (χ : H1Unit) := hmul
      _ = _ := by simp only [C_tot]; ring
  exact (mul_le_mul_of_nonneg_left hsum_abs hε₂.le).trans
    (hprod.trans (mul_le_mul_of_nonneg_left (l2Norm_le_energyNorm hε₁.le (χ : H1Unit))
      (mul_nonneg (by positivity : 0 ≤ C_tot) (by positivity))))

/-! ### 2. Lemma 9: Right-Layer Convection Error (Term `V`) -/

private def cellChiH1 {N : ℕ} (x : Fin (N + 1) → ℝ) (χ : H10Unit) (i : ℕ) : ℝ :=
  if hi : i < N then Real.sqrt (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) *
    |(chiVal χ (x ⟨i + 1, by omega⟩) - chiVal χ (x ⟨i, by omega⟩)) /
      (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩)|
  else 0

private lemma cellChiH1_nonneg {N : ℕ} (x : Fin (N + 1) → ℝ) (χ : H10Unit) (i : ℕ) :
    0 ≤ cellChiH1 x χ i := by unfold cellChiH1; split_ifs <;> positivity

private lemma sum_cellChiH1_sq_eq {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (hx0 : x 0 = 0)
    (hx1 : x (Fin.last N) = 1) {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1) :
    ∑ i ∈ Finset.range N, (cellChiH1 x χ i) ^ 2 = h1SemiNormSq (χ : H1Unit) := by
  rw [h1SemiNormSq_eq_sum_mesh hx hx0 hx1,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ (cellChiH1 x χ i) ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x ⟨k.1, by omega⟩ < x ⟨k.1 + 1, by omega⟩ :=
    hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
  have hgrad : TauCeti.W1p.gradient (χ : H1Unit)
      =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun _ ↦ (chiVal χ (x k.succ) - chiVal χ (x k.castSucc)) / (x k.succ - x k.castSucc) := by
    rw [mem_feSpace_eq_lagrangeInterp hx hx0 hx1 hχ,
      show (fun t ↦ contRep (χ : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)) = chiVal χ from
        funext fun t ↦ (chiVal_def χ t).symm]
    exact gradient_lagrangeInterpH1_ae_on_Ioo hx hx0 hx1 (chiVal χ) k
  have hcongr : ∫ t in x k.castSucc..x k.succ, (TauCeti.W1p.gradient (χ : H1Unit) t) ^ 2 =
      ∫ _ in x k.castSucc..x k.succ,
        ((chiVal χ (x k.succ) - chiVal χ (x k.castSucc)) / (x k.succ - x k.castSucc)) ^ 2 := by
    refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo hlt.le ?_)
    filter_upwards [hgrad] with t ht; rw [ht]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, cellChiH1, dite_eq_left k.isLt,
    mul_pow, Real.sq_sqrt (sub_nonneg.mpr hlt.le), sq_abs]; rfl

private lemma sqrt_sum_cellChiH1_sq_le {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1)
    {s : Finset ℕ} (hs : s ⊆ Finset.range N) :
    Real.sqrt (∑ i ∈ s, (cellChiH1 x χ i) ^ 2) ≤ h1SemiNorm (χ : H1Unit) := by
  have hle : ∑ i ∈ s, (cellChiH1 x χ i) ^ 2 ≤ ∑ i ∈ Finset.range N, (cellChiH1 x χ i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ sq_nonneg _
  rw [sum_cellChiH1_sq_eq hx hx0 hx1 hχ, h1SemiNormSq_eq_sq] at hle
  simpa [Real.sqrt_sq (h1SemiNorm_nonneg (χ : H1Unit))] using Real.sqrt_le_sqrt hle

private lemma cellChiH1_le_h1SemiNorm {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1) {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1)
    {i : ℕ} (hi : i < N) : cellChiH1 x χ i ≤ h1SemiNorm (χ : H1Unit) := by
  simpa [Real.sqrt_sq (cellChiH1_nonneg x χ i)] using sqrt_sum_cellChiH1_sq_le hx hx0 hx1 hχ
    (s := {i}) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi))

private lemma right_convection_integral_eq_sum_cells {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (hx0 : x 0 = 0) (hx1 : x (Fin.last N) = 1)
    (hN : 3 * N / 4 + 1 < N) {b E₁ : ℝ → ℝ}
    (hb : ContinuousOn b (Icc (0 : ℝ) 1)) (hE₁ : ContDiffOn ℝ 1 E₁ (Icc (0 : ℝ) 1))
    {χ : H10Unit} (hχ : χ ∈ feSpace hx hx0 hx1) :
    ∫ t in (0 : ℝ)..1,
        b t * TauCeti.W1p.value (piE1H1 hN hx hx0 hx1 E₁ - contDiffOn_toH1 hE₁) t *
          TauCeti.W1p.gradient (χ : H1Unit) t =
      ∑ i ∈ Finset.range N, if hi : i < N then
        ∫ t in x ⟨i, by omega⟩..x ⟨i + 1, by omega⟩, b t * (piE1 (le_of_lt hN) x E₁ t - E₁ t) *
          ((chiVal χ (x ⟨i + 1, by omega⟩) - chiVal χ (x ⟨i, by omega⟩)) /
            (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩))
      else 0 := by
  set eH1 : H1Unit := piE1H1 hN hx hx0 hx1 E₁ - contDiffOn_toH1 hE₁
  rw [integral_zero_one_eq_sum_mesh hx hx0 hx1 (intervalIntegrable_cont_mul_lp hb
      (Lp.memLp (TauCeti.W1p.value eH1)) (Lp.memLp (TauCeti.W1p.gradient (χ : H1Unit)))),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  have hsub : Ioo (x k.castSucc) (x k.succ) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨(mesh_node_mem_Icc hx hx0 hx1 k.castSucc).1.trans_lt ht.1,
     ht.2.trans_le (mesh_node_mem_Icc hx hx0 hx1 k.succ).2⟩
  have hval : TauCeti.W1p.value eH1 =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun t ↦ piE1 (le_of_lt hN) x E₁ t - E₁ t := by
    have hv : TauCeti.W1p.value eH1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ TauCeti.W1p.value (piE1H1 hN hx hx0 hx1 E₁) t -
          TauCeti.W1p.value (contDiffOn_toH1 hE₁) t := TauCeti.W1p.value_sub_ae _ _
    have hpi : TauCeti.W1p.value (piE1H1 hN hx hx0 hx1 E₁) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        piE1 (le_of_lt hN) x E₁ := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
          (piE1H1 hN hx hx0 hx1 E₁), ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [← contRep_def] at ht
      refine ht.trans ?_
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
      exact contRep_piE1H1 hN hx hx0 hx1 E₁ ⟨t, Ioo_subset_Icc_self hmem⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv,
      ae_restrict_of_ae_restrict_of_subset hsub hpi,
      ae_restrict_of_ae_restrict_of_subset hsub (value_contDiffOn_toH1_ae hE₁)] with t h1 h2 h3
    rw [h1, h2, h3]
  have hgrad : TauCeti.W1p.gradient (χ : H1Unit)
      =ᵐ[volume.restrict (Ioo (x k.castSucc) (x k.succ))]
      fun _ ↦ (chiVal χ (x k.succ) - chiVal χ (x k.castSucc)) / (x k.succ - x k.castSucc) := by
    rw [mem_feSpace_eq_lagrangeInterp hx hx0 hx1 hχ,
      show (fun t ↦ contRep (χ : H1Unit) (projIcc (0 : ℝ) 1 zero_le_one t)) = chiVal χ from
        funext fun t ↦ (chiVal_def χ t).symm]
    exact gradient_lagrangeInterpH1_ae_on_Ioo hx hx0 hx1 (chiVal χ) k
  rw [dite_eq_left k.isLt]
  refine intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_Ioo hlt.le ?_)
  filter_upwards [hval, hgrad] with t h1 h2; rw [h1, h2]; rfl

private noncomputable def rightCellInt (τ p μ₀ μ₁ : ℝ) {N : ℕ} (hN : 3 * N / 4 + 1 ≤ N)
    (b E₁ : ℝ → ℝ) (χ : H10Unit) (i : ℕ) : ℝ :=
  ∫ t in bakhvalovNode τ p μ₀ μ₁ N i..bakhvalovNode τ p μ₀ μ₁ N (i + 1),
    b t * (piE1 hN (bakhvalovFin τ p μ₀ μ₁ N) E₁ t - E₁ t) *
      ((chiVal χ (bakhvalovNode τ p μ₀ μ₁ N (i + 1)) - chiVal χ (bakhvalovNode τ p μ₀ μ₁ N i)) /
        (bakhvalovNode τ p μ₀ μ₁ N (i + 1) - bakhvalovNode τ p μ₀ μ₁ N i))

private lemma abs_integral_b_hatFun_mul_le {N : ℕ} {xF : Fin (N + 1) → ℝ} (hx : StrictMono xF)
    (idx : Fin (N + 1)) {b : ℝ → ℝ} {a b_end c sl M_b C_c : ℝ}
    (hab : a ≤ b_end) (hb : ContinuousOn b (Icc a b_end)) (hMb : 0 ≤ M_b)
    (hb_bd : ∀ t ∈ Icc a b_end, |b t| ≤ M_b) (hc : |c| ≤ C_c) :
    |∫ t in a..b_end, b t * (c * hatFun xF idx t) * sl| ≤ M_b * C_c * |sl| * (b_end - a) := by
  refine (abs_integral_le_const_mul hab
    (((hb.mul (continuousOn_const.mul (continuous_hatFun hx idx).continuousOn)).mul
      continuousOn_const)) (C := M_b * C_c * |sl|) fun t ht ↦ ?_).trans_eq (by ring)
  simp only [Pi.mul_apply]; rw [abs_mul, abs_mul, abs_mul]
  have hhat : |hatFun xF idx t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hatFun_nonneg hx idx t], hatFun_le_one hx idx t⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hb_bd t ht)
      ((mul_le_mul_of_nonneg_left hhat (abs_nonneg _)).trans (by simpa using hc))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMb) (abs_nonneg _)

private lemma rightLayer_outer_sum_le {b : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    {p τ C_1 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC1 : 0 < C_1) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ}
      (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1)) {χ : H10Unit}
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin 2 E₁ (Icc (0 : ℝ) 1) x| ≤
          C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - x))) →
      χ ∈ feSpace
        (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
        (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) →
      ∀ {s : Finset ℕ}, s ⊆ Finset.range N →
        (∀ i ∈ s, (i + 1 ≤ 3 * N / 4 ∨ 3 * N / 4 + 2 ≤ i) ∧
          ∀ t ∈ Icc (bakhvalovNode τ p μ₀ μ₁ N i) (bakhvalovNode τ p μ₀ μ₁ N (i + 1)),
            (meshSize τ p μ₀ μ₁ N i) ^ (5 / 2 : ℝ) * Real.exp (-p * μ₁ * (1 - t)) ≤
              max ((max 2 (4 * τ / p)) ^ (5 / 2 : ℝ)) ((8 * τ / p) ^ (5 / 2 : ℝ)) *
                μ₁ ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(5 / 2 : ℝ))) →
        |∑ i ∈ s, rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ i| ≤
          C * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) * h1SemiNorm (χ : H1Unit) := by
  obtain ⟨M_b, hMb, hb_bd⟩ := exists_bound_pos_on_Icc hb
  set K_r := max ((max 2 (4 * τ / p)) ^ (5 / 2 : ℝ)) ((8 * τ / p) ^ (5 / 2 : ℝ))
  have hKr : 0 < K_r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨(1 / 8) * M_b * C_1 * K_r, by positivity, ?_⟩
  intro μ₀ μ₁ N E₁ hE₁ χ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₁2 hχ s hs_sub hs_prop
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let xN := bakhvalovNode τ p μ₀ μ₁ N; let hM := meshSize τ p μ₀ μ₁ N
  set xF := bakhvalovFin τ p μ₀ μ₁ N
  set hx := bakhvalovFin_strictMono hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set B := (1 / 8) * M_b * C_1 * K_r * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-(5 / 2 : ℝ))
  have hcell : ∀ i ∈ s,
      |rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ i| ≤ B * cellChiH1 xF χ i := by
    intro i hi
    have hi_lt : i < N := Finset.mem_range.mp (hs_sub hi)
    obtain ⟨houter_idx, hexp_bd⟩ := hs_prop i hi
    set a := xN i; set b_end := xN (i + 1); set h := hM i
    have hh_def : b_end - a = h := (meshSize_def τ p μ₀ μ₁ N i).symm
    have hh_pos := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    have hab : a < b_end := by linarith
    have hsub : Icc a b_end ⊆ Icc (0 : ℝ) 1 :=
      bakhvalov_cell_subset_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ hi_lt
    set sl := (chiVal χ b_end - chiVal χ a) / h
    have hcongr : ∫ t in a..b_end, b t * (piE1 (by omega : 3 * N / 4 + 1 ≤ N) xF E₁ t - E₁ t) * sl =
        ∫ t in a..b_end, b t * ((E₁ a + ((E₁ b_end - E₁ a) / h) * (t - a)) - E₁ t) * sl := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab.le] at ht
      have hside : t ≤ xF ⟨3 * N / 4, by omega⟩ ∨ xF ⟨3 * N / 4 + 2, by omega⟩ ≤ t :=
        houter_idx.imp
          (fun hle ↦ ht.2.trans (by
            simpa only [xF, bakhvalovFin_apply] using hx.monotone
              (show (⟨i + 1, by omega⟩ : Fin (N + 1)) ≤ ⟨3 * N / 4, by omega⟩ from
                Fin.mk_le_mk.mpr hle)))
          (fun hge ↦ (show xF ⟨3 * N / 4 + 2, by omega⟩ ≤ a by
            simpa only [xF, bakhvalovFin_apply] using hx.monotone
              (show (⟨3 * N / 4 + 2, by omega⟩ : Fin (N + 1)) ≤ ⟨i, by omega⟩ from
                Fin.mk_le_mk.mpr hge)).trans ht.1)
      have houter := piE1_eq_lagrangeInterp_of_outer (by omega : 3 * N / 4 + 2 ≤ N) hx E₁ hside
      have ht' : t ∈ Icc (xF (⟨i, hi_lt⟩ : Fin N).castSucc) (xF (⟨i, hi_lt⟩ : Fin N).succ) := by
        simpa only [Fin.castSucc_mk, Fin.succ_mk, xF, bakhvalovFin_apply, a, b_end, xN] using ht
      have hlag := lagrangeInterp_eq_on_Icc hx E₁ ⟨i, hi_lt⟩ ht'
      simp only [Fin.castSucc_mk, Fin.succ_mk, bakhvalovFin_apply, a, b_end, xN, hh_def] at hlag
      rw [houter, hlag]
    rw [show rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ i =
      ∫ t in a..b_end, b t * (piE1 (by omega : 3 * N / 4 + 1 ≤ N) xF E₁ t - E₁ t) * sl by
        simp only [rightCellInt, xF, a, b_end, xN, sl, hh_def], hcongr]
    have h1 := abs_integral_b_linearErr_mul_le hab hp hμ₁ (hb.mono hsub) (hE₁.mono hsub) hMb.le
      hC1.le (fun t ht ↦ hb_bd t (hsub ht)) (sl := sl) fun t ht ↦ by
        rw [iteratedDeriv_eq_iteratedDerivWithin_unit (Ioo_subset_Icc_self.trans hsub) ht]
        exact hE₁2 t (hsub (Ioo_subset_Icc_self ht))
    rw [hh_def] at h1
    have hcH1 : cellChiH1 xF χ i = Real.sqrt h * |sl| := by
      simp only [cellChiH1, dite_eq_left hi_lt, xF, bakhvalovFin_apply, a, b_end, xN, sl, hh_def]
    have hrew : M_b * ((1 / 8) * h ^ 2 *
          (C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - b_end)))) * |sl| * h =
        ((1 / 8) * M_b * C_1 * μ₁ ^ 2 *
          (h ^ (5 / 2 : ℝ) * Real.exp (-p * μ₁ * (1 - b_end)))) * cellChiH1 xF χ i := by
      rw [hcH1]; dsimp only [h, hM]
      rw [rpow_five_halves_eq hh_pos.le]
      have hs := Real.mul_self_sqrt hh_pos.le
      linear_combination (1 / 8) * M_b * C_1 * μ₁ ^ 2 *
        Real.exp (-p * μ₁ * (1 - b_end)) * |sl| * (meshSize τ p μ₀ μ₁ N i) ^ 2 * hs.symm
    refine (h1.trans_eq hrew).trans (mul_le_mul_of_nonneg_right ?_ (cellChiH1_nonneg _ _ _))
    refine (mul_le_mul_of_nonneg_left (hexp_bd b_end (right_mem_Icc.mpr hab.le))
      (by positivity : 0 ≤ (1 / 8) * M_b * C_1 * μ₁ ^ 2)).trans_eq ?_
    have hμ_tau := sq_mul_rpow_neg_five_halves hμ₁
    simp only [B, K_r]
    linear_combination (1 / 8) * M_b * C_1 * K_r * (N : ℝ) ^ (-(5 / 2 : ℝ)) * hμ_tau
  have hcs := ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)).trans
    (sum_mul_le_const_sqrt_N hs_sub (B := B) (by positivity)
      (fun _ _ ↦ ⟨by positivity, le_rfl⟩) (fun i _ ↦ cellChiH1_nonneg _ _ i))
  have hBN : B * Real.sqrt (N : ℝ) =
      (1 / 8) * M_b * C_1 * K_r * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) := by
    rw [show B * Real.sqrt (N : ℝ) = (1 / 8) * M_b * C_1 * K_r * (Real.sqrt μ₁)⁻¹ *
      ((N : ℝ) ^ (-(5 / 2 : ℝ)) * Real.sqrt (N : ℝ)) by simp only [B]; ring,
      rpow_neg_five_halves_mul_sqrt (by omega : 0 < N)]
  exact hcs.trans ((mul_le_mul_of_nonneg_left
    (sqrt_sum_cellChiH1_sq_le hx (bakhvalovFin_zero _ _ _ _ _) (bakhvalovFin_last _ _ _ _ hN)
      hχ hs_sub)
    (by positivity : 0 ≤ B * Real.sqrt (N : ℝ))).trans_eq (by rw [hBN]))

private lemma integral_exp_right_le {p μ₁ a b : ℝ} (hp : 0 < p) (hμ₁ : 0 < μ₁) :
    ∫ t in a..b, Real.exp (-2 * p * μ₁ * (1 - t)) ≤
      (2 * p * μ₁)⁻¹ * Real.exp (-2 * p * μ₁ * (1 - b)) := by
  set c : ℝ := 2 * p * μ₁; have hc : 0 < c := by positivity
  set F : ℝ → ℝ := fun t ↦ c⁻¹ * Real.exp (-c * (1 - t))
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt F (Real.exp (-2 * p * μ₁ * (1 - t))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ -c * (1 - s)) c t := by
      simpa using (((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (-c))
    convert (h1.exp).const_mul c⁻¹ using 1; simp only [c]; field_simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t ↦ Real.exp (-2 * p * μ₁ * (1 - t))).intervalIntegrable a b)]
  simp only [F, c]
  have hpos : 0 ≤ (2 * p * μ₁)⁻¹ * Real.exp (-(2 * p * μ₁) * (1 - a)) := by positivity
  rw [show -(2 * p * μ₁) * (1 - b) = -2 * p * μ₁ * (1 - b) by ring]; linarith

private lemma rightLayer_Gamma2_le {b : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    {p τ C_1 : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC1 : 0 < C_1) :
    ∃ C > 0, ∀ {μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ}
      (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1)) {χ : H10Unit}
      (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁) (hN : 16 ≤ N) (hdiv4 : 4 ∣ N)
      (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹) (hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      (∀ k ≤ 2, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) x| ≤
          C_1 * μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x))) →
      χ ∈ feSpace
        (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁)
        (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) →
      |rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ (3 * N / 4) +
        rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ (3 * N / 4 + 1)| ≤
        C * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) * h1SemiNorm (χ : H1Unit) := by
  obtain ⟨M_b, hMb, hb_bd⟩ := exists_bound_pos_on_Icc hb
  set C2a : ℝ := M_b * C_1 * (Real.sqrt (4 * τ / p) + (5 : ℝ) ^ τ / Real.sqrt (2 * p))
  set C2b : ℝ := M_b * C_1 * ((1 / 8) * (8 * τ / p) ^ (5 / 2 : ℝ) +
    (5 : ℝ) ^ τ * Real.sqrt (τ / p))
  refine ⟨C2a + C2b, by positivity, ?_⟩
  intro μ₀ μ₁ N E₁ hE₁ χ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₁_bd hχ
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h16 : 16 ≤ μ₁ := mu_ge_sixteen_of_inv_le hN hμ₁ hinv₁
  let xN := bakhvalovNode τ p μ₀ μ₁ N; let hM := meshSize τ p μ₀ μ₁ N
  set xF := bakhvalovFin τ p μ₀ μ₁ N
  set hx := bakhvalovFin_strictMono hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N; set hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  set j := 3 * N / 4; have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_52_to_2 := rpow_neg_five_halves_le_zpow_neg_two h1N
  have hN_tau_to_2 : (N : ℝ) ^ (-τ) ≤ (N : ℝ) ^ (-2 : ℤ) :=
    (rpow_neg_tau_le_neg_five_halves h1N hτ).trans hN_52_to_2
  have hmu_tau_to_2 : μ₁ ^ (-τ) ≤ (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) := by
    have h1 := rpow_neg_tau_le_neg_five_halves (by linarith : (1 : ℝ) ≤ μ₁) hτ
    rw [rpow_neg_five_halves_eq hμ₁, zpow_neg,
      show μ₁ ^ (2 : ℤ) = μ₁ ^ (2 : ℕ) from zpow_natCast μ₁ 2] at h1
    have hinv_sq : (μ₁ ^ (2 : ℕ))⁻¹ ≤ (N : ℝ) ^ (-2 : ℤ) := by
      rw [zpow_neg, show (N : ℝ) ^ (2 : ℤ) = (N : ℝ) ^ (2 : ℕ) from zpow_natCast (N : ℝ) 2,
        ← inv_pow, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hinv₁ 2
    exact h1.trans (mul_le_mul_of_nonneg_left hinv_sq (by positivity))
  have hcell1 : |rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ j| ≤
      C2a * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) * cellChiH1 xF χ j := by
    set a := xN j; set b_end := xN (j + 1); set h := hM j
    have hh_def : b_end - a = h := (meshSize_def τ p μ₀ μ₁ N j).symm
    have hh_pos := meshSize_pos (i := j) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    have hab : a < b_end := by linarith
    have hsub : Icc a b_end ⊆ Icc (0 : ℝ) 1 :=
      bakhvalov_cell_subset_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)
    have hpi_eq : ∀ t ∈ Icc a b_end,
        piE1 (by omega : j + 1 ≤ N) xF E₁ t = E₁ a * hatFun xF ⟨j, by omega⟩ t := by
      intro t ht
      have ht' : t ∈ Icc (xF (⟨j, by omega⟩ : Fin N).castSucc)
          (xF (⟨j, by omega⟩ : Fin N).succ) := by
        simpa only [Fin.castSucc_mk, Fin.succ_mk, xF, bakhvalovFin_apply, a, b_end, xN] using ht
      have hs1 : (⟨3 * N / 4 + 1, by omega⟩ : Fin (N + 1)) = (⟨j, by omega⟩ : Fin N).succ := by
        ext; simp [j]
      rw [piE1_def, lagrangeInterp_eq_on_Icc hx E₁ ⟨j, by omega⟩ ht', projE1_def, hs1]
      change E₁ (xF (⟨j, by omega⟩ : Fin N).castSucc) +
          (E₁ (xF (⟨j, by omega⟩ : Fin N).succ) - E₁ (xF (⟨j, by omega⟩ : Fin N).castSucc)) /
            (xF (⟨j, by omega⟩ : Fin N).succ - xF (⟨j, by omega⟩ : Fin N).castSucc) *
            (t - xF (⟨j, by omega⟩ : Fin N).castSucc) -
          E₁ (xF (⟨j, by omega⟩ : Fin N).succ) * hatFun xF (⟨j, by omega⟩ : Fin N).succ t =
        E₁ a * hatFun xF (⟨j, by omega⟩ : Fin N).castSucc t
      rw [hatFun_eq_left_on_Icc ⟨j, by omega⟩ ht', hatFun_eq_right_on_Icc hx ⟨j, by omega⟩ ht']
      simp only [Fin.castSucc_mk, Fin.succ_mk, xF, bakhvalovFin_apply, a, b_end, xN, hh_def]
      have hne : h ≠ 0 := hh_pos.ne'
      field_simp [hne]; linear_combination E₁ a * hh_def.symm
    set sl := (chiVal χ b_end - chiVal χ a) / h
    have hcongr : rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ j =
        (∫ t in a..b_end, b t * (E₁ a * hatFun xF ⟨j, by omega⟩ t) * sl) -
          (∫ t in a..b_end, b t * E₁ t * sl) := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans (intervalIntegral.integral_sub
        (continuousOn_mul_const_intervalIntegrable hab.le ((hb.mono hsub).mul
          (continuousOn_const.mul (continuous_hatFun hx ⟨j, by omega⟩).continuousOn)))
        (continuousOn_mul_const_intervalIntegrable hab.le
          ((hb.mono hsub).mul (hE₁.continuousOn.mono hsub))))
      rw [uIcc_of_le hab.le] at ht
      simp only [xF, a, b_end, xN, sl, hh_def]; rw [hpi_eq t ht]; ring
    rw [hcongr]
    have hE1_a : |E₁ a| ≤ C_1 * μ₁ ^ (-τ) := by
      have h0 := hE₁_bd 0 (by norm_num) a (hsub (left_mem_Icc.mpr hab.le))
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one] at h0
      rwa [exp_neg_right_transition (μ₀ := μ₀) hp hN hdiv4 hμ₁ hinv₁] at h0
    have hcH1 : cellChiH1 xF χ j = Real.sqrt h * |sl| := by
      simp only [cellChiH1, dite_eq_left (by omega : j < N), xF, bakhvalovFin_apply, a, b_end, xN,
        sl, hh_def]
    have hpart1 : |∫ t in a..b_end, b t * (E₁ a * hatFun xF ⟨j, by omega⟩ t) * sl| ≤
        (M_b * C_1 * Real.sqrt (4 * τ / p)) * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) *
          cellChiH1 xF χ j := by
      have hi1 := abs_integral_b_hatFun_mul_le hx ⟨j, by omega⟩ hab.le (hb.mono hsub) hMb.le
        (fun t ht ↦ hb_bd t (hsub ht)) hE1_a (sl := sl)
      rw [hh_def] at hi1
      have hsq_h : Real.sqrt h ≤ Real.sqrt (4 * τ / p) := by
        simpa using Real.sqrt_le_sqrt ((meshSize_three_quarters_bounds (μ₀ := μ₀)
          hp (by linarith : (0 : ℝ) ≤ τ) hN hdiv4 hμ₁ hinv₁).2.trans
          (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h1N) (by positivity)))
      have hrew1 : M_b * (C_1 * μ₁ ^ (-τ)) * |sl| * h =
          (M_b * C_1 * Real.sqrt h * μ₁ ^ (-τ)) * cellChiH1 xF χ j := by
        rw [hcH1]; dsimp only [h, hM]
        linear_combination M_b * C_1 * μ₁ ^ (-τ) * |sl| * (Real.mul_self_sqrt hh_pos.le).symm
      refine (hi1.trans_eq hrew1).trans (mul_le_mul_of_nonneg_right ?_ (cellChiH1_nonneg _ _ _))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsq_h (by positivity)) hmu_tau_to_2
        (Real.rpow_nonneg hμ₁.le (-τ)) (by positivity)).trans_eq (by ring)
    have hpart2 : |∫ t in a..b_end, b t * E₁ t * sl| ≤
        (M_b * C_1 * (5 : ℝ) ^ τ / Real.sqrt (2 * p)) * (Real.sqrt μ₁)⁻¹ *
          (N : ℝ) ^ (-2 : ℤ) * cellChiH1 xF χ j := by
      have hi2 : |∫ t in a..b_end, b t * E₁ t * sl| ≤ (M_b * |sl|) * ∫ t in a..b_end, |E₁ t| := by
        refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hab.le
          (continuousOn_mul_const_intervalIntegrable hab.le
            ((hb.mono hsub).mul (hE₁.continuousOn.mono hsub))).norm
          (((hE₁.continuousOn.mono hsub).norm.const_mul (M_b * |sl|)).mono
            (by rw [uIcc_of_le hab.le])).intervalIntegrable fun t ht ↦ ?_
        rw [abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb_bd t (hsub ht))
          (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
      have hcs_e := integral_abs_le_sqrt_mul_sqrt_sq hab.le (hE₁.continuousOn.mono hsub)
      rw [hh_def] at hcs_e
      have hsq_int : ∫ t in a..b_end, (E₁ t) ^ 2 ≤
          C_1 ^ 2 * ((2 * p * μ₁)⁻¹ * Real.exp (-2 * p * μ₁ * (1 - b_end))) := by
        refine (intervalIntegral.integral_mono_on hab.le
          (((hE₁.continuousOn.mono hsub).pow 2).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
          (((by fun_prop : Continuous fun t ↦ Real.exp (-2 * p * μ₁ * (1 - t))).const_mul
            (C_1 ^ 2)).intervalIntegrable a b_end) fun t ht ↦ ?_).trans ?_
        · have h0 := hE₁_bd 0 (by norm_num) t (hsub ht)
          simp only [iteratedDerivWithin_zero, pow_zero, mul_one] at h0
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h0 2
          rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hsq; exact hsq.trans_eq (by ring_nf)
        · rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_exp_right_le hp hμ₁) (sq_nonneg C_1)
      have hsqrt_e : Real.sqrt (∫ t in a..b_end, (E₁ t) ^ 2) ≤
          (C_1 / Real.sqrt (2 * p)) * (Real.sqrt μ₁)⁻¹ * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-2 : ℤ)) := by
        have h1 := Real.sqrt_le_sqrt hsq_int
        have hexp_sq : Real.exp (-2 * p * μ₁ * (1 - b_end)) =
            (Real.exp (-p * μ₁ * (1 - b_end))) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
        rw [Real.sqrt_mul (sq_nonneg C_1), Real.sqrt_sq hC1.le, Real.sqrt_mul (by positivity),
          Real.sqrt_inv, show 2 * p * μ₁ = (2 * p) * μ₁ by ring, Real.sqrt_mul (by positivity),
          mul_inv, hexp_sq, Real.sqrt_sq (Real.exp_pos _).le] at h1
        have hexp_b := (exp_neg_right_transition_next (μ₀ := μ₀) hp (by linarith) hN hdiv4 hμ₁
          hinv₁).trans (mul_le_mul_of_nonneg_left hN_tau_to_2 (by positivity))
        dsimp only [b_end, xN, j] at h1 hexp_b
        exact (h1.trans_eq (by rw [div_eq_mul_inv]; ring)).trans (mul_le_mul_of_nonneg_left hexp_b
          (by positivity : 0 ≤ (C_1 / Real.sqrt (2 * p)) * (Real.sqrt μ₁)⁻¹))
      exact hi2.trans ((mul_le_mul_of_nonneg_left
        (hcs_e.trans (mul_le_mul_of_nonneg_left hsqrt_e (Real.sqrt_nonneg _)))
        (by positivity : 0 ≤ M_b * |sl|)).trans_eq (by rw [hcH1]; ring))
    exact ((abs_sub _ _).trans (add_le_add hpart1 hpart2)).trans_eq (by simp only [C2a]; ring)
  have hcell2 : |rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ (j + 1)| ≤
      C2b * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) * cellChiH1 xF χ (j + 1) := by
    set a2 := xN (j + 1); set b2 := xN (j + 2); set h2 := hM (j + 1)
    have hh2_def : b2 - a2 = h2 := (meshSize_def τ p μ₀ μ₁ N (j + 1)).symm
    have hh2_pos := meshSize_pos (i := j + 1) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
    have hab2 : a2 < b2 := by linarith
    have hsub2 : Icc a2 b2 ⊆ Icc (0 : ℝ) 1 :=
      bakhvalov_cell_subset_Icc hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁ (by omega)
    have hpi2_eq : ∀ t ∈ Icc a2 b2,
        piE1 (by omega : j + 1 ≤ N) xF E₁ t =
          (E₁ a2 + ((E₁ b2 - E₁ a2) / h2) * (t - a2)) -
            E₁ a2 * hatFun xF ⟨j + 1, by omega⟩ t := by
      intro t ht
      have ht' : t ∈ Icc (xF ⟨j + 1, by omega⟩) (xF ⟨j + 1 + 1, by omega⟩) := by
        simpa only [xF, bakhvalovFin_apply, a2, b2, xN] using ht
      rw [piE1_def, lagrangeInterp_eq_on_Icc hx E₁ ⟨j + 1, by omega⟩ ht', projE1_def]
      simp only [Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc, xF, bakhvalovFin_apply, a2, b2, xN,
        hh2_def, j]
    set sl2 := (chiVal χ b2 - chiVal χ a2) / h2
    have hcongr2 : rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ (j + 1) =
        (∫ t in a2..b2, b t * ((E₁ a2 + ((E₁ b2 - E₁ a2) / h2) * (t - a2)) - E₁ t) * sl2) -
          (∫ t in a2..b2, b t * (E₁ a2 * hatFun xF ⟨j + 1, by omega⟩ t) * sl2) := by
      refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans (intervalIntegral.integral_sub
        (continuousOn_mul_const_intervalIntegrable hab2.le ((hb.mono hsub2).mul
          ((by fun_prop : ContinuousOn (fun t ↦ E₁ a2 + ((E₁ b2 - E₁ a2) / h2) * (t - a2))
            (Icc a2 b2)).sub (hE₁.continuousOn.mono hsub2))))
        (continuousOn_mul_const_intervalIntegrable hab2.le ((hb.mono hsub2).mul
          (continuousOn_const.mul (continuous_hatFun hx ⟨j + 1, by omega⟩).continuousOn))))
      rw [uIcc_of_le hab2.le] at ht
      simp only [xF, a2, b2, xN, sl2, hh2_def]; rw [hpi2_eq t ht]; ring
    rw [hcongr2]
    have hcH1 : cellChiH1 xF χ (j + 1) = Real.sqrt h2 * |sl2| := by
      simp only [cellChiH1, dite_eq_left (by omega : j + 1 < N), xF, bakhvalovFin_apply, a2, b2,
        xN, sl2, hh2_def]
    have hpart2a :
        |∫ t in a2..b2, b t * ((E₁ a2 + ((E₁ b2 - E₁ a2) / h2) * (t - a2)) - E₁ t) * sl2| ≤
        ((1 / 8) * M_b * C_1 * (8 * τ / p) ^ (5 / 2 : ℝ)) * (Real.sqrt μ₁)⁻¹ *
          (N : ℝ) ^ (-2 : ℤ) * cellChiH1 xF χ (j + 1) := by
      have hi1 := abs_integral_b_linearErr_mul_le hab2 hp hμ₁ (hb.mono hsub2) (hE₁.mono hsub2)
        hMb.le hC1.le (fun t ht ↦ hb_bd t (hsub2 ht)) (sl := sl2) fun t ht ↦ by
          rw [iteratedDeriv_eq_iteratedDerivWithin_unit (Ioo_subset_Icc_self.trans hsub2) ht]
          exact hE₁_bd 2 le_rfl t (hsub2 (Ioo_subset_Icc_self ht))
      rw [hh2_def] at hi1
      have hL3 := bakhvalov_meshSize_pow_mul_exp_right (m := 5 / 2) (μ₀ := μ₀) (i := j + 1)
        hp hN hdiv4 hμ₁ hinv₁ (by norm_num) hτ (by omega : 3 * N / 4 + 1 ≤ j + 1)
        (by omega : j + 1 ≤ N - 1)
      have hrew : M_b * ((1 / 8) * h2 ^ 2 *
            (C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - b2)))) * |sl2| * h2 =
          ((1 / 8) * M_b * C_1 * μ₁ ^ 2 *
            (h2 ^ (5 / 2 : ℝ) * Real.exp (-p * μ₁ * (1 - b2)))) * cellChiH1 xF χ (j + 1) := by
        rw [hcH1]; dsimp only [h2, hM]
        rw [rpow_five_halves_eq hh2_pos.le]
        linear_combination (1 / 8) * M_b * C_1 * μ₁ ^ 2 * Real.exp (-p * μ₁ * (1 - b2)) * |sl2| *
          (meshSize τ p μ₀ μ₁ N (j + 1)) ^ 2 * (Real.mul_self_sqrt hh2_pos.le).symm
      refine (hi1.trans_eq hrew).trans (mul_le_mul_of_nonneg_right ?_ (cellChiH1_nonneg _ _ _))
      refine (mul_le_mul_of_nonneg_left hL3
        (by positivity : 0 ≤ (1 / 8) * M_b * C_1 * μ₁ ^ 2)).trans ?_
      rw [show (1 / 8) * M_b * C_1 * μ₁ ^ 2 *
          ((8 * τ / p) ^ (5 / 2 : ℝ) * μ₁ ^ (-(5 / 2 : ℝ)) * (N : ℝ) ^ (-(5 / 2 : ℝ))) =
        ((1 / 8) * M_b * C_1 * (8 * τ / p) ^ (5 / 2 : ℝ)) *
          (μ₁ ^ 2 * μ₁ ^ (-(5 / 2 : ℝ))) * (N : ℝ) ^ (-(5 / 2 : ℝ)) by ring,
        sq_mul_rpow_neg_five_halves hμ₁]
      exact mul_le_mul_of_nonneg_left hN_52_to_2
        (by positivity : 0 ≤ ((1 / 8) * M_b * C_1 * (8 * τ / p) ^ (5 / 2 : ℝ)) * (Real.sqrt μ₁)⁻¹)
    have hE1_a2 : |E₁ a2| ≤ C_1 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ)) := by
      have h0 := hE₁_bd 0 (by norm_num) a2 (hsub2 (left_mem_Icc.mpr hab2.le))
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left
        (exp_neg_right_transition_next (μ₀ := μ₀) hp (by linarith) hN hdiv4 hμ₁ hinv₁) hC1.le)
    have hpart2b : |∫ t in a2..b2, b t * (E₁ a2 * hatFun xF ⟨j + 1, by omega⟩ t) * sl2| ≤
        (M_b * C_1 * (5 : ℝ) ^ τ * Real.sqrt (τ / p)) * (Real.sqrt μ₁)⁻¹ *
          (N : ℝ) ^ (-2 : ℤ) * cellChiH1 xF χ (j + 1) := by
      have hi2 := abs_integral_b_hatFun_mul_le hx ⟨j + 1, by omega⟩ hab2.le (hb.mono hsub2) hMb.le
        (fun t ht ↦ hb_bd t (hsub2 ht)) hE1_a2 (sl := sl2)
      rw [hh2_def] at hi2
      have hsq_h2 : Real.sqrt h2 ≤ Real.sqrt (τ / p) * (Real.sqrt μ₁)⁻¹ := by
        rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (meshSize_three_quarters_add_one_bounds (μ₀ := μ₀)
          hp (by linarith : (0 : ℝ) ≤ τ) hN hdiv4 hμ₁ hinv₁).2
      have hrew2 : M_b * (C_1 * ((5 : ℝ) ^ τ * (N : ℝ) ^ (-τ))) * |sl2| * h2 =
          (M_b * C_1 * (5 : ℝ) ^ τ * Real.sqrt h2 * (N : ℝ) ^ (-τ)) * cellChiH1 xF χ (j + 1) := by
        rw [hcH1]; dsimp only [h2, hM]
        linear_combination M_b * C_1 * (5 : ℝ) ^ τ * (N : ℝ) ^ (-τ) * |sl2| *
          (Real.mul_self_sqrt hh2_pos.le).symm
      refine (hi2.trans_eq hrew2).trans (mul_le_mul_of_nonneg_right ?_ (cellChiH1_nonneg _ _ _))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsq_h2 (by positivity)) hN_tau_to_2
        (Real.rpow_nonneg hN_pos.le (-τ)) (by positivity)).trans_eq (by ring)
    exact ((abs_sub _ _).trans (add_le_add hpart2a hpart2b)).trans_eq (by simp only [C2b]; ring)
  have h1_norm := hcell1.trans (mul_le_mul_of_nonneg_left
    (cellChiH1_le_h1SemiNorm hx hx0 hx1 hχ (by omega : j < N)) (by positivity))
  have h2_norm := hcell2.trans (mul_le_mul_of_nonneg_left
    (cellChiH1_le_h1SemiNorm hx hx0 hx1 hχ (by omega : j + 1 < N)) (by positivity))
  exact ((abs_add_le _ _).trans (add_le_add h1_norm h2_norm)).trans_eq (by ring)

/-- **Right-Layer Convection Error** (Lemma 9): under `τ ≥ 5/2`, `b ∈ C([0, 1])`,
`E₁ ∈ C²([0, 1])` with layer bounds `|E₁^{(k)}(x)| ≤ C_1 μ₁^k exp(-p μ₁ (1 - x))` (`k ≤ 2`), and
`ε₂ / √(ε₁ μ₁) ≤ C_lam √ε₂`, `|-ε₂ ∫₀¹ b (Π_{E₁} E₁ - E₁) χ'| ≤ C √ε₂ N⁻² ‖χ‖_E`
for all `χ ∈ V^N`. -/
theorem termV_rightLayer_convection_le {b : ℝ → ℝ} (hb : ContinuousOn b (Icc (0 : ℝ) 1))
    {p τ C_1 C_lam : ℝ} (hp : 0 < p) (hτ : 5 / 2 ≤ τ) (hC1 : 0 < C_1) (hClam : 0 < C_lam) :
    ∃ C > 0, ∀ {ε₁ ε₂ μ₀ μ₁ : ℝ} {N : ℕ} {E₁ : ℝ → ℝ}
      (hE₁ : ContDiffOn ℝ 2 E₁ (Icc (0 : ℝ) 1)) {χ : H10Unit},
      0 < ε₁ → 0 < ε₂ → ∀ (hμ₀ : 0 < μ₀) (hμ₁ : 0 < μ₁)
      (hN : 16 ≤ N) (hdiv4 : 4 ∣ N) (hμ₁₀ : μ₁⁻¹ ≤ μ₀⁻¹) (hinv₀ : μ₀⁻¹ ≤ (N : ℝ)⁻¹)
      (hσ₀ : sigma τ p μ₀ ≤ 1 / 4) (hσ₁ : sigma τ p μ₁ ≤ 1 / 4),
      ε₂ * (Real.sqrt (ε₁ * μ₁))⁻¹ ≤ C_lam * Real.sqrt ε₂ →
      (∀ k ≤ 2, ∀ x ∈ Icc (0 : ℝ) 1,
        |iteratedDerivWithin k E₁ (Icc (0 : ℝ) 1) x| ≤
          C_1 * μ₁ ^ k * Real.exp (-p * μ₁ * (1 - x))) →
      χ ∈ feSpace
        (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ (hμ₁₀.trans hinv₀)
          hσ₀ hσ₁)
        (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) →
      |-(ε₂ * ∫ t in (0 : ℝ)..1,
          b t * TauCeti.W1p.value
            (piE1H1 (by omega : 3 * N / 4 + 1 < N)
              (bakhvalovFin_strictMono hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀
                (hμ₁₀.trans hinv₀) hσ₀ hσ₁)
              (bakhvalovFin_zero τ p μ₀ μ₁ N) (bakhvalovFin_last τ p μ₀ μ₁ hN) E₁ -
              contDiffOn_toH1 (hE₁.of_le (by norm_num))) t *
            TauCeti.W1p.gradient (χ : H1Unit) t)| ≤
        C * Real.sqrt ε₂ * (N : ℝ) ^ (-2 : ℤ) * energyNorm ε₁ (χ : H1Unit) := by
  obtain ⟨C₁, hC₁, hOut⟩ := rightLayer_outer_sum_le hb hp hτ hC1
  obtain ⟨C₂, hC₂, hG2⟩ := rightLayer_Gamma2_le hb hp hτ hC1
  refine ⟨(2 * C₁ + C₂) * C_lam, by positivity, ?_⟩
  intro ε₁ ε₂ μ₀ μ₁ N E₁ hE₁ χ hε₁ hε₂ hμ₀ hμ₁ hN hdiv4 hμ₁₀ hinv₀ hσ₀ hσ₁ hε₂_lam hE₁_bd hχ
  have hinv₁ : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hμ₁₀.trans hinv₀
  have hτ1 : 1 ≤ τ := by linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h16 : 16 ≤ μ₁ := mu_ge_sixteen_of_inv_le hN hμ₁ hinv₁
  set xF := bakhvalovFin τ p μ₀ μ₁ N
  set hx := bakhvalovFin_strictMono hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
  set hx0 := bakhvalovFin_zero τ p μ₀ μ₁ N; set hx1 := bakhvalovFin_last τ p μ₀ μ₁ hN
  rw [abs_neg, abs_mul, abs_of_pos hε₂,
    right_convection_integral_eq_sum_cells hx hx0 hx1 (by omega) hb (hE₁.of_le one_le_two) hχ]
  set f := rightCellInt τ p μ₀ μ₁ (by omega : 3 * N / 4 + 1 ≤ N) b E₁ χ
  have hI_eq : (∑ i ∈ Finset.range N, if hi : i < N then
      ∫ t in xF ⟨i, by omega⟩..xF ⟨i + 1, by omega⟩,
        b t * (piE1 (by omega : 3 * N / 4 + 1 ≤ N) xF E₁ t - E₁ t) *
          ((chiVal χ (xF ⟨i + 1, by omega⟩) - chiVal χ (xF ⟨i, by omega⟩)) /
            (xF ⟨i + 1, by omega⟩ - xF ⟨i, by omega⟩)) else 0) = ∑ i ∈ Finset.range N, f i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [dite_eq_left (Finset.mem_range.mp hi)]
      simp only [f, rightCellInt, xF, bakhvalovFin_apply]
  have hsplit : ∑ i ∈ Finset.range N, f i = (∑ i ∈ Finset.range (3 * N / 4), f i) +
      (f (3 * N / 4) + f (3 * N / 4 + 1)) + ∑ i ∈ Finset.Ico (3 * N / 4 + 2) N, f i := by
    have c1 := Finset.sum_Ico_consecutive f (by omega : 0 ≤ 3 * N / 4) (by omega : 3 * N / 4 ≤ N)
    have c2 := Finset.sum_eq_sum_Ico_succ_bot (by omega : 3 * N / 4 < N) f
    have c3 := Finset.sum_eq_sum_Ico_succ_bot (by omega : 3 * N / 4 + 1 < N) f
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]; linarith
  have hG1 := hOut hE₁ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ (fun x hx' ↦ hE₁_bd 2 le_rfl x hx')
    hχ (s := Finset.range (3 * N / 4)) (Finset.range_mono (by omega : 3 * N / 4 ≤ N)) fun i hi ↦ by
      have hi_lt : i < 3 * N / 4 := Finset.mem_range.mp hi
      refine ⟨Or.inl (by omega), fun t ht ↦ ?_⟩
      have hb_le : bakhvalovNode τ p μ₀ μ₁ N (i + 1) ≤ bakhvalovNode τ p μ₀ μ₁ N (3 * N / 4) := by
        simpa only [xF, bakhvalovFin_apply] using hx.monotone
          (show (⟨i + 1, by omega⟩ : Fin (N + 1)) ≤ ⟨3 * N / 4, by omega⟩ from
            Fin.mk_le_mk.mpr (by omega))
      have hexp : Real.exp (-p * μ₁ * (1 - t)) ≤ μ₁ ^ (-(5 / 2 : ℝ)) := by
        refine ((exp_neg_right_mono hp hμ₁ (ht.2.trans hb_le)).trans ?_).trans
          (rpow_neg_tau_le_neg_five_halves (by linarith : (1 : ℝ) ≤ μ₁) hτ)
        rw [exp_neg_right_transition (μ₀ := μ₀) hp hN hdiv4 hμ₁ hinv₁]
      have hh_ub := meshSize_le_inv_N (i := i) hp (by linarith) hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁
        hσ₀ hσ₁ (by omega : i < N)
      have hh_pos := meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁
      have hh_pow : (meshSize τ p μ₀ μ₁ N i) ^ (5 / 2 : ℝ) ≤
          max ((max 2 (4 * τ / p)) ^ (5 / 2 : ℝ)) ((8 * τ / p) ^ (5 / 2 : ℝ)) *
            (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
        refine (Real.rpow_le_rpow hh_pos.le hh_ub (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans ?_
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hN_pos.le,
          ← Real.rpow_neg hN_pos.le]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      exact (mul_le_mul hh_pow hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hG3 := hOut hE₁ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ (fun x hx' ↦ hE₁_bd 2 le_rfl x hx')
    hχ (s := Finset.Ico (3 * N / 4 + 2) N)
    (fun _ hx' ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx').2) fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; refine ⟨Or.inr hi.1, fun t ht ↦ ?_⟩
      have hL3 := bakhvalov_meshSize_pow_mul_exp_right (m := 5 / 2) (μ₀ := μ₀) (i := i)
        hp hN hdiv4 hμ₁ hinv₁ (by norm_num) hτ (by omega : 3 * N / 4 + 1 ≤ i)
        (by omega : i ≤ N - 1)
      have hmono := mul_le_mul_of_nonneg_left (exp_neg_right_mono hp hμ₁ ht.2)
        (Real.rpow_nonneg (meshSize_pos (i := i) hp hτ1 hN hdiv4 hμ₀ hμ₁ hinv₀ hinv₁ hσ₀ hσ₁).le
          (5 / 2 : ℝ))
      exact (hmono.trans hL3).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  have hG2' := hG2 hE₁ hμ₀ hμ₁ hN hdiv4 hinv₀ hinv₁ hσ₀ hσ₁ hE₁_bd hχ
  have hsum_abs : |∑ i ∈ Finset.range N, f i| ≤
      (2 * C₁ + C₂) * (Real.sqrt μ₁)⁻¹ * (N : ℝ) ^ (-2 : ℤ) * h1SemiNorm (χ : H1Unit) := by
    rw [hsplit]
    have htri1 := abs_add_le
      ((∑ i ∈ Finset.range (3 * N / 4), f i) + (f (3 * N / 4) + f (3 * N / 4 + 1)))
      (∑ i ∈ Finset.Ico (3 * N / 4 + 2) N, f i)
    have htri2 := abs_add_le (∑ i ∈ Finset.range (3 * N / 4), f i)
      (f (3 * N / 4) + f (3 * N / 4 + 1))
    linarith
  rw [hI_eq]
  set H : ℝ := h1SemiNorm (χ : H1Unit); set N2 : ℝ := (N : ℝ) ^ (-2 : ℤ); set C12 := 2 * C₁ + C₂
  have hsq1 : (Real.sqrt ε₁)⁻¹ * Real.sqrt ε₁ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hε₁).ne'
  have hrew_eps : ε₂ * (C12 * (Real.sqrt μ₁)⁻¹ * N2 * H) =
      C12 * (ε₂ * (Real.sqrt (ε₁ * μ₁))⁻¹) * N2 * (Real.sqrt ε₁ * H) := by
    rw [Real.sqrt_mul hε₁.le, mul_inv]
    linear_combination C12 * ε₂ * (Real.sqrt μ₁)⁻¹ * N2 * H * hsq1.symm
  have hmul_lhs : C12 * (ε₂ * (Real.sqrt (ε₁ * μ₁))⁻¹) * N2 ≤ C12 * C_lam * Real.sqrt ε₂ * N2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₂_lam (by positivity : 0 ≤ C12))
      (zpow_nonneg hN_pos.le _)).trans_eq (by ring)
  exact ((mul_le_mul_of_nonneg_left hsum_abs hε₂.le).trans_eq hrew_eps).trans
    (mul_le_mul hmul_lhs (sqrt_eps1_mul_h1SemiNorm_le_energyNorm hε₁.le (χ : H1Unit))
      (mul_nonneg (Real.sqrt_nonneg _) (h1SemiNorm_nonneg _)) (by positivity))

end Papers.arxiv_2011_05631
