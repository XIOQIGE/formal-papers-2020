/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Fasondini, Sheehan Olver, Yuan Xu,
   "Orthogonal Polynomials on Planar Cubic Curves", arXiv:2011.10884v1,
   https://arxiv.org/abs/2011.10884v1, DOI: https://doi.org/10.1007/s10208-021-09540-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Papers.arxiv_2011_10884.OrthogonalBasis

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Worked Curve Families and Orthogonal Polynomial Examples

Formalizes Section 2.5 of Fasondini, Olver, and Xu,
*Orthogonal polynomials on planar cubic curves*
(`paper_OPs_cubic.tex`, lines 854–1000): the general Jacobi and
Laguerre endpoint factorizations (Eq. (2.14), Eq. (2.15)) and classical (`k = 0`) vs.
non-classical (`k > 0`) characterization, classical Laguerre bases on the cuspidal cubic
`y^2 = x^3`, classical Jacobi bases on the teardrop curve `y^2 = (1/4)(1 - x)^2(1 + x)`,
non-classical Jacobi/Laguerre bases on one- and two-component elliptic curves, and compiling
witnesses for two printed weight/norm typos in §2.5.

## Main declarations

- **General endpoint factorizations (`eq:jacnonclassw`, `eq:legnonclassw`)**:
  `cubic_jacobi_endpoint_factorization`, `cubic_laguerre_endpoint_factorization`.
- **Cuspidal cubic `y^2 = x^3` with Laguerre weights**:
  `cuspidalLaguerre_mulWeight_eq`, `cuspidalLaguerre_isOrthogonalPolyMeasure`,
  `laguerre_normSq_binomial_identity`, `laguerre_normSq_line924_erratum_counterexample`.
- **Teardrop cubic `y^2 = (1/4)(1 - x)^2(1 + x)` with Jacobi weights**:
  `teardropCubic`, `teardropCubic_natDegree`, `teardropJacobi_isOrthogonalPolyMeasure`.
- **Elliptic curve families (`y^2 = x^3 - 2x + 4` and `y^2 = x^3 - 4x`)**:
  `ellipticOneComp_laguerre_weight_identity`, `ellipticOneComp_jacobi_weight_identity`,
  `ellipticTwoComp_jacobi_weight_identity`, `ellipticTwoComp_line996_sign_counterexample`,
  `ellipticTwoComp_laguerre_weight_identity`.

## Source correspondence

- `paper_OPs_cubic.tex` §2.5 (Eq. (2.14), Eq. (2.15),
  lines 880–894): `cubic_jacobi_endpoint_factorization`, `cubic_laguerre_endpoint_factorization`.
- `paper_OPs_cubic.tex` §2.5.1 (`y^2 = x^3`, lines 902–926): `cuspidalLaguerre_mulWeight_eq`,
  `cuspidalLaguerre_isOrthogonalPolyMeasure`, `laguerre_normSq_binomial_identity`,
  `laguerre_normSq_line924_erratum_counterexample`.
- `paper_OPs_cubic.tex` §2.5.2 (teardrop curve, lines 928–954): `teardropCubic`,
  `teardropCubic_natDegree`, `teardropJacobi_isOrthogonalPolyMeasure`.
- `paper_OPs_cubic.tex` §2.5.3 (elliptic curves, lines 956–997):
  `ellipticOneComp_laguerre_weight_identity`, `ellipticOneComp_jacobi_weight_identity`,
  `ellipticTwoComp_jacobi_weight_identity`, `ellipticTwoComp_line996_sign_counterexample`,
  `ellipticTwoComp_laguerre_weight_identity`.

## Formalization notes

- **Laguerre norm integral typo (`line 924`)**: `paper_OPs_cubic.tex` prints
  `h_n^{(\alpha)} = \frac{1}{\Gamma(\alpha+1)} \int_0^\infty [L_n^{(\alpha)}(x)]^2 e^{-x} dx`
  `= \binom{n+\alpha}{n}`, omitting the weight factor `x^\alpha` inside the integral. At
  `n = 0, \alpha = 2`, the printed integral gives `1 / \Gamma(3) = 1/2 \neq 1 = \binom{2}{0}`
  (`laguerre_normSq_line924_erratum_counterexample`; true identity in
  `laguerre_normSq_binomial_identity`).
- **Elliptic two-component weight sign typo (`line 996`)**: For `y^2 = x^3 - 4x = x(x^2 - 4)` on
  `[-2, 0]` under `u = x + 1 \in [-1, 1]`, `\phi(u - 1) = (1 - u)(1 + u)(3 - u)`, so
  `\phi w_{\alpha,\beta} = w_{\alpha+1,\beta+1}(u)(3 - u) > 0` on `(-1, 1)`. Line 996 prints
  `w_{\alpha+1,\beta+1}(u - 3)`, which has the opposite sign and is negative on `(-1, 1)`
  (`ellipticTwoComp_line996_sign_counterexample`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped Topology

namespace Papers.arxiv_2011_10884

private lemma mulWeightMeasure_weightMeasure_eq {s : Set ℝ} (hs : MeasurableSet s)
    {w w' : ℝ → ℝ} (hwm : Measurable (fun x ↦ ENNReal.ofReal (w x)))
    (hw0 : ∀ x ∈ s, 0 ≤ w x) (φ : ℝ[X]) (heq : ∀ x ∈ s, φ.eval x * w x = w' x) :
    mulWeightMeasure (weightMeasure s w) φ = weightMeasure s w' := by
  have hm2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (φ.eval x)) :=
    φ.continuous.measurable.ennreal_ofReal
  rw [mulWeightMeasure_def, weightMeasure_def, weightMeasure_def,
    ← withDensity_mul (volume.restrict s) hwm hm2]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hw0 x hx), mul_comm (w x) (φ.eval x), heq x hx]

private lemma measurable_ofReal_jacobiWeight (α β : ℝ) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight α β x)) := by
  have h : (fun x : ℝ ↦ ENNReal.ofReal (jacobiWeight α β x)) =
      fun x ↦ ENNReal.ofReal ((1 - x) ^ α * (1 + x) ^ β) := by
    ext x; rw [jacobiWeight_def]
  rw [h]
  exact (((continuous_const.sub continuous_id).measurable.pow_const α).mul
    ((continuous_const.add continuous_id).measurable.pow_const β)).ennreal_ofReal

private lemma measurable_ofReal_laguerreWeight (α : ℝ) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ α * Real.exp (-x))) :=
  ((measurable_id.pow_const α).mul
    (Real.continuous_exp.comp continuous_neg).measurable).ennreal_ofReal

private lemma zero_lt_eval_on_Icc_of_Ioo_pos {g : ℝ[X]}
    (hg_pos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < g.eval x)
    (hg1 : g.eval 1 ≠ 0) (hg_neg1 : g.eval (-1) ≠ 0) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < g.eval x := by
  have hten0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) := by
    have hfun : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
        (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) := by
      ext n; simp [Nat.cast_add]; ring
    rw [hfun]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · have hten : Filter.Tendsto (fun n : ℕ ↦ (-1 : ℝ) + 1 / ((n : ℝ) + 2))
        Filter.atTop (𝓝 (-1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add hten0
    have hge : 0 ≤ g.eval (-1) :=
      ge_of_tendsto (g.continuous.continuousAt.tendsto.comp hten)
        (Filter.Eventually.of_forall fun n : ℕ ↦ by
          have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one zero_lt_two
              (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact (hg_pos _ ⟨by linarith, by linarith⟩).le)
    exact lt_of_le_of_ne hge hg_neg1.symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · have hten : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2))
          Filter.atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hten0
      have hge : 0 ≤ g.eval 1 :=
        ge_of_tendsto (g.continuous.continuousAt.tendsto.comp hten)
          (Filter.Eventually.of_forall fun n : ℕ ↦ by
            have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one zero_lt_two
                (by linarith [Nat.cast_nonneg (α := ℝ) n])
            exact (hg_pos _ ⟨by linarith, by linarith⟩).le)
      exact lt_of_le_of_ne hge hg1.symm
    · exact hg_pos x ⟨hx1, hx2⟩

private lemma zero_lt_eval_on_Ici_of_Ioi_pos {g : ℝ[X]}
    (hg_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < g.eval x) (hg0 : g.eval 0 ≠ 0) :
    ∀ x ∈ Set.Ici (0 : ℝ), 0 < g.eval x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx0
  · have hten : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
        Filter.atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hge : 0 ≤ g.eval 0 :=
      ge_of_tendsto (g.continuous.continuousAt.tendsto.comp hten)
        (Filter.Eventually.of_forall fun n : ℕ ↦
          (hg_pos _ (one_div_pos.mpr (by positivity))).le)
    exact lt_of_le_of_ne hge hg0.symm
  · exact hg_pos x hx0

private lemma rpow_half_pow_eq_one_imp {u L : ℝ} (hL : L ≠ 0)
    (hlim : Filter.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ u) ^ (n + 1)) Filter.atTop (𝓝 L)) :
    u = 0 := by
  set r : ℝ := (1 / 2 : ℝ) ^ u
  have h1 : Filter.Tendsto (fun n : ℕ ↦ r ^ (n + 2)) Filter.atTop (𝓝 L) := by
    rw [show (fun n : ℕ ↦ r ^ (n + 2)) = (fun n : ℕ ↦ r ^ (n + 1)) ∘ (fun n : ℕ ↦ n + 1) from
      rfl]
    exact hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ r * r ^ (n + 1)) Filter.atTop (𝓝 (r * L)) :=
    tendsto_const_nhds.mul hlim
  have hfun : (fun n : ℕ ↦ r ^ (n + 2)) = fun n : ℕ ↦ r * r ^ (n + 1) := by
    ext n; rw [pow_succ']
  rw [hfun] at h1
  have hrL : r * L = L := tendsto_nhds_unique h2 h1
  have hr1 : r = 1 := by
    have : (r - 1) * L = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hL)
  have hlog := congrArg Real.log hr1
  rw [show r = (1 / 2 : ℝ) ^ u from rfl, Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2),
    Real.log_one] at hlog
  have hneg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  exact (mul_eq_zero.mp hlog).resolve_right hneg.ne

private lemma eq_C_of_eval_on_Ioo01_eq {g : ℝ[X]} (c : ℝ)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g.eval x = c) : g = C c := by
  by_contra hne
  have hsub_ne : g - C c ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset ℝ := (Finset.range (g.natDegree + 1)).image (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹)
  have hinj : Set.InjOn (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) (Finset.range (g.natDegree + 1)) := by
    intro a _ b _ hab
    have hinv : (a : ℝ) + 2 = (b : ℝ) + 2 := inv_injective hab
    exact Nat.cast_injective (add_right_cancel hinv)
  have hcard : s.card = g.natDegree + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : s ⊆ (g - C c).roots.toFinset := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    refine Multiset.mem_toFinset.mpr ((mem_roots hsub_ne).mpr ?_)
    have hx_mem : ((n : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    rw [IsRoot, eval_sub, eval_C, heq _ hx_mem, sub_self]
  have hle1 : s.card ≤ (g - C c).roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : (g - C c).roots.toFinset.card ≤ (g - C c).roots.card := Multiset.toFinset_card_le _
  have hle3 : (g - C c).roots.card ≤ (g - C c).natDegree := card_roots' _
  have hle4 : (g - C c).natDegree ≤ g.natDegree :=
    (natDegree_sub_le g (C c)).trans (by simp [natDegree_C])
  omega

private lemma not_exists_jacobiWeight_eq_of_natDegree_pos {g : ℝ[X]}
    (hg_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < g.eval x) (hk : 0 < g.natDegree) (α β : ℝ) :
    ¬ ∃ c a b : ℝ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      g.eval x * jacobiWeight α β x = c * jacobiWeight a b x := by
  rintro ⟨c, a, b, h⟩
  have hc_eq : c = g.eval 0 := by
    have h0 := h 0 ⟨by norm_num, by norm_num⟩
    simp only [jacobiWeight_def, sub_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact h0.symm
  have hc_pos : 0 < c := hc_eq ▸ hg_pos 0 ⟨by norm_num, by norm_num⟩
  have ha_eq : a = α := by
    let xseq : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)
    have hx_mem : ∀ n : ℕ, xseq n ∈ Set.Ioo (-1 : ℝ) 1 := fun n ↦ by
      have hp1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
      have hp2 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      exact ⟨by linarith, by linarith⟩
    have hx_lim : Filter.Tendsto xseq Filter.atTop (𝓝 1) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [xseq] using tendsto_const_nhds.sub hp
    have hval : ∀ n : ℕ, ((1 / 2 : ℝ) ^ (a - α)) ^ (n + 1) =
        g.eval (xseq n) / (c * (1 + xseq n) ^ (b - β)) := fun n ↦ by
      have hx := hx_mem n
      have h1x : 0 < 1 - xseq n := sub_pos.mpr hx.2
      have h2x : 0 < 1 + xseq n := by linarith [hx.1]
      have h1seq : 1 - xseq n = (1 / 2 : ℝ) ^ (n + 1) := by simp [xseq]
      have hx0 := h (xseq n) hx
      simp only [jacobiWeight_def] at hx0
      have hpow : ((1 / 2 : ℝ) ^ (a - α)) ^ (n + 1) = (1 - xseq n) ^ (a - α) := by
        rw [h1seq, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (a - α)) (n + 1),
          ← Real.rpow_natCast (1 / 2 : ℝ) (n + 1),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
      rw [hpow, eq_div_iff (mul_pos hc_pos (Real.rpow_pos_of_pos h2x _)).ne']
      calc (1 - xseq n) ^ (a - α) * (c * (1 + xseq n) ^ (b - β))
          = (c * ((1 - xseq n) ^ a * (1 + xseq n) ^ b)) *
              ((1 - xseq n) ^ (-α) * (1 + xseq n) ^ (-β)) := by
            rw [Real.rpow_sub h1x, Real.rpow_sub h2x, Real.rpow_neg h1x.le, Real.rpow_neg h2x.le]
            ring
        _ = (g.eval (xseq n) * ((1 - xseq n) ^ α * (1 + xseq n) ^ β)) *
              ((1 - xseq n) ^ (-α) * (1 + xseq n) ^ (-β)) := by rw [← hx0]
        _ = g.eval (xseq n) := by
            have h1id : (1 - xseq n) ^ α * (1 - xseq n) ^ (-α) = 1 := by
              rw [← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero]
            have h2id : (1 + xseq n) ^ β * (1 + xseq n) ^ (-β) = 1 := by
              rw [← Real.rpow_add h2x, add_neg_cancel, Real.rpow_zero]
            linear_combination g.eval (xseq n) * (1 + xseq n) ^ β * (1 + xseq n) ^ (-β) * h1id +
              g.eval (xseq n) * h2id
    have hcont_den : Filter.Tendsto (fun n : ℕ ↦ c * (1 + xseq n) ^ (b - β))
        Filter.atTop (𝓝 (c * (1 + 1 : ℝ) ^ (b - β))) := by
      refine tendsto_const_nhds.mul ?_
      exact ((tendsto_const_nhds.add hx_lim).rpow tendsto_const_nhds (Or.inl (by norm_num)))
    have hden_ne : c * (1 + 1 : ℝ) ^ (b - β) ≠ 0 :=
      (mul_pos hc_pos (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (a - α)) ^ (n + 1))
        Filter.atTop (𝓝 (g.eval 1 / (c * (1 + 1 : ℝ) ^ (b - β)))) := by
      rw [funext hval]
      exact (g.continuous.continuousAt.tendsto.comp hx_lim).div hcont_den hden_ne
    have hL : g.eval 1 / (c * (1 + 1 : ℝ) ^ (b - β)) ≠ 0 :=
      div_ne_zero (hg_pos 1 ⟨by norm_num, by norm_num⟩).ne' hden_ne
    exact sub_eq_zero.mp (rpow_half_pow_eq_one_imp hL hlim)
  have hb_eq : b = β := by
    let yseq : ℕ → ℝ := fun n ↦ -1 + (1 / 2 : ℝ) ^ (n + 1)
    have hy_mem : ∀ n : ℕ, yseq n ∈ Set.Ioo (-1 : ℝ) 1 := fun n ↦ by
      have hp1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
      have hp2 : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      exact ⟨by linarith, by linarith⟩
    have hy_lim : Filter.Tendsto yseq Filter.atTop (𝓝 (-1 : ℝ)) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [yseq] using tendsto_const_nhds.add hp
    have hval : ∀ n : ℕ, ((1 / 2 : ℝ) ^ (b - β)) ^ (n + 1) =
        g.eval (yseq n) / (c * (1 - yseq n) ^ (a - α)) := fun n ↦ by
      have hy := hy_mem n
      have h1y : 0 < 1 - yseq n := sub_pos.mpr hy.2
      have h2y : 0 < 1 + yseq n := by linarith [hy.1]
      have h2seq : 1 + yseq n = (1 / 2 : ℝ) ^ (n + 1) := by simp [yseq]
      have hy0 := h (yseq n) hy
      simp only [jacobiWeight_def] at hy0
      have hpow : ((1 / 2 : ℝ) ^ (b - β)) ^ (n + 1) = (1 + yseq n) ^ (b - β) := by
        rw [h2seq, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (b - β)) (n + 1),
          ← Real.rpow_natCast (1 / 2 : ℝ) (n + 1),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
      rw [hpow, eq_div_iff (mul_pos hc_pos (Real.rpow_pos_of_pos h1y _)).ne']
      calc (1 + yseq n) ^ (b - β) * (c * (1 - yseq n) ^ (a - α))
          = (c * ((1 - yseq n) ^ a * (1 + yseq n) ^ b)) *
              ((1 - yseq n) ^ (-α) * (1 + yseq n) ^ (-β)) := by
            rw [Real.rpow_sub h1y, Real.rpow_sub h2y, Real.rpow_neg h1y.le, Real.rpow_neg h2y.le]
            ring
        _ = (g.eval (yseq n) * ((1 - yseq n) ^ α * (1 + yseq n) ^ β)) *
              ((1 - yseq n) ^ (-α) * (1 + yseq n) ^ (-β)) := by rw [← hy0]
        _ = g.eval (yseq n) := by
            have h1id : (1 - yseq n) ^ α * (1 - yseq n) ^ (-α) = 1 := by
              rw [← Real.rpow_add h1y, add_neg_cancel, Real.rpow_zero]
            have h2id : (1 + yseq n) ^ β * (1 + yseq n) ^ (-β) = 1 := by
              rw [← Real.rpow_add h2y, add_neg_cancel, Real.rpow_zero]
            linear_combination g.eval (yseq n) * (1 + yseq n) ^ β * (1 + yseq n) ^ (-β) * h1id +
              g.eval (yseq n) * h2id
    have hcont_den : Filter.Tendsto (fun n : ℕ ↦ c * (1 - yseq n) ^ (a - α))
        Filter.atTop (𝓝 (c * (1 - (-1 : ℝ)) ^ (a - α))) := by
      refine tendsto_const_nhds.mul ?_
      exact ((tendsto_const_nhds.sub hy_lim).rpow tendsto_const_nhds (Or.inl (by norm_num)))
    have hden_ne : c * (1 - (-1 : ℝ)) ^ (a - α) ≠ 0 :=
      (mul_pos hc_pos (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (b - β)) ^ (n + 1))
        Filter.atTop (𝓝 (g.eval (-1) / (c * (1 - (-1 : ℝ)) ^ (a - α)))) := by
      rw [funext hval]
      exact (g.continuous.continuousAt.tendsto.comp hy_lim).div hcont_den hden_ne
    have hL : g.eval (-1) / (c * (1 - (-1 : ℝ)) ^ (a - α)) ≠ 0 :=
      div_ne_zero (hg_pos (-1) ⟨by norm_num, by norm_num⟩).ne' hden_ne
    exact sub_eq_zero.mp (rpow_half_pow_eq_one_imp hL hlim)
  rw [ha_eq, hb_eq] at h
  have hgC : g = C c := eq_C_of_eval_on_Ioo01_eq c fun x hx ↦ by
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    exact mul_right_cancel₀ (jacobiWeight_pos α β hx').ne' (h x hx')
  rw [hgC, natDegree_C] at hk
  exact Nat.not_lt_zero 0 hk

private lemma not_exists_laguerreWeight_eq_of_natDegree_pos {g : ℝ[X]}
    (hg_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g.eval x) (hk : 0 < g.natDegree) (α : ℝ) :
    ¬ ∃ c a : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ),
      g.eval x * (x ^ α * Real.exp (-x)) = c * (x ^ a * Real.exp (-x)) := by
  rintro ⟨c, a, h⟩
  have hc_eq : c = g.eval 1 := by
    have h1 := h 1 zero_lt_one
    simp only [Real.one_rpow, one_mul] at h1
    exact (mul_right_cancel₀ (Real.exp_pos _).ne' h1).symm
  have hc_pos : 0 < c := hc_eq ▸ hg_pos 1 zero_le_one
  have ha_eq : a = α := by
    let xseq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    have hx_pos : ∀ n : ℕ, 0 < xseq n := fun n ↦ pow_pos (by norm_num) _
    have hx_lim : Filter.Tendsto xseq Filter.atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1)
    have hval : ∀ n : ℕ, ((1 / 2 : ℝ) ^ (a - α)) ^ (n + 1) = g.eval (xseq n) / c := fun n ↦ by
      have hx := hx_pos n
      have hpow : ((1 / 2 : ℝ) ^ (a - α)) ^ (n + 1) = (xseq n) ^ (a - α) := by
        simp only [xseq]
        rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (a - α)) (n + 1),
          ← Real.rpow_natCast (1 / 2 : ℝ) (n + 1),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
      have hx0 : g.eval (xseq n) * xseq n ^ α = c * xseq n ^ a :=
        mul_right_cancel₀ (Real.exp_pos (-(xseq n))).ne'
          (by linear_combination h (xseq n) hx)
      rw [hpow, eq_div_iff hc_pos.ne']
      calc (xseq n) ^ (a - α) * c
          = (c * (xseq n) ^ a) * (xseq n) ^ (-α) := by
            rw [Real.rpow_sub hx, Real.rpow_neg hx.le]; ring
        _ = (g.eval (xseq n) * (xseq n) ^ α) * (xseq n) ^ (-α) := by rw [← hx0]
        _ = g.eval (xseq n) := by
            rw [mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (a - α)) ^ (n + 1))
        Filter.atTop (𝓝 (g.eval 0 / c)) := by
      rw [funext hval]
      exact (g.continuous.continuousAt.tendsto.comp hx_lim).div_const c
    have hL : g.eval 0 / c ≠ 0 := div_ne_zero (hg_pos 0 le_rfl).ne' hc_pos.ne'
    exact sub_eq_zero.mp (rpow_half_pow_eq_one_imp hL hlim)
  rw [ha_eq] at h
  have hgC : g = C c := eq_C_of_eval_on_Ioo01_eq c fun x hx ↦ by
    have hmul : g.eval x * (x ^ α * Real.exp (-x)) = c * (x ^ α * Real.exp (-x)) := h x hx.1
    exact mul_right_cancel₀ (mul_pos (Real.rpow_pos_of_pos hx.1 α) (Real.exp_pos _)).ne' hmul
  rw [hgC, natDegree_C] at hk
  exact Nat.not_lt_zero 0 hk

private lemma isOrthogonalPolyMeasure_mulWeightMeasure_const_mul
    {μ ν : Measure ℝ} {p₁ p₂ : ℕ → ℝ[X]} {h₁ h₂ : ℕ → ℝ} {φ : ℝ[X]} {c : ℝ}
    (hO1 : IsOrthogonalPolyMeasure μ p₁ h₁) (hO2 : IsOrthogonalPolyMeasure ν p₂ h₂)
    (hc : 0 < c) (hφ_ne : φ ≠ 0) (hφ_ae : ∀ᵐ x ∂μ, 0 ≤ φ.eval x)
    (hint_eq : ∀ f : ℝ → ℝ, ∫ x, f x ∂(mulWeightMeasure μ φ) = c * ∫ x, f x ∂ν) :
    IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) p₂ (fun n ↦ c * h₂ n) := by
  refine (isOrthogonalPolyMeasure_iff _ _ _).mpr
    ⟨hO2.1, fun n ↦ mul_pos hc (hO2.normSq_pos n),
      hasFiniteMoments_mulWeightMeasure hO1.hasFiniteMoments hφ_ae, fun m n ↦ ?_,
      fun q hq ↦ integral_sq_mulWeightMeasure_pos hO1.hasFiniteMoments
        (fun _ hr ↦ hO1.integral_sq_pos hr) hφ_ne hφ_ae hq⟩
  rw [hint_eq, hO2.integral_mul_eq m n]
  split_ifs <;> ring

/-- **General Jacobi endpoint factorization (`sect:OPseg`, `eq:jacnonclassw`)**:
Every cubic polynomial `φ` strictly positive on `(-1, 1)` factors uniquely at the endpoints as
`φ = (1 - X)^i (1 + X)^j g` (`i + j + deg g = 3`), where `g` is strictly positive on `[-1, 1]`
(all roots outside `[-1, 1]`). Under Jacobi weight `w_{α,β}` (`-1 < α`, `-1 < β`),
`φ w_{α,β} = w_{α+i, β+j} g`, yielding classical shifted Jacobi polynomials iff `deg g = 0` and
a genuine non-classical weight admitting a monic orthogonal polynomial family when `deg g > 0`. -/
theorem cubic_jacobi_endpoint_factorization {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    (hpos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < φ.eval x) {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let i : ℕ := φ.rootMultiplicity 1
    let j : ℕ := φ.rootMultiplicity (-1)
    let μ : Measure ℝ := weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight α β)
    ∃ g : ℝ[X],
      let k : ℕ := g.natDegree
      i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 ∧ i + j + k = 3 ∧
        φ = (1 - X) ^ i * (1 + X) ^ j * g ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < g.eval x) ∧
        (∀ x : ℝ, g.eval x = 0 → x ∉ Set.Icc (-1 : ℝ) 1) ∧
        (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
          φ.eval x * jacobiWeight α β x = jacobiWeight (α + i) (β + j) x * g.eval x) ∧
        mulWeightMeasure μ φ = weightMeasure (Set.Ioo (-1 : ℝ) 1)
          (fun x ↦ jacobiWeight (α + i) (β + j) x * g.eval x) ∧
        (k = 0 → ∃ c : ℝ, 0 < c ∧ φ = C c * (1 - X) ^ i * (1 + X) ^ j ∧
          IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) (jacobiPoly ℝ (α + i) (β + j))
            (fun n ↦ c * jacobiNormSq (α + i) (β + j) n)) ∧
        (0 < k →
          (¬ ∃ c a b : ℝ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
            φ.eval x * jacobiWeight α β x = c * jacobiWeight a b x) ∧
          ∃ (q : ℕ → ℝ[X]) (h : ℕ → ℝ), (∀ n, (q n).Monic) ∧
            IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q h) := by
  intro i j μ
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hsub1_eq : (1 - X : ℝ[X]) = (-1 : ℝ[X]) * (X - C 1) := by simp
  have hadd1_eq : (1 + X : ℝ[X]) = X - C (-1 : ℝ) := by simp; ring
  have hdvd1 : (1 - X) ^ i ∣ φ := by
    obtain ⟨u, hu⟩ := pow_rootMultiplicity_dvd φ 1
    refine ⟨(-1 : ℝ[X]) ^ i * u, ?_⟩
    rw [hsub1_eq, mul_pow]
    calc φ = (X - C 1) ^ i * u := hu
      _ = ((-1 : ℝ[X]) ^ i * (X - C 1) ^ i) * ((-1 : ℝ[X]) ^ i * u) := by
          rw [← mul_assoc, mul_comm ((-1 : ℝ[X]) ^ i * (X - C 1) ^ i) ((-1 : ℝ[X]) ^ i),
            ← mul_assoc, ← mul_pow, show (-1 : ℝ[X]) * (-1) = 1 by ring, one_pow, one_mul]
  have hdvd2 : (1 + X) ^ j ∣ φ := by
    rw [hadd1_eq]; exact pow_rootMultiplicity_dvd φ (-1)
  have hcop : IsCoprime ((1 - X : ℝ[X]) ^ i) ((1 + X : ℝ[X]) ^ j) := by
    have hcop0 : IsCoprime (X - C (1 : ℝ)) (X - C (-1 : ℝ)) :=
      isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (by norm_num))
    rw [hsub1_eq, hadd1_eq]
    have hcop1 : IsCoprime ((-1 : ℝ[X]) * (X - C 1)) (X - C (-1 : ℝ)) := by
      simpa using hcop0.neg_left
    exact hcop1.pow
  obtain ⟨g, hfac⟩ := hcop.mul_dvd hdvd1 hdvd2
  have h1_ne : (1 - X : ℝ[X]) ^ i ≠ 0 :=
    pow_ne_zero i (fun h0 ↦ by have := congrArg (eval 0) h0; simp at this)
  have h2_ne : (1 + X : ℝ[X]) ^ j ≠ 0 :=
    pow_ne_zero j (fun h0 ↦ by have := congrArg (eval 0) h0; simp at this)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by rw [hg0, mul_zero] at hfac; exact hφ_ne hfac
  have hd1 : ((1 - X : ℝ[X]) ^ i).natDegree = i := by
    rw [natDegree_pow, show (1 - X : ℝ[X]) = -(X - C 1) by simp [map_one], natDegree_neg,
      natDegree_X_sub_C, mul_one]
  have hd2 : ((1 + X : ℝ[X]) ^ j).natDegree = j := by
    rw [natDegree_pow, hadd1_eq, natDegree_X_sub_C, mul_one]
  have hsum_deg : i + j + g.natDegree = 3 := by
    have h0 := congrArg natDegree hfac
    rw [hdeg, natDegree_mul (mul_ne_zero h1_ne h2_ne) hg_ne, natDegree_mul h1_ne h2_ne, hd1,
      hd2] at h0
    exact h0.symm
  have hg1 : g.eval 1 ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr h0
    have hdvd_bad : (X - C (1 : ℝ)) ^ (i + 1) ∣ φ := by
      refine ⟨(-1 : ℝ[X]) ^ i * (1 + X) ^ j * w, ?_⟩
      calc φ = (1 - X) ^ i * (1 + X) ^ j * g := hfac
        _ = ((-1 : ℝ[X]) ^ i * (X - C 1) ^ i) * (1 + X) ^ j * ((X - C 1) * w) := by
            rw [hsub1_eq, mul_pow, hw]
        _ = (X - C 1) ^ (i + 1) * ((-1 : ℝ[X]) ^ i * (1 + X) ^ j * w) := by
            rw [pow_succ]; ring
    exact pow_rootMultiplicity_not_dvd hφ_ne 1 hdvd_bad
  have hg_neg1 : g.eval (-1) ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr h0
    have hdvd_bad : (X - C (-1 : ℝ)) ^ (j + 1) ∣ φ := by
      refine ⟨(1 - X) ^ i * w, ?_⟩
      calc φ = (1 - X) ^ i * (1 + X) ^ j * g := hfac
        _ = (1 - X) ^ i * (X - C (-1)) ^ j * ((X - C (-1)) * w) := by
            rw [hadd1_eq, hw]
        _ = (X - C (-1)) ^ (j + 1) * ((1 - X) ^ i * w) := by rw [pow_succ]; ring
    exact pow_rootMultiplicity_not_dvd hφ_ne (-1) hdvd_bad
  have hg_pos_Ioo : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 < g.eval x := fun x hx ↦ by
    have hfac_x := congrArg (eval x) hfac
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X] at hfac_x
    have hden_pos : 0 < (1 - x) ^ i * (1 + x) ^ j :=
      mul_pos (pow_pos (sub_pos.mpr hx.2) i) (pow_pos (by linarith [hx.1]) j)
    have hmul_pos : 0 < (1 - x) ^ i * (1 + x) ^ j * g.eval x := hfac_x ▸ hpos x hx
    exact (mul_pos_iff_of_pos_left hden_pos).mp hmul_pos
  have hg_pos_Icc : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < g.eval x :=
    zero_lt_eval_on_Icc_of_Ioo_pos hg_pos_Ioo hg1 hg_neg1
  have hwt_eq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      φ.eval x * jacobiWeight α β x = jacobiWeight (α + i) (β + j) x * g.eval x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h2x : 0 < 1 + x := by linarith [hx.1]
    have hfac_x := congrArg (eval x) hfac
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X] at hfac_x
    rw [hfac_x, jacobiWeight_def, jacobiWeight_def, Real.rpow_add h1x α i,
      Real.rpow_add h2x β j, Real.rpow_natCast, Real.rpow_natCast]
    ring
  have hmeas : mulWeightMeasure μ φ = weightMeasure (Set.Ioo (-1 : ℝ) 1)
      (fun x ↦ jacobiWeight (α + i) (β + j) x * g.eval x) :=
    mulWeightMeasure_weightMeasure_eq measurableSet_Ioo (measurable_ofReal_jacobiWeight α β)
      (fun x hx ↦ (jacobiWeight_pos α β hx).le) φ hwt_eq
  have hO1 := isOrthogonalPolyMeasure_jacobi hα hβ
  have hφ_ae : ∀ᵐ x ∂μ, 0 ≤ φ.eval x :=
    (ae_iff.mpr (weightMeasure_compl_eq_zero measurableSet_Ioo Set.Subset.rfl _)).mono
      fun x hx ↦ (hpos x hx).le
  refine ⟨g, by omega, by omega, by omega, hsum_deg, hfac, hg_pos_Icc,
    fun x hx0 hxmem ↦ (hg_pos_Icc x hxmem).ne' hx0, hwt_eq, hmeas, ?_, ?_⟩
  · intro hk0
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hk0
    have hc_pos : 0 < c := by
      simpa using hg_pos_Icc 0 ⟨by norm_num, by norm_num⟩
    refine ⟨c, hc_pos, by rw [hfac]; ring, ?_⟩
    have hO2 := isOrthogonalPolyMeasure_jacobi (α := α + i) (β := β + j)
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hwm2 : AEMeasurable (jacobiWeight (α + i) (β + j))
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
      (continuousOn_jacobiWeight (α + i) (β + j)).aemeasurable measurableSet_Ioo
    have hw02 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        0 ≤ jacobiWeight (α + i) (β + j) x :=
      (ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun _ hx ↦ (jacobiWeight_pos (α + i) (β + j) hx).le)
    have hwm3 : AEMeasurable (fun x ↦ jacobiWeight (α + i) (β + j) x * (C c).eval x)
        (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
      simp only [eval_C]; exact hwm2.mul_const c
    have hw03 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        0 ≤ jacobiWeight (α + i) (β + j) x * (C c).eval x :=
      (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun _ hx ↦
        mul_nonneg (jacobiWeight_pos (α + i) (β + j) hx).le (by simpa using hc_pos.le))
    have hint_eq : ∀ f : ℝ → ℝ, ∫ x, f x ∂(mulWeightMeasure μ φ) =
        c * ∫ x, f x ∂(weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight (α + i) (β + j))) := by
      intro f
      rw [hmeas, integral_weightMeasure hwm3 hw03, integral_weightMeasure hwm2 hw02,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      simp only [eval_C]; ring
    exact isOrthogonalPolyMeasure_mulWeightMeasure_const_mul hO1 hO2 hc_pos hφ_ne hφ_ae hint_eq
  · intro hk
    refine ⟨?_, exists_monic_isOrthogonalPolyMeasure
      (hasFiniteMoments_mulWeightMeasure hO1.hasFiniteMoments hφ_ae)
      (fun _ hq ↦ integral_sq_mulWeightMeasure_pos hO1.hasFiniteMoments
        (fun _ hr ↦ hO1.integral_sq_pos hr) hφ_ne hφ_ae hq)⟩
    rintro ⟨c, a, b, h⟩
    refine not_exists_jacobiWeight_eq_of_natDegree_pos hg_pos_Icc hk (α + i) (β + j)
      ⟨c, a, b, fun x hx ↦ ?_⟩
    rw [mul_comm (g.eval x), ← hwt_eq x hx]
    exact h x hx

/-- **General Laguerre endpoint factorization (`sect:OPseg`, `eq:legnonclassw`)**:
Every cubic polynomial `φ` strictly positive on `(0, ∞)` factors uniquely at `0` as
`φ = X^j g` (`j + deg g = 3`), where `g` is strictly positive on `[0, ∞)` (all roots outside
`[0, ∞)`). Under Laguerre weight `w_α(x) = x^α e^{-x}` (`-1 < α`), `φ w_α = w_{α+j} g`,
yielding classical shifted Laguerre polynomials (`α + 3`) iff `deg g = 0` and a genuine
non-classical weight admitting a monic orthogonal polynomial family when `deg g > 0`. -/
theorem cubic_laguerre_endpoint_factorization {φ : ℝ[X]} (hdeg : φ.natDegree = 3)
    (hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < φ.eval x) {α : ℝ} (hα : -1 < α) :
    let j : ℕ := φ.rootMultiplicity 0
    let μ : Measure ℝ := weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ α * Real.exp (-x))
    ∃ g : ℝ[X],
      let k : ℕ := g.natDegree
      j ≤ 3 ∧ k ≤ 3 ∧ j + k = 3 ∧
        φ = X ^ j * g ∧
        (∀ x ∈ Set.Ici (0 : ℝ), 0 < g.eval x) ∧
        (∀ x : ℝ, g.eval x = 0 → x ∉ Set.Ici (0 : ℝ)) ∧
        (∀ x ∈ Set.Ioi (0 : ℝ),
          φ.eval x * (x ^ α * Real.exp (-x)) = (x ^ (α + j) * Real.exp (-x)) * g.eval x) ∧
        mulWeightMeasure μ φ = weightMeasure (Set.Ioi (0 : ℝ))
          (fun x ↦ (x ^ (α + j) * Real.exp (-x)) * g.eval x) ∧
        (k = 0 → ∃ c : ℝ, 0 < c ∧ φ = C c * X ^ 3 ∧
          IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) (genLaguerre ℝ (α + 3))
            (fun n ↦ c * (Real.Gamma (α + 3 + n + 1) / (Nat.factorial n : ℝ)))) ∧
        (0 < k →
          (¬ ∃ c a : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ),
            φ.eval x * (x ^ α * Real.exp (-x)) = c * (x ^ a * Real.exp (-x))) ∧
          ∃ (q : ℕ → ℝ[X]) (h : ℕ → ℝ), (∀ n, (q n).Monic) ∧
            IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q h) := by
  intro j μ
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hdvd : X ^ j ∣ φ := by simpa using pow_rootMultiplicity_dvd φ 0
  obtain ⟨g, hfac⟩ := hdvd
  have hj_ne : (X : ℝ[X]) ^ j ≠ 0 := pow_ne_zero j X_ne_zero
  have hg_ne : g ≠ 0 := fun hg0 ↦ by rw [hg0, mul_zero] at hfac; exact hφ_ne hfac
  have hsum_deg : j + g.natDegree = 3 := by
    have h0 := congrArg natDegree hfac
    rw [hdeg, natDegree_mul hj_ne hg_ne, natDegree_X_pow] at h0
    exact h0.symm
  have hg0 : g.eval 0 ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr h0
    have hdvd_bad : (X - C (0 : ℝ)) ^ (j + 1) ∣ φ := by
      refine ⟨w, ?_⟩
      simp only [map_zero, sub_zero]
      calc φ = X ^ j * g := hfac
        _ = X ^ j * (X * w) := by rw [hw]; simp
        _ = X ^ (j + 1) * w := by rw [pow_succ]; ring
    exact pow_rootMultiplicity_not_dvd hφ_ne 0 hdvd_bad
  have hg_pos_Ioi : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < g.eval x := fun x (hx : 0 < x) ↦ by
    have hfac_x := congrArg (eval x) hfac
    simp only [eval_mul, eval_pow, eval_X] at hfac_x
    have hden_pos : 0 < x ^ j := pow_pos hx j
    have hmul_pos : 0 < x ^ j * g.eval x := hfac_x ▸ hpos x hx
    exact (mul_pos_iff_of_pos_left hden_pos).mp hmul_pos
  have hg_pos_Ici : ∀ x ∈ Set.Ici (0 : ℝ), 0 < g.eval x :=
    zero_lt_eval_on_Ici_of_Ioi_pos hg_pos_Ioi hg0
  have hwt_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      φ.eval x * (x ^ α * Real.exp (-x)) = (x ^ (α + j) * Real.exp (-x)) * g.eval x := by
    intro x (hx : 0 < x)
    have hfac_x := congrArg (eval x) hfac
    simp only [eval_mul, eval_pow, eval_X] at hfac_x
    rw [hfac_x, Real.rpow_add hx α j, Real.rpow_natCast]
    ring
  have hmeas : mulWeightMeasure μ φ = weightMeasure (Set.Ioi (0 : ℝ))
      (fun x ↦ (x ^ (α + j) * Real.exp (-x)) * g.eval x) :=
    mulWeightMeasure_weightMeasure_eq measurableSet_Ioi (measurable_ofReal_laguerreWeight α)
      (fun x (hx : 0 < x) ↦ mul_nonneg (Real.rpow_nonneg hx.le α) (Real.exp_pos _).le) φ hwt_eq
  have hO1 := isOrthogonalPolyMeasure_laguerre hα
  have hφ_ae : ∀ᵐ x ∂μ, 0 ≤ φ.eval x :=
    (ae_iff.mpr (weightMeasure_compl_eq_zero measurableSet_Ioi Set.Subset.rfl _)).mono
      fun x hx ↦ (hpos x hx).le
  refine ⟨g, by omega, by omega, hsum_deg, hfac, hg_pos_Ici,
    fun x hx0 hxmem ↦ (hg_pos_Ici x hxmem).ne' hx0, hwt_eq, hmeas, ?_, ?_⟩
  · intro hk0
    have hj3 : j = 3 := by omega
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hk0
    have hc_pos : 0 < c := by simpa using hg_pos_Ici 0 le_rfl
    refine ⟨c, hc_pos, by rw [hfac, hj3]; ring, ?_⟩
    have hO2 := isOrthogonalPolyMeasure_laguerre (α := α + 3) (by linarith)
    have hwm2 : AEMeasurable (fun x : ℝ ↦ x ^ (α + 3) * Real.exp (-x))
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (((continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)).aemeasurable measurableSet_Ioi
    have hw02 : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ x ^ (α + 3) * Real.exp (-x) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun _ hx ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hx) (α + 3)) (Real.exp_pos _).le)
    have hwm3 : AEMeasurable (fun x : ℝ ↦ (x ^ (α + 3) * Real.exp (-x)) * (C c).eval x)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      simp only [eval_C]; exact hwm2.mul_const c
    have hw03 : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ (x ^ (α + 3) * Real.exp (-x)) * (C c).eval x :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun _ hx ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) (α + 3)) (Real.exp_pos _).le)
          (by simpa using hc_pos.le))
    have hint_eq : ∀ f : ℝ → ℝ, ∫ x, f x ∂(mulWeightMeasure μ φ) =
        c * ∫ x, f x ∂(weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ (α + 3) * Real.exp (-x))) := by
      intro f
      rw [hmeas, hj3]
      simp only [Nat.cast_ofNat]
      rw [integral_weightMeasure hwm3 hw03, integral_weightMeasure hwm2 hw02,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [eval_C]; ring
    exact isOrthogonalPolyMeasure_mulWeightMeasure_const_mul hO1 hO2 hc_pos hφ_ne hφ_ae hint_eq
  · intro hk
    refine ⟨?_, exists_monic_isOrthogonalPolyMeasure
      (hasFiniteMoments_mulWeightMeasure hO1.hasFiniteMoments hφ_ae)
      (fun _ hq ↦ integral_sq_mulWeightMeasure_pos hO1.hasFiniteMoments
        (fun _ hr ↦ hO1.integral_sq_pos hr) hφ_ne hφ_ae hq)⟩
    rintro ⟨c, a, h⟩
    refine not_exists_laguerreWeight_eq_of_natDegree_pos hg_pos_Ici hk (α + j)
      ⟨c, a, fun x hx ↦ ?_⟩
    rw [mul_comm (g.eval x), ← hwt_eq x hx]
    exact h x hx


/-- **Worked Example 1 (`sect:OPseg`, `y^2 = x^3`, Laguerre weight `x^α e^{-x}`)**:
Multiplying the Laguerre measure `x^α e^{-x} dx` on `(0, ∞)` by `φ(x) = x^3` yields the Laguerre
measure with parameter `α + 3`. -/
theorem cuspidalLaguerre_mulWeight_eq {α : ℝ} :
    mulWeightMeasure (weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ α * Real.exp (-x))) (X ^ 3) =
      weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ (α + 3) * Real.exp (-x)) := by
  have hm1 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ α * Real.exp (-x))) :=
    ((measurable_id.pow_const α).mul
      (Real.continuous_exp.comp continuous_neg).measurable).ennreal_ofReal
  have hm2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((X ^ 3 : ℝ[X]).eval x)) := by
    simp_rw [eval_pow, eval_X]
    exact (measurable_id.pow_const 3).ennreal_ofReal
  rw [mulWeightMeasure_def, weightMeasure_def, weightMeasure_def,
    ← withDensity_mul (volume.restrict (Set.Ioi 0)) hm1 hm2]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Pi.mul_apply,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx.le α) (Real.exp_pos _).le)]
  congr 1
  rw [eval_pow, eval_X, Real.rpow_add hx α 3,
    show (x : ℝ) ^ (3 : ℝ) = x ^ (3 : ℕ) from Real.rpow_natCast x 3]
  ring

/-- **Worked Example 1 (`sect:OPseg`, `y^2 = x^3`)**: For `-1 < α`, both `genLaguerre ℝ α` and
`genLaguerre ℝ (α + 3)` form orthogonal polynomial families on `(0, ∞)` for `μ` and
`mulWeightMeasure μ (X ^ 3)`, giving an explicit Laguerre orthogonal basis on `y^2 = x^3`. -/
theorem cuspidalLaguerre_isOrthogonalPolyMeasure {α : ℝ} (hα : -1 < α) :
    let φ : ℝ[X] := X ^ 3
    let μ : Measure ℝ := weightMeasure (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ α * Real.exp (-x))
    let p : ℕ → ℝ[X] := genLaguerre ℝ α
    let q : ℕ → ℝ[X] := genLaguerre ℝ (α + 3)
    let hp : ℕ → ℝ := fun n ↦ Real.Gamma (α + n + 1) / (Nat.factorial n : ℝ)
    let hq : ℕ → ℝ := fun n ↦ Real.Gamma (α + 3 + n + 1) / (Nat.factorial n : ℝ)
    IsOrthogonalPolyMeasure μ p hp ∧
      IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq ∧
      (∀ n n' i i', curveInner φ μ (curveOrthBasis φ p q n i) (curveOrthBasis φ p q n' i') =
        if n = n' ∧ (i : ℕ) = (i' : ℕ) then curveOrthNormSq hp hq n i else 0) := by
  intro φ μ p q hp hq
  have hOp : IsOrthogonalPolyMeasure μ p hp := isOrthogonalPolyMeasure_laguerre hα
  have hOq : IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q hq := by
    dsimp only [φ, μ, q, hq]
    rw [cuspidalLaguerre_mulWeight_eq]
    exact isOrthogonalPolyMeasure_laguerre (by linarith)
  have hsupp : μ (nonnegDomain φ)ᶜ = 0 := weightMeasure_compl_eq_zero measurableSet_Ioi
    (fun x (hx : 0 < x) ↦ by rw [mem_nonnegDomain_iff]; simp [φ, eval_pow, eval_X, hx.le]) _
  exact ⟨hOp, hOq, curveInner_curveOrthBasis_eq hOp hOq hsupp⟩

/-- **Laguerre squared norm binomial identity (`line 924`, corrected)**:
For `-1 < α`, `(1 / Γ(α + 1)) ∫_0^∞ [L_n^{(α)}(x)]^2 x^α e^{-x} dx = Ring.choose (α + n) n`. -/
theorem laguerre_normSq_binomial_identity {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (1 / Real.Gamma (α + 1)) *
        ∫ x in Set.Ioi (0 : ℝ), (genLaguerre ℝ α n).eval x ^ 2 * (x ^ α * Real.exp (-x)) =
      Ring.choose (α + n) n := by
  have hO := isOrthogonalPolyMeasure_laguerre hα
  have hwm : AEMeasurable (fun x : ℝ ↦ x ^ α * Real.exp (-x)) (volume.restrict (Set.Ioi 0)) :=
    ((continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).aemeasurable measurableSet_Ioi
  have hw0 : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ x ^ α * Real.exp (-x) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun _ hx ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hx) α) (Real.exp_pos _).le)
  have hnn := hO.integral_mul_eq n n
  rw [ite_eq_left rfl, integral_weightMeasure hwm hw0] at hnn
  have heq : ∫ x in Set.Ioi (0 : ℝ), (genLaguerre ℝ α n).eval x ^ 2 * (x ^ α * Real.exp (-x)) =
      Real.Gamma (α + n + 1) / (Nat.factorial n : ℝ) := by
    rw [← hnn]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; ring
  rw [heq, Gamma_add_nat_add_one_div_factorial hα n, one_div,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- **Source erratum counterexample (`line 924`)**: omitting `x^α` inside the integral
`(1 / Γ(α + 1)) ∫_0^∞ [L_n^{(α)}(x)]^2 e^{-x} dx` fails at `n = 0, α = 2` (`1 / 2 ≠ 1`). -/
theorem laguerre_normSq_line924_erratum_counterexample :
    (1 / Real.Gamma ((2 : ℝ) + 1)) *
        ∫ x in Set.Ioi (0 : ℝ), (genLaguerre ℝ 2 0).eval x ^ 2 * Real.exp (-x) = 1 / 2 ∧
      Ring.choose ((2 : ℝ) + (0 : ℕ)) 0 = 1 ∧
      (1 / Real.Gamma ((2 : ℝ) + 1)) *
        ∫ x in Set.Ioi (0 : ℝ), (genLaguerre ℝ 2 0).eval x ^ 2 * Real.exp (-x) ≠
        Ring.choose ((2 : ℝ) + (0 : ℕ)) 0 := by
  have hint : ∫ x in Set.Ioi (0 : ℝ), (genLaguerre ℝ 2 0).eval x ^ 2 * Real.exp (-x) = 1 := by
    have hfun : (fun x : ℝ ↦ (genLaguerre ℝ 2 0).eval x ^ 2 * Real.exp (-x)) =
        fun x ↦ Real.exp (-x) := by ext x; simp
    rw [hfun]; simpa [neg_one_mul] using integral_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hgam : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hch : Ring.choose ((2 : ℝ) + (0 : ℕ)) 0 = 1 := by simp
  rw [hint, hgam, hch]; norm_num

/-- Teardrop cubic polynomial `φ(x) = (1 / 4) (1 - x)^2 (1 + x)` (`line 931`). -/
def teardropCubic : ℝ[X] := C (1 / 4 : ℝ) * (1 - X) ^ 2 * (1 + X)

/-- `teardropCubic` has degree `3`. -/
theorem teardropCubic_natDegree : teardropCubic.natDegree = 3 := by
  have h1 : ((1 - X) ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_pow, show (1 - X : ℝ[X]) = -(X - C 1) by simp [map_one], natDegree_neg,
      natDegree_X_sub_C]
  have h2 : (1 + X : ℝ[X]).natDegree = 1 := by
    rw [add_comm]; exact natDegree_X_add_C 1
  have h1_ne : ((1 - X) ^ 2 : ℝ[X]) ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by
    intro h; have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h; simp at this))
  have h2_ne : (1 + X : ℝ[X]) ≠ 0 := by
    intro h; have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h; simp at this
  rw [teardropCubic, mul_assoc, natDegree_C_mul (by norm_num : (1 / 4 : ℝ) ≠ 0),
    natDegree_mul h1_ne h2_ne, h1, h2]

/-- **Worked Example 2 (`sect:OPseg`, teardrop curve `y^2 = (1/4)(1 - x)^2(1 + x)`)**:
For `-1 < α` and `-1 < β`, `jacobiPoly ℝ (α + 2) (β + 1)` forms an orthogonal polynomial family
with respect to `mulWeightMeasure (weightMeasure (Set.Ioo (-1) 1) (jacobiWeight α β)) teardropCubic`
with squared norms `(1 / 4) * jacobiNormSq (α + 2) (β + 1) n` (`line 943`). -/
theorem teardropJacobi_isOrthogonalPolyMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let μ : Measure ℝ := weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight α β)
    IsOrthogonalPolyMeasure (mulWeightMeasure μ teardropCubic)
      (jacobiPoly ℝ (α + 2) (β + 1)) (fun n ↦ (1 / 4 : ℝ) * jacobiNormSq (α + 2) (β + 1) n) := by
  intro μ
  have hO2 := isOrthogonalPolyMeasure_jacobi (α := α + 2) (β := β + 1) (by linarith) (by linarith)
  have hφ_nn_on : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ teardropCubic.eval x := by
    intro x hx; simp only [teardropCubic, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one,
      eval_X]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [hx.1])
  have hφ_ae : ∀ᵐ x ∂μ, 0 ≤ teardropCubic.eval x := by
    have hcompl : μ (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 :=
      weightMeasure_compl_eq_zero measurableSet_Ioo Set.Subset.rfl _
    exact (ae_iff.mpr hcompl).mono fun x hx ↦ hφ_nn_on x hx
  have hwm1 : AEMeasurable (jacobiWeight α β) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (continuousOn_jacobiWeight α β).aemeasurable measurableSet_Ioo
  have hw01 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), 0 ≤ jacobiWeight α β x :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun _ hx ↦ (jacobiWeight_pos α β hx).le)
  have hwm2 : AEMeasurable (jacobiWeight (α + 2) (β + 1))
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (continuousOn_jacobiWeight (α + 2) (β + 1)).aemeasurable measurableSet_Ioo
  have hw02 : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
      0 ≤ jacobiWeight (α + 2) (β + 1) x :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun _ hx ↦ (jacobiWeight_pos (α + 2) (β + 1) hx).le)
  have hint_eq : ∀ f : ℝ → ℝ, ∫ x, f x ∂(mulWeightMeasure μ teardropCubic) =
      (1 / 4 : ℝ) *
        ∫ x, f x ∂(weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight (α + 2) (β + 1))) := by
    intro f
    rw [integral_mulWeightMeasure hφ_ae]
    dsimp only [μ]
    rw [integral_weightMeasure hwm1 hw01, integral_weightMeasure hwm2 hw02, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h2x : 0 < 1 + x := by linarith [hx.1]
    simp only [teardropCubic, jacobiWeight_def, eval_mul, eval_C, eval_pow, eval_sub, eval_add,
      eval_one, eval_X]
    rw [Real.rpow_add h1x α 2, Real.rpow_add h2x β 1, Real.rpow_two, Real.rpow_one]
    ring
  have hφ_ne : teardropCubic ≠ 0 := fun h0 ↦ by
    have := teardropCubic_natDegree; rw [h0, natDegree_zero] at this; omega
  have hO1 := isOrthogonalPolyMeasure_jacobi hα hβ
  exact isOrthogonalPolyMeasure_mulWeightMeasure_const_mul hO1 hO2 (by norm_num) hφ_ne hφ_ae hint_eq

/-- **Worked Example 3.1a (`sect:OPseg`, elliptic curve `y^2 = x^3 - 2x + 4`, Laguerre shift)**:
Under `u = x + 2`, `(x^3 - 2x + 4)|_{x = u - 2} = u ((u - 3)^2 + 1)`, so
`\phi(u - 2) w_α(u) = ((u - 3)^2 + 1) u^{α+1} e^{-u} > 0` on `(0, ∞)` (`line 972`), yielding a
non-classical orthogonal polynomial family for `-1 < α`. -/
theorem ellipticOneComp_laguerre_weight_identity {α : ℝ} (hα : -1 < α) :
    let φ : ℝ[X] := X * ((X - C 3) ^ 2 + 1)
    let μ : Measure ℝ := weightMeasure (Set.Ioi (0 : ℝ)) (fun u ↦ u ^ α * Real.exp (-u))
    (X ^ 3 - C (2 : ℝ) * X + C 4).comp (X - C 2) = φ ∧
      (∀ u ∈ Set.Ioi (0 : ℝ),
        φ.eval u * (u ^ α * Real.exp (-u)) = ((u - 3) ^ 2 + 1) * (u ^ (α + 1) * Real.exp (-u)) ∧
          0 < φ.eval u * (u ^ α * Real.exp (-u))) ∧
      mulWeightMeasure μ φ = weightMeasure (Set.Ioi (0 : ℝ))
        (fun u ↦ ((u - 3) ^ 2 + 1) * (u ^ (α + 1) * Real.exp (-u))) ∧
      (¬ ∃ c a : ℝ, ∀ u ∈ Set.Ioi (0 : ℝ),
        φ.eval u * (u ^ α * Real.exp (-u)) = c * (u ^ a * Real.exp (-u))) ∧
      ∃ (q : ℕ → ℝ[X]) (h : ℕ → ℝ), (∀ n, (q n).Monic) ∧
        IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q h := by
  intro φ μ
  have hcomp : (X ^ 3 - C (2 : ℝ) * X + C 4).comp (X - C 2) = φ := by
    simp only [φ, sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [map_ofNat]
    ring
  have hid : ∀ u ∈ Set.Ioi (0 : ℝ),
      φ.eval u * (u ^ α * Real.exp (-u)) = ((u - 3) ^ 2 + 1) * (u ^ (α + 1) * Real.exp (-u)) ∧
        0 < φ.eval u * (u ^ α * Real.exp (-u)) := by
    intro u (hu : 0 < u)
    have heq : φ.eval u * (u ^ α * Real.exp (-u)) =
        ((u - 3) ^ 2 + 1) * (u ^ (α + 1) * Real.exp (-u)) := by
      simp only [φ, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
      rw [Real.rpow_add hu α 1, Real.rpow_one]
      ring
    exact ⟨heq, (by
      rw [heq]
      exact mul_pos (by positivity)
        (mul_pos (Real.rpow_pos_of_pos hu (α + 1)) (Real.exp_pos _)))⟩
  have hmeas : mulWeightMeasure μ φ = weightMeasure (Set.Ioi (0 : ℝ))
      (fun u ↦ ((u - 3) ^ 2 + 1) * (u ^ (α + 1) * Real.exp (-u))) :=
    mulWeightMeasure_weightMeasure_eq measurableSet_Ioi (measurable_ofReal_laguerreWeight α)
      (fun u (hu : 0 < u) ↦ mul_nonneg (Real.rpow_nonneg hu.le α) (Real.exp_pos _).le) φ
      (fun u hu ↦ (hid u hu).1)
  have hO := isOrthogonalPolyMeasure_laguerre hα
  have hφ_ae : ∀ᵐ u ∂μ, 0 ≤ φ.eval u :=
    (ae_iff.mpr (weightMeasure_compl_eq_zero measurableSet_Ioi Set.Subset.rfl _)).mono
      fun u (hu : 0 < u) ↦ by
        simp only [φ, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
        exact mul_nonneg hu.le (by positivity)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 1) h0; simp [φ] at this; norm_num at this
  have hnonclass : ¬ ∃ c a : ℝ, ∀ u ∈ Set.Ioi (0 : ℝ),
      φ.eval u * (u ^ α * Real.exp (-u)) = c * (u ^ a * Real.exp (-u)) := by
    have hg_pos : ∀ u ∈ Set.Ici (0 : ℝ), 0 < ((X - C 3) ^ 2 + 1 : ℝ[X]).eval u := fun u _ ↦ by
      simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]; positivity
    have hgk : 0 < ((X - C 3) ^ 2 + 1 : ℝ[X]).natDegree := by
      have hsq : ((X - C 3 : ℝ[X]) ^ 2 + 1).natDegree = 2 := by
        rw [add_comm, natDegree_add_eq_right_of_natDegree_lt]
        · rw [natDegree_pow, natDegree_X_sub_C]
        · rw [natDegree_one, natDegree_pow, natDegree_X_sub_C]; norm_num
      omega
    rintro ⟨c, a, h⟩
    refine not_exists_laguerreWeight_eq_of_natDegree_pos hg_pos hgk (α + 1) ⟨c, a, fun u hu ↦ ?_⟩
    have hu_eq := (hid u hu).1
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
    rw [← hu_eq]; exact h u hu
  exact ⟨hcomp, hid, hmeas, hnonclass, exists_monic_isOrthogonalPolyMeasure
    (hasFiniteMoments_mulWeightMeasure hO.hasFiniteMoments hφ_ae)
    (fun _ hq ↦ integral_sq_mulWeightMeasure_pos hO.hasFiniteMoments
      (fun _ hr ↦ hO.integral_sq_pos hr) hφ_ne hφ_ae hq)⟩

/-- **Worked Example 3.1b (`sect:OPseg`, elliptic curve `y^2 = x^3 - 2x + 4`, Jacobi rescaling)**:
Under `x = 2u`, `(x^3 - 2x + 4)|_{x = 2u} = 2 ((2u - 1)^2 + 1) (1 + u)`, so
`\phi(2u) w_{α, β}(u) = 2 ((2u - 1)^2 + 1) w_{α, β + 1}(u) > 0` on `(-1, 1)` (`line 983`),
yielding a non-classical orthogonal polynomial family. -/
theorem ellipticOneComp_jacobi_weight_identity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let φ : ℝ[X] := C 2 * ((C 2 * X - 1) ^ 2 + 1) * (1 + X)
    let μ : Measure ℝ := weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight α β)
    (X ^ 3 - C (2 : ℝ) * X + C 4).comp (C 2 * X) = φ ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        φ.eval u * jacobiWeight α β u =
          2 * ((2 * u - 1) ^ 2 + 1) * jacobiWeight α (β + 1) u ∧
          0 < φ.eval u * jacobiWeight α β u) ∧
      mulWeightMeasure μ φ = weightMeasure (Set.Ioo (-1 : ℝ) 1)
        (fun u ↦ 2 * ((2 * u - 1) ^ 2 + 1) * jacobiWeight α (β + 1) u) ∧
      (¬ ∃ c a b : ℝ, ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        φ.eval u * jacobiWeight α β u = c * jacobiWeight a b u) ∧
      ∃ (q : ℕ → ℝ[X]) (h : ℕ → ℝ), (∀ n, (q n).Monic) ∧
        IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q h := by
  intro φ μ
  have hcomp : (X ^ 3 - C (2 : ℝ) * X + C 4).comp (C 2 * X) = φ := by
    simp only [φ, sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [map_ofNat]
    ring
  have hid : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      φ.eval u * jacobiWeight α β u =
        2 * ((2 * u - 1) ^ 2 + 1) * jacobiWeight α (β + 1) u ∧
        0 < φ.eval u * jacobiWeight α β u := by
    intro u hu
    have h2u : 0 < 1 + u := by linarith [hu.1]
    have heq : φ.eval u * jacobiWeight α β u =
        2 * ((2 * u - 1) ^ 2 + 1) * jacobiWeight α (β + 1) u := by
      simp only [φ, jacobiWeight_def, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C,
        eval_one]
      rw [Real.rpow_add h2u β 1, Real.rpow_one]
      ring
    exact ⟨heq, (by
      rw [heq]; exact mul_pos (by positivity) (jacobiWeight_pos α (β + 1) hu))⟩
  have hmeas : mulWeightMeasure μ φ = weightMeasure (Set.Ioo (-1 : ℝ) 1)
      (fun u ↦ 2 * ((2 * u - 1) ^ 2 + 1) * jacobiWeight α (β + 1) u) :=
    mulWeightMeasure_weightMeasure_eq measurableSet_Ioo (measurable_ofReal_jacobiWeight α β)
      (fun u hu ↦ (jacobiWeight_pos α β hu).le) φ (fun u hu ↦ (hid u hu).1)
  have hO := isOrthogonalPolyMeasure_jacobi hα hβ
  have hφ_ae : ∀ᵐ u ∂μ, 0 ≤ φ.eval u :=
    (ae_iff.mpr (weightMeasure_compl_eq_zero measurableSet_Ioo Set.Subset.rfl _)).mono
      fun u hu ↦ by
        simp only [φ, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
        exact mul_nonneg (mul_nonneg zero_le_two (by positivity)) (by linarith [hu.1])
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0; simp [φ] at this
  have hnonclass : ¬ ∃ c a b : ℝ, ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      φ.eval u * jacobiWeight α β u = c * jacobiWeight a b u := by
    let g : ℝ[X] := C 2 * ((C 2 * X - 1) ^ 2 + 1)
    have hg_pos : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 < g.eval u := fun u _ ↦ by
      simp only [g, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]; positivity
    have hgk : 0 < g.natDegree := by
      have hsq : ((C 2 * X - 1 : ℝ[X]) ^ 2).natDegree = 2 := by
        rw [natDegree_pow, show (C 2 * X - 1 : ℝ[X]) = C 2 * X + C (-1) by simp [sub_eq_add_neg],
          natDegree_add_C, natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_X]
      have hadd : ((C 2 * X - 1 : ℝ[X]) ^ 2 + 1).natDegree = 2 := by
        rw [add_comm, natDegree_add_eq_right_of_natDegree_lt]
        · exact hsq
        · rw [natDegree_one, hsq]; norm_num
      have hg_deg : g.natDegree = 2 := by
        rw [show g = C 2 * ((C 2 * X - 1) ^ 2 + 1) from rfl,
          natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), hadd]
      omega
    rintro ⟨c, a, b, h⟩
    refine not_exists_jacobiWeight_eq_of_natDegree_pos hg_pos hgk α (β + 1) ⟨c, a, b, fun u hu ↦ ?_⟩
    have hu_eq := (hid u hu).1
    simp only [g, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
    rw [show (2 : ℝ) * ((2 * u - 1) ^ 2 + 1) * jacobiWeight α (β + 1) u =
        φ.eval u * jacobiWeight α β u from hu_eq.symm]
    exact h u hu
  exact ⟨hcomp, hid, hmeas, hnonclass, exists_monic_isOrthogonalPolyMeasure
    (hasFiniteMoments_mulWeightMeasure hO.hasFiniteMoments hφ_ae)
    (fun _ hq ↦ integral_sq_mulWeightMeasure_pos hO.hasFiniteMoments
      (fun _ hr ↦ hO.integral_sq_pos hr) hφ_ne hφ_ae hq)⟩

/-- **Worked Example 3.2a (`sect:OPseg`, elliptic curve `y^2 = x^3 - 4x`, compact component)**:
On `[-2, 0]` under `u = x + 1 \in [-1, 1]` (`x = u - 1`),
`\phi(u - 1) = (1 - u)(1 + u)(3 - u)`, so `\phi(u - 1) w_{α, β}(u) = w_{α+1, β+1}(u) (3 - u) > 0`
on `(-1, 1)` (`line 996`, corrected sign). -/
theorem ellipticTwoComp_jacobi_weight_identity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    let φ : ℝ[X] := (1 - X) * (1 + X) * (C 3 - X)
    let μ : Measure ℝ := weightMeasure (Set.Ioo (-1 : ℝ) 1) (jacobiWeight α β)
    (X ^ 3 - C (4 : ℝ) * X).comp (X - 1) = φ ∧
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        φ.eval u * jacobiWeight α β u = jacobiWeight (α + 1) (β + 1) u * (3 - u) ∧
          0 < φ.eval u * jacobiWeight α β u) ∧
      ∃ (q : ℕ → ℝ[X]) (h : ℕ → ℝ), (∀ n, (q n).Monic) ∧
        IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q h := by
  intro φ μ
  have hcomp : (X ^ 3 - C (4 : ℝ) * X).comp (X - 1) = φ := by
    simp only [φ, sub_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [map_ofNat]
    ring
  have hid : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      φ.eval u * jacobiWeight α β u = jacobiWeight (α + 1) (β + 1) u * (3 - u) ∧
        0 < φ.eval u * jacobiWeight α β u := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have h2u : 0 < 1 + u := by linarith [hu.1]
    have h3u : 0 < 3 - u := by linarith [hu.2]
    have heq : φ.eval u * jacobiWeight α β u = jacobiWeight (α + 1) (β + 1) u * (3 - u) := by
      simp only [φ, jacobiWeight_def, eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_C]
      rw [Real.rpow_add h1u α 1, Real.rpow_add h2u β 1, Real.rpow_one, Real.rpow_one]
      ring
    exact ⟨heq, by rw [heq]; exact mul_pos (jacobiWeight_pos (α + 1) (β + 1) hu) h3u⟩
  have hO := isOrthogonalPolyMeasure_jacobi hα hβ
  have hφ_ae : ∀ᵐ u ∂μ, 0 ≤ φ.eval u :=
    (ae_iff.mpr (weightMeasure_compl_eq_zero measurableSet_Ioo Set.Subset.rfl _)).mono
      fun u hu ↦ by
        simp only [φ, eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_C]
        exact mul_nonneg (mul_nonneg (by linarith [hu.2]) (by linarith [hu.1])) (by linarith [hu.2])
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0; simp [φ] at this
  exact ⟨hcomp, hid, exists_monic_isOrthogonalPolyMeasure
    (hasFiniteMoments_mulWeightMeasure hO.hasFiniteMoments hφ_ae)
    (fun _ hq ↦ integral_sq_mulWeightMeasure_pos hO.hasFiniteMoments
      (fun _ hr ↦ hO.integral_sq_pos hr) hφ_ne hφ_ae hq)⟩

/-- **Source erratum counterexample (`line 996`)**: `paper_OPs_cubic.tex` prints
`\phi w = w_{\alpha+1, \beta+1}(u - 3)` instead of `w_{\alpha+1, \beta+1}(u)(3 - u)`. At `u = 0`
and `α = β = 0`, the true weight is `3 > 0`, whereas the printed expression is `-3 < 0`. -/
theorem ellipticTwoComp_line996_sign_counterexample :
    let φ : ℝ[X] := (X ^ 3 - C (4 : ℝ) * X).comp (X - 1)
    φ.eval 0 * jacobiWeight 0 0 0 = 3 ∧
      jacobiWeight (0 + 1) (0 + 1) 0 * ((0 : ℝ) - 3) = -3 ∧
      φ.eval 0 * jacobiWeight 0 0 0 ≠ jacobiWeight (0 + 1) (0 + 1) 0 * ((0 : ℝ) - 3) := by
  intro φ
  have h1 : φ.eval 0 * jacobiWeight 0 0 0 = 3 := by
    simp [φ, jacobiWeight_def]; norm_num
  have h2 : jacobiWeight (0 + 1) (0 + 1) 0 * ((0 : ℝ) - 3) = -3 := by
    simp [jacobiWeight_def]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Worked Example 3.2b (`sect:OPseg`, elliptic curve `y^2 = x^3 - 4x`, unbounded component)**:
On `[2, ∞)` under `u = x - 2 \in [0, ∞)` (`x = u + 2`),
`\phi(u + 2) = u (u + 4) (u + 2)`, so `\phi(u + 2) w_α(u) = w_{α+1}(u) (u + 4) (u + 2) > 0`
on `(0, ∞)` (`line 996`). -/
theorem ellipticTwoComp_laguerre_weight_identity {α : ℝ} (hα : -1 < α) :
    let φ : ℝ[X] := X * (X + C 4) * (X + C 2)
    let μ : Measure ℝ := weightMeasure (Set.Ioi (0 : ℝ)) (fun u ↦ u ^ α * Real.exp (-u))
    (X ^ 3 - C (4 : ℝ) * X).comp (X + C 2) = φ ∧
      (∀ u ∈ Set.Ioi (0 : ℝ),
        φ.eval u * (u ^ α * Real.exp (-u)) = (u ^ (α + 1) * Real.exp (-u)) * (u + 4) * (u + 2) ∧
          0 < φ.eval u * (u ^ α * Real.exp (-u))) ∧
      ∃ (q : ℕ → ℝ[X]) (h : ℕ → ℝ), (∀ n, (q n).Monic) ∧
        IsOrthogonalPolyMeasure (mulWeightMeasure μ φ) q h := by
  intro φ μ
  have hcomp : (X ^ 3 - C (4 : ℝ) * X).comp (X + C 2) = φ := by
    simp only [φ, sub_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [map_ofNat]
    ring
  have hid : ∀ u ∈ Set.Ioi (0 : ℝ),
      φ.eval u * (u ^ α * Real.exp (-u)) = (u ^ (α + 1) * Real.exp (-u)) * (u + 4) * (u + 2) ∧
        0 < φ.eval u * (u ^ α * Real.exp (-u)) := by
    intro u (hu : 0 < u)
    have heq : φ.eval u * (u ^ α * Real.exp (-u)) =
        (u ^ (α + 1) * Real.exp (-u)) * (u + 4) * (u + 2) := by
      simp only [φ, eval_mul, eval_add, eval_X, eval_C]
      rw [Real.rpow_add hu α 1, Real.rpow_one]
      ring
    exact ⟨heq, by rw [heq]; exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hu (α + 1))
      (Real.exp_pos _)) (by linarith)) (by linarith)⟩
  have hO := isOrthogonalPolyMeasure_laguerre hα
  have hφ_ae : ∀ᵐ u ∂μ, 0 ≤ φ.eval u :=
    (ae_iff.mpr (weightMeasure_compl_eq_zero measurableSet_Ioi Set.Subset.rfl _)).mono
      fun u (hu : 0 < u) ↦ by
        simp only [φ, eval_mul, eval_add, eval_X, eval_C]
        exact mul_nonneg (mul_nonneg hu.le (by linarith)) (by linarith)
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 1) h0; simp [φ] at this; norm_num at this
  exact ⟨hcomp, hid, exists_monic_isOrthogonalPolyMeasure
    (hasFiniteMoments_mulWeightMeasure hO.hasFiniteMoments hφ_ae)
    (fun _ hq ↦ integral_sq_mulWeightMeasure_pos hO.hasFiniteMoments
      (fun _ hr ↦ hO.integral_sq_pos hr) hφ_ne hφ_ae hq)⟩

end Papers.arxiv_2011_10884
