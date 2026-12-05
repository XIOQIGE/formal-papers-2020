module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruida Zhou, Chao Tian, Tie Liu,
   "Individually Conditional Individual Mutual Information Bound on Generalization Error",
   arXiv:2012.09922 (v2), https://arxiv.org/abs/2012.09922v2, DOI:
   https://doi.org/10.1109/tit.2022.3144615. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09922.GaussianCmiConditional

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2012_09922.UnifiedBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Lower Bounds on Strengthened CMI and CIMI for Gaussian Mean Estimation

This module completes the formalization of Proposition `prop:CMI-CIMI-Gaussian` from Ruida Zhou,
Chao Tian, and Tie Liu, *Individually Conditional Individual Mutual Information Bound on
Generalization Error* (`arXiv:2012.09922v2`, lines 427–429 and Appendix lines 630–720), building
on the supersample conditional CGF and inverse Fenchel conjugate lower bounds in
`GaussianCmiConditional`.

We establish the Gaussian absolute-expectation lower bound `2 * v / π ≤ E[|deltaMean zTable i|]`
for `2 ≤ n`, compute the exact conditional expectation `E[deltaMean zTable i | Z_i^±]` (along with
a counterexample refuting the uncentered formula on line 659 when `μ ≠ 0`), verify finiteness and
`.toReal` agreement of both strengthened bounds (`eqn:CMI-general`, `eqn:CIMI-general`), and prove
that both strengthened CMI and CIMI bounds are at least `v / π` (hence at least
`v / (π * √(1 / log 2))`) for all `[NeZero n]`, `μ : ℝ`, and `v : ℝ≥0`.

## Main declarations

* **Gaussian `deltaMean` integrability, conditional expectation, and lower bound**:
  `Papers.arxiv_2012_09922.integrable_deltaMean`,
  `Papers.arxiv_2012_09922.integrable_abs_deltaMean`,
  `Papers.arxiv_2012_09922.integral_abs_deltaMean_ge`,
  `Papers.arxiv_2012_09922.condExp_deltaMean_eq_ae`,
  `Papers.arxiv_2012_09922.cmi_condExp_deltaMean_uncentered_ne`.
* **Finiteness and Gaussian instantiations of strengthened CMI and CIMI bounds**:
  `Papers.arxiv_2012_09922.cmi_bound_ne_top_gaussianMean`,
  `Papers.arxiv_2012_09922.cimi_bound_ne_top_gaussianMean`,
  `Papers.arxiv_2012_09922.toReal_cmi_bound_eq_integral`,
  `Papers.arxiv_2012_09922.toReal_cimi_bound_eq_integral`,
  `Papers.arxiv_2012_09922.cmi_general_bound_gaussianMean_ennreal`,
  `Papers.arxiv_2012_09922.cmi_general_bound_gaussianMean`,
  `Papers.arxiv_2012_09922.cimi_general_bound_gaussianMean_ennreal`,
  `Papers.arxiv_2012_09922.cimi_general_bound_gaussianMean`.
* **Constant-order lower bounds (`prop:CMI-CIMI-Gaussian`)**:
  `Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge_ennreal`,
  `Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge_log2_ennreal`,
  `Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge`,
  `Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge_log2`,
  `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge_ennreal`,
  `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge_log2_ennreal`,
  `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge`,
  `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge_log2`.

## Source correspondence

* `main.tex` (`arXiv:2012.09922v2`):
  *  (line 344):
    `Papers.arxiv_2012_09922.cmi_general_bound_gaussianMean`,
    `Papers.arxiv_2012_09922.cmi_general_bound_gaussianMean_ennreal`.
  *  (line 345):
    `Papers.arxiv_2012_09922.cimi_general_bound_gaussianMean`,
    `Papers.arxiv_2012_09922.cimi_general_bound_gaussianMean_ennreal`.
  *  (line 660): `Papers.arxiv_2012_09922.integral_abs_deltaMean_ge`.
  *  (lines 427–429, 630–720):
    `Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge`,
    `Papers.arxiv_2012_09922.cmi_bound_gaussianMean_ge_log2`,
    `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge`,
    `Papers.arxiv_2012_09922.cimi_bound_gaussianMean_ge_log2`, and `ENNReal` counterparts.

## Formalization Notes

* `main.tex` (`arXiv:2012.09922v2`), line 659: the proof of
   writes
  $\mathbb{E}[\Delta_i \mid Z_i^\pm] = (1 - \frac{1}{n})((Z_i^-)^2 - (Z_i^+)^2)$, omitting
  the $-2\mu(Z_i^- - Z_i^+)$ centering correction when $\mu \ne 0$. Centering by $\mu$ gives
  $\mathbb{E}[\Delta_i \mid Z_i^\pm] = (1 - \frac{1}{n})((Z_i^- - \mu)^2 - (Z_i^+ - \mu)^2)$
  (`Papers.arxiv_2012_09922.condExp_deltaMean_eq_ae`), preserving
  `2 * v / π ≤ E[|deltaMean zTable i|]`. Refuted at `n = 2`, `μ = 1`, `(z₀⁻, z₀⁺) = (1, 0)` by
  `Papers.arxiv_2012_09922.cmi_condExp_deltaMean_uncentered_ne`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_09922

section GaussianExpectationLowerBound

private lemma integrable_id_gaussianReal' (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma integrable_add_prod_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) ((gaussianReal μ v).prod (gaussianReal μ v)) :=
  ((measurePreserving_fst.integrable_comp
    (integrable_id_gaussianReal' μ v).aestronglyMeasurable).mpr
    (integrable_id_gaussianReal' μ v)).add
    ((measurePreserving_snd.integrable_comp
      (integrable_id_gaussianReal' μ v).aestronglyMeasurable).mpr
      (integrable_id_gaussianReal' μ v))

private lemma integral_add_prod_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ p : ℝ × ℝ, (p.1 + p.2) ∂((gaussianReal μ v).prod (gaussianReal μ v)) = 2 * μ := by
  let μ₀ := (gaussianReal μ v).prod (gaussianReal μ v)
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) μ₀ :=
    (measurePreserving_fst.integrable_comp
      (integrable_id_gaussianReal' μ v).aestronglyMeasurable).mpr
      (integrable_id_gaussianReal' μ v)
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) μ₀ :=
    (measurePreserving_snd.integrable_comp
      (integrable_id_gaussianReal' μ v).aestronglyMeasurable).mpr
      (integrable_id_gaussianReal' μ v)
  rw [integral_add h1 h2,
    ← integral_map (f := fun x : ℝ ↦ x) measurable_fst.aemeasurable (by fun_prop),
    ← integral_map (f := fun x : ℝ ↦ x) measurable_snd.aemeasurable (by fun_prop),
    measurePreserving_fst.map_eq, measurePreserving_snd.map_eq, integral_id_gaussianReal]
  ring

private lemma integrable_fst_sq_gaussianReal_prod (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      ((gaussianReal μ v).prod (gaussianReal μ v)) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact ((measurePreserving_fst.integrable_comp hsq.aestronglyMeasurable).mpr hsq).add
    ((measurePreserving_snd.integrable_comp hsq.aestronglyMeasurable).mpr hsq)

private lemma integrable_sum_sq_pi_gaussianReal {n : ℕ} (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun zTable : Fin n → ℝ × ℝ ↦
        6 * ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2))
      (Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) := by
  refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul 6
  have hmp := measurePreserving_eval
    (fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) j
  exact (hmp.integrable_comp (integrable_fst_sq_gaussianReal_prod μ v).aestronglyMeasurable).mpr
    (integrable_fst_sq_gaussianReal_prod μ v)

private lemma abs_sqLoss_sub_le_six_sum_sq {n : ℕ} (zTable : Fin n → ℝ × ℝ) (i : Fin n)
    {w : ℝ} (hw : w ^ 2 ≤ ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2)) :
    |sqLoss w (zTable i).1 - sqLoss w (zTable i).2| ≤
      6 * ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2) := by
  have h1 : sqLoss w (zTable i).1 ≤ 2 * (w ^ 2 + (zTable i).1 ^ 2) := by
    rw [sqLoss_def]; nlinarith [sq_nonneg (w + (zTable i).1)]
  have h2 : sqLoss w (zTable i).2 ≤ 2 * (w ^ 2 + (zTable i).2 ^ 2) := by
    rw [sqLoss_def]; nlinarith [sq_nonneg (w + (zTable i).2)]
  have hcoord : (zTable i).1 ^ 2 + (zTable i).2 ^ 2 ≤
      ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2) :=
    Finset.single_le_sum (f := fun j : Fin n ↦ (zTable j).1 ^ 2 + (zTable j).2 ^ 2)
      (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  have h0_1 : 0 ≤ sqLoss w (zTable i).1 := by rw [sqLoss_def]; positivity
  have h0_2 : 0 ≤ sqLoss w (zTable i).2 := by rw [sqLoss_def]; positivity
  linarith [abs_sub_le (sqLoss w (zTable i).1) 0 (sqLoss w (zTable i).2),
    show |sqLoss w (zTable i).1 - 0| = sqLoss w (zTable i).1 by simp [h0_1],
    show |0 - sqLoss w (zTable i).2| = sqLoss w (zTable i).2 by simp [h0_2]]

private lemma inv_mul_sum_sq_le {n : ℕ} [NeZero n] (a : Fin n → ℝ) {b : ℝ}
    (hb : ∑ j : Fin n, a j ^ 2 ≤ b) : ((n : ℝ)⁻¹ * ∑ j : Fin n, a j) ^ 2 ≤ b := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hb0 : 0 ≤ b := le_trans (Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n) _ ↦
    sq_nonneg (a j)) hb
  rw [mul_pow]
  calc ((n : ℝ)⁻¹) ^ 2 * (∑ j : Fin n, a j) ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * b) := by
        gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hb hn_pos.le)
    _ = (n : ℝ)⁻¹ * b := by field_simp [hn_pos.ne']
    _ ≤ b := mul_le_of_le_one_left hb0
        (inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos n))

private lemma supersampleMean_sq_le_sum_sq {n : ℕ} [NeZero n] (zTable : Fin n → ℝ × ℝ) :
    supersampleMean zTable ^ 2 ≤ ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2) := by
  have hsum : ∑ j : Fin n, (((zTable j).1 + (zTable j).2) / 2) ^ 2 ≤
      ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2) :=
    Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg ((zTable j).1 - (zTable j).2)]
  have heq : supersampleMean zTable =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (((zTable j).1 + (zTable j).2) / 2) := by
    rw [supersampleMean_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]; exact inv_mul_sum_sq_le _ hsum

private lemma wMean_sq_le_sum_sq {n : ℕ} [NeZero n] (zTable : Fin n → ℝ × ℝ)
    (rVec : Fin n → Bool) :
    ((n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec j)) ^ 2 ≤
      ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2) :=
  inv_mul_sum_sq_le _ (Finset.sum_le_sum fun j _ ↦ by
    cases rVec j
    · simp only [pickPair_false, le_add_iff_nonneg_right]; positivity
    · simp only [pickPair_true, le_add_iff_nonneg_left]; positivity)

/-- Integrability of `zTable ↦ deltaMean zTable i` under the i.i.d. Gaussian supersample table
law for `[NeZero n]`, `μ : ℝ`, and `v : ℝ≥0`. -/
theorem integrable_deltaMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    Integrable (fun zTable : Fin n → ℝ × ℝ ↦ deltaMean zTable i)
      (Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) := by
  refine Integrable.mono' (integrable_sum_sq_pi_gaussianReal μ v)
    (measurable_deltaMean i).aestronglyMeasurable (ae_of_all _ fun zTable ↦ ?_)
  rw [Real.norm_eq_abs, deltaMean_def]
  exact abs_sqLoss_sub_le_six_sum_sq zTable i (supersampleMean_sq_le_sum_sq zTable)

/-- Integrability of `zTable ↦ |deltaMean zTable i|` under the i.i.d. Gaussian supersample table
law for `[NeZero n]`, `μ : ℝ`, and `v : ℝ≥0`. -/
theorem integrable_abs_deltaMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    Integrable (fun zTable : Fin n → ℝ × ℝ ↦ |deltaMean zTable i|)
      (Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) :=
  (integrable_deltaMean μ v i).abs

private lemma map_sub_add_prod_gaussianReal (v : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2)) =
      (gaussianReal 0 (2 * v)).prod (gaussianReal 0 (2 * v)) := by
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  let a : ℝ := L (1, 0); let b : ℝ := L (0, 1)
  have hL : ∀ u w : ℝ, L (u, w) = u * a + w * b := fun u w ↦ by
    rw [show (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [charFunDual_apply, charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    show (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (p.1 - p.2, p.1 + p.2)) * Complex.I)) =
      fun p ↦ Complex.exp (↑((a + b) * p.1) * Complex.I) *
        Complex.exp (↑((b - a) * p.2) * Complex.I) from funext fun p ↦ by
          rw [hL, ← Complex.exp_add]; congr 1; push_cast; ring,
    show (fun p : ℝ × ℝ ↦ Complex.exp (↑(L p) * Complex.I)) =
      fun p ↦ Complex.exp (↑(a * p.1) * Complex.I) *
        Complex.exp (↑(b * p.2) * Complex.I) from funext fun p ↦ by
          rw [hL, ← Complex.exp_add]; congr 1; push_cast; ring,
    integral_prod_mul (f := fun x : ℝ ↦ Complex.exp (↑((a + b) * x) * Complex.I))
      (g := fun y : ℝ ↦ Complex.exp (↑((b - a) * y) * Complex.I)),
    integral_prod_mul (f := fun x : ℝ ↦ Complex.exp (↑(a * x) * Complex.I))
      (g := fun y : ℝ ↦ Complex.exp (↑(b * y) * Complex.I))]
  have hchar : ∀ (w : ℝ≥0) (t : ℝ),
      (∫ x : ℝ, Complex.exp (↑(t * x) * Complex.I) ∂gaussianReal 0 w) =
        Complex.exp (-↑w * ↑t ^ 2 / 2) := fun w t ↦ by
    have hc := charFun_gaussianReal (μ := 0) (v := w) t
    rw [charFun_apply_real] at hc
    convert hc using 2 <;> [ (push_cast; ring) ; (simp; ring) ]
  rw [hchar v (a + b), hchar v (b - a), hchar (2 * v) a, hchar (2 * v) b,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma integral_abs_sub_mul_add_gaussianReal (v : ℝ≥0) :
    ∫ p : ℝ × ℝ, |(p.1 - p.2) * (p.1 + p.2)| ∂((gaussianReal 0 v).prod (gaussianReal 0 v)) =
      4 * (v : ℝ) / Real.pi := by
  have heq : (fun p : ℝ × ℝ ↦ |(p.1 - p.2) * (p.1 + p.2)|) =
      fun p : ℝ × ℝ ↦ |p.1 - p.2| * |p.1 + p.2| := funext fun p ↦ abs_mul _ _
  rw [heq, ← integral_map (f := fun q : ℝ × ℝ ↦ |q.1| * |q.2|)
      (φ := fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2)) (by fun_prop) (by fun_prop),
    map_sub_add_prod_gaussianReal,
    integral_prod_mul (f := fun x : ℝ ↦ |x|) (g := fun y : ℝ ↦ |y|),
    TauCeti.Probability.integral_abs_gaussianReal]
  have hnn : 0 ≤ 2 * (2 * (v : ℝ)) / Real.pi := by positivity
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  rw [← Real.sqrt_mul hnn, show 2 * (2 * (v : ℝ)) / Real.pi * (2 * (2 * (v : ℝ)) / Real.pi) =
      (4 * (v : ℝ) / Real.pi) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private lemma measurePreserving_shift_pi_gaussianReal {n : ℕ} (μ : ℝ) (v : ℝ≥0) :
    MeasurePreserving (fun (zTable : Fin n → ℝ × ℝ) (j : Fin n) ↦
        ((zTable j).1 - μ, (zTable j).2 - μ))
      (Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v))
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  refine measurePreserving_pi _ _ (f := fun _ (p : ℝ × ℝ) ↦ (p.1 - μ, p.2 - μ))
    fun _ ↦ ⟨by fun_prop, ?_⟩
  rw [show (fun p : ℝ × ℝ ↦ (p.1 - μ, p.2 - μ)) = Prod.map (· - μ) (· - μ) from rfl,
    ← Measure.map_prod_map (gaussianReal μ v) (gaussianReal μ v) (by fun_prop) (by fun_prop),
    gaussianReal_map_sub_const, sub_self]

private lemma deltaMean_insertNth {m : ℕ} (i : Fin (m + 1)) (x : ℝ × ℝ) (f : Fin m → ℝ × ℝ) :
    deltaMean (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) i =
      (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (x.1 - x.2) * (x.1 + x.2) -
        ((m + 1 : ℕ) : ℝ)⁻¹ * (x.1 - x.2) * ∑ k : Fin m, ((f k).1 + (f k).2) := by
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [deltaMean_eq, supersampleMean_def, Fin.insertNth_apply_same, Fin.sum_univ_succAbove _ i,
    Fin.insertNth_apply_same]
  have hrest : ∑ k : Fin m, ((Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f (i.succAbove k)).1 +
      (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f (i.succAbove k)).2) =
      ∑ k : Fin m, ((f k).1 + (f k).2) := Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hrest]; field_simp [hm0]; ring

private lemma integral_insertNth_deltaMean {m : ℕ} (μ : ℝ) (v : ℝ≥0)
    (i : Fin (m + 1)) (x : ℝ × ℝ) :
    ∫ f : Fin m → ℝ × ℝ, deltaMean (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) i
        ∂(Measure.pi fun _ : Fin m ↦ (gaussianReal μ v).prod (gaussianReal μ v)) =
      (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (x.1 - x.2) * (x.1 + x.2 - 2 * μ) := by
  let μ₀ := (gaussianReal μ v).prod (gaussianReal μ v)
  let μRest := Measure.pi fun _ : Fin m ↦ μ₀
  have hint_k : ∀ k : Fin m, Integrable (fun f : Fin m → ℝ × ℝ ↦ (f k).1 + (f k).2) μRest :=
    fun k ↦ ((measurePreserving_eval (fun _ : Fin m ↦ μ₀) k).integrable_comp
      (integrable_add_prod_gaussianReal μ v).aestronglyMeasurable).mpr
      (integrable_add_prod_gaussianReal μ v)
  simp_rw [deltaMean_insertNth]
  rw [integral_sub (integrable_const _)
      ((integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  have hmean_k : ∀ k : Fin m, ∫ f : Fin m → ℝ × ℝ, ((f k).1 + (f k).2) ∂μRest = 2 * μ := fun k ↦ by
    have hmpk := measurePreserving_eval (fun _ : Fin m ↦ μ₀) k
    rw [← integral_map (f := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (φ := fun f : Fin m → ℝ × ℝ ↦ f k) (measurable_pi_apply k).aemeasurable
      (by fun_prop), hmpk.map_eq, integral_add_prod_gaussianReal]
  simp_rw [hmean_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  field_simp [hm0]; push_cast; ring

private lemma integral_piFinSuccAbove {m : ℕ} (μ₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ₀]
    (i : Fin (m + 1)) {F : (Fin (m + 1) → ℝ × ℝ) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : Fin (m + 1) ↦ μ₀)) :
    ∫ zTable : Fin (m + 1) → ℝ × ℝ, F zTable ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ₀) =
      ∫ x : ℝ × ℝ, (∫ f : Fin m → ℝ × ℝ, F (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f)
        ∂(Measure.pi fun _ : Fin m ↦ μ₀)) ∂μ₀ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) i).symm
  have hmp : MeasurePreserving e (μ₀.prod (Measure.pi fun _ : Fin m ↦ μ₀))
      (Measure.pi fun _ : Fin (m + 1) ↦ μ₀) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₀) i).symm
  have hint_e : Integrable (fun xf ↦ F (e xf)) (μ₀.prod (Measure.pi fun _ : Fin m ↦ μ₀)) :=
    (hmp.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hF_meas : AEStronglyMeasurable F
      (Measure.map e (μ₀.prod (Measure.pi fun _ : Fin m ↦ μ₀))) := by
    rw [hmp.map_eq]; exact hF.aestronglyMeasurable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_meas,
    integral_prod (fun xf ↦ F (e xf)) hint_e]
  rfl

/-- Gaussian expectation lower bound on `|deltaMean zTable i|`: for `2 ≤ n`, `μ : ℝ`, `v : ℝ≥0`,
and any coordinate `i : Fin n`, `2 * v / π ≤ E[|deltaMean zTable i|]`. -/
theorem integral_abs_deltaMean_ge {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    2 * (v : ℝ) / Real.pi ≤
      ∫ zTable : Fin n → ℝ × ℝ, |deltaMean zTable i|
        ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) := by
  rcases n with _ | m
  · omega
  let μ₀ := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let μPi := Measure.pi fun _ : Fin (m + 1) ↦ μ₀
  let μRest := Measure.pi fun _ : Fin m ↦ μ₀
  have hshift := measurePreserving_shift_pi_gaussianReal (n := m + 1) μ v
  have h_center : ∫ zTable : Fin (m + 1) → ℝ × ℝ, |deltaMean zTable i|
      ∂(Measure.pi fun _ : Fin (m + 1) ↦ (gaussianReal μ v).prod (gaussianReal μ v)) =
      ∫ uTable : Fin (m + 1) → ℝ × ℝ, |deltaMean uTable i| ∂μPi := by
    conv_lhs =>
      rw [show (fun zTable : Fin (m + 1) → ℝ × ℝ ↦ |deltaMean zTable i|) =
          fun zTable ↦ |deltaMean (fun j ↦ ((zTable j).1 - μ, (zTable j).2 - μ)) i|
          from funext fun zTable ↦ congrArg abs (deltaMean_sub_const zTable μ i).symm,
        ← integral_map (f := fun uTable : Fin (m + 1) → ℝ × ℝ ↦ |deltaMean uTable i|)
          hshift.measurable.aemeasurable
          (continuous_abs.measurable.comp (measurable_deltaMean i)).aestronglyMeasurable,
        hshift.map_eq]
  rw [h_center, integral_piFinSuccAbove μ₀ i (integrable_abs_deltaMean (n := m + 1) 0 v i)]
  have hm_ge : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have h_coeff : 0 ≤ 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
  have h_inner_abs : ∀ x : ℝ × ℝ,
      (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * |(x.1 - x.2) * (x.1 + x.2)| ≤
        ∫ f : Fin m → ℝ × ℝ,
          |deltaMean (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) i| ∂μRest := fun x ↦ by
    have h_inner_eq := integral_insertNth_deltaMean (m := m) 0 v i x
    rw [mul_zero, sub_zero] at h_inner_eq
    calc (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * |(x.1 - x.2) * (x.1 + x.2)|
        = |((1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (x.1 - x.2) * (x.1 + x.2))| := by
          conv_lhs => rw [← abs_of_nonneg h_coeff, ← abs_mul, ← mul_assoc]
      _ = |∫ f : Fin m → ℝ × ℝ,
            deltaMean (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) i ∂μRest| := by rw [h_inner_eq]
      _ ≤ ∫ f : Fin m → ℝ × ℝ,
            |deltaMean (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) i| ∂μRest :=
          abs_integral_le_integral_abs
  have h_coeff_ge : (1 / 2 : ℝ) ≤ 1 - ((m + 1 : ℕ) : ℝ)⁻¹ := by
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hm_ge]
  have h_prod_int : Integrable (fun x : ℝ × ℝ ↦ |(x.1 - x.2) * (x.1 + x.2)|) μ₀ := by
    refine Integrable.mono' ((integrable_fst_sq_gaussianReal_prod 0 v).const_mul 2)
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _),
      show (x.1 - x.2) * (x.1 + x.2) = x.1 ^ 2 - x.2 ^ 2 by ring, abs_le]
    constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h_rhs_int : Integrable (fun x : ℝ × ℝ ↦ ∫ f : Fin m → ℝ × ℝ,
      |deltaMean (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) i| ∂μRest) μ₀ := by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₀) i).symm
    exact ((hmp.integrable_comp (continuous_abs.measurable.comp
      (measurable_deltaMean i)).aestronglyMeasurable).mpr
      (integrable_abs_deltaMean (n := m + 1) 0 v i)).integral_prod_left
  calc 2 * (v : ℝ) / Real.pi = (1 / 2 : ℝ) * (4 * (v : ℝ) / Real.pi) := by ring
    _ ≤ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (4 * (v : ℝ) / Real.pi) :=
        mul_le_mul_of_nonneg_right h_coeff_ge (by positivity)
    _ = ∫ x : ℝ × ℝ, (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * |(x.1 - x.2) * (x.1 + x.2)| ∂μ₀ := by
        rw [integral_const_mul, integral_abs_sub_mul_add_gaussianReal]
    _ ≤ _ := integral_mono (h_prod_int.const_mul _) h_rhs_int h_inner_abs

/-- Exact conditional expectation of `deltaMean zTable i` given the `i`-th supersample pair
`zTable i` under the i.i.d. Gaussian supersample law:
`E[deltaMean zTable i | Z_i^±] = (1 - n⁻¹) * ((Z_i^- - Z_i^+) * (Z_i^- + Z_i^+ - 2 * μ))` a.e. -/
theorem condExp_deltaMean_eq_ae {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    let μTable : Measure (Fin n → ℝ × ℝ) :=
      Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)
    (μTable[fun zTable : Fin n → ℝ × ℝ ↦ deltaMean zTable i |
        MeasurableSpace.comap (fun zTable : Fin n → ℝ × ℝ ↦ zTable i) inferInstance]) =ᵐ[μTable]
      fun zTable ↦ (1 - (n : ℝ)⁻¹) *
        ((zTable i).1 - (zTable i).2) * ((zTable i).1 + (zTable i).2 - 2 * μ) := by
  intro μTable; rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  have hm : MeasurableSpace.comap (fun zTable : Fin (m + 1) → ℝ × ℝ ↦ zTable i) inferInstance ≤
      (inferInstance : MeasurableSpace (Fin (m + 1) → ℝ × ℝ)) :=
    (measurable_pi_apply (X := fun _ : Fin (m + 1) ↦ ℝ × ℝ) i).comap_le
  let g₀ : ℝ × ℝ → ℝ := fun x ↦ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * (x.1 - x.2) * (x.1 + x.2 - 2 * μ)
  let g : (Fin (m + 1) → ℝ × ℝ) → ℝ := fun zTable ↦ g₀ (zTable i)
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap
      (fun zTable : Fin (m + 1) → ℝ × ℝ ↦ zTable i) inferInstance] g :=
    (by fun_prop : StronglyMeasurable g₀).comp_measurable (comap_measurable _)
  have hg₀_int : Integrable g₀ ((gaussianReal μ v).prod (gaussianReal μ v)) := by
    refine Integrable.mono' ((((integrable_fst_sq_gaussianReal_prod μ v).const_mul 2).add
      ((TauCeti.Probability.integrable_abs_add_abs_gaussianReal μ μ v v).const_mul
        |2 * μ|)).const_mul |1 - ((m + 1 : ℕ) : ℝ)⁻¹|) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, show g₀ x = (1 - ((m + 1 : ℕ) : ℝ)⁻¹) *
        ((x.1 ^ 2 - x.2 ^ 2) - 2 * μ * (x.1 - x.2)) by dsimp only [g₀]; ring, abs_mul]
    have h12 : |x.1 ^ 2 - x.2 ^ 2| ≤ 2 * (x.1 ^ 2 + x.2 ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h3 : |2 * μ * (x.1 - x.2)| ≤ |2 * μ| * (|x.1| + |x.2|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h12 h3)) (abs_nonneg _)
  have hg_int : Integrable g μTable :=
    ((measurePreserving_eval (fun _ : Fin (m + 1) ↦ (gaussianReal μ v).prod (gaussianReal μ v))
      i).integrable_comp hg₀_int.aestronglyMeasurable).mpr hg₀_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_deltaMean μ v i)
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  rcases hs with ⟨t, ht, rfl⟩
  let μ₀ := (gaussianReal μ v).prod (gaussianReal μ v)
  let μRest := Measure.pi fun _ : Fin m ↦ μ₀
  let φ : (Fin (m + 1) → ℝ × ℝ) → ℝ := fun zTable ↦ t.indicator (fun _ ↦ 1) (zTable i)
  have hsplit_set : ∀ (F : (Fin (m + 1) → ℝ × ℝ) → ℝ), Integrable F μTable →
      ∫ zTable in (fun zTable : Fin (m + 1) → ℝ × ℝ ↦ zTable i) ⁻¹' t, F zTable ∂μTable =
        ∫ x : ℝ × ℝ, t.indicator (fun _ ↦ (1 : ℝ)) x *
          (∫ f : Fin m → ℝ × ℝ, F (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) ∂μRest) ∂μ₀ :=
    fun F hF ↦ by
      have hmeas : AEStronglyMeasurable φ μTable :=
        ((measurable_const.indicator ht).comp
          (measurable_pi_apply (X := fun _ : Fin (m + 1) ↦ ℝ × ℝ) i)).aestronglyMeasurable
      have hφ_le : ∀ zTable : Fin (m + 1) → ℝ × ℝ, ‖φ zTable‖ ≤ 1 := fun zTable ↦ by
        by_cases hz : zTable i ∈ t <;> simp [φ, hz]
      have hφF : Integrable (fun zTable ↦ φ zTable * F zTable) μTable :=
        hF.bdd_mul hmeas (ae_of_all _ hφ_le)
      rw [← integral_indicator (ht.preimage (measurable_pi_apply i)),
        show (fun zTable : Fin (m + 1) → ℝ × ℝ ↦ ((fun z ↦ z i) ⁻¹' t).indicator F zTable) =
          fun zTable ↦ φ zTable * F zTable from funext fun zTable ↦ by
            by_cases hz : zTable i ∈ t <;> simp [φ, hz],
        integral_piFinSuccAbove μ₀ i hφF]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp_rw [show ∀ f : Fin m → ℝ × ℝ,
          φ (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) *
            F (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) =
          t.indicator (fun _ ↦ (1 : ℝ)) x * F (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f)
        from fun _ ↦ by simp [φ, Fin.insertNth_apply_same], integral_const_mul]
      rfl
  rw [hsplit_set g hg_int, hsplit_set _ (integrable_deltaMean μ v i)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have h1 : (∫ f : Fin m → ℝ × ℝ, g (Fin.insertNth (α := fun _ ↦ ℝ × ℝ) i x f) ∂μRest) =
      g₀ x := by
    simp [g, Fin.insertNth_apply_same, integral_const, probReal_univ]
  dsimp only [μRest, μ₀] at h1 ⊢
  rw [h1, integral_insertNth_deltaMean μ v i x]

/-- **Counterexample to the uncentered conditional expectation formula when `μ ≠ 0`**:
for `n = 2` and `μ = 1`:
1. At `(z₀⁻, z₀⁺) = (1, 0)`, the conditional expectation of `deltaMean` given `Z₀^± = (1, 0)` is
   `-1/2`, disproving `(1 - 1/n) * ((Z₀⁻)^2 - (Z₀⁺)^2) = 1/2`.
2. At `v = 1`, `condExp` of `deltaMean · 0` given `Z₀^±` is not `a.e.` equal to
   `fun zTable ↦ (1 - 2⁻¹) * ((zTable 0).1 ^ 2 - (zTable 0).2 ^ 2)`. -/
theorem cmi_condExp_deltaMean_uncentered_ne :
    (∀ v : ℝ≥0,
      ∫ z₁ : ℝ × ℝ, deltaMean ![((1 : ℝ), (0 : ℝ)), z₁] 0
          ∂((gaussianReal (1 : ℝ) v).prod (gaussianReal (1 : ℝ) v)) = -(2⁻¹ : ℝ) ∧
        -(2⁻¹ : ℝ) ≠ (1 - (2 : ℝ)⁻¹) * ((1 : ℝ) ^ 2 - (0 : ℝ) ^ 2)) ∧
    ¬ ((Measure.pi fun _ : Fin 2 ↦
          (gaussianReal (1 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1))[
          fun zTable : Fin 2 → ℝ × ℝ ↦ deltaMean zTable 0 |
            MeasurableSpace.comap (fun zTable : Fin 2 → ℝ × ℝ ↦ zTable 0) inferInstance] =ᵐ[
          Measure.pi fun _ : Fin 2 ↦ (gaussianReal (1 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)]
        fun zTable ↦ (1 - (2 : ℝ)⁻¹) * ((zTable 0).1 ^ 2 - (zTable 0).2 ^ 2)) := by
  refine ⟨fun v ↦ ⟨?_, by norm_num⟩, ?_⟩
  · have hfun : (fun z₁ : ℝ × ℝ ↦ deltaMean ![((1 : ℝ), (0 : ℝ)), z₁] 0) =
        fun z₁ ↦ 2⁻¹ - 2⁻¹ * (z₁.1 + z₁.2) := by
      ext z₁; rw [deltaMean_eq, supersampleMean_def, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hfun, integral_sub (integrable_const _)
        ((integrable_add_prod_gaussianReal 1 v).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_add_prod_gaussianReal]
    norm_num
  · intro heq
    let μTable := Measure.pi fun _ : Fin 2 ↦ (gaussianReal (1 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)
    have hae_diff : ∀ᵐ zTable ∂μTable, (zTable 0).1 - (zTable 0).2 = 0 := by
      filter_upwards [(condExp_deltaMean_eq_ae (n := 2) (1 : ℝ) 1 0).symm.trans heq] with zTable hz
      linarith [show (1 - (2 : ℝ)⁻¹) * ((zTable 0).1 - (zTable 0).2) *
          ((zTable 0).1 + (zTable 0).2 - 2 * 1) -
          (1 - (2 : ℝ)⁻¹) * ((zTable 0).1 ^ 2 - (zTable 0).2 ^ 2) =
          -((zTable 0).1 - (zTable 0).2) by ring]
    have hmap0 : μTable.map (fun zTable : Fin 2 → ℝ × ℝ ↦ (zTable 0).1 - (zTable 0).2) =
        gaussianReal 0 2 := by
      have hmp0 := measurePreserving_eval
        (fun _ : Fin 2 ↦ (gaussianReal (1 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)) 0
      rw [show (fun zTable : Fin 2 → ℝ × ℝ ↦ (zTable 0).1 - (zTable 0).2) =
          (fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ Function.eval 0 from rfl,
        ← Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2)
          (measurable_pi_apply 0), hmp0.map_eq]
      have hcenter : ((gaussianReal (1 : ℝ) 1).prod (gaussianReal (1 : ℝ) 1)).map
          (fun p : ℝ × ℝ ↦ (p.1 - 1, p.2 - 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
        rw [show (fun p : ℝ × ℝ ↦ (p.1 - 1, p.2 - 1)) = Prod.map (· - 1) (· - 1) from rfl,
          ← Measure.map_prod_map (gaussianReal 1 1) (gaussianReal 1 1) (by fun_prop) (by fun_prop),
          gaussianReal_map_sub_const, sub_self]
      rw [show (fun p : ℝ × ℝ ↦ p.1 - p.2) = Prod.fst ∘ (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2)) ∘
            (fun p : ℝ × ℝ ↦ (p.1 - 1, p.2 - 1)) from funext fun p ↦ by simp,
        ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop), hcenter, map_sub_add_prod_gaussianReal,
        ← Measure.fst, Measure.fst_prod]
      norm_num
    have hzero : μTable {zTable : Fin 2 → ℝ × ℝ | (zTable 0).1 - (zTable 0).2 = 0} = 1 := by
      rw [ae_iff] at hae_diff
      have hs : MeasurableSet {zTable : Fin 2 → ℝ × ℝ | (zTable 0).1 - (zTable 0).2 = 0} :=
        measurableSet_eq_fun (by fun_prop) measurable_const
      have hsum := measure_add_measure_compl (μ := μTable) hs
      rw [show {zTable : Fin 2 → ℝ × ℝ | (zTable 0).1 - (zTable 0).2 = 0}ᶜ =
          {zTable | ¬ (zTable 0).1 - (zTable 0).2 = 0} from rfl,
        hae_diff, add_zero, measure_univ] at hsum
      exact hsum
    rw [show {zTable : Fin 2 → ℝ × ℝ | (zTable 0).1 - (zTable 0).2 = 0} =
        (fun zTable : Fin 2 → ℝ × ℝ ↦ (zTable 0).1 - (zTable 0).2) ⁻¹' {0} from rfl,
      ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0), hmap0] at hzero
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (2 : ℝ≥0)) two_ne_zero
    rw [measure_singleton] at hzero
    exact zero_ne_one hzero

end GaussianExpectationLowerBound

section GaussianLowerBounds

private lemma centeredCGF_le_of_zero_mean_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {F : Ω → ℝ} {B lam : ℝ}
    (hlam : 0 ≤ lam) (hF : Integrable F ν)
    (hexp : Integrable (fun ω ↦ Real.exp (lam * F ω)) ν)
    (hmean : ∫ ω, F ω ∂ν = 0) (hB : ∀ ω, |F ω| ≤ B) :
    centeredCGF F ν lam ≤ ENNReal.ofReal (lam * B) := by
  rw [centeredCGF_eq_ofReal_log (by simpa [hmean] using hexp), hmean]
  simp_rw [sub_zero]
  have h1 : 1 ≤ ∫ ω, Real.exp (lam * F ω) ∂ν := by
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ Set.mem_univ _) (hF.const_mul lam) hexp
    simpa [Function.comp_def, integral_const_mul, hmean] using hj
  have h2 : ∫ ω, Real.exp (lam * F ω) ∂ν ≤ Real.exp (lam * B) := by
    refine (integral_mono hexp (integrable_const _) fun ω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hB ω)) hlam)).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ENNReal.ofReal_le_ofReal ((Real.log_le_log (by linarith) h2).trans_eq (Real.log_exp _))

private lemma condCGF_cmi_one_ne_top {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    condCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
      Prod.fst Q 1 ≠ ∞ := by
  intro P Q
  let g : (Fin n → ℝ × ℝ) → ℝ × (Fin n → Bool) → ℝ := fun zTable wr ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      rademacherSign (wr.2 i) * (sqLoss wr.1 (zTable i).1 - sqLoss wr.1 (zTable i).2)
  have hg : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦ g p.1 p.2) := by
    fun_prop
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hae : ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      sampleCondCGF (fun q ↦ g q.1 q.2) Prod.fst Q 1 zTable ≤
        ENNReal.ofReal (6 * ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2)) := by
    filter_upwards [sampleCondCGF_decoupled_gaussianMean_ae μ v (g := g) hg] with zTable hz
    rw [hz 1]
    let wMean : (Fin n → Bool) → ℝ :=
      fun rVec' ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j)
    have hmean : ∫ rr' : (Fin n → Bool) × (Fin n → Bool), g zTable (wMean rr'.1, rr'.2)
        ∂(μR.prod μR) = 0 := by
      simp only [g]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have h0 : ∀ i : Fin n, ∫ rr' : (Fin n → Bool) × (Fin n → Bool),
          rademacherSign (rr'.2 i) * (sqLoss (wMean rr'.1) (zTable i).1 -
            sqLoss (wMean rr'.1) (zTable i).2) ∂(μR.prod μR) = 0 := fun i ↦ by
        dsimp only [μR]
        exact integral_rademacherSign_mul_prod_eq_zero
          (fun rVec' ↦ sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2) i
      simp [h0]
    refine (centeredCGF_le_of_zero_mean_abs_le zero_le_one Integrable.of_finite
      Integrable.of_finite hmean fun rr' ↦ ?_).trans_eq (by rw [one_mul])
    simp only [g]
    rw [abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr (NeZero.pos n))]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, rademacherSign (rr'.2 i) *
          (sqLoss (wMean rr'.1) (zTable i).1 - sqLoss (wMean rr'.1) (zTable i).2)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |rademacherSign (rr'.2 i) *
          (sqLoss (wMean rr'.1) (zTable i).1 - sqLoss (wMean rr'.1) (zTable i).2)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n,
          (6 * ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [abs_mul, abs_rademacherSign, one_mul]
          exact abs_sqLoss_sub_le_six_sum_sq zTable i (wMean_sq_le_sum_sq zTable rr'.1)
      _ = 6 * ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  rw [condCGF_def, ← Measure.fst, fst_condDecoupledLaw]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hae)
  rw [map_supersample_zTable,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sum_sq_pi_gaussianReal μ v)
      (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact ENNReal.ofReal_ne_top

private lemma condCGF_cimi_one_ne_top {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi := condDecoupledLaw (fun p : ((Fin n → ℝ × ℝ) × (Fin n → Bool)) × ℝ ↦ p.2)
      (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    condCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
        rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
      Prod.fst Qi 1 ≠ ∞ := by
  intro P Qi
  have : NeZero n := ⟨i.pos.ne'⟩
  let g : (Fin n → ℝ × ℝ) → ℝ × (Fin n → Bool) → ℝ := fun zTable wr ↦
    rademacherSign (wr.2 i) * (sqLoss wr.1 (zTable i).1 - sqLoss wr.1 (zTable i).2)
  have hg : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × (Fin n → Bool)) ↦ g p.1 p.2) := by
    fun_prop
  let μR : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ uniformBoolMeasure
  have hae : ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
      sampleCondCGF (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
        Prod.fst Qi 1 zTable ≤
        ENNReal.ofReal (6 * ∑ j : Fin n, ((zTable j).1 ^ 2 + (zTable j).2 ^ 2)) := by
    filter_upwards [sampleCondCGF_cimi_eq_joint_ae μ v i,
      sampleCondCGF_decoupled_gaussianMean_ae μ v (g := g) hg] with zTable heq hz
    rw [heq 1, hz 1]
    let wMean : (Fin n → Bool) → ℝ :=
      fun rVec' ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, pickPair (zTable j) (rVec' j)
    have hmean : ∫ rr' : (Fin n → Bool) × (Fin n → Bool), g zTable (wMean rr'.1, rr'.2)
        ∂(μR.prod μR) = 0 := by
      dsimp only [g, μR]
      exact integral_rademacherSign_mul_prod_eq_zero
        (fun rVec' ↦ sqLoss (wMean rVec') (zTable i).1 - sqLoss (wMean rVec') (zTable i).2) i
    refine (centeredCGF_le_of_zero_mean_abs_le zero_le_one Integrable.of_finite
      Integrable.of_finite hmean fun rr' ↦ ?_).trans_eq (by rw [one_mul])
    simp only [g]; rw [abs_mul, abs_rademacherSign, one_mul]
    exact abs_sqLoss_sub_le_six_sum_sq zTable i (wMean_sq_le_sum_sq zTable rr'.1)
  rw [condCGF_def, ← Measure.fst, fst_condDecoupledLaw]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hae)
  rw [map_supersample_zTable,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sum_sq_pi_gaussianReal μ v)
      (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact ENNReal.ofReal_ne_top

/-- Finiteness of the conditional-CGF inverse Fenchel conjugate in the strengthened CMI bound for
Gaussian mean estimation. -/
theorem cmi_bound_ne_top_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    invFenchelConj (condCGF
        (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
          rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
        Prod.fst (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P) ≠ ⊤ := by
  intro P
  refine ne_top_of_le_ne_top ?_ (invFenchelConj_le (lam := 1) one_pos)
  rw [ENNReal.ofReal_one, div_one]
  exact ENNReal.add_ne_top.mpr
    ⟨condMutualInfoRV_ne_top_of_finite_right _ _ _ P, condCGF_cmi_one_ne_top μ v⟩

/-- Finiteness of each coordinate's conditional-CGF inverse Fenchel conjugate in the strengthened
CIMI bound for Gaussian mean estimation. -/
theorem cimi_bound_ne_top_gaussianMean {n : ℕ} (μ : ℝ) (v : ℝ≥0) (i : Fin n) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    invFenchelConj (condCGF
        (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
        Prod.fst (condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P) ≠ ⊤ := by
  intro P
  refine ne_top_of_le_ne_top ?_ (invFenchelConj_le (lam := 1) one_pos)
  rw [ENNReal.ofReal_one, div_one]
  exact ENNReal.add_ne_top.mpr
    ⟨condMutualInfoRV_ne_top_of_finite_right _ _ _ P, condCGF_cimi_one_ne_top μ v i⟩

/-- Extended-nonnegative strengthened CMI bound instantiated on Gaussian mean estimation. -/
theorem cmi_general_bound_gaussianMean_ennreal {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ENNReal.ofReal (expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss) ≤
        ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P u)
          ∂(P.map fun p ↦ p.1.1) ∧
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P u)
          ∂(P.map fun p ↦ p.1.1) ≤
        invFenchelConj (condCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q)
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P) :=
  cmi_general_bound_ennreal (gaussianReal μ v) (meanAlg n) sqLoss measurable_sqLoss
    (integrable_sqLoss_jointSampleLaw μ v) (integrable_sqLoss_decoupledSampleLaw μ v)

/-- Real-valued strengthened CMI bound instantiated on Gaussian mean estimation. -/
theorem cmi_general_bound_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss ≤
        ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P u)).toReal
          ∂(P.map fun p ↦ p.1.1) ∧
      ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P u)).toReal
          ∂(P.map fun p ↦ p.1.1) ≤
        (invFenchelConj (condCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
              rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst Q)
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P)).toReal :=
  cmi_general_bound (gaussianReal μ v) (meanAlg n) sqLoss measurable_sqLoss
    (integrable_sqLoss_jointSampleLaw μ v) (integrable_sqLoss_decoupledSampleLaw μ v)
    (cmi_bound_ne_top_gaussianMean μ v)

/-- Extended-nonnegative strengthened CIMI bound instantiated on Gaussian mean estimation. -/
theorem cimi_general_bound_gaussianMean_ennreal {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi : Fin n → Measure ((Fin n → ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    ENNReal.ofReal (expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
              rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst (Qi i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P u)
          ∂(P.map fun p ↦ p.1.1) ∧
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
              rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst (Qi i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P u)
          ∂(P.map fun p ↦ p.1.1) ≤
        (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj (condCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
              rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst (Qi i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P) :=
  cimi_general_bound_ennreal (gaussianReal μ v) (meanAlg n) sqLoss measurable_sqLoss
    (integrable_sqLoss_jointSampleLaw μ v) (integrable_sqLoss_decoupledSampleLaw μ v)

/-- Real-valued strengthened CIMI bound instantiated on Gaussian mean estimation. -/
theorem cimi_general_bound_gaussianMean {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi : Fin n → Measure ((Fin n → ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    expectedGenError (gaussianReal μ v) (meanAlg n) sqLoss ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
              rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst (Qi i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P u)).toReal
          ∂(P.map fun p ↦ p.1.1) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
              rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst (Qi i) lam u)
          (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P u)).toReal
          ∂(P.map fun p ↦ p.1.1) ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, (invFenchelConj (condCGF
            (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
              rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
            Prod.fst (Qi i))
          (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P)).toReal :=
  cimi_general_bound (gaussianReal μ v) (meanAlg n) sqLoss measurable_sqLoss
    (integrable_sqLoss_jointSampleLaw μ v) (integrable_sqLoss_decoupledSampleLaw μ v)
    (cimi_bound_ne_top_gaussianMean μ v)

/-- Agreement between `.toReal` of the `ENNReal` Lebesgue integral and the Bochner integral for the
strengthened CMI bound in Gaussian mean estimation. -/
theorem toReal_cmi_bound_eq_integral {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    (∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P u)
        ∂(P.map fun p ↦ p.1.1)).toReal =
      ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P u)).toReal
        ∂(P.map fun p ↦ p.1.1) := by
  intro P Q
  have hne := ne_top_of_le_ne_top (cmi_bound_ne_top_gaussianMean (n := n) μ v)
    (cmi_general_bound_gaussianMean_ennreal (n := n) μ v).2
  have hm := measurable_invFenchelConj_sampleCondCGF (P := Q) (U := Prod.fst)
    (F := fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
      rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
    (measurable_sampleCondMutualInfo (X := fun p ↦ p.2) (Y := fun p ↦ p.1.2)
      (U := fun p ↦ p.1.1) (P := P))
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm hne)).symm

/-- Agreement between `.toReal` of the `ENNReal` average Lebesgue integral and the Bochner average
integral for the strengthened CIMI bound in Gaussian mean estimation. -/
theorem toReal_cimi_bound_eq_integral {n : ℕ} (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi : Fin n → Measure ((Fin n → ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    ((n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P u)
        ∂(P.map fun p ↦ p.1.1)).toReal =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ u, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P u)).toReal
        ∂(P.map fun p ↦ p.1.1) := by
  intro P Qi
  have hle_each : ∀ i : Fin n,
      ∫⁻ u, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam u)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P u)
        ∂(P.map fun p ↦ p.1.1) ≠ ⊤ := fun i ↦ by
    refine ne_top_of_le_ne_top (cimi_bound_ne_top_gaussianMean μ v i) ?_
    have hl := lintegral_invFenchelConj_sampleCondCGF_le (P := Qi i) (U := Prod.fst)
      (F := fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
        rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
      (η := sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P)
    rwa [← Measure.fst, fst_condDecoupledLaw,
      ← condMutualInfoRV_eq_lintegral_sampleCondMutualInfo (by fun_prop) (by fun_prop)
        (by fun_prop)] at hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ hle_each i]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm := measurable_invFenchelConj_sampleCondCGF (P := Qi i) (U := Prod.fst)
    (F := fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
      rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
    (measurable_sampleCondMutualInfo (X := fun p ↦ p.2) (Y := fun p ↦ p.1.2 i)
      (U := fun p ↦ p.1.1) (P := P))
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm (hle_each i))).symm

private lemma integral_half_sq_sub_finOne (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun zTable : Fin 1 → ℝ × ℝ ↦ 2⁻¹ * ((zTable 0).1 - (zTable 0).2) ^ 2)
      (Measure.pi fun _ : Fin 1 ↦ (gaussianReal μ v).prod (gaussianReal μ v)) ∧
    ∫ zTable : Fin 1 → ℝ × ℝ, 2⁻¹ * ((zTable 0).1 - (zTable 0).2) ^ 2
      ∂(Measure.pi fun _ : Fin 1 ↦ (gaussianReal μ v).prod (gaussianReal μ v)) = (v : ℝ) := by
  let μ₀ := (gaussianReal μ v).prod (gaussianReal μ v)
  have hmp0 := measurePreserving_eval (fun _ : Fin 1 ↦ μ₀) 0
  have hmap : μ₀.map (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal 0 (2 * v) := by
    have hcenter : μ₀.map (fun p : ℝ × ℝ ↦ (p.1 - μ, p.2 - μ)) =
        (gaussianReal 0 v).prod (gaussianReal 0 v) := by
      rw [show (fun p : ℝ × ℝ ↦ (p.1 - μ, p.2 - μ)) = Prod.map (· - μ) (· - μ) from rfl,
        ← Measure.map_prod_map (gaussianReal μ v) (gaussianReal μ v) (by fun_prop) (by fun_prop),
        gaussianReal_map_sub_const, sub_self]
    rw [show (fun p : ℝ × ℝ ↦ p.1 - p.2) =
          Prod.fst ∘ (fun p : ℝ × ℝ ↦ (p.1 - p.2, p.1 + p.2)) ∘
            (fun p : ℝ × ℝ ↦ (p.1 - μ, p.2 - μ)) from funext fun p ↦ by simp,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hcenter, map_sub_add_prod_gaussianReal,
      ← Measure.fst, Measure.fst_prod]
  have hp_int : Integrable (fun p : ℝ × ℝ ↦ 2⁻¹ * (p.1 - p.2) ^ 2) μ₀ :=
    Integrable.mono' (integrable_fst_sq_gaussianReal_prod μ v) (by fun_prop)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; nlinarith [sq_nonneg (p.1 + p.2)])
  refine ⟨(hmp0.integrable_comp hp_int.aestronglyMeasurable).mpr hp_int, ?_⟩
  rw [← integral_map (f := fun p : ℝ × ℝ ↦ 2⁻¹ * (p.1 - p.2) ^ 2)
      (φ := fun zTable : Fin 1 → ℝ × ℝ ↦ zTable 0)
      (measurable_pi_apply 0).aemeasurable (by fun_prop), hmp0.map_eq,
    ← integral_map (f := fun x : ℝ ↦ 2⁻¹ * x ^ 2) (φ := fun p : ℝ × ℝ ↦ p.1 - p.2)
      (by fun_prop) (by fun_prop), hmap,
    integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
  push_cast; ring

/-- **`ENNReal` lower bound on the strengthened CMI bound for Gaussian mean estimation**
(`prop:CMI-CIMI-Gaussian`): for every `[NeZero n]`, `μ : ℝ`, and `v : ℝ≥0`, the strengthened CMI
bound (`eqn:CMI-general`) is at least `ENNReal.ofReal (v / π)`. -/
theorem cmi_bound_gaussianMean_ge_ennreal {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ENNReal.ofReal ((v : ℝ) / Real.pi) ≤
      ∫⁻ zTable, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P zTable)
        ∂(P.map fun p ↦ p.1.1) := by
  intro P Q
  by_cases hv : v = 0
  · simp [hv]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [Nat.cast_one]
    refine le_trans ?_ (lintegral_mono_ae (invFenchelConj_cmi_finOne_ae μ hv))
    rw [map_supersample_zTable, ← ofReal_integral_eq_lintegral_ofReal
      (integral_half_sq_sub_finOne μ v).1 (ae_of_all _ fun _ ↦ by positivity),
      (integral_half_sq_sub_finOne μ v).2]
    exact ENNReal.ofReal_le_ofReal
      (div_le_self (NNReal.coe_nonneg v) (by linarith [Real.pi_gt_three]))
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    refine le_trans ?_ (lintegral_mono_ae (invFenchelConj_cmi_ge_ae μ hv))
    have hint : Integrable
        (fun zTable : Fin n → ℝ × ℝ ↦ ∑ i : Fin n, |deltaMean zTable i| / (2 * n))
        (Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) :=
      integrable_finsetSum Finset.univ fun i _ ↦ (integrable_abs_deltaMean μ v i).div_const _
    rw [map_supersample_zTable,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      integral_finsetSum Finset.univ fun i _ ↦ (integrable_abs_deltaMean μ v i).div_const _]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (v : ℝ) / Real.pi
        = ∑ _i : Fin n, (2 * (v : ℝ) / Real.pi) / (2 * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn0, Real.pi_pos.ne']
      _ ≤ ∑ i : Fin n, (∫ zTable, |deltaMean zTable i|
            ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v))) / (2 * n) :=
          Finset.sum_le_sum fun i _ ↦
            div_le_div_of_nonneg_right (integral_abs_deltaMean_ge hn2 μ v i) (by positivity)
      _ = ∑ i : Fin n, ∫ zTable, |deltaMean zTable i| / (2 * n)
            ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) :=
          Finset.sum_congr rfl fun i _ ↦ (integral_div _ _).symm

/-- **`ENNReal` lower bound on the strengthened CIMI bound for Gaussian mean estimation**
(`prop:CMI-CIMI-Gaussian`): for every `[NeZero n]`, `μ : ℝ`, and `v : ℝ≥0`, the strengthened CIMI
bound (`eqn:CIMI-general`) is at least `ENNReal.ofReal (v / π)`. -/
theorem cimi_bound_gaussianMean_ge_ennreal {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi : Fin n → Measure ((Fin n → ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    ENNReal.ofReal ((v : ℝ) / Real.pi) ≤
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ zTable, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable)
        ∂(P.map fun p ↦ p.1.1) := by
  intro P Qi
  by_cases hv : v = 0
  · simp [hv]
  have heach : ∀ i : Fin n, ENNReal.ofReal ((v : ℝ) / Real.pi) ≤
      ∫⁻ zTable, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable)
        ∂(P.map fun p ↦ p.1.1) := fun i ↦ by
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [Fin.eq_zero i]
      have hae : ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
          ENNReal.ofReal (2⁻¹ * ((zTable 0).1 - (zTable 0).2) ^ 2) ≤
            invFenchelConj (fun lam ↦ sampleCondCGF
                (fun q : (Fin 1 → ℝ × ℝ) × ℝ × Bool ↦
                  rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 0).1 - sqLoss q.2.1 (q.1 0).2))
                Prod.fst (Qi 0) lam zTable)
              (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 0) (fun p ↦ p.1.1) P zTable) := by
        filter_upwards [sampleCondCGF_cimi_eq_joint_ae μ v (0 : Fin 1),
          invFenchelConj_cimi_finOne_ae μ hv] with zTable heq hge
        rwa [show (fun lam ↦ sampleCondCGF _ Prod.fst (Qi 0) lam zTable) = _ from funext heq]
      refine le_trans ?_ (lintegral_mono_ae hae)
      rw [map_supersample_zTable, ← ofReal_integral_eq_lintegral_ofReal
        (integral_half_sq_sub_finOne μ v).1 (ae_of_all _ fun _ ↦ by positivity),
        (integral_half_sq_sub_finOne μ v).2]
      exact ENNReal.ofReal_le_ofReal
        (div_le_self (NNReal.coe_nonneg v) (by linarith [Real.pi_gt_three]))
    · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
      have hae : ∀ᵐ zTable ∂(P.map fun p ↦ p.1.1),
          ENNReal.ofReal (2⁻¹ * |deltaMean zTable i|) ≤
            invFenchelConj (fun lam ↦ sampleCondCGF
                (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
                  rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
                Prod.fst (Qi i) lam zTable)
              (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable) := by
        filter_upwards [sampleCondCGF_cimi_eq_joint_ae μ v i,
          invFenchelConj_cimi_ge_ae μ hv i] with zTable heq hge
        rwa [show (fun lam ↦ sampleCondCGF _ Prod.fst (Qi i) lam zTable) = _ from funext heq]
      refine le_trans ?_ (lintegral_mono_ae hae)
      rw [map_supersample_zTable, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_abs_deltaMean μ v i).const_mul _) (ae_of_all _ fun _ ↦ by positivity),
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (v : ℝ) / Real.pi = 2⁻¹ * (2 * (v : ℝ) / Real.pi) := by ring
        _ ≤ 2⁻¹ * ∫ zTable, |deltaMean zTable i|
              ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal μ v).prod (gaussianReal μ v)) :=
            mul_le_mul_of_nonneg_left (integral_abs_deltaMean_ge hn2 μ v i) (by positivity)
  calc ENNReal.ofReal ((v : ℝ) / Real.pi)
      = (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, ENNReal.ofReal ((v : ℝ) / Real.pi) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n),
          one_mul]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ heach i) _

private lemma div_pi_sqrt_inv_log_two_le (v : ℝ≥0) :
    (v : ℝ) / (Real.pi * Real.sqrt (1 / Real.log 2)) ≤ (v : ℝ) / Real.pi := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hdiv : 1 ≤ 1 / Real.log 2 := (one_le_div hlog_pos).mpr hlog_le
  have h1le_sqrt : 1 ≤ Real.sqrt (1 / Real.log 2) := by simpa using Real.sqrt_le_sqrt hdiv
  exact div_le_div_of_nonneg_left (NNReal.coe_nonneg v) Real.pi_pos
    (le_mul_of_one_le_right Real.pi_pos.le h1le_sqrt)

/-- **`ENNReal` lower bound `v / (π * √(1 / log 2))` on the strengthened CMI bound**
(`prop:CMI-CIMI-Gaussian`). -/
theorem cmi_bound_gaussianMean_ge_log2_ennreal {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    ENNReal.ofReal ((v : ℝ) / (Real.pi * Real.sqrt (1 / Real.log 2))) ≤
      ∫⁻ zTable, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P zTable)
        ∂(P.map fun p ↦ p.1.1) :=
  (ENNReal.ofReal_le_ofReal (div_pi_sqrt_inv_log_two_le v)).trans
    (cmi_bound_gaussianMean_ge_ennreal μ v)

/-- **Real-valued lower bound `v / π` on the strengthened CMI bound**
(`prop:CMI-CIMI-Gaussian`). -/
theorem cmi_bound_gaussianMean_ge {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    (v : ℝ) / Real.pi ≤
      ∫ zTable, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P zTable)).toReal
        ∂(P.map fun p ↦ p.1.1) := by
  intro P Q
  rw [← toReal_cmi_bound_eq_integral (n := n) μ v]
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top (cmi_bound_ne_top_gaussianMean (n := n) μ v)
      (cmi_general_bound_gaussianMean_ennreal (n := n) μ v).2)).mp
    (cmi_bound_gaussianMean_ge_ennreal (n := n) μ v)

/-- **Real-valued lower bound `v / (π * √(1 / log 2))` on the strengthened CMI bound**
(`prop:CMI-CIMI-Gaussian`, lines 427–429). -/
theorem cmi_bound_gaussianMean_ge_log2 {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Q := condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P
    (v : ℝ) / (Real.pi * Real.sqrt (1 / Real.log 2)) ≤
      ∫ zTable, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × (Fin n → Bool) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
            rademacherSign (q.2.2 i) * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst Q lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2) (fun p ↦ p.1.1) P zTable)).toReal
        ∂(P.map fun p ↦ p.1.1) :=
  (div_pi_sqrt_inv_log_two_le v).trans (cmi_bound_gaussianMean_ge μ v)

/-- **`ENNReal` lower bound `v / (π * √(1 / log 2))` on the strengthened CIMI bound**
(`prop:CMI-CIMI-Gaussian`). -/
theorem cimi_bound_gaussianMean_ge_log2_ennreal {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi : Fin n → Measure ((Fin n → ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    ENNReal.ofReal ((v : ℝ) / (Real.pi * Real.sqrt (1 / Real.log 2))) ≤
      (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ zTable, invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable)
        ∂(P.map fun p ↦ p.1.1) :=
  (ENNReal.ofReal_le_ofReal (div_pi_sqrt_inv_log_two_le v)).trans
    (cimi_bound_gaussianMean_ge_ennreal μ v)

/-- **Real-valued lower bound `v / π` on the strengthened CIMI bound**
(`prop:CMI-CIMI-Gaussian`). -/
theorem cimi_bound_gaussianMean_ge {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi : Fin n → Measure ((Fin n → ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    (v : ℝ) / Real.pi ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ zTable, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable)).toReal
        ∂(P.map fun p ↦ p.1.1) := by
  intro P Qi
  rw [← toReal_cimi_bound_eq_integral (n := n) μ v]
  have hsum_ne : (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, invFenchelConj (condCGF
        (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
          rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
        Prod.fst (Qi i))
      (condMutualInfoRV (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
      (ENNReal.sum_ne_top.mpr fun i _ ↦ cimi_bound_ne_top_gaussianMean μ v i)
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top hsum_ne (cimi_general_bound_gaussianMean_ennreal (n := n) μ v).2)).mp
    (cimi_bound_gaussianMean_ge_ennreal (n := n) μ v)

/-- **Real-valued lower bound `v / (π * √(1 / log 2))` on the strengthened CIMI bound**
(`prop:CMI-CIMI-Gaussian`, lines 427–429). -/
theorem cimi_bound_gaussianMean_ge_log2 {n : ℕ} [NeZero n] (μ : ℝ) (v : ℝ≥0) :
    let P := supersampleLaw (gaussianReal μ v) (meanAlg n)
    let Qi : Fin n → Measure ((Fin n → ℝ × ℝ) × ℝ × Bool) := fun i ↦
      condDecoupledLaw (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P
    (v : ℝ) / (Real.pi * Real.sqrt (1 / Real.log 2)) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ zTable, (invFenchelConj (fun lam ↦ sampleCondCGF
          (fun q : (Fin n → ℝ × ℝ) × ℝ × Bool ↦
            rademacherSign q.2.2 * (sqLoss q.2.1 (q.1 i).1 - sqLoss q.2.1 (q.1 i).2))
          Prod.fst (Qi i) lam zTable)
        (sampleCondMutualInfo (fun p ↦ p.2) (fun p ↦ p.1.2 i) (fun p ↦ p.1.1) P zTable)).toReal
        ∂(P.map fun p ↦ p.1.1) :=
  (div_pi_sqrt_inv_log_two_le v).trans (cimi_bound_gaussianMean_ge μ v)

end GaussianLowerBounds

end Papers.arxiv_2012_09922
