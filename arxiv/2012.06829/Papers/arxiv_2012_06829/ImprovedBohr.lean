module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Bohr radius for certain close-to-convex harmonic mappings", arXiv:2012.06829
   (v1), https://arxiv.org/abs/2012.06829. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06829.Geometry
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Improved Bohr and Bohr–Type Inequalities for $\mathcal{P}_{\mathcal{H}}^0(\alpha)$

This module formalizes Sections 3 and 5 of Ahamed–Allu–Halder for the close-to-convex harmonic
class $\mathcal{P}_{\mathcal{H}}^0(\alpha)$ (`0 ≤ α < 1`), together with the cited analytic
Kayumov–Ponnusamy refinements (`him-thm-3.1`, `him-thm-3.4`) and rigorous errata analyses for
Corollary 3.4 and Theorem 2.16.

## Main declarations

* `Papers.arxiv_2012_06829.cited_kayumov_ponnusamy_area_one`,
  `Papers.arxiv_2012_06829.cited_kayumov_ponnusamy_area_two`,
  `Papers.arxiv_2012_06829.cited_kayumov_ponnusamy_quad`: cited Kayumov–Ponnusamy theorems.
* `Papers.arxiv_2012_06829.polyP`, `Papers.arxiv_2012_06829.improvedBohrEq5`,
  `Papers.arxiv_2012_06829.existsUnique_root_improvedBohrEq5`,
  `Papers.arxiv_2012_06829.theorem_2_13`, `Papers.arxiv_2012_06829.theorem_2_13_sharp`:
  Theorem 2.13 and sharpness.
* `Papers.arxiv_2012_06829.corollary_3_4`, `Papers.arxiv_2012_06829.corollary_3_4_sharp`,
  `Papers.arxiv_2012_06829.corollary34PrintedEq`,
  `Papers.arxiv_2012_06829.existsUnique_root_corollary34PrintedEq`,
  `Papers.arxiv_2012_06829.corollary_3_4_printed_valid`,
  `Papers.arxiv_2012_06829.corollary_3_4_printed_not_sharp`: Corollary 3.4 and errata analysis.
* `Papers.arxiv_2012_06829.hasSum_pow_div_sq_add_two`,
  `Papers.arxiv_2012_06829.improvedBohrEq6`,
  `Papers.arxiv_2012_06829.existsUnique_root_improvedBohrEq6`,
  `Papers.arxiv_2012_06829.theorem_2_16`, `Papers.arxiv_2012_06829.theorem_2_16_sharp`,
  `Papers.arxiv_2012_06829.improvedBohrEq6Printed`,
  `Papers.arxiv_2012_06829.existsUnique_root_improvedBohrEq6Printed`,
  `Papers.arxiv_2012_06829.theorem_2_16_printed_valid`,
  `Papers.arxiv_2012_06829.theorem_2_16_printed_not_sharp`: Theorem 2.16 and errata analysis.
* `Papers.arxiv_2012_06829.bohrTypeEq10`,
  `Papers.arxiv_2012_06829.existsUnique_root_bohrTypeEq10`,
  `Papers.arxiv_2012_06829.theorem_2_31`, `Papers.arxiv_2012_06829.theorem_2_31_sharp`:
  Theorem 2.31 and sharpness.

## Source correspondence

Compiled source: `Ahamed-Vasu-Himadri-p1_-12-12-2020.tex`
(`arXiv:2012.06829v1`).

* Section 3 (`him-thm-3.1`, `him-thm-3.4`): `cited_kayumov_ponnusamy_area_one`,
  `cited_kayumov_ponnusamy_area_two`, `cited_kayumov_ponnusamy_quad`.
* Section 3 & Section 6 (`th-2.13`, `e-2.14`, `e-2.15`): `polyP`, `improvedBohrEq5`,
  `existsUnique_root_improvedBohrEq5`, `theorem_2_13`, `theorem_2_13_sharp`.
* Section 3 (`cor-3.4`, `e-2.11`, `e-2.12`): `corollary_3_4`, `corollary_3_4_sharp`,
  `corollary34PrintedEq`, `existsUnique_root_corollary34PrintedEq`,
  `corollary_3_4_printed_valid`, `corollary_3_4_printed_not_sharp`.
* Section 3 & Section 6 (`th-2.16`, `e-2.17`, `e-2.18`): `hasSum_pow_div_sq_add_two`,
  `improvedBohrEq6`, `existsUnique_root_improvedBohrEq6`, `theorem_2_16`, `theorem_2_16_sharp`,
  `improvedBohrEq6Printed`, `existsUnique_root_improvedBohrEq6Printed`,
  `theorem_2_16_printed_valid`, `theorem_2_16_printed_not_sharp`.
* Section 5 & Section 6 (`th-2.31`, `e-2.32`, `e-2.33`): `bohrTypeEq10`,
  `existsUnique_root_bohrTypeEq10`, `theorem_2_31`, `theorem_2_31_sharp`.

## Formalization Notes

* **Errata #3 (`cor-3.4`, `e-2.12`)**: The printed equation replaces $r^2 + \ln(1 - r^2)$ by
  $r + \ln(1 - r)$ in the $N = 1$ specialization of `th-2.13`. Inequality `e-2.11` still holds
  up to the printed root (`corollary_3_4_printed_valid`), but the printed root is strictly smaller
  than the true sharp radius $r_1(\alpha)$ for every $\alpha \in [0, 1)$, disproving sharpness of
  `e-2.12` (`corollary_3_4_printed_not_sharp`).
* **Errata #4 (`th-2.16`, `e-2.18`)**: The theorem statement prints $4(1 - \alpha^2)$ instead of
  the proof's $4(1 - \alpha)^2$ (function $H_6$). Inequality `e-2.17` still holds up to the
  printed root (`theorem_2_16_printed_valid`), but for every $\alpha \in (0, 1)$ the printed root
  is strictly smaller than the true sharp root of $H_6$, disproving sharpness of `e-2.18`
  (`theorem_2_16_printed_not_sharp`).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_06829

/-! ### Shared Logarithmic, Series, and Monotonicity Helpers -/

section SharedHelpers

private lemma log_two_sub_two_mul {r : ℝ} (hr : r < 1) :
    Real.log (2 - 2 * r) = Real.log 2 + Real.log (1 - r) := by
  rw [show 2 - 2 * r = 2 * (1 - r) by ring, Real.log_mul (by norm_num) (sub_pos.mpr hr).ne']

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun r ↦ ∑ i ∈ s, f i r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma strictMonoOn_neg_add_log :
    StrictMonoOn (fun u : ℝ ↦ -(u + Real.log (1 - u))) (Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    ((continuousOn_id.add ((continuousOn_const.sub continuousOn_id).log
      fun u hu ↦ by dsimp; linarith [hu.2])).neg) fun u hu ↦ ?_
  rw [interior_Ico] at hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hd : HasDerivAt (fun x : ℝ ↦ -(x + Real.log (1 - x))) (-(1 + -1 / (1 - u))) u :=
    ((hasDerivAt_id u).add (((hasDerivAt_id u).const_sub 1).log h1u.ne')).neg
  rw [hd.deriv, show -(1 + -1 / (1 - u)) = u / (1 - u) by field_simp [h1u.ne']; ring]
  exact div_pos hu.1 h1u

private noncomputable def linearPart (α r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r))

private lemma linearPart_eq_sub_distLowerBound (α : ℝ) {r : ℝ} (hr : r < 1) :
    linearPart α r = r + 2 * (1 - α) * (-(r + Real.log (1 - r))) - distLowerBound α := by
  dsimp only [linearPart]; rw [log_two_sub_two_mul hr, distLowerBound_def]; ring

private lemma strictMonoOn_and_existsUnique_root_of_eq_linearPart_add {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {H G : ℝ → ℝ} (hEq : ∀ r ∈ Ico (0 : ℝ) 1, H r = linearPart α r + G r)
    (hG_cont : ContinuousOn G (Ico 0 1)) (hG_mono : MonotoneOn G (Ico 0 1)) (hG0 : G 0 = 0) :
    StrictMonoOn H (Ico 0 1) ∧ ∃! r₀ ∈ Ioo (0 : ℝ) 1, H r₀ = 0 := by
  have hL_cont : ContinuousOn (linearPart α) (Ico 0 1) :=
    (continuousOn_id.sub continuousOn_const).sub (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).add
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
          fun r hr ↦ by dsimp; linarith [hr.2])))
  have hL_mono : StrictMonoOn (linearPart α) (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rw [linearPart_eq_sub_distLowerBound α hr₁.2, linearPart_eq_sub_distLowerBound α hr₂.2]
    have hlog := strictMonoOn_neg_add_log hr₁ hr₂ hlt
    nlinarith
  have hmono : StrictMonoOn H (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rw [hEq r₁ hr₁, hEq r₂ hr₂]
    exact add_lt_add_of_lt_of_le (hL_mono hr₁ hr₂ hlt) (hG_mono hr₁ hr₂ hlt.le)
  have h0 : H 0 < 0 := by
    rw [hEq 0 ⟨le_rfl, zero_lt_one⟩, hG0, add_zero, linearPart_eq_sub_distLowerBound α zero_lt_one]
    simp only [sub_zero, Real.log_one, add_zero, neg_zero, mul_zero, zero_sub]
    linarith [distLowerBound_pos hα0]
  have htop : Tendsto H (𝓝[<] 1) atTop := by
    have hlow : Tendsto (fun r : ℝ ↦ 2 * (1 - α) * (-Real.log (1 - r)) +
        (-2 * (1 - α) - distLowerBound α)) (𝓝[<] 1) atTop :=
      tendsto_atTop_add_const_right _ _
        (Tendsto.const_mul_atTop (by linarith) tendsto_neg_log_one_sub_atTop)
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hlow
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hG_nn : 0 ≤ G r := by
      have := hG_mono ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1.le
      rwa [hG0] at this
    rw [hEq r ⟨hr.1.le, hr.2⟩, linearPart_eq_sub_distLowerBound α hr.2]
    nlinarith [hr.1, hr.2]
  exact ⟨hmono, existsUnique_root_Ioo_of_continuousOn_strictMono
    ((hL_cont.add hG_cont).congr hEq) hmono h0 htop⟩

private lemma tsum_norm_taylorCoeff_add_mul_pow_le {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + N)‖ +
        ‖Complex.taylorCoeffAtZero g (n + N)‖) * r ^ (n + N) ≤
      2 * (1 - α) * (-(Real.log (1 - r) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hdom := (hasSum_pow_div_add_N hr_abs (by omega : 1 ≤ N)).mul_left (2 * (1 - α))
  have hterm : ∀ n : ℕ, (‖Complex.taylorCoeffAtZero h (n + N)‖ +
      ‖Complex.taylorCoeffAtZero g (n + N)‖) * r ^ (n + N) ≤
      2 * (1 - α) * (r ^ (n + N) / (n + N : ℝ)) := fun n ↦
    (mul_le_mul_of_nonneg_right (hf.norm_taylorCoeff_add_le (n := n + N) (by omega))
      (pow_nonneg hr0 _)).trans_eq (by push_cast; ring)
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hdom.summable).tsum_le_tsum
    hterm hdom.summable).trans_eq hdom.tsum_eq

private lemma tsum_norm_taylorCoeff_add_mul_pow_extremalAnalytic {α : ℝ} (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * r ^ (n + N) =
      2 * (1 - α) * (-(Real.log (1 - r) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hdom := (hasSum_pow_div_add_N hr_abs (by omega : 1 ≤ N)).mul_left (2 * (1 - α))
  rw [← hdom.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [norm_taylorCoeffAtZero_extremalAnalytic_ge_two hα1 (n := n + N) (by omega),
    show Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N) = 0 by simp [Complex.taylorCoeffAtZero_def],
    norm_zero, add_zero]
  push_cast; ring

private lemma sum_Ico_one_two (r : ℝ) : ∑ k ∈ Finset.Ico (1 : ℕ) 2, r ^ k / (k : ℝ) = r := by
  rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide]; simp

private lemma sum_Ico_one_eq_add_Ico_two {N : ℕ} (hN : 2 ≤ N) (r : ℝ) :
    ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ) = r + ∑ k ∈ Finset.Ico 2 N, r ^ k / (k : ℝ) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N)]; simp

end SharedHelpers

/-! ### Cited Kayumov–Ponnusamy Theorems (Section 3) -/

section CitedKayumovPonnusamy

/-- **Cited Kayumov–Ponnusamy first area-functional Bohr theorem (`him-thm-3.1`, part 1)**:
for every holomorphic $f$ on $\mathbb{D}$ with $|f(z)| \le 1$ and $0 \le r \le 1/3$,
$\sum_{n=0}^\infty |a_n| r^n + \frac{16}{9}\frac{S_r}{\pi} \le 1$, and neither $1/3$ nor $16/9$
can be improved. -/
theorem cited_kayumov_ponnusamy_area_one :
    (∀ {f : ℂ → ℂ}, Complex.IsBoundedByOneOnDisc f → ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 / 3 →
        Complex.bohrMajorant f r + 16 / (9 * Real.pi) * Complex.discSubdiskArea f r ≤ 1) ∧
      (∀ {r : ℝ}, 1 / 3 < r → r < 1 →
        ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
          1 < Complex.bohrMajorant f r + 16 / (9 * Real.pi) * Complex.discSubdiskArea f r) ∧
      (∀ {lam : ℝ}, 16 / 9 < lam →
        ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
          1 < Complex.bohrMajorant f (1 / 3) +
            lam / Real.pi * Complex.discSubdiskArea f (1 / 3)) :=
  ⟨fun {_} hf {_} hr0 hr3 ↦
      hf.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one hr0 hr3,
    fun hr3 hr1 ↦ Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area hr3 hr1,
    fun hlam ↦
      Complex.exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt hlam⟩

/-- **Cited Kayumov–Ponnusamy second area-functional Bohr theorem (`him-thm-3.1`, part 2)**:
for every holomorphic $f$ on $\mathbb{D}$ with $|f(z)| \le 1$ and $0 \le r \le 1/2$,
$|a_0|^2 + \sum_{n=1}^\infty |a_n| r^n + \frac{9}{8}\frac{S_r}{\pi} \le 1$, and neither $1/2$ nor
$9/8$ can be improved. -/
theorem cited_kayumov_ponnusamy_area_two :
    (∀ {f : ℂ → ℂ}, Complex.IsBoundedByOneOnDisc f → ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 / 2 →
        ‖f 0‖ ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          9 / (8 * Real.pi) * Complex.discSubdiskArea f r ≤ 1) ∧
      (∀ {r : ℝ}, 1 / 2 < r → r < 1 →
        ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
          1 < ‖f 0‖ ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
            9 / (8 * Real.pi) * Complex.discSubdiskArea f r) ∧
      (∀ {lam : ℝ}, 9 / 8 < lam →
        ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
          1 < ‖f 0‖ ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * (1 / 2) ^ (k + 1)) +
            lam / Real.pi * Complex.discSubdiskArea f (1 / 2)) :=
  ⟨fun {_} hf {_} hr0 hr2 ↦
      hf.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one hr0 hr2,
    fun hr2 hr1 ↦ Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_area hr2 hr1,
    fun hlam ↦
      Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_sq_add_tail_add_mul_area_of_gt hlam⟩

/-- **Cited Kayumov–Ponnusamy quadratic-coefficient Bohr theorem (`him-thm-3.4`)**: for every
holomorphic $f$ on $\mathbb{D}$ with $|f(z)| \le 1$ and $0 \le r \le 1/3$,
$|a_0| + \sum_{n=1}^\infty (|a_n| + \frac{1}{2}|a_n|^2) r^n \le 1$, and neither $1/3$ nor $1/2$
can be improved. -/
theorem cited_kayumov_ponnusamy_quad :
    (∀ {f : ℂ → ℂ}, Complex.IsBoundedByOneOnDisc f → ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 / 3 →
        ‖f 0‖ + (∑' j : ℕ, (‖Complex.taylorCoeffAtZero f (j + 1)‖ +
          1 / 2 * ‖Complex.taylorCoeffAtZero f (j + 1)‖ ^ 2) * r ^ (j + 1)) ≤ 1) ∧
      (∀ {r : ℝ}, 1 / 3 < r → r < 1 →
        ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
          1 < ‖f 0‖ + ∑' j : ℕ, (‖Complex.taylorCoeffAtZero f (j + 1)‖ +
            1 / 2 * ‖Complex.taylorCoeffAtZero f (j + 1)‖ ^ 2) * r ^ (j + 1)) ∧
      (∀ {mu : ℝ}, 1 / 2 < mu →
        ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧
          1 < ‖f 0‖ + ∑' j : ℕ, (‖Complex.taylorCoeffAtZero f (j + 1)‖ +
            mu * ‖Complex.taylorCoeffAtZero f (j + 1)‖ ^ 2) * (1 / 3) ^ (j + 1)) :=
  ⟨fun {_} hf {_} hr0 hr3 ↦ hf.norm_zero_add_tsum_add_half_sq_le_one hr0 hr3,
    fun hr3 hr1 ↦ Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_add_tsum_add_half_sq hr3 hr1,
    fun hmu ↦
      Complex.exists_isUnitDiscSelfMap_one_lt_norm_zero_add_tsum_add_mul_sq_of_gt hmu⟩

end CitedKayumovPonnusamy

/-! ### Theorem 2.13: Polynomial Subdisk-Area Improved Bohr Radius -/

section Theorem213

/-- The polynomial $P(w) = \sum_{k=1}^N w^k = w + w^2 + \cdots + w^N$ of Theorem 2.13. -/
def polyP (N : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, w ^ k

/-- Definitional expansion of `polyP`. -/
theorem polyP_def (N : ℕ) (w : ℝ) : polyP N w = ∑ k ∈ Finset.Icc 1 N, w ^ k := by rfl

/-- Evaluation at zero: `polyP N 0 = 0`. -/
@[simp]
theorem polyP_zero (N : ℕ) : polyP N 0 = 0 := by
  rw [polyP_def]
  exact Finset.sum_eq_zero fun k hk ↦ zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega)

/-- Specialization at $N = 1$: `polyP 1 w = w`. -/
@[simp]
theorem polyP_one (w : ℝ) : polyP 1 w = w := by
  rw [polyP_def, Finset.Icc_self, Finset.sum_singleton, pow_one]

/-- For every $N \ge 1$, `polyP N` is strictly increasing on $[0, \infty)$. -/
theorem polyP_strictMonoOn_nonneg {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (polyP N) (Ici 0) := fun _ hx _ _ hlt ↦ by
  rw [polyP_def, polyP_def]
  exact Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ fun k hk ↦
    pow_lt_pow_left₀ hlt hx (by have := (Finset.mem_Icc.mp hk).1; omega)

/-- Characteristic function $H_5(r)$ of Theorem 2.13 (`e-2.15`):
$r - 1 - 2(1 - \alpha)(r - 1 + \ln(2 - 2r)) + P(r^2 - 4(1 - \alpha)^2(r^2 + \ln(1 - r^2)))$. -/
noncomputable def improvedBohrEq5 (α : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) +
    polyP N (r ^ 2 - 4 * (1 - α) ^ 2 * (r ^ 2 + Real.log (1 - r ^ 2)))

/-- Definitional expansion of `improvedBohrEq5`. -/
theorem improvedBohrEq5_def (α : ℝ) (N : ℕ) (r : ℝ) :
    improvedBohrEq5 α N r =
      r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) +
        polyP N (r ^ 2 - 4 * (1 - α) ^ 2 * (r ^ 2 + Real.log (1 - r ^ 2))) := by rfl

private lemma strictMonoOn_and_existsUnique_root_improvedBohrEq5 {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (improvedBohrEq5 α N) (Ico 0 1) ∧
      ∃! r₀ ∈ Ioo (0 : ℝ) 1, improvedBohrEq5 α N r₀ = 0 := by
  let w : ℝ → ℝ := fun r ↦ r ^ 2 - 4 * (1 - α) ^ 2 * (r ^ 2 + Real.log (1 - r ^ 2))
  have hw_cont : ContinuousOn w (Ico 0 1) :=
    (continuousOn_id.pow 2).sub (continuousOn_const.mul ((continuousOn_id.pow 2).add
      ((continuousOn_const.sub (continuousOn_id.pow 2)).log fun r hr ↦ by
        dsimp; have := pow_lt_one₀ hr.1 hr.2 two_ne_zero; linarith)))
  have hw_mono : MonotoneOn w (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have hsq := pow_le_pow_left₀ hr₁.1 hle 2
    have hlog := strictMonoOn_neg_add_log.monotoneOn
      ⟨sq_nonneg r₁, pow_lt_one₀ hr₁.1 hr₁.2 two_ne_zero⟩
      ⟨sq_nonneg r₂, pow_lt_one₀ hr₂.1 hr₂.2 two_ne_zero⟩ hsq
    dsimp only [w]; nlinarith [sq_nonneg (1 - α)]
  have hw_nn : ∀ r ∈ Ico (0 : ℝ) 1, 0 ≤ w r := fun r hr ↦ by
    simpa [w] using hw_mono ⟨le_rfl, zero_lt_one⟩ hr hr.1
  exact strictMonoOn_and_existsUnique_root_of_eq_linearPart_add hα0 hα1
    (G := fun r ↦ polyP N (w r)) (fun _ _ ↦ rfl)
    (continuousOn_sum_real (Finset.Icc 1 N) fun k _ ↦ hw_cont.pow k)
    (fun r₁ hr₁ r₂ hr₂ hle ↦ (polyP_strictMonoOn_nonneg hN).monotoneOn
      (hw_nn r₁ hr₁) (hw_nn r₂ hr₂) (hw_mono hr₁ hr₂ hle))
    (by simp [w])

/-- For `0 ≤ α < 1` and `1 ≤ N`, equation `e-2.15` (`improvedBohrEq5 α N r = 0`) has a unique
root in `(0, 1)`. -/
theorem existsUnique_root_improvedBohrEq5 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, improvedBohrEq5 α N r₀ = 0 :=
  (strictMonoOn_and_existsUnique_root_improvedBohrEq5 hα0 hα1 hN).2

/-- **Theorem 2.13 (`th-2.13`, `e-2.14`, `e-2.15`)**: for every
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, every $N \ge 1$, the unique root
$r_0 \in (0, 1)$ of `improvedBohrEq5 α N r₀ = 0`, and every $0 \le r \le r_0$,
$r + \sum_{n=2}^\infty (|a_n| + |b_n|) r^n + P(S_r / \pi) \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_13 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g) {N : ℕ} (hN : 1 ≤ N)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : improvedBohrEq5 α N r₀ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) +
        polyP N (harmonicSubdiskArea h g r / Real.pi) ≤
      boundaryDist h g := by
  have hr1 : r < 1 := hrr₀.trans_lt hr₀.2
  have hsum := tsum_norm_taylorCoeff_add_mul_pow_le hf (N := 2) le_rfl hr0 hr1
  rw [sum_Ico_one_two] at hsum
  have harea := hf.harmonicSubdiskArea_div_pi_le hr0 hr1
  have harea_nn : 0 ≤ harmonicSubdiskArea h g r / Real.pi :=
    div_nonneg (harmonicSubdiskArea_nonneg h g r) Real.pi_pos.le
  have hpoly := (polyP_strictMonoOn_nonneg hN).monotoneOn harea_nn (harea_nn.trans harea) harea
  have hmono := (strictMonoOn_and_existsUnique_root_improvedBohrEq5 hf.alpha_nonneg
    hf.alpha_lt_one hN).1
  have hH_le : improvedBohrEq5 α N r ≤ 0 :=
    (le_zero_iff_le_of_strictMonoOn_root hmono hr₀ hroot ⟨hr0, hr1⟩).mpr hrr₀
  have hH_eq : r + 2 * (1 - α) * (-(Real.log (1 - r) + r)) +
        polyP N (r ^ 2 - 4 * (1 - α) ^ 2 * (r ^ 2 + Real.log (1 - r ^ 2))) =
      improvedBohrEq5 α N r + distLowerBound α := by
    rw [improvedBohrEq5_def, distLowerBound_def, log_two_sub_two_mul hr1]; ring
  linarith [hf.distLowerBound_le_boundaryDist]

/-- **Sharpness of Theorem 2.13 (`th-2.13`)**: the extremal mapping $(f_\alpha, 0)$ attains
equality in `e-2.14` at $r = r_0$ and strictly violates `e-2.14` for every $r \in (r_0, 1)$. -/
theorem theorem_2_13_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : improvedBohrEq5 α N r₀ = 0) :
    (r₀ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r₀ ^ (n + 2) +
        polyP N (harmonicSubdiskArea (extremalAnalytic α) 0 r₀ / Real.pi) =
        boundaryDist (extremalAnalytic α) 0) ∧
      ∀ r ∈ Ioo r₀ 1,
        boundaryDist (extremalAnalytic α) 0 <
          r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) +
            polyP N (harmonicSubdiskArea (extremalAnalytic α) 0 r / Real.pi) := by
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) +
          polyP N (harmonicSubdiskArea (extremalAnalytic α) 0 r / Real.pi) =
        improvedBohrEq5 α N r + boundaryDist (extremalAnalytic α) 0 := fun r hr ↦ by
    rw [tsum_norm_taylorCoeff_add_mul_pow_extremalAnalytic hα1 (N := 2) le_rfl hr.1 hr.2,
      sum_Ico_one_two, harmonicSubdiskArea_extremalAnalytic_div_pi hα0 hα1 hr.1 hr.2,
      boundaryDist_extremalAnalytic hα0 hα1, improvedBohrEq5_def, distLowerBound_def,
      log_two_sub_two_mul hr.2]
    ring
  have hmono := (strictMonoOn_and_existsUnique_root_improvedBohrEq5 hα0 hα1 hN).1
  refine ⟨by rw [heval r₀ ⟨hr₀.1.le, hr₀.2⟩, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r ⟨(hr₀.1.trans hr.1).le, hr.2⟩]
  linarith [pos_of_gt_root_of_strictMonoOn hmono hr₀ hroot hr.1 hr.2]

end Theorem213

/-! ### Corollary 3.4: Sharp $N = 1$ Specialization and Errata #3 -/

section Corollary34

/-- **Corollary 3.4 (repaired sharp $N = 1$ specialization of Theorem 2.13)**: for every
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, the unique root $r_1 \in (0, 1)$
of `improvedBohrEq5 α 1 r₁ = 0`, and every $0 \le r \le r_1$,
$r + \sum_{n=2}^\infty (|a_n| + |b_n|) r^n + S_r / \pi \le d(f(0), \partial f(\mathbb{D}))$. -/
theorem corollary_3_4 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hroot : improvedBohrEq5 α 1 r₁ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrr₁ : r ≤ r₁) :
    r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) +
        harmonicSubdiskArea h g r / Real.pi ≤
      boundaryDist h g := by
  simpa only [polyP_one] using theorem_2_13 hf le_rfl hr₁ hroot hr0 hrr₁

/-- **Sharpness of Corollary 3.4 (repaired $N = 1$ specialization)**: the extremal mapping
$(f_\alpha, 0)$ attains equality at $r_1$ and strictly fails on $(r_1, 1)$. -/
theorem corollary_3_4_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hroot : improvedBohrEq5 α 1 r₁ = 0) :
    (r₁ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r₁ ^ (n + 2) +
        harmonicSubdiskArea (extremalAnalytic α) 0 r₁ / Real.pi =
        boundaryDist (extremalAnalytic α) 0) ∧
      ∀ r ∈ Ioo r₁ 1,
        boundaryDist (extremalAnalytic α) 0 <
          r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) * r ^ (n + 2) +
            harmonicSubdiskArea (extremalAnalytic α) 0 r / Real.pi := by
  simpa only [polyP_one] using theorem_2_13_sharp hα0 hα1 le_rfl hr₁ hroot

/-- The printed equation `(e-2.12)` of Corollary 3.4 (Errata #3):
$r^2 + r - 1 - 2(1 - \alpha)(3 - 2\alpha)(r + \ln(1 - r)) - 2(1 - \alpha)(\ln 2 - 1)$. -/
noncomputable def corollary34PrintedEq (α r : ℝ) : ℝ :=
  r ^ 2 + r - 1 - 2 * (1 - α) * (3 - 2 * α) * (r + Real.log (1 - r)) -
    2 * (1 - α) * (Real.log 2 - 1)

/-- Definitional expansion of `corollary34PrintedEq`. -/
theorem corollary34PrintedEq_def (α r : ℝ) :
    corollary34PrintedEq α r =
      r ^ 2 + r - 1 - 2 * (1 - α) * (3 - 2 * α) * (r + Real.log (1 - r)) -
        2 * (1 - α) * (Real.log 2 - 1) := by rfl

/-- For `0 ≤ α < 1`, the printed equation `e-2.12` (`corollary34PrintedEq α r = 0`) has a unique
root in `(0, 1)`. -/
theorem existsUnique_root_corollary34PrintedEq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, corollary34PrintedEq α r₀ = 0 := by
  let G : ℝ → ℝ := fun r ↦ r ^ 2 + 4 * (1 - α) ^ 2 * (-(r + Real.log (1 - r)))
  have hEq : ∀ r ∈ Ico (0 : ℝ) 1, corollary34PrintedEq α r = linearPart α r + G r := fun r hr ↦ by
    dsimp only [linearPart, G]; rw [corollary34PrintedEq_def, log_two_sub_two_mul hr.2]; ring
  have hG_cont : ContinuousOn G (Ico 0 1) :=
    (continuousOn_id.pow 2).add (continuousOn_const.mul
      (continuousOn_id.add ((continuousOn_const.sub continuousOn_id).log
        fun r hr ↦ by dsimp; linarith [hr.2])).neg)
  have hG_mono : MonotoneOn G (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    dsimp only [G]
    have hsq := pow_le_pow_left₀ hr₁.1 hle 2
    have hlog := strictMonoOn_neg_add_log.monotoneOn hr₁ hr₂ hle
    nlinarith [sq_nonneg (1 - α)]
  exact (strictMonoOn_and_existsUnique_root_of_eq_linearPart_add hα0 hα1 hEq hG_cont hG_mono
    (by simp [G])).2

/-- **Errata #3 (`cor-3.4`, `e-2.12` is not sharp)**: for every $\alpha \in [0, 1)$, the unique
root $r_p$ of the printed equation `e-2.12` is strictly smaller than the true sharp root $r_1$
of `improvedBohrEq5 α 1 r = 0`, and inequality `e-2.11` continues to hold for every
$f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ throughout $(r_p, r_1]$. -/
theorem corollary_3_4_printed_not_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r_p r₁ : ℝ} (hrp : r_p ∈ Ioo (0 : ℝ) 1) (hroot_p : corollary34PrintedEq α r_p = 0)
    (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hroot₁ : improvedBohrEq5 α 1 r₁ = 0) :
    r_p < r₁ ∧ ∀ r ∈ Ioc r_p r₁, ∀ {h g : ℂ → ℂ}, IsInClassPH0 α h g →
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) +
          harmonicSubdiskArea h g r / Real.pi ≤
        boundaryDist h g := by
  have hlog_lt : -(r_p ^ 2 + Real.log (1 - r_p ^ 2)) < -(r_p + Real.log (1 - r_p)) :=
    strictMonoOn_neg_add_log ⟨sq_nonneg r_p, pow_lt_one₀ hrp.1.le hrp.2 two_ne_zero⟩
      ⟨hrp.1.le, hrp.2⟩ (by nlinarith [hrp.1, hrp.2])
  have hdiff : corollary34PrintedEq α r_p - improvedBohrEq5 α 1 r_p =
      4 * (1 - α) ^ 2 * (-(r_p + Real.log (1 - r_p)) - (-(r_p ^ 2 + Real.log (1 - r_p ^ 2)))) := by
    rw [corollary34PrintedEq_def, improvedBohrEq5_def, polyP_one, log_two_sub_two_mul hrp.2]; ring
  have hpos : 0 < 4 * (1 - α) ^ 2 := by nlinarith
  have hH5_lt : improvedBohrEq5 α 1 r_p < improvedBohrEq5 α 1 r₁ := by nlinarith
  have hmono₁ := (strictMonoOn_and_existsUnique_root_improvedBohrEq5 hα0 hα1 (N := 1) le_rfl).1
  have hrp_lt : r_p < r₁ :=
    (hmono₁.lt_iff_lt ⟨hrp.1.le, hrp.2⟩ ⟨hr₁.1.le, hr₁.2⟩).mp hH5_lt
  exact ⟨hrp_lt, fun r hr _ _ hf ↦ corollary_3_4 hf hr₁ hroot₁ (hrp.1.trans hr.1).le hr.2⟩

/-- **Validity of Corollary 3.4 at the printed root**: inequality `e-2.11` holds for all
$0 \le r \le r_p$, where $r_p$ is the unique root of the printed equation `e-2.12`. -/
theorem corollary_3_4_printed_valid {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {r_p : ℝ} (hrp : r_p ∈ Ioo (0 : ℝ) 1) (hroot : corollary34PrintedEq α r_p = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrrp : r ≤ r_p) :
    r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (n + 2)‖) * r ^ (n + 2) +
        harmonicSubdiskArea h g r / Real.pi ≤
      boundaryDist h g := by
  obtain ⟨r₁, ⟨hr₁, hroot₁⟩, _⟩ :=
    existsUnique_root_improvedBohrEq5 hf.alpha_nonneg hf.alpha_lt_one (N := 1) le_rfl
  have hrp_lt :=
    (corollary_3_4_printed_not_sharp hf.alpha_nonneg hf.alpha_lt_one hrp hroot hr₁ hroot₁).1
  exact corollary_3_4 hf hr₁ hroot₁ hr0 (hrrp.trans hrp_lt.le)

end Corollary34

/-! ### Theorem 2.16: Dilogarithm Quadratic-Coefficient Bohr Radius and Errata #4 -/

section Theorem216

/-- Shifted real dilogarithm power series: for $r \in [0, 1)$,
$\sum_{n=0}^\infty \frac{r^{n+2}}{(n+2)^2} = \mathrm{Re}(\mathrm{Li}_2(r)) - r$. -/
theorem hasSum_pow_div_sq_add_two {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 2) / ((n + 2 : ℝ) ^ 2))
      ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r) := by
  have hnorm : ‖(r : ℂ)‖ ≤ 1 := by rw [Complex.norm_of_nonneg hr.1]; exact hr.2.le
  have hre : HasSum (fun n : ℕ ↦ r ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (TauCeti.Polylog.polylog 2 (r : ℂ)).re := by
    refine (Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hnorm)).congr_fun fun n ↦ ?_
    change r ^ (n + 1) / ((n + 1 : ℝ) ^ 2) = ((r : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)).re
    rw [show (r : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2) =
      ((r ^ (n + 1) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hshift := (hasSum_nat_add_iff' 1).mpr hre
  convert hshift using 1
  · ext n; push_cast; ring
  · simp

private lemma continuousOn_dilogTail :
    ContinuousOn (fun r : ℝ ↦ (TauCeti.Polylog.polylog 2 (r : ℂ)).re - r) (Ico 0 1) := by
  have hmaps : MapsTo (fun r : ℝ ↦ (r : ℂ)) (Ico 0 1) (closedBall (0 : ℂ) 1) := fun r hr ↦ by
    rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg hr.1]; exact hr.2.le
  exact (Complex.continuous_re.comp_continuousOn
    (TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp
      Complex.continuous_ofReal.continuousOn hmaps)).sub continuousOn_id

private lemma strictMonoOn_dilogTail :
    StrictMonoOn (fun r : ℝ ↦ (TauCeti.Polylog.polylog 2 (r : ℂ)).re - r) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  have hs₁ := hasSum_pow_div_sq_add_two hr₁
  have hs₂ := hasSum_pow_div_sq_add_two hr₂
  rw [← hs₁.tsum_eq, ← hs₂.tsum_eq, hs₁.summable.tsum_eq_zero_add, hs₂.summable.tsum_eq_zero_add]
  have h0 : r₁ ^ (0 + 2) / ((0 + 2 : ℝ) ^ 2) < r₂ ^ (0 + 2) / ((0 + 2 : ℝ) ^ 2) :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ hlt hr₁.1 two_ne_zero) (by norm_num)
  have htail := ((summable_nat_add_iff 1).mpr hs₁.summable).tsum_le_tsum
    (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hlt.le _) (by positivity))
    ((summable_nat_add_iff 1).mpr hs₂.summable)
  linarith

private lemma dilogTail_zero :
    (TauCeti.Polylog.polylog 2 ((0 : ℝ) : ℂ)).re - (0 : ℝ) = 0 := by
  simp [TauCeti.Polylog.polylog_zero]

/-- Repaired characteristic function $H_6(r)$ of Theorem 2.16 (Section 6, `e-6.22`):
$r - 1 - 2(1 - \alpha)(r - 1 + \ln(2 - 2r)) + 4(1 - \alpha)^2 (\mathrm{Re}(\mathrm{Li}_2(r)) - r)$.
-/
noncomputable def improvedBohrEq6 (α r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) +
    4 * (1 - α) ^ 2 * ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r)

/-- Definitional expansion of `improvedBohrEq6`. -/
theorem improvedBohrEq6_def (α r : ℝ) :
    improvedBohrEq6 α r =
      r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) +
        4 * (1 - α) ^ 2 * ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r) := by rfl

private lemma strictMonoOn_and_existsUnique_root_improvedBohrEq6 {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    StrictMonoOn (improvedBohrEq6 α) (Ico 0 1) ∧
      ∃! r₀ ∈ Ioo (0 : ℝ) 1, improvedBohrEq6 α r₀ = 0 :=
  strictMonoOn_and_existsUnique_root_of_eq_linearPart_add hα0 hα1
    (G := fun r ↦ 4 * (1 - α) ^ 2 * ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r))
    (fun _ _ ↦ rfl) (continuousOn_const.mul continuousOn_dilogTail)
    (fun _ hr₁ _ hr₂ hle ↦ mul_le_mul_of_nonneg_left
      (strictMonoOn_dilogTail.monotoneOn hr₁ hr₂ hle) (by positivity))
    (by rw [dilogTail_zero, mul_zero])

/-- For `0 ≤ α < 1`, the repaired equation `improvedBohrEq6 α r = 0` ($H_6$) has a unique root in
`(0, 1)`. -/
theorem existsUnique_root_improvedBohrEq6 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, improvedBohrEq6 α r₀ = 0 :=
  (strictMonoOn_and_existsUnique_root_improvedBohrEq6 hα0 hα1).2

/-- **Theorem 2.16 (`th-2.16`, `e-2.17`, repaired equation $H_6$)**: for every
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, the unique root $r_0 \in (0, 1)$
of `improvedBohrEq6 α r₀ = 0`, and every $0 \le r \le r_0$,
$r + \sum_{n=2}^\infty (|a_n| + |b_n| + (|a_n| + |b_n|)^2) r^n \le d(f(0), \partial f(\mathbb{D}))$.
-/
theorem theorem_2_16 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : improvedBohrEq6 α r₀ = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) :
    r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (n + 2)‖ +
        (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖) ^ 2) * r ^ (n + 2) ≤
      boundaryDist h g := by
  have hr1 : r < 1 := hrr₀.trans_lt hr₀.2
  have hdom := ((hasSum_pow_div_add_two (r := r) (by rwa [abs_of_nonneg hr0])).mul_left
    (2 * (1 - α))).add ((hasSum_pow_div_sq_add_two ⟨hr0, hr1⟩).mul_left (4 * (1 - α) ^ 2))
  have hterm : ∀ n : ℕ,
      (‖Complex.taylorCoeffAtZero h (n + 2)‖ + ‖Complex.taylorCoeffAtZero g (n + 2)‖ +
          (‖Complex.taylorCoeffAtZero h (n + 2)‖ + ‖Complex.taylorCoeffAtZero g (n + 2)‖) ^ 2) *
          r ^ (n + 2) ≤
        2 * (1 - α) * (r ^ (n + 2) / (n + 2 : ℝ)) +
          4 * (1 - α) ^ 2 * (r ^ (n + 2) / ((n + 2 : ℝ) ^ 2)) := fun n ↦ by
    have hc : ‖Complex.taylorCoeffAtZero h (n + 2)‖ + ‖Complex.taylorCoeffAtZero g (n + 2)‖ ≤
        2 * (1 - α) / (n + 2 : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using hf.norm_taylorCoeff_add_le (n := n + 2) (by omega)
    have hsq := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hc 2
    refine (mul_le_mul_of_nonneg_right (add_le_add hc hsq) (pow_nonneg hr0 (n + 2))).trans_eq ?_
    rw [div_pow]; ring
  have htsum_le :=
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hdom.summable).tsum_le_tsum
      hterm hdom.summable).trans_eq hdom.tsum_eq
  have hmono := (strictMonoOn_and_existsUnique_root_improvedBohrEq6 hf.alpha_nonneg
    hf.alpha_lt_one).1
  have hH_le : improvedBohrEq6 α r ≤ 0 :=
    (le_zero_iff_le_of_strictMonoOn_root hmono hr₀ hroot ⟨hr0, hr1⟩).mpr hrr₀
  have hH_eq : r + (2 * (1 - α) * (-(r + Real.log (1 - r))) +
        4 * (1 - α) ^ 2 * ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r)) =
      improvedBohrEq6 α r + distLowerBound α := by
    rw [improvedBohrEq6_def, distLowerBound_def, log_two_sub_two_mul hr1]; ring
  linarith [hf.distLowerBound_le_boundaryDist]

/-- **Sharpness of Theorem 2.16 (`th-2.16`, repaired equation $H_6$)**: the extremal mapping
$(f_\alpha, 0)$ attains equality in `e-2.17` at $r_0$ and strictly fails on $(r_0, 1)$. -/
theorem theorem_2_16_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : improvedBohrEq6 α r₀ = 0) :
    (r₀ + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖ +
        (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2) * r₀ ^ (n + 2) =
        boundaryDist (extremalAnalytic α) 0) ∧
      ∀ r ∈ Ioo r₀ 1,
        boundaryDist (extremalAnalytic α) 0 <
          r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖ +
            (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
              ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2) * r ^ (n + 2) := by
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖ +
          (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2) * r ^ (n + 2) =
        improvedBohrEq6 α r + boundaryDist (extremalAnalytic α) 0 := fun r hr ↦ by
    have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
    have hdom := ((hasSum_pow_div_add_two hr_abs).mul_left (2 * (1 - α))).add
      ((hasSum_pow_div_sq_add_two hr).mul_left (4 * (1 - α) ^ 2))
    have hcongr : (∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖ +
          (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2)‖) ^ 2) * r ^ (n + 2)) =
        ∑' n : ℕ, (2 * (1 - α) * (r ^ (n + 2) / (n + 2 : ℝ)) +
          4 * (1 - α) ^ 2 * (r ^ (n + 2) / ((n + 2 : ℝ) ^ 2))) := by
      refine tsum_congr fun n ↦ ?_
      rw [norm_taylorCoeffAtZero_extremalAnalytic_ge_two hα1 (n := n + 2) (by omega),
        show Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + 2) = 0 by
          simp [Complex.taylorCoeffAtZero_def],
        norm_zero, add_zero]
      push_cast; rw [div_pow]; ring
    rw [hcongr, hdom.tsum_eq, boundaryDist_extremalAnalytic hα0 hα1, improvedBohrEq6_def,
      distLowerBound_def, log_two_sub_two_mul hr.2]
    ring
  have hmono := (strictMonoOn_and_existsUnique_root_improvedBohrEq6 hα0 hα1).1
  refine ⟨by rw [heval r₀ ⟨hr₀.1.le, hr₀.2⟩, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r ⟨(hr₀.1.trans hr.1).le, hr.2⟩]
  linarith [pos_of_gt_root_of_strictMonoOn hmono hr₀ hroot hr.1 hr.2]

/-- Printed equation `(e-2.18)` of Theorem 2.16 (Errata #4, using $4(1 - \alpha^2)$ instead of
$4(1 - \alpha)^2$):
$r - 1 - 2(1 - \alpha)(r - 1 + \ln(2 - 2r)) + 4(1 - \alpha^2)(\mathrm{Re}(\mathrm{Li}_2(r)) - r)$.
-/
noncomputable def improvedBohrEq6Printed (α r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) +
    4 * (1 - α ^ 2) * ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r)

/-- Definitional expansion of `improvedBohrEq6Printed`. -/
theorem improvedBohrEq6Printed_def (α r : ℝ) :
    improvedBohrEq6Printed α r =
      r - 1 - 2 * (1 - α) * (r - 1 + Real.log (2 - 2 * r)) +
        4 * (1 - α ^ 2) * ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r) := by rfl

/-- For `0 ≤ α < 1`, the printed equation `e-2.18` (`improvedBohrEq6Printed α r = 0`) has a unique
root in `(0, 1)`. -/
theorem existsUnique_root_improvedBohrEq6Printed {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, improvedBohrEq6Printed α r₀ = 0 :=
  (strictMonoOn_and_existsUnique_root_of_eq_linearPart_add hα0 hα1
    (G := fun r ↦ 4 * (1 - α ^ 2) * ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - r))
    (fun _ _ ↦ rfl) (continuousOn_const.mul continuousOn_dilogTail)
    (fun _ hr₁ _ hr₂ hle ↦ mul_le_mul_of_nonneg_left
      (strictMonoOn_dilogTail.monotoneOn hr₁ hr₂ hle) (by nlinarith))
    (by rw [dilogTail_zero, mul_zero])).2

/-- **Validity of Theorem 2.16 at the printed root**: for every `0 ≤ α < 1`, inequality `e-2.17`
holds for all $0 \le r \le r_p$, where $r_p$ is the unique root of the printed equation `e-2.18`.
-/
theorem theorem_2_16_printed_valid {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g)
    {r_p : ℝ} (hrp : r_p ∈ Ioo (0 : ℝ) 1) (hroot : improvedBohrEq6Printed α r_p = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrrp : r ≤ r_p) :
    r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
        ‖Complex.taylorCoeffAtZero g (n + 2)‖ +
        (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖) ^ 2) * r ^ (n + 2) ≤
      boundaryDist h g := by
  obtain ⟨r₀, ⟨hr₀, hroot₀⟩, _⟩ :=
    existsUnique_root_improvedBohrEq6 hf.alpha_nonneg hf.alpha_lt_one
  have hdt_nn : 0 ≤ (TauCeti.Polylog.polylog 2 (r_p : ℂ)).re - r_p := by
    have h := strictMonoOn_dilogTail.monotoneOn ⟨le_rfl, zero_lt_one⟩ ⟨hrp.1.le, hrp.2⟩ hrp.1.le
    rwa [dilogTail_zero] at h
  have hdiff : improvedBohrEq6Printed α r_p - improvedBohrEq6 α r_p =
      8 * α * (1 - α) * ((TauCeti.Polylog.polylog 2 (r_p : ℂ)).re - r_p) := by
    rw [improvedBohrEq6Printed_def, improvedBohrEq6_def]; ring
  have hH6_le : improvedBohrEq6 α r_p ≤ 0 := by
    have h8 : 0 ≤ 8 * α * (1 - α) := by nlinarith [hf.alpha_nonneg, hf.one_sub_alpha_pos]
    nlinarith
  have hmono := (strictMonoOn_and_existsUnique_root_improvedBohrEq6 hf.alpha_nonneg
    hf.alpha_lt_one).1
  have hrp_le : r_p ≤ r₀ :=
    (le_zero_iff_le_of_strictMonoOn_root hmono hr₀ hroot₀ ⟨hrp.1.le, hrp.2⟩).mp hH6_le
  exact theorem_2_16 hf hr₀ hroot₀ hr0 (hrrp.trans hrp_le)

/-- **Errata #4 (`th-2.16`, `e-2.18` is not sharp)**: for every $\alpha \in (0, 1)$, the unique
root $r_p$ of the printed equation `e-2.18` is strictly smaller than the true sharp root $r_0$ of
`improvedBohrEq6 α r = 0` ($H_6$), and inequality `e-2.17` continues to hold for every
$f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ throughout $(r_p, r_0]$. -/
theorem theorem_2_16_printed_not_sharp {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {r_p r₀ : ℝ} (hrp : r_p ∈ Ioo (0 : ℝ) 1) (hroot_p : improvedBohrEq6Printed α r_p = 0)
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot₀ : improvedBohrEq6 α r₀ = 0) :
    r_p < r₀ ∧ ∀ r ∈ Ioc r_p r₀, ∀ {h g : ℂ → ℂ}, IsInClassPH0 α h g →
      r + ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
          ‖Complex.taylorCoeffAtZero g (n + 2)‖ +
          (‖Complex.taylorCoeffAtZero h (n + 2)‖ +
            ‖Complex.taylorCoeffAtZero g (n + 2)‖) ^ 2) * r ^ (n + 2) ≤
        boundaryDist h g := by
  have hdt_pos : 0 < (TauCeti.Polylog.polylog 2 (r_p : ℂ)).re - r_p := by
    have h := strictMonoOn_dilogTail ⟨le_rfl, zero_lt_one⟩ ⟨hrp.1.le, hrp.2⟩ hrp.1
    dsimp only at h; rwa [dilogTail_zero] at h
  have hdiff : improvedBohrEq6Printed α r_p - improvedBohrEq6 α r_p =
      8 * α * (1 - α) * ((TauCeti.Polylog.polylog 2 (r_p : ℂ)).re - r_p) := by
    rw [improvedBohrEq6Printed_def, improvedBohrEq6_def]; ring
  have h8 : 0 < 8 * α * (1 - α) := by nlinarith [hα.1, hα.2]
  have hH6_lt : improvedBohrEq6 α r_p < improvedBohrEq6 α r₀ := by nlinarith
  have hmono := (strictMonoOn_and_existsUnique_root_improvedBohrEq6 hα.1.le hα.2).1
  have hrp_lt : r_p < r₀ :=
    (hmono.lt_iff_lt ⟨hrp.1.le, hrp.2⟩ ⟨hr₀.1.le, hr₀.2⟩).mp hH6_lt
  exact ⟨hrp_lt, fun r hr _ _ hf ↦ theorem_2_16 hf hr₀ hroot₀ (hrp.1.trans hr.1).le hr.2⟩

end Theorem216

/-! ### Theorem 2.31: Bohr–Type Inequality with $|f(z)|$ and $\sqrt{|J_f(z)|}\,|z|$ (Section 5) -/

section Theorem231

/-- Characteristic function $H_{10}(r)$ of Theorem 2.31 (`e-2.33`):
$r - 1 - 2(1 - \alpha)(2r - 1 + \sum_{k=2}^{N-1} \frac{r^k}{k} + \ln 2 + 2\ln(1 - r))
+ (\alpha + (1 - \alpha)\frac{1 + r}{1 - r}) r$. -/
noncomputable def bohrTypeEq10 (α : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  r - 1 - 2 * (1 - α) * (2 * r - 1 + ∑ k ∈ Finset.Ico 2 N, r ^ k / (k : ℝ) +
    Real.log 2 + 2 * Real.log (1 - r)) + (α + (1 - α) * ((1 + r) / (1 - r))) * r

/-- Definitional expansion of `bohrTypeEq10`. -/
theorem bohrTypeEq10_def (α : ℝ) (N : ℕ) (r : ℝ) :
    bohrTypeEq10 α N r =
      r - 1 - 2 * (1 - α) * (2 * r - 1 + ∑ k ∈ Finset.Ico 2 N, r ^ k / (k : ℝ) +
        Real.log 2 + 2 * Real.log (1 - r)) + (α + (1 - α) * ((1 + r) / (1 - r))) * r := by rfl

private lemma strictMonoOn_and_existsUnique_root_bohrTypeEq10 {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (bohrTypeEq10 α N) (Ico 0 1) ∧
      ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrTypeEq10 α N r₀ = 0 := by
  let tailLog : ℝ → ℝ := fun r ↦ -(Real.log (1 - r) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))
  let derivTerm : ℝ → ℝ := fun r ↦ (α + (1 - α) * ((1 + r) / (1 - r))) * r
  let G : ℝ → ℝ := fun r ↦ 2 * (1 - α) * tailLog r + derivTerm r
  have hEq : ∀ r ∈ Ico (0 : ℝ) 1, bohrTypeEq10 α N r = linearPart α r + G r := fun r hr ↦ by
    dsimp only [linearPart, G, tailLog, derivTerm]
    rw [bohrTypeEq10_def, log_two_sub_two_mul hr.2, sum_Ico_one_eq_add_Ico_two hN r]; ring
  have htail_cont : ContinuousOn tailLog (Ico 0 1) :=
    (((continuousOn_const.sub continuousOn_id).log fun r hr ↦ by dsimp; linarith [hr.2]).add
      (continuousOn_sum_real (Finset.Ico 1 N) fun k _ ↦ (continuousOn_id.pow k).div_const _)).neg
  have hderiv_cont : ContinuousOn derivTerm (Ico 0 1) :=
    (continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        fun r hr ↦ by dsimp; linarith [hr.2]))).mul continuousOn_id
  have htail_mono : MonotoneOn tailLog (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    have h1 := hasSum_pow_div_add_N (r := r₁) (by rw [abs_of_nonneg hr₁.1]; exact hr₁.2)
      (N := N) (by omega)
    have h2 := hasSum_pow_div_add_N (r := r₂) (by rw [abs_of_nonneg hr₂.1]; exact hr₂.2)
      (N := N) (by omega)
    dsimp only [tailLog]; rw [← h1.tsum_eq, ← h2.tsum_eq]
    exact h1.summable.tsum_le_tsum
      (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hr₁.1 hle _) (by positivity))
      h2.summable
  have hderiv_mono : MonotoneOn derivTerm (Ico 0 1) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    dsimp only [derivTerm]
    have h1 : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
    have h2 : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
    have hfrac : (1 + r₁) / (1 - r₁) ≤ (1 + r₂) / (1 - r₂) := by
      rw [div_le_div_iff₀ h1 h2]; nlinarith
    have hfac_nn : 0 ≤ α + (1 - α) * ((1 + r₁) / (1 - r₁)) :=
      add_nonneg hα0 (mul_nonneg (sub_nonneg.mpr hα1.le) (div_nonneg (by linarith [hr₁.1]) h1.le))
    exact mul_le_mul (by nlinarith) hle hr₁.1 (hfac_nn.trans (by nlinarith))
  have hG0 : G 0 = 0 := by
    have hsum0 : ∑ k ∈ Finset.Ico 1 N, (0 : ℝ) ^ k / (k : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [zero_pow (by have := (Finset.mem_Ico.mp hk).1; omega), zero_div]
    simp [G, tailLog, derivTerm, hsum0]
  exact strictMonoOn_and_existsUnique_root_of_eq_linearPart_add hα0 hα1 hEq
    ((continuousOn_const.mul htail_cont).add hderiv_cont)
    (fun _ hr₁ _ hr₂ hle ↦ add_le_add
      (mul_le_mul_of_nonneg_left (htail_mono hr₁ hr₂ hle) (by linarith))
      (hderiv_mono hr₁ hr₂ hle)) hG0

/-- For `0 ≤ α < 1` and `2 ≤ N`, equation `e-2.33` (`bohrTypeEq10 α N r = 0`) has a unique root
in `(0, 1)`. -/
theorem existsUnique_root_bohrTypeEq10 {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    ∃! r₀ ∈ Ioo (0 : ℝ) 1, bohrTypeEq10 α N r₀ = 0 :=
  (strictMonoOn_and_existsUnique_root_bohrTypeEq10 hα0 hα1 hN).2

/-- **Theorem 2.31 (`th-2.31`, `e-2.32`, `e-2.33`)**: for every
$f = h + \overline{g} \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$, every $N \ge 2$, the unique root
$r_0 \in (0, 1)$ of `bohrTypeEq10 α N r₀ = 0`, and every $z \in \mathbb{D}$ with $|z| \le r_0$,
$|f(z)| + \sqrt{|J_f(z)|}\,|z| + \sum_{n=N}^\infty (|a_n| + |b_n|)|z|^n \le
d(f(0), \partial f(\mathbb{D}))$. -/
theorem theorem_2_31 {α : ℝ} {h g : ℂ → ℂ} (hf : IsInClassPH0 α h g) {N : ℕ} (hN : 2 ≤ N)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : bohrTypeEq10 α N r₀ = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzr₀ : ‖z‖ ≤ r₀) :
    ‖harmonicMap h g z‖ + Real.sqrt |Complex.complexJacobian (harmonicMap h g) z| * ‖z‖ +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero h (n + N)‖ +
          ‖Complex.taylorCoeffAtZero g (n + N)‖) * ‖z‖ ^ (n + N) ≤
      boundaryDist h g := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hnorm_f := hf.norm_harmonicMap_le hz
  have hjac := mul_le_mul_of_nonneg_right (hf.sqrt_abs_complexJacobian_le hz) hr0
  have htail := tsum_norm_taylorCoeff_add_mul_pow_le hf hN hr0 hr1
  have hmono := (strictMonoOn_and_existsUnique_root_bohrTypeEq10 hf.alpha_nonneg
    hf.alpha_lt_one hN).1
  have hH_le : bohrTypeEq10 α N r ≤ 0 :=
    (le_zero_iff_le_of_strictMonoOn_root hmono hr₀ hroot ⟨hr0, hr1⟩).mpr hzr₀
  have hH_eq : (r - 2 * (1 - α) * (r + Real.log (1 - r))) +
        (α + (1 - α) * ((1 + r) / (1 - r))) * r +
        2 * (1 - α) * (-(Real.log (1 - r) + ∑ k ∈ Finset.Ico 1 N, r ^ k / (k : ℝ))) =
      bohrTypeEq10 α N r + distLowerBound α := by
    rw [bohrTypeEq10_def, distLowerBound_def, sum_Ico_one_eq_add_Ico_two hN r]; ring
  linarith [hf.distLowerBound_le_boundaryDist]

/-- **Sharpness of Theorem 2.31 (`th-2.31`)**: the extremal mapping $(f_\alpha, 0)$ attains
equality in `e-2.32` at $z = r_0$ and strictly violates `e-2.32` at $z = r$ for every
$r \in (r_0, 1)$. -/
theorem theorem_2_31_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {N : ℕ} (hN : 2 ≤ N)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hroot : bohrTypeEq10 α N r₀ = 0) :
    (‖harmonicMap (extremalAnalytic α) 0 (r₀ : ℂ)‖ +
        Real.sqrt |Complex.complexJacobian (harmonicMap (extremalAnalytic α) 0) (r₀ : ℂ)| *
          ‖(r₀ : ℂ)‖ +
        ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
          ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * ‖(r₀ : ℂ)‖ ^ (n + N) =
        boundaryDist (extremalAnalytic α) 0) ∧
      ∀ r ∈ Ioo r₀ 1,
        boundaryDist (extremalAnalytic α) 0 <
          ‖harmonicMap (extremalAnalytic α) 0 (r : ℂ)‖ +
            Real.sqrt |Complex.complexJacobian (harmonicMap (extremalAnalytic α) 0) (r : ℂ)| *
              ‖(r : ℂ)‖ +
            ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
              ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * ‖(r : ℂ)‖ ^ (n + N) := by
  have hf := isInClassPH0_extremalAnalytic hα0 hα1
  have heval : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖harmonicMap (extremalAnalytic α) 0 (r : ℂ)‖ +
          Real.sqrt |Complex.complexJacobian (harmonicMap (extremalAnalytic α) 0) (r : ℂ)| *
            ‖(r : ℂ)‖ +
          ∑' n : ℕ, (‖Complex.taylorCoeffAtZero (extremalAnalytic α) (n + N)‖ +
            ‖Complex.taylorCoeffAtZero (0 : ℂ → ℂ) (n + N)‖) * ‖(r : ℂ)‖ ^ (n + N) =
        bohrTypeEq10 α N r + boundaryDist (extremalAnalytic α) 0 := fun r hr ↦ by
    have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.1]; exact hr.2
    have hJ : Complex.complexJacobian (harmonicMap (extremalAnalytic α) 0) (r : ℂ) =
        ‖deriv (extremalAnalytic α) (r : ℂ)‖ ^ 2 := by
      rw [harmonicMap_def, Complex.complexJacobian_add_conj
        (hf.differentiableOn_h.differentiableAt (isOpen_ball.mem_nhds hz))
        (hf.differentiableOn_g.differentiableAt (isOpen_ball.mem_nhds hz))]
      simp [show deriv (0 : ℂ → ℂ) (r : ℂ) = 0 from deriv_const (r : ℂ) 0]
    have hjac : Real.sqrt |Complex.complexJacobian (harmonicMap (extremalAnalytic α) 0) (r : ℂ)| =
        α + (1 - α) * ((1 + r) / (1 - r)) := by
      rw [hJ, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
        deriv_extremalAnalytic α hz,
        show (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + (r : ℂ)) / (1 - (r : ℂ))) =
          ((α + (1 - α) * ((1 + r) / (1 - r)) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (add_nonneg hα0 (mul_nonneg (sub_nonneg.mpr hα1.le)
          (div_nonneg (by linarith [hr.1]) (sub_pos.mpr hr.2).le)))]
    rw [Complex.norm_of_nonneg hr.1, hjac, harmonicMap_zero_right,
      norm_extremalAnalytic_ofReal hα1 hr.1 hr.2,
      tsum_norm_taylorCoeff_add_mul_pow_extremalAnalytic hα1 hN hr.1 hr.2,
      boundaryDist_extremalAnalytic hα0 hα1, bohrTypeEq10_def, distLowerBound_def,
      sum_Ico_one_eq_add_Ico_two hN r]
    ring
  have hmono := (strictMonoOn_and_existsUnique_root_bohrTypeEq10 hα0 hα1 hN).1
  refine ⟨by rw [heval r₀ ⟨hr₀.1.le, hr₀.2⟩, hroot, zero_add], fun r hr ↦ ?_⟩
  rw [heval r ⟨(hr₀.1.trans hr.1).le, hr.2⟩]
  linarith [pos_of_gt_root_of_strictMonoOn hmono hr₀ hroot hr.1 hr.2]

end Theorem231

end Papers.arxiv_2012_06829
