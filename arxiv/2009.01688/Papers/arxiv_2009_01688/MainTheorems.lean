module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Chesneau, Marko Kostic, Branko
   Malesevic, Bojan Banjac, Yogesh J. Bagul, "New Refinements of Cusa-Huygens inequality",
   arXiv:2009.01688v1, https://arxiv.org/abs/2009.01688, DOI:
   https://doi.org/10.1007/s00025-021-01392-8. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_01688.Defs

import PaperLib.Analysis.SpecialFunctions.Tanc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp Refinements of the Cusa–Huygens Inequality and Hierarchy of Bounds

Main theorems, auxiliary monotonicity quotients, Bernoulli–Biernacki–Krzyż power-series proof,
auxiliary-function factorization proofs, and bound comparisons for Christophe Chesneau,
Marko Kostić, Branko Malešević, Bojan Banjac, and Yogesh J. Bagul,
*New refinements of Cusa-Huygens inequality* (`arXiv:2009.01688v1`,
`Refinements_Cusa-Huygens__1_.TeX`).

## Main declarations

* **First Cusa–Huygens refinement family — left inequality quotient (`f(x)`)**:
  `Papers.arxiv_2009_01688.quotF1`, `Papers.arxiv_2009_01688.quotF1_def`,
  `Papers.arxiv_2009_01688.quotF1_pi_div_two`, `Papers.arxiv_2009_01688.quotF1_eq_div`,
  `Papers.arxiv_2009_01688.strictAntiOn_quotF1`, `Papers.arxiv_2009_01688.quotF1_gt_pi_div_two`.
* **First Cusa–Huygens refinement family — right inequality quotient (`F(x)`),
  Bernoulli–Biernacki–Krzyż series proof, and factorization proof**:
  `Papers.arxiv_2009_01688.quotF2`, `Papers.arxiv_2009_01688.quotF2_def`,
  `Papers.arxiv_2009_01688.quotF2_pi_div_two`, `Papers.arxiv_2009_01688.coeffA`,
  `Papers.arxiv_2009_01688.coeffA_def`, `Papers.arxiv_2009_01688.coeffB`,
  `Papers.arxiv_2009_01688.coeffB_def`, `Papers.arxiv_2009_01688.coeffC`,
  `Papers.arxiv_2009_01688.coeffC_def`, `Papers.arxiv_2009_01688.boundN`,
  `Papers.arxiv_2009_01688.boundN_def`, `Papers.arxiv_2009_01688.coeffA_pos`,
  `Papers.arxiv_2009_01688.coeffB_pos`, `Papers.arxiv_2009_01688.boundN_lt_four`,
  `Papers.arxiv_2009_01688.coeffC_strictAnti`, `Papers.arxiv_2009_01688.seriesM`,
  `Papers.arxiv_2009_01688.seriesM_def`, `Papers.arxiv_2009_01688.seriesA`,
  `Papers.arxiv_2009_01688.seriesA_def`, `Papers.arxiv_2009_01688.seriesB`,
  `Papers.arxiv_2009_01688.seriesB_def`, `Papers.arxiv_2009_01688.quotF2_eq_seriesM_sub_div`,
  `Papers.arxiv_2009_01688.strictMonoOn_seriesM`,
  `Papers.arxiv_2009_01688.strictAntiOn_seriesA_div_seriesB`,
  `Papers.arxiv_2009_01688.strictMonoOn_quotF2`,
  `Papers.arxiv_2009_01688.quotF2_eq_third_mul_auxQ_mul_auxR_mul_auxT_sq`,
  `Papers.arxiv_2009_01688.strictMonoOn_quotF2_of_aux_factorization`,
  `Papers.arxiv_2009_01688.quotF2_lt_pi_div_two`, `Papers.arxiv_2009_01688.sin_div_bounds_phi`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_phi_bounds`.
* **Second Cusa–Huygens refinement family (`g(x)` and `G(x)`)**:
  `Papers.arxiv_2009_01688.quotG1`, `Papers.arxiv_2009_01688.quotG1_def`,
  `Papers.arxiv_2009_01688.quotG1_pi_div_two`, `Papers.arxiv_2009_01688.quotG1_eq_div`,
  `Papers.arxiv_2009_01688.strictAntiOn_quotG1`, `Papers.arxiv_2009_01688.quotG1_gt_pi_div_two`,
  `Papers.arxiv_2009_01688.quotG2`, `Papers.arxiv_2009_01688.quotG2_def`,
  `Papers.arxiv_2009_01688.quotG2_pi_div_two`,
  `Papers.arxiv_2009_01688.quotG2_eq_third_mul_auxP_sq_mul_auxQ_mul_auxR`,
  `Papers.arxiv_2009_01688.strictMonoOn_quotG2`, `Papers.arxiv_2009_01688.quotG2_lt_pi_div_two`,
  `Papers.arxiv_2009_01688.sin_div_bounds_psi`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi_bounds`.
* **Comparison and hierarchy of the obtained bounds**:
  `Papers.arxiv_2009_01688.phi1_lt_psi1_iff`, `Papers.arxiv_2009_01688.phi1_lt_psi1`,
  `Papers.arxiv_2009_01688.phi2_lt_psi2`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi1_lt_phi1`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi2_lt_phi2`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_full_hierarchy`,
  `Papers.arxiv_2009_01688.sin_div_best_bounds`.

## Source correspondence

In `Refinements_Cusa-Huygens__1_.TeX` (`arXiv:2009.01688v1`):
* Theorem 1, equation `(2.1)` (Section 2, p. 2, and Section 3.2, pp. 5–8):
  `Papers.arxiv_2009_01688.quotF1`, `Papers.arxiv_2009_01688.strictAntiOn_quotF1`,
  `Papers.arxiv_2009_01688.quotF1_gt_pi_div_two`, `Papers.arxiv_2009_01688.quotF2`,
  `Papers.arxiv_2009_01688.coeffA`, `Papers.arxiv_2009_01688.coeffB`,
  `Papers.arxiv_2009_01688.coeffC`, `Papers.arxiv_2009_01688.boundN`,
  `Papers.arxiv_2009_01688.coeffA_pos`, `Papers.arxiv_2009_01688.coeffB_pos`,
  `Papers.arxiv_2009_01688.boundN_lt_four`, `Papers.arxiv_2009_01688.coeffC_strictAnti`,
  `Papers.arxiv_2009_01688.seriesM`, `Papers.arxiv_2009_01688.seriesA`,
  `Papers.arxiv_2009_01688.seriesB`, `Papers.arxiv_2009_01688.quotF2_eq_seriesM_sub_div`,
  `Papers.arxiv_2009_01688.strictMonoOn_seriesM`,
  `Papers.arxiv_2009_01688.strictAntiOn_seriesA_div_seriesB`,
  `Papers.arxiv_2009_01688.strictMonoOn_quotF2`, `Papers.arxiv_2009_01688.quotF2_lt_pi_div_two`,
  `Papers.arxiv_2009_01688.sin_div_bounds_phi`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_phi_bounds`.
* Section 3.2, Remark 1 (p. 8, auxiliary factorization of `F(x)`):
  `Papers.arxiv_2009_01688.quotF2_eq_third_mul_auxQ_mul_auxR_mul_auxT_sq`,
  `Papers.arxiv_2009_01688.strictMonoOn_quotF2_of_aux_factorization`.
* Theorem 2, equation `(2.2)` (Section 2, p. 2, and Section 3.2, pp. 8–9):
  `Papers.arxiv_2009_01688.quotG1`, `Papers.arxiv_2009_01688.strictAntiOn_quotG1`,
  `Papers.arxiv_2009_01688.quotG1_gt_pi_div_two`, `Papers.arxiv_2009_01688.quotG2`,
  `Papers.arxiv_2009_01688.quotG2_eq_third_mul_auxP_sq_mul_auxQ_mul_auxR`,
  `Papers.arxiv_2009_01688.strictMonoOn_quotG2`, `Papers.arxiv_2009_01688.quotG2_lt_pi_div_two`,
  `Papers.arxiv_2009_01688.sin_div_bounds_psi`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi_bounds`.
* Section 4.1 (p. 9, comparison of the obtained bounds and sharpest combined double inequality):
  `Papers.arxiv_2009_01688.phi1_lt_psi1_iff`, `Papers.arxiv_2009_01688.phi1_lt_psi1`,
  `Papers.arxiv_2009_01688.phi2_lt_psi2`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi1_lt_phi1`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_psi2_lt_phi2`,
  `Papers.arxiv_2009_01688.cusaHuygensBound_full_hierarchy`,
  `Papers.arxiv_2009_01688.sin_div_best_bounds`.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2009_01688

/-! ### Shared Monotonicity Helpers for l'Hôpital Chains and Product Factorizations -/

private lemma strictMonoOn_tanc_Ioo : StrictMonoOn Real.tanc (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2))
    (fun z hz ↦ (Real.continuousAt_tanc
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩).ne').continuousWithinAt)
    fun z hz ↦ ?_
  rw [interior_Ioo] at hz
  exact Real.deriv_tanc_pos_of_pos hz.1
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩).ne'

private lemma div_tan_pos_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < x / Real.tan x := by
  have htanc_pos : 0 < Real.tanc x :=
    Real.tanc_pos_of_abs_lt_pi_div_two (by rw [abs_of_pos hx.1]; exact hx.2)
  have heq : x / Real.tan x = (Real.tanc x)⁻¹ := by
    rw [Real.tanc_of_ne_zero hx.1.ne', inv_div]
  rw [heq]
  exact inv_pos.mpr htanc_pos

private lemma strictAntiOn_div_tan_Ioo :
    StrictAntiOn (fun x ↦ x / Real.tan x) (Set.Ioo 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have htx : 0 < Real.tanc x :=
    Real.tanc_pos_of_abs_lt_pi_div_two (by rw [abs_of_pos hx.1]; exact hx.2)
  have ht_lt : Real.tanc x < Real.tanc y := strictMonoOn_tanc_Ioo hx hy hxy
  have hx_eq : x / Real.tan x = (Real.tanc x)⁻¹ := by
    rw [Real.tanc_of_ne_zero hx.1.ne', inv_div]
  have hy_eq : y / Real.tan y = (Real.tanc y)⁻¹ := by
    rw [Real.tanc_of_ne_zero hy.1.ne', inv_div]
  dsimp only
  rw [hx_eq, hy_eq]
  exact inv_strictAnti₀ htx ht_lt

/-- Shared 3-step numerator chain `g₀, g₁, g₂` for both `quotF1` and `quotG1`. -/
private noncomputable def lhopitalNum : ℕ → ℝ → ℝ
  | 0 => fun x ↦ 3 * Real.sin x - x * Real.cos x - 2 * x
  | 1 => fun x ↦ x * Real.sin x + 2 * Real.cos x - 2
  | _ => fun x ↦ x * Real.cos x - Real.sin x

private lemma lhopitalNum_continuousOn :
    ∀ j < 3, ContinuousOn (lhopitalNum j) (Set.Icc 0 (Real.pi / 2)) := by
  intro j hj
  rcases j with _ | _ | _ | j
  · simp only [lhopitalNum]; fun_prop
  · simp only [zero_add, lhopitalNum]; fun_prop
  · simp only [zero_add, Nat.reduceAdd, lhopitalNum]; fun_prop
  · omega

private lemma lhopitalNum_zero : ∀ j < 3, lhopitalNum j 0 = 0 := by
  intro j hj
  rcases j with _ | _ | _ | j <;> simp [lhopitalNum]

private lemma hasDerivAt_lhopitalNum_zero (x : ℝ) :
    HasDerivAt (lhopitalNum 0) (lhopitalNum 1 x) x :=
  ((((Real.hasDerivAt_sin x).const_mul 3).sub
    ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).sub
    ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by simp only [lhopitalNum]; ring)

private lemma hasDerivAt_lhopitalNum_one (x : ℝ) :
    HasDerivAt (lhopitalNum 1) (lhopitalNum 2 x) x :=
  ((((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).add
    ((Real.hasDerivAt_cos x).const_mul 2)).sub
    (hasDerivAt_const x 2)).congr_deriv (by simp only [lhopitalNum]; ring)

private lemma hasDerivAt_lhopitalNum_two (x : ℝ) :
    HasDerivAt (lhopitalNum 2) (-x * Real.sin x) x :=
  (((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).sub
    (Real.hasDerivAt_sin x)).congr_deriv (by ring)

private lemma lhopitalNum_differentiableOn :
    ∀ j < 3, DifferentiableOn ℝ (lhopitalNum j) (Set.Ioo 0 (Real.pi / 2)) := by
  intro j hj x _
  rcases j with _ | _ | _ | j
  · exact (hasDerivAt_lhopitalNum_zero x).differentiableAt.differentiableWithinAt
  · exact (hasDerivAt_lhopitalNum_one x).differentiableAt.differentiableWithinAt
  · exact (hasDerivAt_lhopitalNum_two x).differentiableAt.differentiableWithinAt
  · omega

private lemma strictAntiOn_mul_of_pos {p₁ p₂ : ℝ → ℝ} {s : Set ℝ}
    (h₁_pos : ∀ x ∈ s, 0 < p₁ x) (h₁_anti : StrictAntiOn p₁ s)
    (h₂_pos : ∀ x ∈ s, 0 < p₂ x) (h₂_anti : StrictAntiOn p₂ s) :
    StrictAntiOn (fun x ↦ p₁ x * p₂ x) s := fun _ hx _ hy hxy ↦
  mul_lt_mul'' (h₁_anti hx hy hxy) (h₂_anti hx hy hxy) (h₁_pos _ hy).le (h₂_pos _ hy).le

private lemma strictMonoOn_mul_of_neg_of_pos {q p : ℝ → ℝ} {s : Set ℝ}
    (hq_neg : ∀ x ∈ s, q x < 0) (hq_mono : StrictMonoOn q s)
    (hp_pos : ∀ x ∈ s, 0 < p x) (hp_anti : StrictAntiOn p s) :
    StrictMonoOn (fun x ↦ q x * p x) s := fun x hx y hy hxy ↦
  (mul_lt_mul_of_pos_right (hq_mono hx hy hxy) (hp_pos x hx)).trans
    (mul_lt_mul_of_neg_left (hp_anti hx hy hxy) (hq_neg y hy))

/-! ### Left Inequality of the First Refinement Family (`quotF1`) -/

/-- Auxiliary quotient `f(x) = (sin x / x - (2 + cos x) / 3) / (x - sin x)` for the left
inequality of the first Cusa–Huygens refinement family. -/
noncomputable def quotF1 (x : ℝ) : ℝ :=
  (Real.sin x / x - (2 + Real.cos x) / 3) / (x - Real.sin x)

/-- Definitional unfolding of `quotF1`. -/
theorem quotF1_def (x : ℝ) :
    quotF1 x = (Real.sin x / x - (2 + Real.cos x) / 3) / (x - Real.sin x) :=
  rfl

/-- Right-endpoint evaluation of `quotF1` at `π / 2`. -/
@[simp, grind =]
theorem quotF1_pi_div_two :
    quotF1 (Real.pi / 2) = (2 / Real.pi - 2 / 3) / (Real.pi / 2 - 1) := by
  rw [quotF1_def, Real.sin_pi_div_two, Real.cos_pi_div_two, one_div_div, add_zero]

/-- Cleared-denominator representation of `quotF1` away from `0`. -/
theorem quotF1_eq_div {x : ℝ} (hx : x ≠ 0) :
    quotF1 x = (3 * Real.sin x - x * Real.cos x - 2 * x) / (3 * x ^ 2 - 3 * x * Real.sin x) := by
  rw [quotF1_def]
  have hnum : Real.sin x / x - (2 + Real.cos x) / 3 =
      (3 * Real.sin x - x * Real.cos x - 2 * x) / (3 * x) := by
    field_simp [hx]
    ring
  rw [hnum, div_div]
  congr 1
  ring

private noncomputable def quotF1Den : ℕ → ℝ → ℝ
  | 0 => fun x ↦ 3 * x ^ 2 - 3 * x * Real.sin x
  | 1 => fun x ↦ 6 * x - 3 * Real.sin x - 3 * x * Real.cos x
  | _ => fun x ↦ 3 * x * Real.sin x - 6 * Real.cos x + 6

private lemma hasDerivAt_quotF1Den_zero (x : ℝ) :
    HasDerivAt (quotF1Den 0) (quotF1Den 1 x) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul 3).congr_deriv (by push_cast; ring)
  have hprod : HasDerivAt (fun t : ℝ ↦ 3 * t * Real.sin t)
      (3 * Real.sin x + 3 * x * Real.cos x) x := by
    have heq : (fun t : ℝ ↦ 3 * t * Real.sin t) = fun t : ℝ ↦ 3 * (t * Real.sin t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).const_mul 3).congr_deriv (by ring)
  exact (hpow.sub hprod).congr_deriv (by simp only [quotF1Den]; ring)

private lemma hasDerivAt_quotF1Den_one (x : ℝ) :
    HasDerivAt (quotF1Den 1) (quotF1Den 2 x) x := by
  have hprod : HasDerivAt (fun t : ℝ ↦ 3 * t * Real.cos t)
      (3 * Real.cos x - 3 * x * Real.sin x) x := by
    have heq : (fun t : ℝ ↦ 3 * t * Real.cos t) = fun t : ℝ ↦ 3 * (t * Real.cos t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).const_mul 3).congr_deriv (by ring)
  exact ((((hasDerivAt_id' x).const_mul 6).sub
    ((Real.hasDerivAt_sin x).const_mul 3)).sub hprod).congr_deriv
    (by simp only [quotF1Den]; ring)

private lemma hasDerivAt_quotF1Den_two (x : ℝ) :
    HasDerivAt (quotF1Den 2) (9 * Real.sin x + 3 * x * Real.cos x) x := by
  have hprod : HasDerivAt (fun t : ℝ ↦ 3 * t * Real.sin t)
      (3 * Real.sin x + 3 * x * Real.cos x) x := by
    have heq : (fun t : ℝ ↦ 3 * t * Real.sin t) = fun t : ℝ ↦ 3 * (t * Real.sin t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).const_mul 3).congr_deriv (by ring)
  exact ((hprod.sub ((Real.hasDerivAt_cos x).const_mul 6)).add
    (hasDerivAt_const x 6)).congr_deriv (by ring)

/-- `quotF1` is strictly decreasing on `(0, π / 2)` via a three-step monotone l'Hôpital chain. -/
theorem strictAntiOn_quotF1 : StrictAntiOn quotF1 (Set.Ioo 0 (Real.pi / 2)) := by
  have hchain : StrictAntiOn (fun x ↦ lhopitalNum 0 x / quotF1Den 0 x)
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine PaperLib.Real.strictAntiOn_div_of_deriv_div_chain (n := 3) (by omega)
      lhopitalNum_continuousOn
      (fun j hj ↦ by
        rcases j with _ | _ | _ | j
        · simp only [quotF1Den]; fun_prop
        · simp only [zero_add, quotF1Den]; fun_prop
        · simp only [zero_add, Nat.reduceAdd, quotF1Den]; fun_prop
        · omega)
      lhopitalNum_differentiableOn
      (fun j hj x _ ↦ by
        rcases j with _ | _ | _ | j
        · exact (hasDerivAt_quotF1Den_zero x).differentiableAt.differentiableWithinAt
        · exact (hasDerivAt_quotF1Den_one x).differentiableAt.differentiableWithinAt
        · exact (hasDerivAt_quotF1Den_two x).differentiableAt.differentiableWithinAt
        · omega)
      (fun j hj x hx ↦ by
        have hsin : 0 < Real.sin x :=
          Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
        have hcos : 0 < Real.cos x :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
        rcases j with _ | _ | _ | j
        · rw [(hasDerivAt_quotF1Den_zero x).deriv]
          simp only [quotF1Den]
          have hlt := Real.sin_lt hx.1
          have hcos1 := Real.cos_le_one x
          nlinarith [hx.1]
        · rw [(hasDerivAt_quotF1Den_one x).deriv]
          simp only [quotF1Den]
          have hcos1 := Real.cos_le_one x
          nlinarith [mul_pos hx.1 hsin]
        · rw [(hasDerivAt_quotF1Den_two x).deriv]
          positivity [hx.1]
        · omega)
      lhopitalNum_zero
      (fun j hj ↦ by rcases j with _ | _ | _ | j <;> simp [quotF1Den])
      (fun j hj x _ ↦ by
        rcases j with _ | _ | j
        · rw [(hasDerivAt_lhopitalNum_zero x).deriv, (hasDerivAt_quotF1Den_zero x).deriv]
        · rw [(hasDerivAt_lhopitalNum_one x).deriv, (hasDerivAt_quotF1Den_one x).deriv]
        · omega)
      ?_
    intro x hx y hy hxy
    dsimp only
    have hleaf : ∀ z ∈ Set.Ioo 0 (Real.pi / 2),
        deriv (lhopitalNum 2) z / deriv (quotF1Den 2) z =
          -(1 / 3) * (z / (3 + z / Real.tan z)) := fun z hz ↦ by
      rw [(hasDerivAt_lhopitalNum_two z).deriv, (hasDerivAt_quotF1Den_two z).deriv,
        Real.tan_eq_sin_div_cos]
      have hsin : 0 < Real.sin z :=
        Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
      have hcos : 0 < Real.cos z :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
      have hd : 0 < 3 * Real.sin z + z * Real.cos z := by positivity [hz.1]
      rw [show 9 * Real.sin z + 3 * z * Real.cos z = 3 * (3 * Real.sin z + z * Real.cos z) by ring]
      field_simp
    rw [hleaf x hx, hleaf y hy]
    have hux : 0 < x / Real.tan x := div_tan_pos_Ioo hx
    have huy : 0 < y / Real.tan y := div_tan_pos_Ioo hy
    have hu_lt : y / Real.tan y < x / Real.tan x := strictAntiOn_div_tan_Ioo hx hy hxy
    have hfrac : x / (3 + x / Real.tan x) < y / (3 + y / Real.tan y) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hx.1, hy.1]
    linarith
  intro x hx y hy hxy
  rw [quotF1_eq_div hx.1.ne', quotF1_eq_div hy.1.ne']
  exact hchain hx hy hxy

/-- On `(0, π / 2)`, `quotF1 x` strictly exceeds its right-endpoint value `quotF1 (π / 2)`. -/
theorem quotF1_gt_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    quotF1 (Real.pi / 2) < quotF1 x := by
  have hcont : ContinuousWithinAt quotF1 (Set.Ioc 0 (Real.pi / 2)) (Real.pi / 2) := by
    have hfun : quotF1 = fun t ↦ (Real.sin t / t - (2 + Real.cos t) / 3) / (t - Real.sin t) :=
      funext quotF1_def
    rw [hfun]
    refine ContinuousAt.continuousWithinAt ?_
    have hpi2_ne : Real.pi / 2 ≠ 0 := Real.pi_div_two_pos.ne'
    have hden_ne : Real.pi / 2 - Real.sin (Real.pi / 2) ≠ 0 := by
      rw [Real.sin_pi_div_two]
      linarith [Real.pi_gt_three]
    exact ((Real.continuous_sin.continuousAt.div continuousAt_id hpi2_ne).sub
      ((continuousAt_const.add Real.continuous_cos.continuousAt).div_const 3)).div
      (continuousAt_id.sub Real.continuous_sin.continuousAt) hden_ne
  exact PaperLib.Real.strictAntiOn_Ioc_of_strictAntiOn_Ioo strictAntiOn_quotF1 hcont
    ⟨hx.1, hx.2.le⟩ ⟨Real.pi_div_two_pos, le_rfl⟩ hx.2

/-! ### Right Inequality of the First Refinement Family (`quotF2`): Series and Factorization -/

/-- Auxiliary quotient `F(x) = (sin x / x - (2 + cos x) / 3) / (x - sin x) ^ 2` for the right
inequality of the first Cusa–Huygens refinement family. -/
noncomputable def quotF2 (x : ℝ) : ℝ :=
  (Real.sin x / x - (2 + Real.cos x) / 3) / (x - Real.sin x) ^ 2

/-- Definitional unfolding of `quotF2`. -/
theorem quotF2_def (x : ℝ) :
    quotF2 x = (Real.sin x / x - (2 + Real.cos x) / 3) / (x - Real.sin x) ^ 2 :=
  rfl

/-- Right-endpoint evaluation of `quotF2` at `π / 2`. -/
@[simp, grind =]
theorem quotF2_pi_div_two :
    quotF2 (Real.pi / 2) = (2 / Real.pi - 2 / 3) * (Real.pi / 2 - 1)⁻¹ ^ 2 := by
  rw [quotF2_def, Real.sin_pi_div_two, Real.cos_pi_div_two, one_div_div, add_zero,
    div_eq_mul_inv, inv_pow]

/-- Numerator power-series coefficient
`a_k = (4 |B_{2k+2}| / (2k+2)!) * (2k * 2^{2k} - 2 * 2^{2k} + k + 2)`. -/
noncomputable def coeffA (k : ℕ) : ℝ :=
  4 * |(bernoulli (2 * k + 2) : ℝ)| / ((2 * k + 2).factorial : ℝ) *
    (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 2 * (2 : ℝ) ^ (2 * k) + (k : ℝ) + 2)

/-- Definitional unfolding of `coeffA`. -/
theorem coeffA_def (k : ℕ) :
    coeffA k =
      4 * |(bernoulli (2 * k + 2) : ℝ)| / ((2 * k + 2).factorial : ℝ) *
        (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 2 * (2 : ℝ) ^ (2 * k) + (k : ℝ) + 2) :=
  rfl

/-- Denominator power-series coefficient
`b_k = (3 |B_{2k}| / (2k)!) * (2k * 2^{2k} - 3 * 2^{2k} + 4)`. -/
noncomputable def coeffB (k : ℕ) : ℝ :=
  3 * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
    (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 3 * (2 : ℝ) ^ (2 * k) + 4)

/-- Definitional unfolding of `coeffB`. -/
theorem coeffB_def (k : ℕ) :
    coeffB k =
      3 * |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
        (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 3 * (2 : ℝ) ^ (2 * k) + 4) :=
  rfl

/-- Coefficient ratio `c_k = a_k / b_k` for the Biernacki–Krzyż power-series quotient `A / B`. -/
noncomputable def coeffC (k : ℕ) : ℝ :=
  coeffA k / coeffB k

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (k : ℕ) : coeffC k = coeffA k / coeffB k := rfl

/-- Rational-exponential majorant `N(k)` bounding `4 * (c_{k+1} / c_k)` via Qi's Bernoulli ratio
inequalities. -/
noncomputable def boundN (k : ℕ) : ℝ :=
  2 * (4 * (2 : ℝ) ^ (2 * k) - 1) * (2 * (2 : ℝ) ^ (2 * k) - 1) /
    ((16 * (2 : ℝ) ^ (2 * k) - 1) * ((2 : ℝ) ^ (2 * k) - 2)) *
    ((8 * (k : ℝ) * (2 : ℝ) ^ (2 * k) + (k : ℝ) + 3) *
      (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 3 * (2 : ℝ) ^ (2 * k) + 4) /
      ((2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ (2 * k) + 1) *
        (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 2 * (2 : ℝ) ^ (2 * k) + (k : ℝ) + 2)))

/-- Definitional unfolding of `boundN`. -/
theorem boundN_def (k : ℕ) :
    boundN k =
      2 * (4 * (2 : ℝ) ^ (2 * k) - 1) * (2 * (2 : ℝ) ^ (2 * k) - 1) /
        ((16 * (2 : ℝ) ^ (2 * k) - 1) * ((2 : ℝ) ^ (2 * k) - 2)) *
        ((8 * (k : ℝ) * (2 : ℝ) ^ (2 * k) + (k : ℝ) + 3) *
          (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 3 * (2 : ℝ) ^ (2 * k) + 4) /
          ((2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ (2 * k) + 1) *
            (2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 2 * (2 : ℝ) ^ (2 * k) + (k : ℝ) + 2))) :=
  rfl

/-- Strict positivity of `coeffA k` for `2 ≤ k`. -/
theorem coeffA_pos {k : ℕ} (hk : 2 ≤ k) : 0 < coeffA k := by
  rw [coeffA_def]
  have hB : 0 < |(bernoulli (2 * k + 2) : ℝ)| := by
    simpa only [Nat.mul_add] using
      PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 1) (by omega)
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  have hpoly : 0 < 2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 2 * (2 : ℝ) ^ (2 * k) + (k : ℝ) + 2 := by
    nlinarith
  positivity

/-- Strict positivity of `coeffB k` for `2 ≤ k`. -/
theorem coeffB_pos {k : ℕ} (hk : 2 ≤ k) : 0 < coeffB k := by
  rw [coeffB_def]
  have hB : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
  have hpoly : 0 < 2 * (k : ℝ) * (2 : ℝ) ^ (2 * k) - 3 * (2 : ℝ) ^ (2 * k) + 4 := by
    nlinarith
  positivity

private lemma two_mul_sq_add_eight_le_two_pow {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) ^ 2 + 8 ≤ (2 : ℝ) ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    rw [hstep]
    push_cast
    nlinarith

/-- Strict upper bound `boundN k < 4` for all `k ≥ 2`. -/
theorem boundN_lt_four {k : ℕ} (hk : 2 ≤ k) : boundN k < 4 := by
  rw [boundN_def]
  set u : ℝ := (2 : ℝ) ^ (2 * k)
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu_bound : 2 * (k : ℝ) ^ 2 + 8 ≤ u := two_mul_sq_add_eight_le_two_pow hk
  have hu_ge : 16 ≤ u := by nlinarith
  have hd1 : 0 < 16 * u - 1 := by linarith
  have hd2 : 0 < u - 2 := by linarith
  have hd3 : 0 < 2 * (k : ℝ) * u - u + 1 := by nlinarith
  have hd4 : 0 < 2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2 := by nlinarith
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (mul_pos hd1 hd2) (mul_pos hd3 hd4))]
  suffices 0 <
      4 * ((16 * u - 1) * (u - 2) *
        ((2 * (k : ℝ) * u - u + 1) * (2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2))) -
      2 * (4 * u - 1) * (2 * u - 1) *
        ((8 * (k : ℝ) * u + (k : ℝ) + 3) * (2 * (k : ℝ) * u - 3 * u + 4)) by
    linarith
  have hdiff :
      4 * ((16 * u - 1) * (u - 2) *
        ((2 * (k : ℝ) * u - u + 1) * (2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2))) -
      2 * (4 * u - 1) * (2 * u - 1) *
        ((8 * (k : ℝ) * u + (k : ℝ) + 3) * (2 * (k : ℝ) * u - 3 * u + 4)) =
      2 * ((64 * u - (120 * (k : ℝ) ^ 2 + 188)) * u ^ 3 +
        (132 * (k : ℝ) * u - (120 * (k : ℝ) ^ 2 + 120 * (k : ℝ))) * u ^ 2 +
        ((186 * u + 6 * (k : ℝ) ^ 2) * u - ((57 * (k : ℝ) + 67) * u + 4))) := by
    ring
  rw [hdiff]
  have ht1 : 0 < 64 * u - (120 * (k : ℝ) ^ 2 + 188) := by nlinarith
  have ht2 : 0 < 132 * (k : ℝ) * u - (120 * (k : ℝ) ^ 2 + 120 * (k : ℝ)) := by nlinarith
  have ht3 : 0 < (186 * u + 6 * (k : ℝ) ^ 2) * u - ((57 * (k : ℝ) + 67) * u + 4) := by nlinarith
  positivity

/-- The coefficient ratio `coeffC` is strictly decreasing for `k ≥ 2`: `coeffC (k + 1) < coeffC k`.
-/
theorem coeffC_strictAnti {k : ℕ} (hk : 2 ≤ k) : coeffC (k + 1) < coeffC k := by
  have hck_pos : 0 < coeffC k := div_pos (coeffA_pos hk) (coeffB_pos hk)
  set u : ℝ := (2 : ℝ) ^ (2 * k) with hu_def
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hu_ge : 16 ≤ u := by
    have h := two_mul_sq_add_eight_le_two_pow hk
    nlinarith
  have hB0 : 0 < |(bernoulli (2 * k) : ℝ)| := PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  have hB1 : 0 < |(bernoulli (2 * k + 2) : ℝ)| := by
    simpa only [Nat.mul_add] using
      PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 1) (by omega)
  have hB2 : 0 < |(bernoulli (2 * k + 4) : ℝ)| := by
    simpa only [Nat.mul_add] using
      PaperLib.Real.abs_bernoulli_two_mul_pos (k := k + 2) (by omega)
  have hu_succ : (2 : ℝ) ^ (2 * (k + 1)) = 4 * u := by
    rw [hu_def, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring
  have hfac1 : ((2 * k + 2).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
    push_cast; ring
  have hfac2 : ((2 * k + 4).factorial : ℝ) =
      (2 * (k : ℝ) + 4) * (2 * (k : ℝ) + 3) * ((2 * k + 2).factorial : ℝ) := by
    rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega,
      Nat.factorial_succ (2 * k + 3), Nat.factorial_succ (2 * k + 2)]
    push_cast; ring
  have hrat_eq : 4 * (coeffC (k + 1) / coeffC k) =
      (|(bernoulli (2 * k + 4) : ℝ)| / |(bernoulli (2 * k + 2) : ℝ)|) *
        (|(bernoulli (2 * k) : ℝ)| / |(bernoulli (2 * k + 2) : ℝ)|) *
        (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) *
        ((8 * (k : ℝ) * u + (k : ℝ) + 3) * (2 * (k : ℝ) * u - 3 * u + 4) /
          ((2 * (k : ℝ) * u - u + 1) * (2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2))) := by
    rw [coeffC_def, coeffC_def, coeffA_def, coeffA_def, coeffB_def, coeffB_def,
      show 2 * (k + 1) + 2 = 2 * k + 4 by omega, hu_succ, hfac2, hfac1,
      show 2 * (k + 1) = 2 * k + 2 by omega, hfac1]
    have hf0 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk21 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hk22 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    have hk23 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    have hk24 : 2 * (k : ℝ) + 4 ≠ 0 := by positivity
    have hp1 : 2 * (k : ℝ) * u - 3 * u + 4 ≠ 0 := by nlinarith
    have hp2 : 2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2 ≠ 0 := by nlinarith
    have hp3 : 2 * (k : ℝ) * u - u + 1 ≠ 0 := by nlinarith
    have hp4 : 2 * ((k + 1 : ℕ) : ℝ) * (4 * u) - 3 * (4 * u) + 4 ≠ 0 := by push_cast; nlinarith
    push_cast
    field_simp [hB0.ne', hB1.ne', hB2.ne', hf0, hk1, hk2, hk21, hk22, hk23, hk24,
      hp1, hp2, hp3, hp4]
    ring
  have hqi_upper :
      |(bernoulli (2 * k + 4) : ℝ)| / |(bernoulli (2 * k + 2) : ℝ)| <
        2 * (4 * u - 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) /
          (Real.pi ^ 2 * (16 * u - 1)) := by
    have h := (bernoulli_even_ratio_bounds (k := k + 1) (by omega)).2
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega, hu_succ,
      show 2 * (k + 1) = 2 * k + 2 by omega] at h
    have h4u : (2 : ℝ) ^ (2 * k + 4) = 16 * u := by
      rw [hu_def, show 2 * k + 4 = 2 * k + 4 by rfl, pow_add]; norm_num; ring
    rw [h4u] at h
    convert h using 1
    push_cast
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hd : 16 * u - 1 ≠ 0 := by linarith
    field_simp [hpi2, hd]
    ring
  have hqi_lower :
      |(bernoulli (2 * k) : ℝ)| / |(bernoulli (2 * k + 2) : ℝ)| <
        Real.pi ^ 2 * (2 * u - 1) /
          ((u - 2) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
    have h := (bernoulli_even_ratio_bounds (k := k) (by omega)).1
    have h2km1 : (2 : ℝ) ^ (2 * k - 1) = u / 2 := by
      rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * k), hu_def]
    have h2kp1 : (2 : ℝ) ^ (2 * k + 1) = 2 * u := by
      rw [pow_succ', hu_def]
    rw [h2km1, h2kp1] at h
    have hlhs_pos : 0 < (u / 2 - 1) / (2 * u - 1) *
        ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / Real.pi ^ 2) := by
      have : 0 < u / 2 - 1 := by linarith
      have : 0 < 2 * u - 1 := by linarith
      positivity [Real.pi_pos]
    have hinv := inv_strictAnti₀ hlhs_pos h
    rw [inv_div] at hinv
    convert hinv using 1
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hu2 : u - 2 ≠ 0 := by linarith
    have hu2' : u / 2 - 1 ≠ 0 := by linarith
    have h2u1 : 2 * u - 1 ≠ 0 := by linarith
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk21 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hk22 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hpi2, hu2, hu2', h2u1, hk1, hk21, hk22]
  have hprod_lt :
      (|(bernoulli (2 * k + 4) : ℝ)| / |(bernoulli (2 * k + 2) : ℝ)|) *
        (|(bernoulli (2 * k) : ℝ)| / |(bernoulli (2 * k + 2) : ℝ)|) <
      (2 * (4 * u - 1) * ((k : ℝ) + 2) * (2 * (k : ℝ) + 3) /
        (Real.pi ^ 2 * (16 * u - 1))) *
      (Real.pi ^ 2 * (2 * u - 1) /
        ((u - 2) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) :=
    mul_lt_mul'' hqi_upper hqi_lower (by positivity) (by positivity)
  have hpos_factor : 0 <
      (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 3))) *
      ((8 * (k : ℝ) * u + (k : ℝ) + 3) * (2 * (k : ℝ) * u - 3 * u + 4) /
        ((2 * (k : ℝ) * u - u + 1) * (2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2))) := by
    have : 0 < 2 * (k : ℝ) * u - 3 * u + 4 := by nlinarith
    have : 0 < 2 * (k : ℝ) * u - u + 1 := by nlinarith
    have : 0 < 2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2 := by nlinarith
    positivity
  have hlt_N : 4 * (coeffC (k + 1) / coeffC k) < boundN k := by
    have hmul := mul_lt_mul_of_pos_right hprod_lt hpos_factor
    rw [← mul_assoc] at hmul
    rw [hrat_eq]
    refine hmul.trans_eq ?_
    rw [boundN_def, ← hu_def]
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hd1 : 16 * u - 1 ≠ 0 := by linarith
    have hd2 : u - 2 ≠ 0 := by linarith
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk21 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hk23 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    have hp1 : 2 * (k : ℝ) * u - u + 1 ≠ 0 := by nlinarith
    have hp2 : 2 * (k : ℝ) * u - 2 * u + (k : ℝ) + 2 ≠ 0 := by nlinarith
    field_simp [hpi2, hd1, hd2, hk1, hk2, hk21, hk23, hp1, hp2]
  have hlt4 : 4 * (coeffC (k + 1) / coeffC k) < 4 := hlt_N.trans (boundN_lt_four hk)
  exact (div_lt_one hck_pos).mp (by linarith)

/-- Leading reciprocal Bernoulli series term `M(x)` in the decomposition
`F(x) = M(x) - A(x) / B(x)`. -/
noncomputable def seriesM (x : ℝ) : ℝ :=
  -1 /
    ∑' m : ℕ,
      180 * |(bernoulli (2 * (m + 2)) : ℝ)| / ((2 * (m + 2)).factorial : ℝ) *
        (2 * ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (m + 2)) -
          3 * (2 : ℝ) ^ (2 * (m + 2)) + 4) *
        x ^ (2 * (m + 2) - 2)

/-- Definitional unfolding of `seriesM`. -/
theorem seriesM_def (x : ℝ) :
    seriesM x =
      -1 /
        ∑' m : ℕ,
          180 * |(bernoulli (2 * (m + 2)) : ℝ)| / ((2 * (m + 2)).factorial : ℝ) *
            (2 * ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (m + 2)) -
              3 * (2 : ℝ) ^ (2 * (m + 2)) + 4) *
            x ^ (2 * (m + 2) - 2) :=
  rfl

/-- Numerator power series `A(x) = ∑_{m=0}^∞ coeffA (m + 2) * x ^ (2 * (m + 2) + 1)`. -/
noncomputable def seriesA (x : ℝ) : ℝ :=
  ∑' m : ℕ, coeffA (m + 2) * x ^ (2 * (m + 2) + 1)

/-- Definitional unfolding of `seriesA`. -/
theorem seriesA_def (x : ℝ) :
    seriesA x = ∑' m : ℕ, coeffA (m + 2) * x ^ (2 * (m + 2) + 1) :=
  rfl

/-- Denominator power series `B(x) = ∑_{m=0}^∞ coeffB (m + 2) * x ^ (2 * (m + 2) + 1)`. -/
noncomputable def seriesB (x : ℝ) : ℝ :=
  ∑' m : ℕ, coeffB (m + 2) * x ^ (2 * (m + 2) + 1)

/-- Definitional unfolding of `seriesB`. -/
theorem seriesB_def (x : ℝ) :
    seriesB x = ∑' m : ℕ, coeffB (m + 2) * x ^ (2 * (m + 2) + 1) :=
  rfl

private lemma hasSum_seriesB_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasSum (fun m : ℕ ↦ coeffB (m + 2) * x ^ (2 * (m + 2) + 1))
      (3 * x * (x / Real.sin x) ^ 2 - 6 * x * (x / Real.sin x) + 3 * x) := by
  let fB : ℕ → ℝ := fun k ↦
    3 * x * ((2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) *
      |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1))) -
    6 * x * (2 * ((2 : ℝ) ^ (2 * k + 1) - 1) *
      |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
  have hfull : HasSum fB (3 * x * (x / Real.sin x) ^ 2 - 6 * x * (x / Real.sin x) + 3 * x) := by
    convert ((PaperLib.Real.hasSum_div_sin_sq_sub_one hx).mul_left (3 * x)).sub
      ((PaperLib.Real.hasSum_div_sin_sub_one hx).mul_left (6 * x)) using 1
    ring
  have hfB0 : fB 0 = 0 := by
    dsimp only [fB]
    norm_num
    ring
  have hshift := (hasSum_nat_add_iff' 1).mpr hfull
  rw [Finset.sum_range_one, hfB0, sub_zero] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  dsimp only [fB]
  rw [coeffB_def, show 2 * (m + 1 + 1) = 2 * (m + 2) by omega,
    show 2 * (m + 2) + 1 = 2 * (m + 2) + 1 by rfl,
    pow_add x (2 * (m + 2)) 1, pow_one,
    show 2 * (m + 1) + 1 = 2 * (m + 2) - 1 by omega]
  have h2pow : (2 : ℝ) ^ (2 * (m + 2) - 1) = (2 : ℝ) ^ (2 * (m + 2)) / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * (m + 2))]
  rw [h2pow]
  have hfac : ((2 * (m + 2)).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hfac]
  ring

private lemma hasSum_seriesA_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    HasSum (fun m : ℕ ↦ coeffA (m + 2) * x ^ (2 * (m + 2) + 1))
      (-(1 / 60) * x ^ 3 -
        (3 * (1 / Real.sin x) - (2 / x) * (x / Real.sin x) ^ 2 -
          x * (Real.cos x / Real.sin x ^ 2))) := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  let fA : ℕ → ℝ := fun k ↦
    3 * (2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
      ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1)) -
    (2 / x) * ((2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
      ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1))) +
    x * ((2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 2) * |(bernoulli (2 * (k + 1)) : ℝ)| /
      ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k))
  have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_mem_Ioo hx).ne'
  have hfull : HasSum fA
      (3 * (1 / Real.sin x) - (2 / x) * (x / Real.sin x) ^ 2 -
        x * (Real.cos x / Real.sin x ^ 2)) := by
    convert (((PaperLib.Real.hasSum_inv_sin_sub_inv hx).mul_left 3).sub
      ((PaperLib.Real.hasSum_div_sin_sq_sub_one hx).mul_left (2 / x))).add
      ((PaperLib.Real.hasSum_inv_sq_sub_cos_div_sin_sq hx).mul_left x) using 1
    field_simp [hx_ne, hsin_ne]
    ring
  have hfA0 : fA 0 = 0 := by
    dsimp only [fA]
    norm_num
    field_simp [hx_ne]
    ring
  have hfA1 : fA 1 = -(1 / 60) * x ^ 3 := by
    dsimp only [fA]
    have hb4 : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    have hf4 : (4 : ℕ).factorial = 24 := by decide
    simp only [Nat.reduceAdd, Nat.reduceMul, hb4, hf4]
    push_cast
    rw [abs_of_neg (by norm_num : (-1 / 30 : ℝ) < 0)]
    field_simp [hx_ne]
    ring
  have hshift := ((hasSum_nat_add_iff' 2).mpr hfull).neg
  rw [Finset.sum_range_succ, Finset.sum_range_one, hfA0, hfA1, zero_add] at hshift
  have hval_eq :
      -(3 * (1 / Real.sin x) - 2 / x * (x / Real.sin x) ^ 2 -
          x * (Real.cos x / Real.sin x ^ 2) - -(1 / 60) * x ^ 3) =
        -(1 / 60) * x ^ 3 -
          (3 * (1 / Real.sin x) - 2 / x * (x / Real.sin x) ^ 2 -
            x * (Real.cos x / Real.sin x ^ 2)) := by ring
  rw [hval_eq] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  dsimp only [fA]
  rw [coeffA_def, show 2 * (m + 2) + 2 = 2 * (m + 3) by omega]
  have hp1 : (2 : ℝ) ^ (2 * (m + 2) + 1) = 2 * (2 : ℝ) ^ (2 * (m + 2)) := by
    rw [pow_succ']
  have hp2 : (2 : ℝ) ^ (2 * (m + 3)) = 4 * (2 : ℝ) ^ (2 * (m + 2)) := by
    rw [show 2 * (m + 3) = 2 * (m + 2) + 2 by omega, pow_add]; ring
  have hx1 : x ^ (2 * (m + 3)) = x * x ^ (2 * (m + 2) + 1) := by
    rw [show 2 * (m + 3) = (2 * (m + 2) + 1) + 1 by omega, pow_succ']
  rw [show m + 2 + 1 = m + 3 by omega, hp1, hp2, hx1]
  have hfac : ((2 * (m + 3)).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hx_ne, hfac]
  rw [pow_succ x (2 * (m + 2))]
  ring

private lemma seriesM_eq_neg_pow_div_seriesB {x : ℝ} (hx : x ≠ 0) :
    seriesM x = (-(1 / 60) * x ^ 3) / seriesB x := by
  rw [seriesM_def, seriesB_def]
  have hterm :
      (fun m : ℕ ↦
        180 * |(bernoulli (2 * (m + 2)) : ℝ)| / ((2 * (m + 2)).factorial : ℝ) *
          (2 * ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (m + 2)) -
            3 * (2 : ℝ) ^ (2 * (m + 2)) + 4) *
          x ^ (2 * (m + 2) - 2)) =
      fun m : ℕ ↦ (60 / x ^ 3) * (coeffB (m + 2) * x ^ (2 * (m + 2) + 1)) := by
    ext m
    rw [coeffB_def, show 2 * (m + 2) + 1 = (2 * (m + 2) - 2) + 3 by omega, pow_add]
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
    have hfac : ((2 * (m + 2)).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hx3, hfac]
    ring
  rw [hterm, tsum_mul_left]
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  by_cases hB : (∑' m : ℕ, coeffB (m + 2) * x ^ (2 * (m + 2) + 1)) = 0
  · simp [hB]
  · field_simp [hx3, hB]

/-- Bernoulli power-series decomposition `quotF2 x = seriesM x - seriesA x / seriesB x` on
`(0, π)`. -/
theorem quotF2_eq_seriesM_sub_div {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    quotF2 x = seriesM x - seriesA x / seriesB x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_mem_Ioo hx).ne'
  have hsub_pos : 0 < x - Real.sin x := sub_pos.mpr (Real.sin_lt hx.1)
  have hB_eq : seriesB x =
      3 * x * (x / Real.sin x) ^ 2 - 6 * x * (x / Real.sin x) + 3 * x := by
    rw [seriesB_def]
    exact (hasSum_seriesB_of_mem_Ioo hx).tsum_eq
  have hA_eq : seriesA x =
      -(1 / 60) * x ^ 3 -
        (3 * (1 / Real.sin x) - (2 / x) * (x / Real.sin x) ^ 2 -
          x * (Real.cos x / Real.sin x ^ 2)) := by
    rw [seriesA_def]
    exact (hasSum_seriesA_of_mem_Ioo hx).tsum_eq
  have hB_fac : seriesB x = 3 * x * (x - Real.sin x) ^ 2 / Real.sin x ^ 2 := by
    rw [hB_eq]
    field_simp [hsin_ne]
    ring
  have hB_ne : seriesB x ≠ 0 := by
    rw [hB_fac]
    have hx_pos : 0 < x := hx.1
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo hx
    positivity
  rw [seriesM_eq_neg_pow_div_seriesB hx_ne, ← sub_div, hA_eq, hB_fac, quotF2_def]
  field_simp [hx_ne, hsin_ne, hsub_pos.ne']
  ring

/-- `seriesM` is strictly increasing on `(0, π / 2)`. -/
theorem strictMonoOn_seriesM : StrictMonoOn seriesM (Set.Ioo 0 (Real.pi / 2)) := by
  let d : ℕ → ℝ := fun m ↦
    180 * |(bernoulli (2 * (m + 2)) : ℝ)| / ((2 * (m + 2)).factorial : ℝ) *
      (2 * ((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (m + 2)) -
        3 * (2 : ℝ) ^ (2 * (m + 2)) + 4)
  have hd_eq : ∀ m : ℕ, d m = 60 * coeffB (m + 2) := fun m ↦ by
    dsimp only [d]
    rw [coeffB_def]
    ring
  have hd_pos : ∀ m : ℕ, 0 < d m := fun m ↦ by
    rw [hd_eq m]
    exact mul_pos (by norm_num) (coeffB_pos (Nat.le_add_left 2 m))
  have hhasSum : ∀ z ∈ Set.Ioo 0 Real.pi,
      HasSum (fun m : ℕ ↦ d m * z ^ (2 * (m + 2) - 2))
        ((60 / z ^ 3) * (3 * z * (z / Real.sin z) ^ 2 - 6 * z * (z / Real.sin z) + 3 * z)) :=
    fun z hz ↦ by
      have hz_ne : z ≠ 0 := hz.1.ne'
      refine ((hasSum_seriesB_of_mem_Ioo hz).mul_left (60 / z ^ 3)).congr_fun fun m ↦ ?_
      rw [hd_eq m, show 2 * (m + 2) + 1 = (2 * (m + 2) - 2) + 3 by omega, pow_add]
      have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz_ne
      field_simp [hz3]
  intro x hx y hy hxy
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hy_pi : y ∈ Set.Ioo 0 Real.pi := ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
  have hsx := hhasSum x hx_pi
  have hsy := hhasSum y hy_pi
  have hle : ∀ m : ℕ, d m * x ^ (2 * (m + 2) - 2) ≤ d m * y ^ (2 * (m + 2) - 2) := fun m ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le _) (hd_pos m).le
  have hlt0 : d 0 * x ^ (2 * (0 + 2) - 2) < d 0 * y ^ (2 * (0 + 2) - 2) :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1.le (by omega)) (hd_pos 0)
  have hsum_lt := hasSum_lt hle hlt0 hsx hsy
  have hsum_x_pos : 0 < ∑' m : ℕ, d m * x ^ (2 * (m + 2) - 2) :=
    hsx.summable.tsum_pos (fun m ↦ mul_nonneg (hd_pos m).le (pow_nonneg hx.1.le _)) 0
      (mul_pos (hd_pos 0) (pow_pos hx.1 _))
  rw [seriesM_def, seriesM_def]
  change -1 / (∑' m : ℕ, d m * x ^ (2 * (m + 2) - 2)) <
    -1 / (∑' m : ℕ, d m * y ^ (2 * (m + 2) - 2))
  have htsum_lt :
      (∑' m : ℕ, d m * x ^ (2 * (m + 2) - 2)) < ∑' m : ℕ, d m * y ^ (2 * (m + 2) - 2) := by
    rwa [hsx.tsum_eq, hsy.tsum_eq]
  rw [neg_div, neg_div]
  exact neg_lt_neg (one_div_lt_one_div_of_lt hsum_x_pos htsum_lt)

/-- The power-series quotient `x ↦ seriesA x / seriesB x` is strictly decreasing on `(0, π / 2)`
by the Biernacki–Krzyż theorem. -/
theorem strictAntiOn_seriesA_div_seriesB :
    StrictAntiOn (fun x ↦ seriesA x / seriesB x) (Set.Ioo 0 (Real.pi / 2)) := by
  let x₀ : ℝ := 3 * Real.pi / 4
  have hx₀ : x₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨by dsimp only [x₀]; positivity [Real.pi_pos], by dsimp only [x₀]; linarith [Real.pi_pos]⟩
  have hx₀_ne : x₀ ≠ 0 := hx₀.1.ne'
  have hsumm_pow : ∀ {c : ℕ → ℝ}, (∀ m : ℕ, 0 ≤ c m) →
      Summable (fun m : ℕ ↦ c m * x₀ ^ (2 * (m + 2) + 1)) →
      ∀ u : ℝ, |u| < (Real.pi / 2) ^ 2 → Summable (fun m : ℕ ↦ c m * u ^ m) := by
    intro c hc_nn hsum u hu
    have hu_lt_x0 : |u| ≤ x₀ ^ 2 := by
      have hsq : (Real.pi / 2) ^ 2 < x₀ ^ 2 := by
        dsimp only [x₀]
        nlinarith [sq_pos_of_pos Real.pi_pos]
      exact (hu.trans hsq).le
    have hdom : Summable (fun m : ℕ ↦ c m * (x₀ ^ 2) ^ m) := by
      refine (hsum.mul_right (x₀ ^ 5)⁻¹).congr fun m ↦ ?_
      rw [show 2 * (m + 2) + 1 = 2 * m + 5 by omega, pow_add, pow_mul, mul_assoc,
        mul_inv_cancel_right₀ (pow_ne_zero 5 hx₀_ne)]
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn m), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu_lt_x0 m) (hc_nn m)
  have hc_anti : StrictAnti (fun m : ℕ ↦ coeffA (m + 2) / coeffB (m + 2)) := by
    have heq : (fun m : ℕ ↦ coeffA (m + 2) / coeffB (m + 2)) = fun m ↦ coeffC (m + 2) :=
      funext fun m ↦ (coeffC_def (m + 2)).symm
    rw [heq]
    exact strictAnti_nat_of_succ_lt fun m ↦ coeffC_strictAnti (Nat.le_add_left 2 m)
  have hbk := PaperLib.Real.strictAntiOn_tsum_shifted_pow_div_of_strictAnti
    (a := fun m ↦ coeffA (m + 2)) (b := fun m ↦ coeffB (m + 2))
    (p := 2) (q := 5) (T := Real.pi / 2) (by omega)
    (hsumm_pow (fun m ↦ (coeffA_pos (Nat.le_add_left 2 m)).le)
      (hasSum_seriesA_of_mem_Ioo hx₀).summable)
    (hsumm_pow (fun m ↦ (coeffB_pos (Nat.le_add_left 2 m)).le)
      (hasSum_seriesB_of_mem_Ioo hx₀).summable)
    (fun m ↦ coeffB_pos (Nat.le_add_left 2 m)) hc_anti
  have hfun : (fun x ↦ seriesA x / seriesB x) =
      fun x ↦ (∑' m : ℕ, coeffA (m + 2) * x ^ (2 * m + 5)) /
        (∑' m : ℕ, coeffB (m + 2) * x ^ (2 * m + 5)) := by
    ext x
    rw [seriesA_def, seriesB_def]
    simp only [show ∀ m : ℕ, 2 * (m + 2) + 1 = 2 * m + 5 by omega]
  rwa [hfun]

/-- `quotF2` is strictly increasing on `(0, π / 2)` via the Bernoulli–Biernacki–Krzyż series
decomposition `quotF2 x = seriesM x - seriesA x / seriesB x`. -/
theorem strictMonoOn_quotF2 : StrictMonoOn quotF2 (Set.Ioo 0 (Real.pi / 2)) := by
  intro x hx y hy hxy
  have hx_pi : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  have hy_pi : y ∈ Set.Ioo 0 Real.pi := ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩
  rw [quotF2_eq_seriesM_sub_div hx_pi, quotF2_eq_seriesM_sub_div hy_pi]
  linarith [strictMonoOn_seriesM hx hy hxy, strictAntiOn_seriesA_div_seriesB hx hy hxy]

/-- Factorization `quotF2 x = (1 / 3) * auxQ x * auxR x * auxT x ^ 2` on `(0, π)`. -/
theorem quotF2_eq_third_mul_auxQ_mul_auxR_mul_auxT_sq {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) :
    quotF2 x = (1 / 3) * auxQ x * auxR x * auxT x ^ 2 := by
  rw [quotF2_def, auxQ_def, auxR_def, auxT_def]
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_mem_Ioo hx).ne'
  have hsub_ne : x - Real.sin x ≠ 0 := (sub_pos.mpr (Real.sin_lt hx.1)).ne'
  field_simp [hx_ne, hsin_ne, hsub_ne]
  ring

/-- Alternative short proof that `quotF2` is strictly increasing on `(0, π / 2)` from the
factorization `(1 / 3) * auxQ x * auxR x * auxT x ^ 2`. -/
theorem strictMonoOn_quotF2_of_aux_factorization :
    StrictMonoOn quotF2 (Set.Ioo 0 (Real.pi / 2)) := by
  have hsub : Set.Ioo 0 (Real.pi / 2) ⊆ Set.Ioo 0 Real.pi :=
    Set.Ioo_subset_Ioo_right (by linarith [Real.pi_pos])
  have hT2_anti : StrictAntiOn (fun x ↦ auxT x ^ 2) (Set.Ioo 0 (Real.pi / 2)) :=
    strictAntiOn_mul_of_pos (fun x hx ↦ auxT_pos (hsub hx)) (strictAntiOn_auxT.mono hsub)
      (fun x hx ↦ auxT_pos (hsub hx)) (strictAntiOn_auxT.mono hsub)
      |>.congr fun x _ ↦ (sq (auxT x)).symm
  have hRT2_anti : StrictAntiOn (fun x ↦ auxR x * auxT x ^ 2) (Set.Ioo 0 (Real.pi / 2)) :=
    strictAntiOn_mul_of_pos (fun x hx ↦ auxR_pos (hsub hx)) strictAntiOn_auxR
      (fun x hx ↦ sq_pos_of_pos (auxT_pos (hsub hx))) hT2_anti
  have hQRT2_mono : StrictMonoOn (fun x ↦ auxQ x * (auxR x * auxT x ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) :=
    strictMonoOn_mul_of_neg_of_pos (fun _ hx ↦ auxQ_neg hx) strictMonoOn_auxQ
      (fun x hx ↦ mul_pos (auxR_pos (hsub hx)) (sq_pos_of_pos (auxT_pos (hsub hx)))) hRT2_anti
  intro x hx y hy hxy
  rw [quotF2_eq_third_mul_auxQ_mul_auxR_mul_auxT_sq (hsub hx),
    quotF2_eq_third_mul_auxQ_mul_auxR_mul_auxT_sq (hsub hy)]
  have hlt := hQRT2_mono hx hy hxy
  dsimp only at hlt
  linarith

/-- On `(0, π / 2)`, `quotF2 x` is strictly below its right-endpoint value `quotF2 (π / 2)`. -/
theorem quotF2_lt_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    quotF2 x < quotF2 (Real.pi / 2) := by
  have hcont : ContinuousWithinAt quotF2 (Set.Ioc 0 (Real.pi / 2)) (Real.pi / 2) := by
    have hfun : quotF2 = fun t ↦ (Real.sin t / t - (2 + Real.cos t) / 3) / (t - Real.sin t) ^ 2 :=
      funext quotF2_def
    rw [hfun]
    refine ContinuousAt.continuousWithinAt ?_
    have hpi2_ne : Real.pi / 2 ≠ 0 := Real.pi_div_two_pos.ne'
    have hden_ne : (Real.pi / 2 - Real.sin (Real.pi / 2)) ^ 2 ≠ 0 := by
      rw [Real.sin_pi_div_two]
      exact pow_ne_zero 2 (by linarith [Real.pi_gt_three])
    exact ((Real.continuous_sin.continuousAt.div continuousAt_id hpi2_ne).sub
      ((continuousAt_const.add Real.continuous_cos.continuousAt).div_const 3)).div
      ((continuousAt_id.sub Real.continuous_sin.continuousAt).pow 2) hden_ne
  exact PaperLib.Real.strictMonoOn_Ioc_of_strictMonoOn_Ioo strictMonoOn_quotF2 hcont
    ⟨hx.1, hx.2.le⟩ ⟨Real.pi_div_two_pos, le_rfl⟩ hx.2

/-- **First Cusa–Huygens double refinement (`Φ₁`, `Φ₂`)**: for every `x ∈ (0, π / 2)`,
`(2 + cos x) / 3 - (2 / 3 - 2 / π) * phi1 x < sin x / x` and
`sin x / x < (2 + cos x) / 3 - (2 / 3 - 2 / π) * phi2 x`. -/
theorem sin_div_bounds_phi {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi1 x < Real.sin x / x ∧
      Real.sin x / x < (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi2 x := by
  have hsub_pos : 0 < x - Real.sin x := sub_pos.mpr (Real.sin_lt hx.1)
  constructor
  · have hleft := quotF1_gt_pi_div_two hx
    rw [quotF1_pi_div_two, quotF1_def, lt_div_iff₀ hsub_pos, div_eq_mul_inv] at hleft
    rw [phi1_def]
    linarith
  · have hright := quotF2_lt_pi_div_two hx
    rw [quotF2_pi_div_two, quotF2_def, div_lt_iff₀ (sq_pos_of_pos hsub_pos)] at hright
    rw [phi2_def]
    linarith

/-- Template-form restatement of `sin_div_bounds_phi` on `(0, π / 2)`. -/
theorem cusaHuygensBound_phi_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    cusaHuygensBound phi1 x < Real.sin x / x ∧ Real.sin x / x < cusaHuygensBound phi2 x := by
  rw [cusaHuygensBound_def, cusaHuygensBound_def]
  exact sin_div_bounds_phi hx

/-! ### Second Refinement Family (`quotG1`, `quotG2`, `psi1`, `psi2`) -/

/-- Auxiliary quotient `g(x) = (sin x / x - (2 + cos x) / 3) / (sin x - x * cos x)` for the left
inequality of the second Cusa–Huygens refinement family. -/
noncomputable def quotG1 (x : ℝ) : ℝ :=
  (Real.sin x / x - (2 + Real.cos x) / 3) / (Real.sin x - x * Real.cos x)

/-- Definitional unfolding of `quotG1`. -/
theorem quotG1_def (x : ℝ) :
    quotG1 x = (Real.sin x / x - (2 + Real.cos x) / 3) / (Real.sin x - x * Real.cos x) :=
  rfl

/-- Right-endpoint evaluation of `quotG1` at `π / 2`. -/
@[simp, grind =]
theorem quotG1_pi_div_two : quotG1 (Real.pi / 2) = 2 / Real.pi - 2 / 3 := by
  rw [quotG1_def, Real.sin_pi_div_two, Real.cos_pi_div_two, one_div_div, add_zero, mul_zero,
    sub_zero, div_one]

/-- Cleared-denominator representation of `quotG1` away from `0`. -/
theorem quotG1_eq_div {x : ℝ} (hx : x ≠ 0) :
    quotG1 x =
      (3 * Real.sin x - x * Real.cos x - 2 * x) /
        (3 * x * Real.sin x - 3 * x ^ 2 * Real.cos x) := by
  rw [quotG1_def]
  have hnum : Real.sin x / x - (2 + Real.cos x) / 3 =
      (3 * Real.sin x - x * Real.cos x - 2 * x) / (3 * x) := by
    field_simp [hx]
    ring
  rw [hnum, div_div]
  congr 1
  ring

/-- Auxiliary quotient `G(x) = (sin x / x - (2 + cos x) / 3) / (sin x - x * cos x) ^ 2` for the
right inequality of the second Cusa–Huygens refinement family. -/
noncomputable def quotG2 (x : ℝ) : ℝ :=
  (Real.sin x / x - (2 + Real.cos x) / 3) / (Real.sin x - x * Real.cos x) ^ 2

/-- Definitional unfolding of `quotG2`. -/
theorem quotG2_def (x : ℝ) :
    quotG2 x = (Real.sin x / x - (2 + Real.cos x) / 3) / (Real.sin x - x * Real.cos x) ^ 2 :=
  rfl

/-- Right-endpoint evaluation of `quotG2` at `π / 2`. -/
@[simp, grind =]
theorem quotG2_pi_div_two : quotG2 (Real.pi / 2) = 2 / Real.pi - 2 / 3 := by
  rw [quotG2_def, Real.sin_pi_div_two, Real.cos_pi_div_two, one_div_div, add_zero, mul_zero,
    sub_zero, one_pow, div_one]

private noncomputable def quotG1Den : ℕ → ℝ → ℝ
  | 0 => fun x ↦ 3 * x * Real.sin x - 3 * x ^ 2 * Real.cos x
  | 1 => fun x ↦ 3 * Real.sin x - 3 * x * Real.cos x + 3 * x ^ 2 * Real.sin x
  | _ => fun x ↦ 9 * x * Real.sin x + 3 * x ^ 2 * Real.cos x

private lemma hasDerivAt_quotG1Den_zero (x : ℝ) :
    HasDerivAt (quotG1Den 0) (quotG1Den 1 x) x := by
  have hp1 : HasDerivAt (fun t : ℝ ↦ 3 * t * Real.sin t)
      (3 * Real.sin x + 3 * x * Real.cos x) x := by
    have heq : (fun t : ℝ ↦ 3 * t * Real.sin t) = fun t : ℝ ↦ 3 * (t * Real.sin t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).const_mul 3).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 * Real.cos t)
      (6 * x * Real.cos x - 3 * x ^ 2 * Real.sin x) x := by
    have heq : (fun t : ℝ ↦ 3 * t ^ 2 * Real.cos t) = fun t : ℝ ↦ 3 * (t ^ 2 * Real.cos t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact ((((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_cos x)).const_mul 3)).congr_deriv
      (by push_cast; ring)
  exact (hp1.sub hp2).congr_deriv (by simp only [quotG1Den]; ring)

private lemma hasDerivAt_quotG1Den_one (x : ℝ) :
    HasDerivAt (quotG1Den 1) (quotG1Den 2 x) x := by
  have hp1 : HasDerivAt (fun t : ℝ ↦ 3 * t * Real.cos t)
      (3 * Real.cos x - 3 * x * Real.sin x) x := by
    have heq : (fun t : ℝ ↦ 3 * t * Real.cos t) = fun t : ℝ ↦ 3 * (t * Real.cos t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).const_mul 3).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 * Real.sin t)
      (6 * x * Real.sin x + 3 * x ^ 2 * Real.cos x) x := by
    have heq : (fun t : ℝ ↦ 3 * t ^ 2 * Real.sin t) = fun t : ℝ ↦ 3 * (t ^ 2 * Real.sin t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_sin x)).const_mul 3).congr_deriv
      (by push_cast; ring)
  exact ((((Real.hasDerivAt_sin x).const_mul 3).sub hp1).add hp2).congr_deriv
    (by simp only [quotG1Den]; ring)

private lemma hasDerivAt_quotG1Den_two (x : ℝ) :
    HasDerivAt (quotG1Den 2)
      (9 * Real.sin x + 15 * x * Real.cos x - 3 * x ^ 2 * Real.sin x) x := by
  have hp1 : HasDerivAt (fun t : ℝ ↦ 9 * t * Real.sin t)
      (9 * Real.sin x + 9 * x * Real.cos x) x := by
    have heq : (fun t : ℝ ↦ 9 * t * Real.sin t) = fun t : ℝ ↦ 9 * (t * Real.sin t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).const_mul 9).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 * Real.cos t)
      (6 * x * Real.cos x - 3 * x ^ 2 * Real.sin x) x := by
    have heq : (fun t : ℝ ↦ 3 * t ^ 2 * Real.cos t) = fun t : ℝ ↦ 3 * (t ^ 2 * Real.cos t) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq]
    exact (((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_cos x)).const_mul 3).congr_deriv
      (by push_cast; ring)
  exact (hp1.add hp2).congr_deriv (by ring)

/-- `quotG1` is strictly decreasing on `(0, π / 2)` via a three-step monotone l'Hôpital chain. -/
theorem strictAntiOn_quotG1 : StrictAntiOn quotG1 (Set.Ioo 0 (Real.pi / 2)) := by
  let v : ℝ → ℝ := fun x ↦ 5 * (x / Real.tan x) - x ^ 2 + 3
  have hv_pos : ∀ x ∈ Set.Ioo 0 (Real.pi / 2), 0 < v x := fun x hx ↦ by
    dsimp only [v]
    have htan : 0 < x / Real.tan x := div_tan_pos_Ioo hx
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hx_lt : x < 3.15 / 2 := by linarith [hx.2]
    nlinarith [hx.1]
  have hv_anti : StrictAntiOn v (Set.Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    dsimp only [v]
    have hu_lt : y / Real.tan y < x / Real.tan x := strictAntiOn_div_tan_Ioo hx hy hxy
    have hsq_lt : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx.1.le two_ne_zero
    linarith
  have hchain : StrictAntiOn (fun x ↦ lhopitalNum 0 x / quotG1Den 0 x)
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine PaperLib.Real.strictAntiOn_div_of_deriv_div_chain (n := 3) (by omega)
      lhopitalNum_continuousOn
      (fun j hj ↦ by
        rcases j with _ | _ | _ | j
        · simp only [quotG1Den]; fun_prop
        · simp only [zero_add, quotG1Den]; fun_prop
        · simp only [zero_add, Nat.reduceAdd, quotG1Den]; fun_prop
        · omega)
      lhopitalNum_differentiableOn
      (fun j hj x _ ↦ by
        rcases j with _ | _ | _ | j
        · exact (hasDerivAt_quotG1Den_zero x).differentiableAt.differentiableWithinAt
        · exact (hasDerivAt_quotG1Den_one x).differentiableAt.differentiableWithinAt
        · exact (hasDerivAt_quotG1Den_two x).differentiableAt.differentiableWithinAt
        · omega)
      (fun j hj x hx ↦ by
        have hsin : 0 < Real.sin x :=
          Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
        have hcos : 0 < Real.cos x :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
        rcases j with _ | _ | _ | j
        · rw [(hasDerivAt_quotG1Den_zero x).deriv]
          simp only [quotG1Den]
          have hpsi : 0 < Real.sin x - x * Real.cos x := by
            have hp := psi1_pos hx
            rwa [psi1_def] at hp
          nlinarith [sq_pos_of_pos hx.1]
        · rw [(hasDerivAt_quotG1Den_one x).deriv]
          simp only [quotG1Den]
          positivity [hx.1]
        · rw [(hasDerivAt_quotG1Den_two x).deriv]
          have hfac : 9 * Real.sin x + 15 * x * Real.cos x - 3 * x ^ 2 * Real.sin x =
              3 * Real.sin x * v x := by
            dsimp only [v]
            rw [Real.tan_eq_sin_div_cos]
            field_simp [hsin.ne', hcos.ne']
            ring
          rw [hfac]
          exact (mul_pos (by positivity) (hv_pos x hx)).ne'
        · omega)
      lhopitalNum_zero
      (fun j hj ↦ by rcases j with _ | _ | _ | j <;> simp [quotG1Den])
      (fun j hj x _ ↦ by
        rcases j with _ | _ | j
        · rw [(hasDerivAt_lhopitalNum_zero x).deriv, (hasDerivAt_quotG1Den_zero x).deriv]
        · rw [(hasDerivAt_lhopitalNum_one x).deriv, (hasDerivAt_quotG1Den_one x).deriv]
        · omega)
      ?_
    intro x hx y hy hxy
    dsimp only
    have hleaf : ∀ z ∈ Set.Ioo 0 (Real.pi / 2),
        deriv (lhopitalNum 2) z / deriv (quotG1Den 2) z = -(1 / 3) * (z / v z) := fun z hz ↦ by
      rw [(hasDerivAt_lhopitalNum_two z).deriv, (hasDerivAt_quotG1Den_two z).deriv]
      have hsin : 0 < Real.sin z :=
        Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2, Real.pi_pos])
      have hcos : 0 < Real.cos z :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
      have hfac : 9 * Real.sin z + 15 * z * Real.cos z - 3 * z ^ 2 * Real.sin z =
          3 * Real.sin z * v z := by
        dsimp only [v]
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hsin.ne', hcos.ne']
        ring
      rw [hfac]
      have hvz : v z ≠ 0 := (hv_pos z hz).ne'
      field_simp [hsin.ne', hvz]
    rw [hleaf x hx, hleaf y hy]
    have hvx : 0 < v x := hv_pos x hx
    have hvy : 0 < v y := hv_pos y hy
    have hv_lt : v y < v x := hv_anti hx hy hxy
    have hfrac : x / v x < y / v y := by
      rw [div_lt_div_iff₀ hvx hvy]
      nlinarith [hx.1, hy.1]
    linarith
  intro x hx y hy hxy
  rw [quotG1_eq_div hx.1.ne', quotG1_eq_div hy.1.ne']
  exact hchain hx hy hxy

/-- On `(0, π / 2)`, `quotG1 x` strictly exceeds its right-endpoint value `quotG1 (π / 2)`. -/
theorem quotG1_gt_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    quotG1 (Real.pi / 2) < quotG1 x := by
  have hcont : ContinuousWithinAt quotG1 (Set.Ioc 0 (Real.pi / 2)) (Real.pi / 2) := by
    have hfun : quotG1 = fun t ↦
        (Real.sin t / t - (2 + Real.cos t) / 3) / (Real.sin t - t * Real.cos t) :=
      funext quotG1_def
    rw [hfun]
    refine ContinuousAt.continuousWithinAt ?_
    have hpi2_ne : Real.pi / 2 ≠ 0 := Real.pi_div_two_pos.ne'
    have hden_ne : Real.sin (Real.pi / 2) - Real.pi / 2 * Real.cos (Real.pi / 2) ≠ 0 := by
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
      norm_num
    exact ((Real.continuous_sin.continuousAt.div continuousAt_id hpi2_ne).sub
      ((continuousAt_const.add Real.continuous_cos.continuousAt).div_const 3)).div
      (Real.continuous_sin.continuousAt.sub
        (continuousAt_id.mul Real.continuous_cos.continuousAt)) hden_ne
  exact PaperLib.Real.strictAntiOn_Ioc_of_strictAntiOn_Ioo strictAntiOn_quotG1 hcont
    ⟨hx.1, hx.2.le⟩ ⟨Real.pi_div_two_pos, le_rfl⟩ hx.2

/-- Factorization `quotG2 x = (1 / 3) * auxP x ^ 2 * auxQ x * auxR x` on `(0, π / 2)`. -/
theorem quotG2_eq_third_mul_auxP_sq_mul_auxQ_mul_auxR {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    quotG2 x = (1 / 3) * auxP x ^ 2 * auxQ x * auxR x := by
  rw [quotG2_def, auxP_def, auxQ_def, auxR_def]
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hsin_ne : Real.sin x ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])).ne'
  have hpsi_ne : Real.sin x - x * Real.cos x ≠ 0 := by
    have hp := psi1_pos hx
    rw [psi1_def] at hp
    exact hp.ne'
  field_simp [hx_ne, hsin_ne, hpsi_ne]
  ring

/-- `quotG2` is strictly increasing on `(0, π / 2)` from the factorization
`(1 / 3) * auxP x ^ 2 * auxQ x * auxR x`. -/
theorem strictMonoOn_quotG2 : StrictMonoOn quotG2 (Set.Ioo 0 (Real.pi / 2)) := by
  have hsub : Set.Ioo 0 (Real.pi / 2) ⊆ Set.Ioo 0 Real.pi :=
    Set.Ioo_subset_Ioo_right (by linarith [Real.pi_pos])
  have hP2_anti : StrictAntiOn (fun x ↦ auxP x ^ 2) (Set.Ioo 0 (Real.pi / 2)) :=
    strictAntiOn_mul_of_pos (fun _ hx ↦ auxP_pos hx) strictAntiOn_auxP
      (fun _ hx ↦ auxP_pos hx) strictAntiOn_auxP
      |>.congr fun x _ ↦ (sq (auxP x)).symm
  have hP2R_anti : StrictAntiOn (fun x ↦ auxP x ^ 2 * auxR x) (Set.Ioo 0 (Real.pi / 2)) :=
    strictAntiOn_mul_of_pos (fun _ hx ↦ sq_pos_of_pos (auxP_pos hx)) hP2_anti
      (fun x hx ↦ auxR_pos (hsub hx)) strictAntiOn_auxR
  have hQP2R_mono : StrictMonoOn (fun x ↦ auxQ x * (auxP x ^ 2 * auxR x))
      (Set.Ioo 0 (Real.pi / 2)) :=
    strictMonoOn_mul_of_neg_of_pos (fun _ hx ↦ auxQ_neg hx) strictMonoOn_auxQ
      (fun x hx ↦ mul_pos (sq_pos_of_pos (auxP_pos hx)) (auxR_pos (hsub hx))) hP2R_anti
  intro x hx y hy hxy
  rw [quotG2_eq_third_mul_auxP_sq_mul_auxQ_mul_auxR hx,
    quotG2_eq_third_mul_auxP_sq_mul_auxQ_mul_auxR hy]
  have hlt := hQP2R_mono hx hy hxy
  dsimp only at hlt
  linarith

/-- On `(0, π / 2)`, `quotG2 x` is strictly below its right-endpoint value `quotG2 (π / 2)`. -/
theorem quotG2_lt_pi_div_two {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    quotG2 x < quotG2 (Real.pi / 2) := by
  have hcont : ContinuousWithinAt quotG2 (Set.Ioc 0 (Real.pi / 2)) (Real.pi / 2) := by
    have hfun : quotG2 = fun t ↦
        (Real.sin t / t - (2 + Real.cos t) / 3) / (Real.sin t - t * Real.cos t) ^ 2 :=
      funext quotG2_def
    rw [hfun]
    refine ContinuousAt.continuousWithinAt ?_
    have hpi2_ne : Real.pi / 2 ≠ 0 := Real.pi_div_two_pos.ne'
    have hden_ne : (Real.sin (Real.pi / 2) - Real.pi / 2 * Real.cos (Real.pi / 2)) ^ 2 ≠ 0 := by
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
      norm_num
    exact ((Real.continuous_sin.continuousAt.div continuousAt_id hpi2_ne).sub
      ((continuousAt_const.add Real.continuous_cos.continuousAt).div_const 3)).div
      ((Real.continuous_sin.continuousAt.sub
        (continuousAt_id.mul Real.continuous_cos.continuousAt)).pow 2) hden_ne
  exact PaperLib.Real.strictMonoOn_Ioc_of_strictMonoOn_Ioo strictMonoOn_quotG2 hcont
    ⟨hx.1, hx.2.le⟩ ⟨Real.pi_div_two_pos, le_rfl⟩ hx.2

/-- **Second Cusa–Huygens double refinement (`Ψ₁`, `Ψ₂`)**: for every `x ∈ (0, π / 2)`,
`(2 + cos x) / 3 - (2 / 3 - 2 / π) * psi1 x < sin x / x` and
`sin x / x < (2 + cos x) / 3 - (2 / 3 - 2 / π) * psi2 x`. -/
theorem sin_div_bounds_psi {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi1 x < Real.sin x / x ∧
      Real.sin x / x < (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi2 x := by
  have hpsi_pos : 0 < Real.sin x - x * Real.cos x := by
    have hp := psi1_pos hx
    rwa [psi1_def] at hp
  constructor
  · have hleft := quotG1_gt_pi_div_two hx
    rw [quotG1_pi_div_two, quotG1_def, lt_div_iff₀ hpsi_pos] at hleft
    rw [psi1_def]
    linarith
  · have hright := quotG2_lt_pi_div_two hx
    rw [quotG2_pi_div_two, quotG2_def, div_lt_iff₀ (sq_pos_of_pos hpsi_pos)] at hright
    rw [psi2_def]
    linarith

/-- Template-form restatement of `sin_div_bounds_psi` on `(0, π / 2)`. -/
theorem cusaHuygensBound_psi_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    cusaHuygensBound psi1 x < Real.sin x / x ∧ Real.sin x / x < cusaHuygensBound psi2 x := by
  rw [cusaHuygensBound_def, cusaHuygensBound_def]
  exact sin_div_bounds_psi hx

/-! ### Comparison and Hierarchy of the Obtained Bounds -/

/-- On `(0, π / 2)`, `phi1 x < psi1 x` is algebraically equivalent to Kober's cosine–sinc
inequality `2 / π + (1 - 2 / π) * cos x < sin x / x`. -/
theorem phi1_lt_psi1_iff {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    phi1 x < psi1 x ↔ 2 / Real.pi + (1 - 2 / Real.pi) * Real.cos x < Real.sin x / x := by
  rw [phi1_def, psi1_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
  have hx_pos : 0 < x := hx.1
  rw [inv_mul_lt_iff₀ hden_pos]
  constructor <;> intro h
  · have hmul : 2 * x + (Real.pi - 2) * x * Real.cos x < Real.pi * Real.sin x := by linarith
    have hdiv := (div_lt_div_iff_of_pos_right (mul_pos hpi_pos hx_pos)).mpr hmul
    convert hdiv using 1 <;> field_simp [hpi_pos.ne', hx_pos.ne']
  · have hdiv : (2 * x + (Real.pi - 2) * x * Real.cos x) / (Real.pi * x) <
        (Real.pi * Real.sin x) / (Real.pi * x) := by
      convert h using 1 <;> field_simp [hpi_pos.ne', hx_pos.ne']
    have hmul := (div_lt_div_iff_of_pos_right (mul_pos hpi_pos hx_pos)).mp hdiv
    linarith

/-- Strict pointwise inequality `phi1 x < psi1 x` on `(0, π / 2)`. -/
theorem phi1_lt_psi1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : phi1 x < psi1 x :=
  (phi1_lt_psi1_iff hx).mpr (PaperLib.Real.two_div_pi_add_cos_lt_sin_div hx)

/-- Strict pointwise inequality `phi2 x < psi2 x` on `(0, π / 2)`. -/
theorem phi2_lt_psi2 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : phi2 x < psi2 x := by
  rw [phi2_eq_sq, psi2_eq_sq]
  exact pow_lt_pow_left₀ (phi1_lt_psi1 hx) (phi1_pos hx).le two_ne_zero

/-- The lower bound `cusaHuygensBound phi1` strictly dominates `cusaHuygensBound psi1` on
`(0, π / 2)`. -/
theorem cusaHuygensBound_psi1_lt_phi1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    cusaHuygensBound psi1 x < cusaHuygensBound phi1 x := by
  rw [cusaHuygensBound_def, cusaHuygensBound_def]
  linarith [mul_lt_mul_of_pos_left (phi1_lt_psi1 hx) two_div_three_sub_two_div_pi_pos]

/-- The upper bound `cusaHuygensBound psi2` strictly improves upon `cusaHuygensBound phi2` on
`(0, π / 2)`. -/
theorem cusaHuygensBound_psi2_lt_phi2 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    cusaHuygensBound psi2 x < cusaHuygensBound phi2 x := by
  rw [cusaHuygensBound_def, cusaHuygensBound_def]
  linarith [mul_lt_mul_of_pos_left (phi2_lt_psi2 hx) two_div_three_sub_two_div_pi_pos]

/-- Full five-step strict ordering hierarchy on `(0, π / 2)` from `cusaHuygensBound psi1 x` up to
the classical Cusa–Huygens upper bound `(2 + cos x) / 3`. -/
theorem cusaHuygensBound_full_hierarchy {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    cusaHuygensBound psi1 x < cusaHuygensBound phi1 x ∧
      cusaHuygensBound phi1 x < Real.sin x / x ∧
      Real.sin x / x < cusaHuygensBound psi2 x ∧
      cusaHuygensBound psi2 x < cusaHuygensBound phi2 x ∧
      cusaHuygensBound phi2 x < (2 + Real.cos x) / 3 :=
  ⟨cusaHuygensBound_psi1_lt_phi1 hx,
    (cusaHuygensBound_phi_bounds hx).1,
    (cusaHuygensBound_psi_bounds hx).2,
    cusaHuygensBound_psi2_lt_phi2 hx,
    cusaHuygensBound_lt_two_add_cos_div_three (phi2_pos hx)⟩

/-- **Sharpest combined Cusa–Huygens double inequality**: on `(0, π / 2)`,
`(2 + cos x) / 3 - (2 / 3 - 2 / π) * phi1 x < sin x / x` and
`sin x / x < (2 + cos x) / 3 - (2 / 3 - 2 / π) * psi2 x`. -/
theorem sin_div_best_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * phi1 x < Real.sin x / x ∧
      Real.sin x / x < (2 + Real.cos x) / 3 - (2 / 3 - 2 / Real.pi) * psi2 x :=
  ⟨(sin_div_bounds_phi hx).1, (sin_div_bounds_psi hx).2⟩

end Papers.arxiv_2009_01688
