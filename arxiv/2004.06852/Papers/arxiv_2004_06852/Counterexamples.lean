module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaroni Robles, José Sanabria, Rainier
   Sánchez, "On a Generalization of Strongly $\eta$-Convex Functions via Fractal Sets",
   arXiv:2004.06852v1, https://arxiv.org/abs/2004.06852, DOI:
   https://doi.org/10.1142/S0218348X21502030. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_06852.Fejer

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2004_06852.SubdivisionOps

/-!
# Intended-Domain Witness and Counterexamples

Joint intended-domain satisfiability witness and exact counterexamples for Section 2 of Zaroni
Robles, José E. Sanabria, and Rainier V. Sánchez C., *On a Generalization of Strongly
$\eta$-Convex Functions via Fractal Sets* (`arXiv:2004.06852v1`).

## Main declarations

- `Papers.arxiv_2004_06852.intendedDomain_joint_witness`: joint satisfiability of the full
  hypotheses of the generalized strongly $\eta$-convex Hermite–Hadamard and Fejér inequalities on
  a concrete non-degenerate example ($\alpha = 1/2$, $[a, b] = [0, 2]$, $c = 1$,
  $f(x) = 2^\alpha (2x)^{2\alpha}$, $\eta(u, v) = 2^\alpha u + v$, non-constant symmetric weight
  $w$).
- `Papers.arxiv_2004_06852.counterexample_teoHH_left_bound`: counterexample disproving the
  leftmost inequality of printed Theorem 2.5 at $\alpha = 1/20$, $c = 1$, $[a, b] = [0, 1]$.
- `Papers.arxiv_2004_06852.counterexample_teoF_nonintegrable_eta`: counterexample at
  $\alpha = 1/2$, $[a, b] = [0, 1]$, $c = 1$ showing the necessity of local fractional integrability
  of `x ↦ η (f (a + b - x)) (f x) * w x` in Theorem 2.8.

## Source correspondence

- `main.tex` (`arXiv:2004.06852v1`):
  - Section 2, Theorem 2.5 (lines 279–289): `counterexample_teoHH_left_bound`,
    `intendedDomain_joint_witness`
  - Section 2, Theorem 2.8 (lines 375–389):
    `counterexample_teoF_nonintegrable_eta`, `intendedDomain_joint_witness`

## Formalization notes

Printed Theorem 2.5 uses Yang's Beta-integral ratio
$A = \frac{\Gamma(1 + 2\alpha)}{\Gamma(1 + 3\alpha)}$ in the lower bound, which fails on the
intended domain (witnessed by `counterexample_teoHH_left_bound` at $\alpha = 1/20$). Printed
Theorem 2.8 omits the hypothesis that `x ↦ η (f (a + b - x)) (f x) * w x` is locally fractionally
integrable on `[a, b]` (witnessed by `counterexample_teoF_nonintegrable_eta` at $\alpha = 1/2$,
$c = 1$). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2004_06852

/-! ### Intended-domain joint satisfiability witness -/

/-- Joint intended-domain witness verifying non-vacuity and simultaneous satisfiability of the
generalized strongly $\eta$-convex Hermite–Hadamard and Fejér-type hypotheses on a genuine
non-degenerate example: `α = 1 / 2`, `[a, b] = [0, 2]`, `c = 1`, `f(x) = 2^α (2x)^{2α}`
(non-constant, non-symmetric strictly convex), `η(u, v) = 2^α u + v`,
`w(x) = 1^α + (x(2 - x))^α` (non-constant symmetric weight). -/
theorem intendedDomain_joint_witness :
    (let α : ℝ := 1 / 2
    let a : ℝ := 0
    let b : ℝ := 2
    let c : ℝ := 1
    let f : ℝ → FractalReal α :=
      fun x ↦ FractalReal.ofReal α (2 * (2 * x) ^ 2)
    let η : FractalReal α → FractalReal α → FractalReal α :=
      fun u v ↦ FractalReal.ofReal α 2 * u + v
    let Mη : FractalReal α := FractalReal.ofReal α 96
    let w : ℝ → FractalReal α := fun x ↦ 1 + FractalReal.ofReal α (x * (2 - x))
    (-1 < α ∧ a < b ∧ IsGenStronglyEtaConvex f η c (Icc a b) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) ∧
      (∀ x ∈ Icc a b, w x ∈ RalphaNonneg α) ∧
      IsSymmetricAboutMid w a b ∧
      IsLocalFracIntegrableOn α w a b ∧
      IsLocalFracIntegrable α (fun x ↦ η (f (a + b - x)) (f x) * w x) a b) ∧
      (localFracIntegral α f 0 2 =
        (Real.Gamma (3 / 2))⁻¹ • FractalReal.ofReal α (64 / 3))) := by
  dsimp only
  have hα : (-1 : ℝ) < 1 / 2 := by norm_num
  have hab : (0 : ℝ) < 2 := by norm_num
  have hf : IsGenStronglyEtaConvex (fun x ↦ FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2))
      (fun u v ↦ FractalReal.ofReal (1 / 2) 2 * u + v) 1 (Icc 0 2) := by
    refine ⟨by norm_num, fun x _ y _ t ht ↦ ?_⟩
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith [sq_nonneg (x - y), mul_nonneg ht0 (sub_nonneg.mpr ht1),
      mul_nonneg ht0 hx2, mul_nonneg ht0 hy2]
  have hMη : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2,
      FractalReal.ofReal (1 / 2) 2 * FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2) +
        FractalReal.ofReal (1 / 2) (2 * (2 * y) ^ 2) ≤ FractalReal.ofReal (1 / 2) 96 := by
    intro x hx y hy
    simp only [FractalReal.le_iff_val_le, FractalReal.val_add, FractalReal.val_mul,
      FractalReal.val_ofReal]
    have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hy2 : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
    linarith
  have hw_nn : ∀ x ∈ Icc (0 : ℝ) 2, (1 + FractalReal.ofReal (1 / 2) (x * (2 - x))) ∈
      RalphaNonneg (1 / 2) := by
    intro x hx
    change (0 : ℝ) ≤ 1 + x * (2 - x)
    nlinarith [hx.1, hx.2]
  have hw_symm :
      IsSymmetricAboutMid (fun x ↦ 1 + FractalReal.ofReal (1 / 2) (x * (2 - x))) 0 2 := by
    intro x _
    ext
    simp only [FractalReal.val_add, FractalReal.val_one, FractalReal.val_ofReal]
    ring
  have hw_cont : Continuous (fun x : ℝ ↦ (1 : FractalReal (1 / 2)) +
      FractalReal.ofReal (1 / 2) (x * (2 - x))) :=
    continuous_const.add ((FractalReal.continuous_ofReal _).comp
      (continuous_id.mul (continuous_const.sub continuous_id)))
  have hw_int : IsLocalFracIntegrableOn (1 / 2)
      (fun x ↦ 1 + FractalReal.ofReal (1 / 2) (x * (2 - x))) 0 2 := by
    intro x hx
    refine ⟨_, hasLocalFracIntegral_of_bdd_continuousOn_Ioo hα hx.1
      ⟨2, fun z hz ↦ ?_⟩ hw_cont.continuousOn⟩
    simp only [FractalReal.val_add, FractalReal.val_one, FractalReal.val_ofReal, abs_le]
    have hz2 : z ≤ 2 := hz.2.trans hx.2
    have h0z : 0 ≤ z := hz.1
    constructor <;> nlinarith [sq_nonneg (z - 1)]
  have hηw_cont : Continuous (fun x : ℝ ↦
      (FractalReal.ofReal (1 / 2) 2 * FractalReal.ofReal (1 / 2) (2 * (2 * (0 + 2 - x)) ^ 2) +
        FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2)) *
      (1 + FractalReal.ofReal (1 / 2) (x * (2 - x)))) := by
    refine (((continuous_const.mul ((FractalReal.continuous_ofReal _).comp ?_)).add
      ((FractalReal.continuous_ofReal _).comp ?_))).mul hw_cont
    · fun_prop
    · fun_prop
  have hηw_int : IsLocalFracIntegrable (1 / 2) (fun x ↦
      (FractalReal.ofReal (1 / 2) 2 * FractalReal.ofReal (1 / 2) (2 * (2 * (0 + 2 - x)) ^ 2) +
        FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2)) *
      (1 + FractalReal.ofReal (1 / 2) (x * (2 - x)))) 0 2 :=
    ⟨_, hasLocalFracIntegral_of_bdd_continuousOn_Ioo hα hab.le
      ⟨200, fun x hx ↦ by
        simp only [FractalReal.val_mul, FractalReal.val_add, FractalReal.val_one,
          FractalReal.val_ofReal]
        have h1 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
        have h2 : (2 - x) ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
        have h3 : 0 ≤ x * (2 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
        have h4 : x * (2 - x) ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
        rw [abs_of_nonneg (by positivity)]
        nlinarith⟩
      hηw_cont.continuousOn⟩
  have hI_val :
      localFracIntegral (1 / 2) (fun x ↦ FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2)) 0 2 =
        (Real.Gamma (3 / 2))⁻¹ • FractalReal.ofReal (1 / 2) (64 / 3) := by
    have hbdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 2,
        |(FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2)).val| ≤ M :=
      ⟨32, fun x hx ↦ by
        rw [FractalReal.val_ofReal, abs_of_nonneg (by positivity)]
        nlinarith [hx.1, hx.2]⟩
    have hcont :
        ContinuousOn (fun x ↦ FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2)) (Ioo 0 2) :=
      ((FractalReal.continuous_ofReal _).comp (by fun_prop)).continuousOn
    rw [localFracIntegral_eq_intervalIntegral hα hab.le hbdd hcont]
    have h13 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [h13]
    have hint_eq :
        ∫ x in (0 : ℝ)..2, (FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2)).val = 64 / 3 := by
      have hfn : (fun x : ℝ ↦ (FractalReal.ofReal (1 / 2) (2 * (2 * x) ^ 2)).val) =
          fun x ↦ 8 * x ^ 2 := by funext x; simp; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    rw [hint_eq]
  exact ⟨⟨hα, hab, hf, hMη, hw_nn, hw_symm, hw_int, hηw_int⟩, hI_val⟩

/-! ### Counterexamples for Section 2 statements -/

/-- Counterexample showing that the leftmost inequality of the printed generalized strongly
$\eta$-convex Hermite–Hadamard statement, which uses
$A = \frac{\Gamma(1 + 2\alpha)}{\Gamma(1 + 3\alpha)}$ inside the second term, fails on the
genuine intended domain: at `α = 1 / 20`, `[a, b] = [0, 1]`, `c = 1`, `f(x) = (x - 1/2)^{2α}`,
`η(u, v) = u - v`, `M_η = (1/4)^α`, all hypotheses hold, yet
$f(1/2) - (M_\eta / 2)^\alpha > \frac{\Gamma(1+\alpha)}{(b-a)^\alpha}
\left[{}_a I_b^{(\alpha)} f - \frac{c^\alpha}{4^\alpha}(b-a)^{3\alpha} A\right]$. -/
theorem counterexample_teoHH_left_bound :
    (let α : ℝ := 1 / 20
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1
    let f : ℝ → FractalReal α := fun x ↦ FractalReal.ofReal α ((x - 1 / 2) ^ 2)
    let η : FractalReal α → FractalReal α → FractalReal α := fun u v ↦ u - v
    let Mη : FractalReal α := FractalReal.ofReal α (1 / 4)
    let A : ℝ := Real.Gamma (1 + 2 * α) / Real.Gamma (1 + 3 * α)
    (0 < α ∧ α ≤ 1) ∧ a < b ∧ IsGenStronglyEtaConvex f η c (Icc a b) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ Mη) ∧
      (Real.Gamma (1 + α) • (localFracIntegral α f a b -
        FractalReal.ofReal α c / FractalReal.ofReal α 4 *
          FractalReal.ofReal α ((b - a) ^ 3) * FractalReal.ofReal α A)) /
        FractalReal.ofReal α (b - a) <
      f ((a + b) / 2) - Mη / FractalReal.ofReal α 2) := by
  dsimp only
  have hα0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hα : (-1 : ℝ) < 1 / 20 := by norm_num
  have hf : IsGenStronglyEtaConvex (fun x ↦ FractalReal.ofReal (1 / 20) ((x - 1 / 2) ^ 2))
      (fun u v ↦ u - v) 1 (Icc 0 1) := by
    refine ⟨zero_le_one, fun x _ y _ t ht ↦ ?_⟩
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal]
    linarith [show (t * x + (1 - t) * y - 1 / 2) ^ 2 =
      (y - 1 / 2) ^ 2 + t * ((x - 1 / 2) ^ 2 - (y - 1 / 2) ^ 2) - t * (1 - t) * (x - y) ^ 2 by
      ring]
  have hMη : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      FractalReal.ofReal (1 / 20) ((x - 1 / 2) ^ 2) -
        FractalReal.ofReal (1 / 20) ((y - 1 / 2) ^ 2) ≤ FractalReal.ofReal (1 / 20) (1 / 4) := by
    intro x hx y _
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_ofReal]
    have hx_le : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hy_nn : 0 ≤ (y - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have hI_val : localFracIntegral (1 / 20)
      (fun x ↦ FractalReal.ofReal (1 / 20) ((x - 1 / 2) ^ 2)) 0 1 =
      (Real.Gamma (1 + 1 / 20))⁻¹ • FractalReal.ofReal (1 / 20) (1 / 12) := by
    have hbdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
        |(FractalReal.ofReal (1 / 20) ((x - 1 / 2) ^ 2)).val| ≤ M :=
      ⟨1, fun x hx ↦ by
        rw [FractalReal.val_ofReal, abs_of_nonneg (sq_nonneg (x - 1 / 2))]
        nlinarith [hx.1, hx.2]⟩
    have hcont :
        ContinuousOn (fun x ↦ FractalReal.ofReal (1 / 20) ((x - 1 / 2) ^ 2)) (Ioo 0 1) :=
      ((FractalReal.continuous_ofReal _).comp (by fun_prop)).continuousOn
    rw [localFracIntegral_eq_intervalIntegral hα zero_le_one hbdd hcont]
    have hint_eq :
        ∫ x in (0 : ℝ)..1, (FractalReal.ofReal (1 / 20) ((x - 1 / 2) ^ 2)).val = 1 / 12 := by
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ ↦ u ^ 2) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      have heq : (fun x : ℝ ↦ (FractalReal.ofReal (1 / 20) ((x - 1 / 2) ^ 2)).val) =
          fun x ↦ (x - 1 / 2) ^ 2 := rfl
      rw [heq, hcomp, integral_pow]
      norm_num
    rw [hint_eq]
  have hlog_bounds : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 + t)⁻¹ ≤ Real.Gamma (1 + t) ∧ Real.Gamma (1 + t) ≤ 1 := by
    intro t ht
    have hlc := Real.convexOn_log_Gamma
    have h1_mem : (1 : ℝ) ∈ Ioi 0 := zero_lt_one
    have h2_mem : (2 : ℝ) ∈ Ioi 0 := by norm_num
    have h1t_mem : 1 + t ∈ Ioi 0 := by change 0 < 1 + t; linarith [ht.1]
    have h2t_mem : 2 + t ∈ Ioi 0 := by change 0 < 2 + t; linarith [ht.1]
    have hΓ1t_pos : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos (by linarith [ht.1])
    have hΓ2t_pos : 0 < Real.Gamma (2 + t) := Real.Gamma_pos_of_pos (by linarith [ht.1])
    have hupper_log : Real.log (Real.Gamma (1 + t)) ≤ 0 := by
      have hpt : (1 - t) • (1 : ℝ) + t • (2 : ℝ) = 1 + t := by simp only [smul_eq_mul]; ring
      have h2 := hlc.2 h1_mem h2_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
      dsimp only [Function.comp_apply] at h2
      rw [hpt, Real.Gamma_one, Real.Gamma_two, Real.log_one] at h2
      simp only [smul_eq_mul, mul_zero, add_zero] at h2
      exact h2
    have hupper : Real.Gamma (1 + t) ≤ 1 := by
      rw [← Real.log_one] at hupper_log
      exact (Real.log_le_log_iff hΓ1t_pos zero_lt_one).mp hupper_log
    have hlower_log : 0 ≤ t * Real.log (Real.Gamma (1 + t)) +
        (1 - t) * Real.log (Real.Gamma (2 + t)) := by
      have hpt : t • (1 + t) + (1 - t) • (2 + t) = 2 := by simp only [smul_eq_mul]; ring
      have h2 := hlc.2 h1t_mem h2t_mem ht.1 (sub_nonneg.mpr ht.2) (by ring)
      dsimp only [Function.comp_apply] at h2
      rw [hpt, Real.Gamma_two, Real.log_one] at h2
      exact h2
    have hrec : Real.Gamma (2 + t) = (1 + t) * Real.Gamma (1 + t) := by
      rw [show (2 + t : ℝ) = (1 + t) + 1 by ring, Real.Gamma_add_one (by linarith [ht.1])]
    rw [hrec, Real.log_mul (by linarith [ht.1]) hΓ1t_pos.ne'] at hlower_log
    have hlog_sum : -Real.log (1 + t) ≤ Real.log (Real.Gamma (1 + t)) := by
      have h1t_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith [ht.1])
      have hrew : t * Real.log (Real.Gamma (1 + t)) +
            (1 - t) * (Real.log (1 + t) + Real.log (Real.Gamma (1 + t))) =
          Real.log (Real.Gamma (1 + t)) + (1 - t) * Real.log (1 + t) := by ring
      rw [hrew] at hlower_log
      linarith [mul_le_of_le_one_left h1t_nn (by linarith [ht.1] : 1 - t ≤ 1)]
    rw [← Real.log_inv] at hlog_sum
    have hlower : (1 + t)⁻¹ ≤ Real.Gamma (1 + t) :=
      (Real.log_le_log_iff (inv_pos.mpr (by linarith [ht.1])) hΓ1t_pos).mp hlog_sum
    exact ⟨hlower, hupper⟩
  have hG1 := (hlog_bounds (1 / 20) (by norm_num)).1
  have hG2 := (hlog_bounds (2 * (1 / 20)) (by norm_num)).1
  have hG3_pos : 0 < Real.Gamma (1 + 3 * (1 / 20 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  have hG3_le := (hlog_bounds (3 * (1 / 20)) (by norm_num)).2
  have hprod_gt :
      (5 / 6 : ℝ) <
        Real.Gamma (1 + 1 / 20) *
          (Real.Gamma (1 + 2 * (1 / 20)) / Real.Gamma (1 + 3 * (1 / 20))) := by
    have h1 : (20 / 21 : ℝ) ≤ Real.Gamma (1 + 1 / 20) := by norm_num at hG1 ⊢; exact hG1
    have h2 : (10 / 11 : ℝ) ≤ Real.Gamma (1 + 2 * (1 / 20)) := by norm_num at hG2 ⊢; exact hG2
    have h3 : (1 : ℝ) ≤ (Real.Gamma (1 + 3 * (1 / 20)))⁻¹ := by
      rw [le_inv_comm₀ zero_lt_one hG3_pos, inv_one]
      exact hG3_le
    have hprod_ge : (20 / 21 : ℝ) * (10 / 11) * 1 ≤
        Real.Gamma (1 + 1 / 20) * Real.Gamma (1 + 2 * (1 / 20)) *
          (Real.Gamma (1 + 3 * (1 / 20)))⁻¹ := by
      have h12 : (20 / 21 : ℝ) * (10 / 11) ≤
          Real.Gamma (1 + 1 / 20) * Real.Gamma (1 + 2 * (1 / 20)) :=
        mul_le_mul h1 h2 (by norm_num) (by linarith)
      exact mul_le_mul h12 h3 zero_le_one (mul_nonneg (by linarith) (by linarith))
    have hlt56 : (5 / 6 : ℝ) < (20 / 21 : ℝ) * (10 / 11) * 1 := by norm_num
    rw [div_eq_mul_inv (Real.Gamma (1 + 2 * (1 / 20))), ← mul_assoc]
    linarith
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, hf, hMη, ?_⟩
  rw [hI_val]
  have hΓ_ne : Real.Gamma (1 + 1 / 20 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  simp only [FractalReal.lt_iff_val_lt, FractalReal.val_div, FractalReal.val_smul,
    FractalReal.val_sub, FractalReal.val_mul, FractalReal.val_ofReal]
  have hlhs_eval : ((1 / 2 : ℝ) - 1 / 2) ^ 2 - 1 / 4 / 2 = -(1 / 8 : ℝ) := by norm_num
  have hrhs_eval : Real.Gamma (1 + 1 / 20) *
      ((Real.Gamma (1 + 1 / 20))⁻¹ * (1 / 12) -
        1 / 4 * (1 - 0) ^ 3 * (Real.Gamma (1 + 2 * (1 / 20)) / Real.Gamma (1 + 3 * (1 / 20)))) /
      (1 - 0) =
      1 / 12 - (1 / 4 : ℝ) * (Real.Gamma (1 + 1 / 20) *
        (Real.Gamma (1 + 2 * (1 / 20)) / Real.Gamma (1 + 3 * (1 / 20)))) := by
    field_simp [hΓ_ne]
    ring
  rw [zero_add, hlhs_eval, hrhs_eval]
  linarith

/-- Counterexample showing why the Fejér-type weighted inequality for generalized strongly
$\eta$-convex functions requires local fractional integrability of
`x ↦ η (f (a + b - x)) (f x) * w x`: on the genuine intended domain `α = 1 / 2`, `[a, b] = [0, 1]`,
`c = 1` (`c > 0`), `f(x) = -(x - 1/2)^{2α}` (generalized strongly $\eta$-convex), `w(x) = 1^α`,
and the bounded Dirichlet-type `η(u, v) = if u ∈ Qalpha α then 3^α else 4^α`, all printed
hypotheses hold, yet `x ↦ η (f (1 - x)) (f x) * w x` fails `IsLocalFracIntegrable`, so under the
totalized `localFracIntegral = 0` the left-hand inequality fails
(`-(1 / 12) / Γ(3 / 2) < (1 / 12) / Γ(3 / 2)`). -/
theorem counterexample_teoF_nonintegrable_eta :
    (let α : ℝ := 1 / 2
    let a : ℝ := 0
    let b : ℝ := 1
    let c : ℝ := 1
    let f : ℝ → FractalReal α := fun x ↦ FractalReal.ofReal α (-((x - 1 / 2) ^ 2))
    let η : FractalReal α → FractalReal α → FractalReal α :=
      fun u _ ↦ @ite (FractalReal α) (u ∈ Qalpha α) (Classical.propDecidable _) 3 4
    let w : ℝ → FractalReal α := fun _ ↦ 1
    (0 < α ∧ α ≤ 1) ∧ a < b ∧ IsGenStronglyEtaConvex f η c (Icc a b) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, η (f x) (f y) ≤ FractalReal.ofReal α 4) ∧
      (∀ x ∈ Icc a b, w x ∈ RalphaNonneg α) ∧
      IsSymmetricAboutMid w a b ∧
      IsLocalFracIntegrableOn α w a b ∧
      ¬ IsLocalFracIntegrable α (fun x ↦ η (f (a + b - x)) (f x) * w x) a b ∧
      localFracIntegral α (fun x ↦ f x * w x) a b <
        f ((a + b) / 2) * localFracIntegral α w a b -
          (1 / FractalReal.ofReal α 2) *
            localFracIntegral α (fun x ↦ η (f (a + b - x)) (f x) * w x) a b +
          FractalReal.ofReal α c / FractalReal.ofReal α 4 *
            localFracIntegral α (fun x ↦ FractalReal.ofReal α ((a + b - 2 * x) ^ 2) * w x)
              a b) := by
  classical
  dsimp only
  have hα : (-1 : ℝ) < 1 / 2 := by norm_num
  have hΓ_pos : 0 < Real.Gamma (1 + 1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : (3 : FractalReal (1 / 2)).val = 3 := by
    rw [← show ((3 : ℕ) : FractalReal (1 / 2)) = 3 by norm_num, FractalReal.val_natCast]
    norm_num
  have h4 : (4 : FractalReal (1 / 2)).val = 4 := by
    rw [← show ((4 : ℕ) : FractalReal (1 / 2)) = 4 by norm_num, FractalReal.val_natCast]
    norm_num
  have hf : IsGenStronglyEtaConvex (fun x ↦ FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)))
      (fun u _ ↦ @ite (FractalReal (1 / 2)) (u ∈ Qalpha (1 / 2))
        (Classical.propDecidable _) 3 4) 1 (Icc 0 1) := by
    refine ⟨zero_le_one, fun x hx y hy t ht ↦ ?_⟩
    simp only [FractalReal.le_iff_val_le, FractalReal.val_sub, FractalReal.val_add,
      FractalReal.val_mul, FractalReal.val_ofReal, one_mul]
    have hη_ge3 : (3 : ℝ) ≤
        (@ite (FractalReal (1 / 2))
          (FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) ∈ Qalpha (1 / 2))
          (Classical.propDecidable _) 3 4).val := by
      split_ifs <;> linarith [h3, h4]
    have hx_le : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hy_le : (y - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
    have hid : -((t * x + (1 - t) * y - 1 / 2) ^ 2) + (y - 1 / 2) ^ 2 +
          t * (1 - t) * (x - y) ^ 2 =
        t * (((y - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2) + 2 * (1 - t) * (x - y) ^ 2) := by
      ring
    have h1 : (y - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2 ≤ 1 / 4 := by
      linarith [sq_nonneg (x - 1 / 2)]
    have hxy_sq : (x - y) ^ 2 ≤ 1 := by
      have hxy1 : -1 ≤ x - y := by linarith [hx.1, hy.2]
      have hxy2 : x - y ≤ 1 := by linarith [hx.2, hy.1]
      nlinarith [sq_nonneg (1 - (x - y)), sq_nonneg (1 + (x - y))]
    have h2 : 2 * (1 - t) * (x - y) ^ 2 ≤ 2 := by
      have h1_t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h1_t1 : 1 - t ≤ 1 := by linarith [ht.1]
      nlinarith [mul_le_mul_of_nonneg_left hxy_sq h1_t0]
    have hcoeff : ((y - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2) + 2 * (1 - t) * (x - y) ^ 2 ≤ 3 := by
      linarith
    have hprod_le :
        t * (((y - 1 / 2) ^ 2 - (x - 1 / 2) ^ 2) + 2 * (1 - t) * (x - y) ^ 2) ≤ t * 3 :=
      mul_le_mul_of_nonneg_left hcoeff ht.1
    have hη_mul : t * 3 ≤ t * (@ite (FractalReal (1 / 2))
        (FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) ∈ Qalpha (1 / 2))
        (Classical.propDecidable _) 3 4).val :=
      mul_le_mul_of_nonneg_left hη_ge3 ht.1
    linarith
  have hMη : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (@ite (FractalReal (1 / 2))
        (FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) ∈ Qalpha (1 / 2))
        (Classical.propDecidable _) 3 4) ≤ FractalReal.ofReal (1 / 2) 4 := by
    intro x _ y _
    split_ifs <;>
      simp only [FractalReal.le_iff_val_le, FractalReal.val_ofReal] <;>
      linarith [h3, h4]
  have hw_nn : ∀ x ∈ Icc (0 : ℝ) 1, (1 : FractalReal (1 / 2)) ∈ RalphaNonneg (1 / 2) :=
    fun _ _ ↦ zero_le_one
  have hw_symm : IsSymmetricAboutMid (fun _ ↦ (1 : FractalReal (1 / 2))) 0 1 := fun _ _ ↦ rfl
  have hw_int : IsLocalFracIntegrableOn (1 / 2) (fun _ ↦ (1 : FractalReal (1 / 2))) 0 1 :=
    fun x _ ↦ ⟨_, hasLocalFracIntegral_const (1 / 2) 1 0 x⟩
  let g : ℝ → FractalReal (1 / 2) := fun x ↦
    (@ite (FractalReal (1 / 2))
      (FractalReal.ofReal (1 / 2) (-((1 - x - 1 / 2) ^ 2)) ∈ Qalpha (1 / 2))
      (Classical.propDecidable _) 3 4) * 1
  have hg_rat : ∀ q : ℚ, g (q : ℝ) = 3 := by
    intro q
    have hmem : FractalReal.ofReal (1 / 2) (-(((1 - (q : ℝ) - 1 / 2) ^ 2))) ∈
        Qalpha (1 / 2) := by
      rw [mem_Qalpha_iff_rat]
      refine ⟨-((1 / 2 - q) ^ 2), ?_⟩
      congr 1
      push_cast
      ring
    dsimp only [g]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), mul_one]
  have hg_irr_at : ∀ {N M : ℕ} (hN_odd : N % 2 = 1) (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N)
      (hM0 : M ≠ 0),
      g ((j : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) = 4 := by
    intro N M hN_odd j _ hjN hM0
    have hnot : FractalReal.ofReal (1 / 2)
        (-(((1 - ((j : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) - 1 / 2) ^ 2)))
        ∉ Qalpha (1 / 2) := by
      rw [mem_Qalpha_iff_rat]
      rintro ⟨r, hr⟩
      have hval := congrArg FractalReal.val hr
      simp only [FractalReal.val_ofReal] at hval
      let q : ℚ := (j : ℚ) / (N : ℚ) - 1 / 2
      have hN0 : N ≠ 0 := by omega
      have hq_ne : q ≠ 0 := by
        dsimp only [q]
        rw [sub_ne_zero]
        intro heq
        have hN0q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
        have hmul : 2 * j = N := by
          field_simp [hN0q] at heq
          have : (2 * j : ℚ) = N := by linarith
          exact_mod_cast this
        omega
      have hqR : (q : ℝ) = (j : ℝ) / (N : ℝ) - 1 / 2 := by push_cast [q]; rfl
      have hexp :
          -(((1 - ((j : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) - 1 / 2) ^ 2)) =
            -((q : ℝ) ^ 2 + 2 / (M : ℝ) ^ 2) + (-(2 * (q : ℝ) / (M : ℝ))) * Real.sqrt 2 := by
        have hbase : 1 - ((j : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) - 1 / 2 =
            -((q : ℝ) + Real.sqrt 2 / (M : ℝ)) := by
          rw [hqR]; ring
        calc
          -(((1 - ((j : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) - 1 / 2) ^ 2))
            = -(((q : ℝ) + Real.sqrt 2 / (M : ℝ)) ^ 2) := by rw [hbase, neg_sq]
          _ = -((q : ℝ) ^ 2 + 2 * (q : ℝ) * (Real.sqrt 2 / (M : ℝ)) +
                (Real.sqrt 2) ^ 2 / (M : ℝ) ^ 2) := by rw [add_sq, div_pow]
          _ = -((q : ℝ) ^ 2 + 2 / (M : ℝ) ^ 2) +
                (-(2 * (q : ℝ) / (M : ℝ))) * Real.sqrt 2 := by
              rw [Real.sq_sqrt (by norm_num)]; ring
      rw [hexp] at hval
      let c₀ : ℚ := r + (q ^ 2 + 2 / ((M : ℚ) ^ 2))
      let c₁ : ℚ := -(2 * q / (M : ℚ))
      have hc1_ne : c₁ ≠ 0 := by
        dsimp only [c₁]
        simp [hq_ne, hM0]
      have hsqrt_eq : Real.sqrt 2 = ((c₀ / c₁ : ℚ) : ℝ) := by
        have hc1R : (c₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc1_ne
        rw [Rat.cast_div]
        exact (eq_div_iff hc1R).mpr (by push_cast [c₀, c₁]; linarith)
      exact irrational_sqrt_two ⟨c₀ / c₁, hsqrt_eq.symm⟩
    dsimp only [g]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_one]
  have hnot_int : ¬ IsLocalFracIntegrable (1 / 2) g 0 1 := by
    rintro ⟨L, hL⟩
    rw [hasLocalFracIntegral_of_le zero_le_one] at hL
    let ε : ℝ := (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ / 4
    have hε : 0 < ε := div_pos (inv_pos.mpr hΓ_pos) (by norm_num)
    obtain ⟨δ, hδ, hP⟩ := hL ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / δ)
    let N : ℕ := 2 * (K + 3) + 1
    have hN_odd : N % 2 = 1 := by dsimp only [N]; omega
    have hN_ge5 : 5 ≤ N := by dsimp only [N]; omega
    have hN_pos : 0 < N := by omega
    have hN_R : (4 : ℝ) / δ < (N : ℝ) := by
      have hle : (K : ℝ) ≤ (N : ℝ) := by dsimp only [N]; norm_cast; omega
      linarith
    have h2N_lt : (2 : ℝ) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
      have := (div_lt_iff₀ hδ).mp hN_R
      linarith
    let M : ℕ := 8 * N
    have hM0 : M ≠ 0 := by dsimp only [M]; omega
    have hs2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hshift_lt : Real.sqrt 2 / (M : ℝ) < 1 / (4 * (N : ℝ)) := by
      have h1 : Real.sqrt 2 / (M : ℝ) < 2 / (8 * (N : ℝ)) := by
        have hM_eq : (M : ℝ) = 8 * (N : ℝ) := by dsimp only [M]; push_cast; ring
        rw [hM_eq]
        exact div_lt_div_of_pos_right hs2_lt (by positivity)
      linarith [show (2 : ℝ) / (8 * (N : ℝ)) = 1 / (4 * (N : ℝ)) by ring]
    let P₁ := IntervalSubdivision.uniform (zero_le_one : (0 : ℝ) ≤ 1) N hN_pos
    have hP1_mesh : P₁.mesh < δ := by
      rw [IntervalSubdivision.mesh_uniform zero_le_one N hN_pos, sub_zero]
      have h1N : (1 : ℝ) / (N : ℝ) ≤ 2 / (N : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact h1N.trans_lt h2N_lt
    let pts₂Fun : ℕ → ℝ := fun j ↦
      if j = 0 then 0
      else if j = N then 1
      else (j : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)
    have Hstep : ∀ m : ℕ, m + 1 ≤ N → pts₂Fun m < pts₂Fun (m + 1) := by
      intro m hm
      dsimp only [pts₂Fun]
      by_cases hm0 : m = 0
      · subst hm0
        have hm1 : ¬ (1 = N) := by omega
        simp only [hm1, ↓reduceIte]
        have h1N : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN_pos)
        have hM_nn : (0 : ℝ) ≤ Real.sqrt 2 / (M : ℝ) :=
          div_nonneg hs2_pos.le (Nat.cast_nonneg M)
        norm_num
        linarith
      · by_cases hmN : m + 1 = N
        · have h1 : ¬ (m = N) := by omega
          have hN0 : N ≠ 0 := Nat.ne_of_gt hN_pos
          simp only [hm0, h1, hmN, hN0, ↓reduceIte]
          have hm_le : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
          have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
          have : (m : ℝ) / (N : ℝ) + 1 / (4 * (N : ℝ)) < 1 := by
            rw [div_add_div _ _ hN_posR.ne' (by positivity), div_lt_one (by positivity)]
            nlinarith
          linarith
        · have h1 : ¬ (m = N) := by omega
          have h2 : ¬ (m + 1 = 0) := by omega
          have h3 : ¬ (m + 1 = N) := hmN
          simp only [hm0, h1, h2, h3, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          rw [add_lt_add_iff_right]
          exact div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hN_pos)
    have Hmono_lt : ∀ b' a', a' < b' → b' ≤ N → pts₂Fun a' < pts₂Fun b' := by
      intro b'
      induction b' with
      | zero => intro _ h; omega
      | succ b' ih =>
        intro a' hab' hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab' with hlt | rfl
        · exact (ih a' hlt (Nat.le_of_succ_le hb)).trans (Hstep b' hb)
        · exact Hstep a' hb
    have hpts₂_strict : StrictMono (fun j : Fin (N + 1) ↦ pts₂Fun j) := by
      intro i j hij
      exact Hmono_lt j i hij (Nat.lt_succ_iff.mp j.isLt)
    let P₂ : IntervalSubdivision 0 1 :=
      { n := N
        hn := hN_pos
        pts := fun j ↦ pts₂Fun j
        monotone := hpts₂_strict.monotone
        pts_zero := by simp [pts₂Fun]
        pts_last := by
          have hN0 : N ≠ 0 := Nat.ne_of_gt hN_pos
          simp [pts₂Fun, hN0] }
    have hP2_mesh : P₂.mesh < δ := by
      have hle : P₂.mesh ≤ 2 / (N : ℝ) := by
        rw [IntervalSubdivision.mesh_le_iff]
        intro i
        change pts₂Fun (i.succ : ℕ) - pts₂Fun (i.castSucc : ℕ) ≤ 2 / (N : ℝ)
        rw [Fin.val_succ, Fin.val_castSucc]
        have hi_lt : (i : ℕ) < N := i.isLt
        dsimp only [pts₂Fun]
        have hs0 : ¬ ((i : ℕ) + 1 = 0) := Nat.succ_ne_zero _
        have hcN : ¬ ((i : ℕ) = N) := hi_lt.ne
        simp only [hs0, hcN, ↓reduceIte]
        split_ifs with hsN hc0 hc0'
        · exfalso; omega
        · have hi_eq : (i : ℕ) = N - 1 := by omega
          have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hi_eq, hN1]
          have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
          have hsub :
              1 - (((N : ℝ) - 1) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) ≤ 1 / (N : ℝ) := by
            have h0 : 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
              field_simp [hN_posR.ne']; ring
            linarith [div_nonneg hs2_pos.le (Nat.cast_nonneg M)]
          have h12 : (1 : ℝ) / (N : ℝ) ≤ 2 / (N : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
          exact hsub.trans h12
        · rw [hc0']
          simp only [zero_add, Nat.cast_one, sub_zero]
          have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
          have h12 : (1 : ℝ) / (N : ℝ) + 1 / (4 * (N : ℝ)) ≤ 2 / (N : ℝ) := by
            rw [div_add_div _ _ hN_posR.ne' (by positivity),
              div_le_div_iff₀ (by positivity) hN_posR]
            nlinarith
          linarith
        · simp only [Nat.cast_add, Nat.cast_one]
          have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
          have heq : ((i : ℝ) + 1) / (N : ℝ) + Real.sqrt 2 / (M : ℝ) -
              ((i : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) = 1 / (N : ℝ) := by
            field_simp [hN_posR.ne']; ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)
      exact hle.trans_lt h2N_lt
    have hd1 := hP P₁ hP1_mesh
    have hd2 := hP P₂ hP2_mesh
    have hdiff_lt : ‖localFracLeftSum (1 / 2) g P₂ - localFracLeftSum (1 / 2) g P₁‖ <
        (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ / 2 := by
      have htri : ‖localFracLeftSum (1 / 2) g P₂ - localFracLeftSum (1 / 2) g P₁‖ ≤
          ‖localFracLeftSum (1 / 2) g P₂ - L‖ + ‖localFracLeftSum (1 / 2) g P₁ - L‖ := by
        rw [show localFracLeftSum (1 / 2) g P₂ - localFracLeftSum (1 / 2) g P₁ =
            (localFracLeftSum (1 / 2) g P₂ - L) - (localFracLeftSum (1 / 2) g P₁ - L) by abel]
        exact norm_sub_le _ _
      dsimp only [ε] at hd1 hd2
      linarith
    have hS1 : (localFracLeftSum (1 / 2) g P₁).val =
        (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ * 3 := by
      rw [localFracLeftSum_def, FractalReal.val_smul, FractalReal.val_sum]
      congr 1
      have hterm : ∀ i : Fin P₁.n, (g (P₁.pts i.castSucc) *
          FractalReal.ofReal (1 / 2) (P₁.pts i.succ - P₁.pts i.castSucc)).val =
          3 * (P₁.pts i.succ - P₁.pts i.castSucc) := by
        intro i
        have hrat_pt : P₁.pts i.castSucc = ((((i : ℕ) : ℚ) / (N : ℚ) : ℚ) : ℝ) := by
          change 0 + ((i : ℕ) : ℝ) * ((1 - 0) / (N : ℝ)) = _
          push_cast; ring
        have hg_pt : g (P₁.pts i.castSucc) = 3 := by rw [hrat_pt, hg_rat]
        rw [FractalReal.val_mul, FractalReal.val_ofReal, hg_pt, h3]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
      have ht := sum_sub_adjacent P₁.n P₁.pts
      have h0 : P₁.pts 0 = 0 := P₁.pts_zero
      have hN : P₁.pts (Fin.last P₁.n) = 1 := P₁.pts_last
      rw [h0, hN, sub_zero] at ht
      rw [ht, mul_one]
    have hS2 :
        (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ * (4 - (1 / (N : ℝ) + Real.sqrt 2 / (M : ℝ))) =
          (localFracLeftSum (1 / 2) g P₂).val := by
      rw [localFracLeftSum_def, FractalReal.val_smul, FractalReal.val_sum]
      congr 1
      have htele : ∑ i : Fin P₂.n, (P₂.pts i.succ - P₂.pts i.castSucc) = 1 := by
        simpa [P₂.pts_zero, P₂.pts_last] using sum_sub_adjacent P₂.n P₂.pts
      have h1_pt : P₂.pts (⟨0, hN_pos⟩ : Fin P₂.n).succ =
          1 / (N : ℝ) + Real.sqrt 2 / (M : ℝ) := by
        have h10 : ¬ ((1 : ℕ) = 0) := one_ne_zero
        have h1N : ¬ ((1 : ℕ) = N) := by omega
        change pts₂Fun ((⟨0, hN_pos⟩ : Fin P₂.n).succ : ℕ) = _
        rw [Fin.val_succ]
        simp [pts₂Fun, h10, h1N]
      have h0_pt : P₂.pts (⟨0, hN_pos⟩ : Fin P₂.n).castSucc = 0 := P₂.pts_zero
      have hfirst : (g (P₂.pts (⟨0, hN_pos⟩ : Fin P₂.n).castSucc) *
          FractalReal.ofReal (1 / 2) (P₂.pts (⟨0, hN_pos⟩ : Fin P₂.n).succ -
            P₂.pts (⟨0, hN_pos⟩ : Fin P₂.n).castSucc)).val =
          3 * (1 / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) := by
        have hg0 : g (P₂.pts (⟨0, hN_pos⟩ : Fin P₂.n).castSucc) = 3 := by
          rw [h0_pt]
          simpa using hg_rat 0
        rw [FractalReal.val_mul, FractalReal.val_ofReal, hg0, h3, h1_pt, h0_pt, sub_zero]
      have hrest : ∀ i : Fin P₂.n, i ≠ ⟨0, hN_pos⟩ →
          (g (P₂.pts i.castSucc) *
            FractalReal.ofReal (1 / 2) (P₂.pts i.succ - P₂.pts i.castSucc)).val =
            4 * (P₂.pts i.succ - P₂.pts i.castSucc) := by
        intro i hi0
        have hi_pos : 1 ≤ (i : ℕ) := by
          have : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          omega
        have hi_lt : (i : ℕ) < N := i.isLt
        have hpt : P₂.pts i.castSucc = ((i : ℕ) : ℝ) / (N : ℝ) + Real.sqrt 2 / (M : ℝ) := by
          have h1 : ¬ ((i : ℕ) = 0) := by omega
          have h2 : ¬ ((i : ℕ) = N) := hi_lt.ne
          change pts₂Fun (i.castSucc : ℕ) = _
          rw [Fin.val_castSucc]
          simp [pts₂Fun, h1, h2]
        have hg_pt : g (P₂.pts i.castSucc) = 4 := by
          rw [hpt]
          exact hg_irr_at hN_odd i hi_pos hi_lt hM0
        rw [FractalReal.val_mul, FractalReal.val_ofReal, hg_pt, h4]
      have hsum_diff :
          (∑ i : Fin P₂.n, (g (P₂.pts i.castSucc) *
              FractalReal.ofReal (1 / 2) (P₂.pts i.succ - P₂.pts i.castSucc)).val) -
            4 * (∑ i : Fin P₂.n, (P₂.pts i.succ - P₂.pts i.castSucc)) =
          -(1 / (N : ℝ) + Real.sqrt 2 / (M : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single ⟨0, hN_pos⟩
            (fun i _ hi ↦ by rw [hrest i hi, sub_self])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          hfirst, h1_pt, h0_pt, sub_zero]
        ring
      rw [htele] at hsum_diff
      linarith
    have hx1_le : 1 / (N : ℝ) + Real.sqrt 2 / (M : ℝ) ≤ 1 / 2 := by
      have h1N_le : (1 : ℝ) / (N : ℝ) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN_ge5)
      have h4N_le : (1 : ℝ) / (4 * (N : ℝ)) ≤ 1 / 20 := by
        have : (20 : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show 20 ≤ 4 * N by omega)
        exact one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hdiff_ge : (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ / 2 ≤
        ‖localFracLeftSum (1 / 2) g P₂ - localFracLeftSum (1 / 2) g P₁‖ := by
      rw [FractalReal.norm_eq_abs_val, FractalReal.val_sub, ← hS2, hS1]
      have hrew :
          (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ * (4 - (1 / (N : ℝ) + Real.sqrt 2 / (M : ℝ))) -
            (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ * 3 =
          (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ * (1 - (1 / (N : ℝ) + Real.sqrt 2 / (M : ℝ))) := by ring
      rw [hrew, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hΓ_pos.le) (by linarith))]
      nlinarith [inv_pos.mpr hΓ_pos]
    linarith
  have hnot_int' : ¬ IsLocalFracIntegrable (1 / 2)
      (fun x ↦ (@ite (FractalReal (1 / 2))
          (FractalReal.ofReal (1 / 2) (-((0 + 1 - x - 1 / 2) ^ 2)) ∈ Qalpha (1 / 2))
          (Classical.propDecidable _) 3 4) * (1 : FractalReal (1 / 2))) 0 1 := by
    have hfeq :
        (fun x ↦ (@ite (FractalReal (1 / 2))
            (FractalReal.ofReal (1 / 2) (-((0 + 1 - x - 1 / 2) ^ 2)) ∈ Qalpha (1 / 2))
            (Classical.propDecidable _) 3 4) * (1 : FractalReal (1 / 2))) = g := by
      funext x
      simp only [g, zero_add]
    rw [hfeq]
    exact hnot_int
  have htotal_zero : localFracIntegral (1 / 2)
      (fun x ↦ (@ite (FractalReal (1 / 2))
          (FractalReal.ofReal (1 / 2) (-((0 + 1 - x - 1 / 2) ^ 2)) ∈ Qalpha (1 / 2))
          (Classical.propDecidable _) 3 4) * (1 : FractalReal (1 / 2))) 0 1 = 0 :=
    localFracIntegral_of_not_integrable hnot_int'
  have hIf_val : localFracIntegral (1 / 2)
      (fun x ↦ FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) * 1) 0 1 =
      (Real.Gamma (1 + 1 / 2))⁻¹ • FractalReal.ofReal (1 / 2) (-(1 / 12)) := by
    have hbdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
        |(FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) * (1 : FractalReal (1 / 2))).val| ≤ M :=
      ⟨1, fun x hx ↦ by
        rw [FractalReal.val_mul, FractalReal.val_ofReal, FractalReal.val_one, mul_one,
          abs_neg, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hx.1, hx.2]⟩
    have hcont : ContinuousOn
        (fun x ↦ FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) * (1 : FractalReal (1 / 2)))
        (Ioo 0 1) :=
      (((FractalReal.continuous_ofReal _).comp (by fun_prop)).mul continuous_const).continuousOn
    rw [localFracIntegral_eq_intervalIntegral hα zero_le_one hbdd hcont]
    have hint_eq :
        ∫ x in (0 : ℝ)..1,
          (FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) * (1 : FractalReal (1 / 2))).val =
          -(1 / 12) := by
      have heq : (fun x : ℝ ↦
            (FractalReal.ofReal (1 / 2) (-((x - 1 / 2) ^ 2)) * (1 : FractalReal (1 / 2))).val) =
          fun x ↦ -((x - 1 / 2) ^ 2) := by
        funext x
        rw [FractalReal.val_mul, FractalReal.val_ofReal, FractalReal.val_one, mul_one]
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ ↦ u ^ 2) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [heq, intervalIntegral.integral_neg, hcomp, integral_pow]
      norm_num
    rw [hint_eq]
  have hIsq_val : localFracIntegral (1 / 2)
      (fun x ↦ FractalReal.ofReal (1 / 2) ((0 + 1 - 2 * x) ^ 2) * 1) 0 1 =
      (Real.Gamma (1 + 1 / 2))⁻¹ • FractalReal.ofReal (1 / 2) (1 / 3) := by
    have hbdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
        |(FractalReal.ofReal (1 / 2) ((0 + 1 - 2 * x) ^ 2) *
          (1 : FractalReal (1 / 2))).val| ≤ M :=
      ⟨1, fun x hx ↦ by
        rw [FractalReal.val_mul, FractalReal.val_ofReal, FractalReal.val_one, mul_one,
          abs_of_nonneg (sq_nonneg _)]
        have h1 : -1 ≤ 0 + 1 - 2 * x := by linarith [hx.2]
        have h2 : 0 + 1 - 2 * x ≤ 1 := by linarith [hx.1]
        nlinarith [sq_nonneg (1 - (0 + 1 - 2 * x)), sq_nonneg (0 + 1 - 2 * x + 1)]⟩
    have hcont : ContinuousOn
        (fun x ↦ FractalReal.ofReal (1 / 2) ((0 + 1 - 2 * x) ^ 2) * (1 : FractalReal (1 / 2)))
        (Ioo 0 1) :=
      (((FractalReal.continuous_ofReal _).comp (by fun_prop)).mul continuous_const).continuousOn
    rw [localFracIntegral_eq_intervalIntegral hα zero_le_one hbdd hcont]
    have hint_eq :
        ∫ x in (0 : ℝ)..1,
          (FractalReal.ofReal (1 / 2) ((0 + 1 - 2 * x) ^ 2) * (1 : FractalReal (1 / 2))).val =
          1 / 3 := by
      have heq : (fun x : ℝ ↦
            (FractalReal.ofReal (1 / 2) ((0 + 1 - 2 * x) ^ 2) *
              (1 : FractalReal (1 / 2))).val) =
          fun x ↦ 4 * (x - 1 / 2) ^ 2 := by
        funext x
        rw [FractalReal.val_mul, FractalReal.val_ofReal, FractalReal.val_one, mul_one]
        ring
      have hcomp := intervalIntegral.integral_comp_sub_right
        (f := fun u : ℝ ↦ u ^ 2) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [heq, intervalIntegral.integral_const_mul, hcomp, integral_pow]
      norm_num
    rw [hint_eq]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, hf, hMη, hw_nn, hw_symm, hw_int, hnot_int', ?_⟩
  rw [hIf_val, htotal_zero, hIsq_val]
  simp only [FractalReal.lt_iff_val_lt, FractalReal.val_add, FractalReal.val_sub,
    FractalReal.val_mul, FractalReal.val_div, FractalReal.val_smul, FractalReal.val_one,
    FractalReal.val_zero, FractalReal.val_ofReal]
  rw [zero_add]
  norm_num
  have hinv_pos : 0 < (Real.Gamma (1 + 1 / 2 : ℝ))⁻¹ := inv_pos.mpr hΓ_pos
  linarith

end Papers.arxiv_2004_06852
