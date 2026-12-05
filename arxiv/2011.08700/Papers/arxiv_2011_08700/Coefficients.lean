module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a conjecture for the fifth coefficients for the class
\mathcal{U}(\lambda)", arXiv:2011.08700, https://arxiv.org/abs/2011.08700. Original paper
copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Taylor Coefficient Relations for Subordinated Functions and Class $\mathcal{U}(\lambda)$

This module establishes Taylor coefficient expansions for Carathéodory functions via their
Cayley–Schwarz parameterization and for normalized analytic functions $f \in \mathcal{A}$ whose
difference quotient $f(z)/z$ satisfies the subordination
$f(z)/z \prec 1 / ((1 + z)(1 + \lambda z))$ on the open unit disc `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `Papers.arxiv_2011_08700.taylorCoeff_succ_eq_dslope_of_isNormalizedAnalytic`: coefficient shift
  $a_{n+1} = (f(z)/z)^{(n)}(0) / n!$ for $f \in \mathcal{A}$.
- `Papers.arxiv_2011_08700.caratheodory_cayleySchwarz_coeffs_one_to_four`: Taylor coefficients
  $p_1, p_2, p_3, p_4$ of $p(z) = (1 + \omega(z)) / (1 - \omega(z))$ in terms of the Schwarz
  coefficients $c_1, c_2, c_3, c_4$ of $\omega$.
- `Papers.arxiv_2011_08700.fifthCoeff_of_eq_subord`: fifth coefficient formula for $a_5$ in terms
  of $\lambda$ and $c_1, c_2, c_3, c_4$.
- `Papers.arxiv_2011_08700.fifthCoeff_extremal_formula`: fifth coefficient
  $1 + \lambda + \lambda^2 + \lambda^3 + \lambda^4$ of the extremal function
  $z / ((1 + z)(1 + \lambda z))$.

## Source correspondence

In `arXiv:2011.08700` (`main.tex`):

- Section 2, Eq. (3): `Papers.arxiv_2011_08700.caratheodory_cayleySchwarz_coeffs_one_to_four`.
- Section 2, Eq. (4) and Eq. (5): `Papers.arxiv_2011_08700.fifthCoeff_of_eq_subord`, via
  `Papers.arxiv_2011_08700.taylorCoeff_succ_eq_dslope_of_isNormalizedAnalytic`.
- Extremal function attaining the bound: `Papers.arxiv_2011_08700.fifthCoeff_extremal_formula`.
-/

public section

open Complex
open scoped Topology

namespace Papers.arxiv_2011_08700

/-- For a normalized analytic function `f` (`IsNormalizedAnalytic f`), the `(n + 1)`-th Taylor
coefficient `f^{(n + 1)}(0) / (n + 1)!` equals the `n`-th Taylor coefficient
`(dslope f 0)^{(n)}(0) / n!` of its difference quotient `dslope f 0`. -/
theorem taylorCoeff_succ_eq_dslope_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (n : ℕ) :
    iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ) =
      iteratedDeriv n (dslope f 0) 0 / (n.factorial : ℂ) := by
  have hd_an : AnalyticAt ℂ (dslope f 0) 0 :=
    hf.differentiableOn_dslope.analyticAt (Metric.ball_mem_nhds 0 one_pos)
  have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (𝕜 := ℂ) (a := (0 : ℂ))
    1 n (hd_an.contDiffAt (n := 1 + n))
  have hfun : (fun z : ℂ ↦ (z - 0) ^ 1 • dslope f 0 z) = f := funext fun z ↦ by
    rw [sub_zero, pow_one, smul_eq_mul, ← hf.eq_mul_dslope z]
  rw [hfun, Nat.add_comm 1 n] at hshift
  simpa [smul_eq_mul, div_eq_inv_mul] using hshift

private lemma iteratedDeriv_pow_mul_eq_zero_of_lt {k p : ℕ} (hk : k < p) {h : ℂ → ℂ}
    (hh : AnalyticAt ℂ h 0) : iteratedDeriv k (fun z : ℂ ↦ z ^ p * h z) 0 = 0 := by
  have hpow (i : ℕ) (hi : i < k + 1) : iteratedDeriv i (fun z : ℂ ↦ z ^ p) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]
    simp [show i ≠ p by omega]
  rw [show (fun z : ℂ ↦ z ^ p * h z) = (fun z : ℂ ↦ z ^ p) * h from rfl,
    iteratedDeriv_mul (by fun_prop) hh.contDiffAt]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [hpow i (Finset.mem_range.mp hi), mul_zero, zero_mul]

private lemma iteratedDeriv_finSum_mul_pow_zero (B : Fin 5 → ℂ) {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (fun z : ℂ ↦ ∑ j : Fin 5, B j * z ^ (j : ℕ)) 0 =
      (k.factorial : ℂ) * B ⟨k, hk⟩ := by
  rw [iteratedDeriv_fun_sum (fun j _ ↦ by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin 5)]
  · simp [mul_comm]
  · intro j _ hj
    have hne : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin 5)) hmem

private lemma iteratedDeriv_eq_of_eventuallyEq_truncFive {F R : ℂ → ℂ} (B : Fin 5 → ℂ)
    (hR : AnalyticAt ℂ R 0)
    (hF : F =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (∑ j : Fin 5, B j * z ^ (j : ℕ)) + z ^ 5 * R z)
    {k : ℕ} (hk : k < 5) : iteratedDeriv k F 0 / (k.factorial : ℂ) = B ⟨k, hk⟩ := by
  have hpoly : ContDiffAt ℂ k (fun z : ℂ ↦ ∑ j : Fin 5, B j * z ^ (j : ℕ)) 0 := by fun_prop
  have hrem : ContDiffAt ℂ k (fun z : ℂ ↦ z ^ 5 * R z) 0 :=
    ((analyticAt_id.pow 5).mul hR).contDiffAt
  rw [hF.iteratedDeriv_eq k, iteratedDeriv_fun_add hpoly hrem,
    iteratedDeriv_finSum_mul_pow_zero B hk,
    iteratedDeriv_pow_mul_eq_zero_of_lt hk hR, add_zero,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

private lemma exists_trunc_of_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ z : ℂ,
      ω z = deriv ω 0 * z + (iteratedDeriv 2 ω 0 / 2) * z ^ 2 +
        (iteratedDeriv 3 ω 0 / 6) * z ^ 3 + (iteratedDeriv 4 ω 0 / 24) * z ^ 4 +
        z ^ 5 * r z := by
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨r, hr_an, hr_eq⟩ := hω_an.exists_eq_sum_add_pow_mul 5
  refine ⟨r, hr_an, fun z ↦ ?_⟩
  have hz := hr_eq z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, iteratedDeriv_zero, hω.map_zero, pow_one, Nat.factorial_one,
    iteratedDeriv_one, smul_eq_mul] at hz
  rw [hz]
  norm_num [Nat.factorial]
  ring

private lemma coeffs_one_to_four_of_eventuallyEq_trunc {ω F G : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (α₁ α₂ α₃ α₄ : ℂ) (hG : AnalyticAt ℂ G 0)
    (hF : F =ᶠ[𝓝 (0 : ℂ)] fun z ↦
      1 + α₁ * ω z + α₂ * (ω z) ^ 2 + α₃ * (ω z) ^ 3 + α₄ * (ω z) ^ 4 + (ω z) ^ 5 * G z) :
    deriv F 0 = α₁ * deriv ω 0 ∧
      iteratedDeriv 2 F 0 / 2 =
        α₁ * (iteratedDeriv 2 ω 0 / 2) + α₂ * (deriv ω 0) ^ 2 ∧
      iteratedDeriv 3 F 0 / 6 =
        α₁ * (iteratedDeriv 3 ω 0 / 6) +
          2 * α₂ * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) + α₃ * (deriv ω 0) ^ 3 ∧
      iteratedDeriv 4 F 0 / 24 =
        α₁ * (iteratedDeriv 4 ω 0 / 24) +
          2 * α₂ * deriv ω 0 * (iteratedDeriv 3 ω 0 / 6) +
          α₂ * (iteratedDeriv 2 ω 0 / 2) ^ 2 +
          3 * α₃ * (deriv ω 0) ^ 2 * (iteratedDeriv 2 ω 0 / 2) + α₄ * (deriv ω 0) ^ 4 := by
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (Metric.ball_mem_nhds 0 one_pos)
  have hψ_an : AnalyticAt ℂ (dslope ω 0) 0 := hω_an.dslope 0
  have hω_dslope (z : ℂ) : ω z = z * dslope ω 0 z := by
    simpa using (sub_smul_dslope_of_zero hω.map_zero z).symm
  obtain ⟨r, hr_an, hr_eq⟩ := exists_trunc_of_isSchwarzMap hω
  let c₁ : ℂ := deriv ω 0
  let c₂ : ℂ := iteratedDeriv 2 ω 0 / 2
  let c₃ : ℂ := iteratedDeriv 3 ω 0 / 6
  let c₄ : ℂ := iteratedDeriv 4 ω 0 / 24
  let P : ℂ → ℂ := fun z ↦ c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4
  let v : ℂ → ℂ := fun z ↦ c₂ + c₃ * z + c₄ * z ^ 2
  let b₁ : ℂ := α₁ * c₁
  let b₂ : ℂ := α₁ * c₂ + α₂ * c₁ ^ 2
  let b₃ : ℂ := α₁ * c₃ + 2 * α₂ * c₁ * c₂ + α₃ * c₁ ^ 3
  let b₄ : ℂ :=
    α₁ * c₄ + 2 * α₂ * c₁ * c₃ + α₂ * c₂ ^ 2 + 3 * α₃ * c₁ ^ 2 * c₂ + α₄ * c₁ ^ 4
  let B : Fin 5 → ℂ := fun j ↦
    if (j : ℕ) = 0 then 1
    else if (j : ℕ) = 1 then b₁
    else if (j : ℕ) = 2 then b₂
    else if (j : ℕ) = 3 then b₃
    else b₄
  let R₀ : ℂ → ℂ := fun z ↦
    α₂ * (2 * c₁ * c₄ + 2 * c₂ * c₃ + (2 * c₂ * c₄ + c₃ ^ 2) * z +
        2 * c₃ * c₄ * z ^ 2 + c₄ ^ 2 * z ^ 3) +
      α₃ * (3 * c₁ ^ 2 * (c₃ + c₄ * z) + 3 * c₁ * (v z) ^ 2 + z * (v z) ^ 3) +
      α₄ * (4 * c₁ ^ 3 * v z + 6 * c₁ ^ 2 * z * (v z) ^ 2 +
        4 * c₁ * z ^ 2 * (v z) ^ 3 + z ^ 3 * (v z) ^ 4)
  let R₁ : ℂ → ℂ := fun z ↦
    r z * (α₁ + α₂ * (2 * P z + z ^ 5 * r z) +
      α₃ * (3 * (P z) ^ 2 + 3 * P z * (z ^ 5 * r z) + (z ^ 5 * r z) ^ 2) +
      α₄ * (4 * (P z) ^ 3 + 6 * (P z) ^ 2 * (z ^ 5 * r z) +
        4 * P z * (z ^ 5 * r z) ^ 2 + (z ^ 5 * r z) ^ 3))
  let R₂ : ℂ → ℂ := fun z ↦ (dslope ω 0 z) ^ 5 * G z
  let R : ℂ → ℂ := fun z ↦ R₀ z + R₁ z + R₂ z
  have hR_an : AnalyticAt ℂ R 0 := by
    have hP_an : AnalyticAt ℂ P 0 := by fun_prop
    have hv_an : AnalyticAt ℂ v 0 := by fun_prop
    have hR₀_an : AnalyticAt ℂ R₀ 0 := by fun_prop
    have hR₁_an : AnalyticAt ℂ R₁ 0 := by fun_prop
    have hR₂_an : AnalyticAt ℂ R₂ 0 := (hψ_an.pow 5).mul hG
    exact (hR₀_an.add hR₁_an).add hR₂_an
  have hF_trunc : F =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (∑ j : Fin 5, B j * z ^ (j : ℕ)) + z ^ 5 * R z := by
    filter_upwards [hF] with z hz
    rw [hz]
    have h1 : 1 + α₁ * ω z + α₂ * (ω z) ^ 2 + α₃ * (ω z) ^ 3 + α₄ * (ω z) ^ 4 =
        (∑ j : Fin 5, B j * z ^ (j : ℕ)) + z ^ 5 * (R₀ z + R₁ z) := by
      rw [hr_eq z]
      simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two, B]
      norm_num
      dsimp only [b₁, b₂, b₃, b₄, R₀, R₁, P, v, c₁, c₂, c₃, c₄]
      ring
    have h2 : (ω z) ^ 5 * G z = z ^ 5 * R₂ z := by
      rw [hω_dslope z]
      simp only [R₂]
      ring
    rw [h1, h2]
    dsimp only [R]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [B, b₁, iteratedDeriv_one] using
      iteratedDeriv_eq_of_eventuallyEq_truncFive B hR_an hF_trunc (k := 1) (by decide)
  · simpa [B, b₂, Nat.factorial] using
      iteratedDeriv_eq_of_eventuallyEq_truncFive B hR_an hF_trunc (k := 2) (by decide)
  · simpa [B, b₃, Nat.factorial] using
      iteratedDeriv_eq_of_eventuallyEq_truncFive B hR_an hF_trunc (k := 3) (by decide)
  · simpa [B, b₄, Nat.factorial] using
      iteratedDeriv_eq_of_eventuallyEq_truncFive B hR_an hF_trunc (k := 4) (by decide)

/-- Taylor coefficient relations expressing the first four Taylor coefficients `p₁, p₂, p₃, p₄`
of `p z = (1 + ω z) / (1 - ω z)` on `Metric.ball (0 : ℂ) 1` in terms of the first four Taylor
coefficients `c₁, c₂, c₃, c₄` of the Schwarz map `ω`. -/
theorem caratheodory_cayleySchwarz_coeffs_one_to_four {ω p : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 + ω z) / (1 - ω z)) :
    deriv p 0 = 2 * deriv ω 0 ∧
      iteratedDeriv 2 p 0 / 2 = 2 * (iteratedDeriv 2 ω 0 / 2 + (deriv ω 0) ^ 2) ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (deriv ω 0) ^ 3) ∧
      iteratedDeriv 4 p 0 / 24 =
        2 * (iteratedDeriv 4 ω 0 / 24 + 2 * deriv ω 0 * (iteratedDeriv 3 ω 0 / 6) +
          (iteratedDeriv 2 ω 0 / 2) ^ 2 + 3 * (deriv ω 0) ^ 2 * (iteratedDeriv 2 ω 0 / 2) +
          (deriv ω 0) ^ 4) := by
  have h1ω_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ω z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  let G : ℂ → ℂ := fun z ↦ 2 / (1 - ω z)
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    (differentiableOn_const 2).div ((differentiableOn_const 1).sub hω.differentiableOn) h1ω_ne
  have hG_an : AnalyticAt ℂ G 0 := hG_diff.analyticAt (Metric.ball_mem_nhds 0 one_pos)
  have hp_trunc : p =ᶠ[𝓝 (0 : ℂ)] fun z ↦
      1 + 2 * ω z + 2 * (ω z) ^ 2 + 2 * (ω z) ^ 3 + 2 * (ω z) ^ 4 + (ω z) ^ 5 * G z := by
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with z hz
    rw [hp z hz]
    dsimp only [G]
    field_simp [h1ω_ne z hz]
    ring
  obtain ⟨hp1, hp2, hp3, hp4⟩ :=
    coeffs_one_to_four_of_eventuallyEq_trunc hω 2 2 2 2 hG_an hp_trunc
  refine ⟨hp1, ?_, ?_, ?_⟩
  · rw [hp2]; ring
  · rw [hp3]; ring
  · rw [hp4]; ring

/-- Fifth Taylor coefficient formula for a normalized analytic function `f` whose difference
quotient `dslope f 0` satisfies `dslope f 0 z = 1 / ((1 - ω z) * (1 - lam * ω z))` on
`Metric.ball (0 : ℂ) 1` for a Schwarz map `ω` and real parameter `0 ≤ lam ≤ 1`. -/
theorem fifthCoeff_of_eq_subord {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (hω : IsSchwarzMap ω)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = 1 / ((1 - ω z) * (1 - (lam : ℂ) * ω z))) :
    iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ) =
      (1 + (lam : ℂ)) * (iteratedDeriv 4 ω 0 / 24) +
        2 * (1 + (lam : ℂ) + (lam : ℂ) ^ 2) * deriv ω 0 * (iteratedDeriv 3 ω 0 / 6) +
        (1 + (lam : ℂ) + (lam : ℂ) ^ 2) * (iteratedDeriv 2 ω 0 / 2) ^ 2 +
        3 * (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3) * (deriv ω 0) ^ 2 *
          (iteratedDeriv 2 ω 0 / 2) +
        (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 + (lam : ℂ) ^ 4) *
          (deriv ω 0) ^ 4 := by
  have hlam_norm : ‖(lam : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hlam0]
    exact hlam1
  have h1ω_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ω z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
  have h1lω_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (lam : ℂ) * ω z ≠ 0 := fun z hz ↦ by
    have hlt : ‖(lam : ℂ) * ω z‖ < 1 := by
      rw [norm_mul]
      calc ‖(lam : ℂ)‖ * ‖ω z‖ ≤ 1 * ‖ω z‖ :=
            mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg _)
        _ < 1 := by simpa using mem_ball_zero_iff.mp (hω.mapsTo hz)
    exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  let L : ℂ := (lam : ℂ)
  let σ₁ : ℂ := 1 + L
  let σ₂ : ℂ := 1 + L + L ^ 2
  let σ₃ : ℂ := 1 + L + L ^ 2 + L ^ 3
  let σ₄ : ℂ := 1 + L + L ^ 2 + L ^ 3 + L ^ 4
  let σ₅ : ℂ := 1 + L + L ^ 2 + L ^ 3 + L ^ 4 + L ^ 5
  let G : ℂ → ℂ := fun z ↦ (σ₅ - L * σ₄ * ω z) / ((1 - ω z) * (1 - L * ω z))
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    ((differentiableOn_const σ₅).sub
      ((differentiableOn_const (L * σ₄)).mul hω.differentiableOn)).div
      (((differentiableOn_const 1).sub hω.differentiableOn).mul
        ((differentiableOn_const 1).sub ((differentiableOn_const L).mul hω.differentiableOn)))
      fun z hz ↦ mul_ne_zero (h1ω_ne z hz) (h1lω_ne z hz)
  have hG_an : AnalyticAt ℂ G 0 := hG_diff.analyticAt (Metric.ball_mem_nhds 0 one_pos)
  have hq_trunc : dslope f 0 =ᶠ[𝓝 (0 : ℂ)] fun z ↦
      1 + σ₁ * ω z + σ₂ * (ω z) ^ 2 + σ₃ * (ω z) ^ 3 + σ₄ * (ω z) ^ 4 + (ω z) ^ 5 * G z := by
    filter_upwards [Metric.ball_mem_nhds 0 one_pos] with z hz
    have hden : (1 - ω z) * (1 - (lam : ℂ) * ω z) ≠ 0 :=
      mul_ne_zero (h1ω_ne z hz) (h1lω_ne z hz)
    rw [hsub z hz]
    dsimp only [G, σ₁, σ₂, σ₃, σ₄, σ₅, L]
    calc 1 / ((1 - ω z) * (1 - (lam : ℂ) * ω z))
        = ((1 - ω z) * (1 - (lam : ℂ) * ω z) *
              (1 + (1 + (lam : ℂ)) * ω z + (1 + (lam : ℂ) + (lam : ℂ) ^ 2) * ω z ^ 2 +
                (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3) * ω z ^ 3 +
                (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 + (lam : ℂ) ^ 4) * ω z ^ 4) +
            ω z ^ 5 * ((1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 +
                (lam : ℂ) ^ 4 + (lam : ℂ) ^ 5) -
              (lam : ℂ) * (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 + (lam : ℂ) ^ 4) *
                ω z)) / ((1 - ω z) * (1 - (lam : ℂ) * ω z)) := by
          congr 1; ring
      _ = 1 + (1 + (lam : ℂ)) * ω z + (1 + (lam : ℂ) + (lam : ℂ) ^ 2) * ω z ^ 2 +
            (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3) * ω z ^ 3 +
            (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 + (lam : ℂ) ^ 4) * ω z ^ 4 +
            ω z ^ 5 * (((1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 +
                (lam : ℂ) ^ 4 + (lam : ℂ) ^ 5) -
              (lam : ℂ) * (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 + (lam : ℂ) ^ 4) *
                ω z) / ((1 - ω z) * (1 - (lam : ℂ) * ω z))) := by
          rw [add_div, mul_div_cancel_left₀ _ hden, mul_div_assoc]
  have hq4 := (coeffs_one_to_four_of_eventuallyEq_trunc hω σ₁ σ₂ σ₃ σ₄ hG_an hq_trunc).2.2.2
  rw [taylorCoeff_succ_eq_dslope_of_isNormalizedAnalytic hf 4]
  change iteratedDeriv 4 (dslope f 0) 0 / 24 = _
  rw [hq4]

/-- Fifth Taylor coefficient of the extremal function `z ↦ z / ((1 + z) * (1 + lam * z))`
for `0 ≤ lam ≤ 1`. -/
theorem fifthCoeff_extremal_formula {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    iteratedDeriv 5 (fun z : ℂ ↦ z / ((1 + z) * (1 + (lam : ℂ) * z))) 0 / (Nat.factorial 5 : ℂ) =
      1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 + (lam : ℂ) ^ 4 := by
  have hlam_norm : ‖(lam : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hlam0]
    exact hlam1
  let ω : ℂ → ℂ := fun z ↦ -z
  let f : ℂ → ℂ := fun z ↦ z / ((1 + z) * (1 + (lam : ℂ) * z))
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨differentiableOn_id.neg, fun z hz ↦ by simpa [ω] using hz, neg_zero⟩
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz ↦ by
    have h := (isUnit_one_sub_of_norm_lt_one (by simpa [ω] using hz : ‖-z‖ < 1)).ne_zero
    simpa [sub_neg_eq_add] using h
  have h1lz_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (lam : ℂ) * z ≠ 0 := fun z hz ↦ by
    have hlt : ‖-((lam : ℂ) * z)‖ < 1 := by
      rw [norm_neg, norm_mul]
      calc ‖(lam : ℂ)‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg _)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    have h := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    simpa [sub_neg_eq_add] using h
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.div
      (((differentiableOn_const 1).add differentiableOn_id).mul
        ((differentiableOn_const 1).add
          ((differentiableOn_const (lam : ℂ)).mul differentiableOn_id)))
      fun z hz ↦ mul_ne_zero (h1z_ne z hz) (h1lz_ne z hz)
  have hf_deriv : deriv f 0 = 1 := by
    have hden_d : HasDerivAt (fun z : ℂ ↦ (1 + z) * (1 + (lam : ℂ) * z))
        (1 * 1 + 1 * (lam : ℂ)) 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ ↦ 1 + (lam : ℂ) * z) (lam : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (lam : ℂ)).const_add (1 : ℂ)
      simpa using h1.fun_mul h2
    have hf_d : HasDerivAt f ((1 * ((1 + 0) * (1 + (lam : ℂ) * 0)) -
        0 * (1 * 1 + 1 * (lam : ℂ))) / ((1 + 0) * (1 + (lam : ℂ) * 0)) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℂ)).div hden_d (by simp)
    simpa using hf_d.deriv
  have hf : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hf_deriv⟩
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = 1 / ((1 - ω z) * (1 - (lam : ℂ) * ω z)) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0
      simp [ω, dslope_same, hf_deriv]
    · rw [hf.dslope_eq_div hz0]
      dsimp only [f, ω]
      field_simp [hz0, h1z_ne z hz, h1lz_ne z hz]
      ring
  have hres := fifthCoeff_of_eq_subord hf hω hlam0 hlam1 hsub
  have hc1 : deriv ω 0 = -1 := by simp [ω]
  have hc_ge2 (k : ℕ) (hk : 2 ≤ k) : iteratedDeriv k ω 0 = 0 := by
    dsimp only [ω]
    rw [iteratedDeriv_fun_neg (f := fun z : ℂ ↦ z), iteratedDeriv_fun_id_zero]
    simp [Nat.ne_of_gt hk]
  rw [hc1, hc_ge2 2 le_rfl, hc_ge2 3 (by decide), hc_ge2 4 (by decide)] at hres
  rw [hres]
  ring

end Papers.arxiv_2011_08700
