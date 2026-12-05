module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05978.FresnelKernel

/-!
# Type-3 and Type-1 NUFFT Factorizations for Fresnel Diffraction

This module formalizes the fast quadratic-phase NUFFT factorizations from Section 2 of
`arXiv:2010.05978v2`, together with the $2\pi$-modular principal-angle wrapping used in both
Section 2.2 and Section 3.2.

## Main declarations

- `Papers.arxiv_2010_05978.fresnelDirectSum`,
  `Papers.arxiv_2010_05978.nufftPrephaseStrength`,
  `Papers.arxiv_2010_05978.nufftType3Sum`,
  `Papers.arxiv_2010_05978.fresnelType3Eval`,
  `Papers.arxiv_2010_05978.fresnelType3Eval_eq_direct`,
  `Papers.arxiv_2010_05978.norm_fresnelType3Approx_sub_direct_le`
- `Papers.arxiv_2010_05978.centeredGridPoint`, `Papers.arxiv_2010_05978.nufftType1Freq`,
  `Papers.arxiv_2010_05978.nufftType1Sum`,
  `Papers.arxiv_2010_05978.nufftType3Sum_centeredGridPoint_eq`,
  `Papers.arxiv_2010_05978.fresnelType1Eval_eq_direct`,
  `Papers.arxiv_2010_05978.principalAngle`,
  `Papers.arxiv_2010_05978.existsUnique_principalAngle`,
  `Papers.arxiv_2010_05978.nufftType1Sum_fold`,
  `Papers.arxiv_2010_05978.principalAngle_nufftType1Freq_eq_self`,
  `Papers.arxiv_2010_05978.nufftType1_translatedGrid_eq`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`):
- Section 2, Eqs. `(4)`–`(5)` and Section 2.1, Eqs. `(7)`–`(9)`:
  `fresnelDirectSum`, `nufftPrephaseStrength`, `nufftType3Sum`, `fresnelType3Eval`,
  `fresnelType3Eval_eq_direct`, `norm_fresnelType3Approx_sub_direct_le`.
- Section 2.2: `centeredGridPoint`, `nufftType1Freq`, `nufftType1Sum`,
  `nufftType3Sum_centeredGridPoint_eq`, `fresnelType1Eval_eq_direct`, `principalAngle`,
  `nufftType1Sum_fold`, `principalAngle_nufftType1Freq_eq_self`, `nufftType1_translatedGrid_eq`.
- Section 3.2 (principal-angle definition): `principalAngle`, `existsUnique_principalAngle`.
-/

public section

noncomputable section

open Complex Set
open scoped Real

namespace Papers.arxiv_2010_05978

/-! ### Type-3 NUFFT factorization for arbitrary targets (Section 2.1) -/

/-- Direct areal quadrature Fresnel sum over nodes `x : Fin N → ℂ` and weights `w : Fin N → ℝ`
at target `ζ : ℂ` (Eq. `(7)` of `arXiv:2010.05978v2`; cf. Eqs. `(4)`–`(5)`). -/
def fresnelDirectSum {N : ℕ} (lam z : ℝ) (x : Fin N → ℂ) (w : Fin N → ℝ) (ζ : ℂ) : ℂ :=
  (1 / (Complex.I * lam * z)) * ∑ j : Fin N, fresnelKernel lam z ζ (x j) * (w j : ℂ)

theorem fresnelDirectSum_def {N : ℕ} (lam z : ℝ) (x : Fin N → ℂ) (w : Fin N → ℝ) (ζ : ℂ) :
    fresnelDirectSum lam z x w ζ =
      (1 / (Complex.I * lam * z)) * ∑ j : Fin N, fresnelKernel lam z ζ (x j) * (w j : ℂ) := by
  rfl

@[simp, grind =]
theorem fresnelDirectSum_apply {N : ℕ} (lam z : ℝ) (x : Fin N → ℂ) (w : Fin N → ℝ) (ζ : ℂ) :
    fresnelDirectSum lam z x w ζ =
      (1 / (Complex.I * lam * z)) * ∑ j : Fin N, fresnelKernel lam z ζ (x j) * (w j : ℂ) := by
  rfl

/-- Pre-phased NUFFT source strengths $c_j = \exp(\frac{i\pi}{\lambda z}(x_j^2 + y_j^2)) w_j$
(Section 2.1, Step 1). -/
def nufftPrephaseStrength (lam z : ℝ) (x : ℂ) (w : ℝ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq x) * (w : ℂ)

theorem nufftPrephaseStrength_def (lam z : ℝ) (x : ℂ) (w : ℝ) :
    nufftPrephaseStrength lam z x w =
      Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq x) * (w : ℂ) := by
  rfl

/-- Evaluation formula for `nufftPrephaseStrength`. -/
theorem nufftPrephaseStrength_apply (lam z : ℝ) (x : ℂ) (w : ℝ) :
    nufftPrephaseStrength lam z x w =
      Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq x) * (w : ℂ) := by
  rfl

/-- Norm of `nufftPrephaseStrength` equals `|w|`. -/
@[simp]
theorem norm_nufftPrephaseStrength (lam z : ℝ) (x : ℂ) (w : ℝ) :
    ‖nufftPrephaseStrength lam z x w‖ = |w| := by
  rw [nufftPrephaseStrength_def, norm_mul]
  have hexp : Complex.I * (Real.pi : ℂ) / ((lam : ℂ) * z) * (Complex.normSq x : ℂ) =
      (((Real.pi / (lam * z) * Complex.normSq x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Type-3 2D NUFFT exponential sum $v(\zeta) = \sum_{j} \exp(-\frac{2\pi i}{\lambda z}(\xi x_j
+ \eta y_j)) c_j$ (Eq. `(9)` of `arXiv:2010.05978v2`). -/
def nufftType3Sum {N : ℕ} (lam z : ℝ) (x : Fin N → ℂ) (c : Fin N → ℂ) (ζ : ℂ) : ℂ :=
  ∑ j : Fin N,
    Complex.exp (-2 * Complex.I * Real.pi / ((lam : ℂ) * z) *
      ((ζ.re * (x j).re + ζ.im * (x j).im : ℝ) : ℂ)) * c j

theorem nufftType3Sum_def {N : ℕ} (lam z : ℝ) (x : Fin N → ℂ) (c : Fin N → ℂ) (ζ : ℂ) :
    nufftType3Sum lam z x c ζ =
      ∑ j : Fin N,
        Complex.exp (-2 * Complex.I * Real.pi / ((lam : ℂ) * z) *
          ((ζ.re * (x j).re + ζ.im * (x j).im : ℝ) : ℂ)) * c j := by
  rfl

@[simp, grind =]
theorem nufftType3Sum_apply {N : ℕ} (lam z : ℝ) (x : Fin N → ℂ) (c : Fin N → ℂ) (ζ : ℂ) :
    nufftType3Sum lam z x c ζ =
      ∑ j : Fin N,
        Complex.exp (-2 * Complex.I * Real.pi / ((lam : ℂ) * z) *
          ((ζ.re * (x j).re + ζ.im * (x j).im : ℝ) : ℂ)) * c j := by
  rfl

/-- Post-multiplied Type-3 NUFFT evaluation $\frac{1}{i\lambda z} \exp(\frac{i\pi}{\lambda z}
\|\zeta\|^2) v(\zeta)$ (Section 2.1, Step 3). -/
def fresnelType3Eval (lam z : ℝ) (ζ v : ℂ) : ℂ :=
  (1 / (Complex.I * lam * z)) *
    Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq ζ) * v

theorem fresnelType3Eval_def (lam z : ℝ) (ζ v : ℂ) :
    fresnelType3Eval lam z ζ v =
      (1 / (Complex.I * lam * z)) *
        Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq ζ) * v := by
  rfl

@[simp, grind =]
theorem fresnelType3Eval_apply (lam z : ℝ) (ζ v : ℂ) :
    fresnelType3Eval lam z ζ v =
      (1 / (Complex.I * lam * z)) *
        Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq ζ) * v := by
  rfl

/-- **Exact quadratic-phase NUFFT factorization** (Eqs. `(7)`–`(9)`): the three-step Type-3 NUFFT
evaluation equals the direct quadrature Fresnel sum identically. -/
theorem fresnelType3Eval_eq_direct {N : ℕ} (lam z : ℝ) (x : Fin N → ℂ) (w : Fin N → ℝ) (ζ : ℂ) :
    fresnelType3Eval lam z ζ
        (nufftType3Sum lam z x (fun j ↦ nufftPrephaseStrength lam z (x j) (w j)) ζ) =
      fresnelDirectSum lam z x w ζ := by
  rw [fresnelType3Eval_apply, nufftType3Sum_apply, fresnelDirectSum_apply, mul_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nufftPrephaseStrength_def, fresnelKernel_def]
  have hnsq : (Complex.normSq (ζ - x j) : ℂ) =
      (Complex.normSq ζ : ℂ) - 2 * ((ζ.re * (x j).re + ζ.im * (x j).im : ℝ) : ℂ) +
        (Complex.normSq (x j) : ℂ) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    push_cast; ring
  have hexp_mul :
      Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq ζ) *
        (Complex.exp (-2 * Complex.I * Real.pi / ((lam : ℂ) * z) *
          ((ζ.re * (x j).re + ζ.im * (x j).im : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq (x j)) *
            (w j : ℂ))) =
      Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq (ζ - x j)) *
        (w j : ℂ) := by
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, hnsq]
    congr 2; ring
  exact hexp_mul

/-- Tolerance propagation bound (Section 2.1): if an approximate Type-3 NUFFT output `v_hat`
satisfies `‖v_hat - v‖ ≤ ε * ∑ j, |w j|`, then the post-multiplied field differs from
`fresnelDirectSum` by at most `(ε / |lam * z|) * ∑ j, |w j|`. -/
theorem norm_fresnelType3Approx_sub_direct_le {N : ℕ} {lam z ε : ℝ}
    (x : Fin N → ℂ) (w : Fin N → ℝ) (ζ v_hat : ℂ)
    (hv : ‖v_hat - nufftType3Sum lam z x (fun j ↦ nufftPrephaseStrength lam z (x j) (w j)) ζ‖ ≤
      ε * ∑ j : Fin N, |w j|) :
    ‖fresnelType3Eval lam z ζ v_hat - fresnelDirectSum lam z x w ζ‖ ≤
      (ε / |lam * z|) * ∑ j : Fin N, |w j| := by
  set v := nufftType3Sum lam z x (fun j ↦ nufftPrephaseStrength lam z (x j) (w j)) ζ
  rw [← fresnelType3Eval_eq_direct lam z x w ζ]
  have hsub : fresnelType3Eval lam z ζ v_hat - fresnelType3Eval lam z ζ v =
      (1 / (Complex.I * lam * z)) *
        Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq ζ) * (v_hat - v) := by
    simp only [fresnelType3Eval_apply]; ring
  rw [hsub, norm_mul, norm_mul]
  have hpref : ‖(1 : ℂ) / (Complex.I * lam * z)‖ = 1 / |lam * z| := by
    rw [one_div, norm_inv, mul_assoc, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, one_div]
  have hexp : ‖Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * Complex.normSq ζ)‖ = 1 := by
    have he : Complex.I * (Real.pi : ℂ) / ((lam : ℂ) * (z : ℂ)) * (Complex.normSq ζ : ℂ) =
        (((Real.pi / (lam * z) * Complex.normSq ζ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [he, Complex.norm_exp_ofReal_mul_I]
  rw [hpref, hexp, mul_one]
  calc (1 / |lam * z|) * ‖v_hat - v‖
      ≤ (1 / |lam * z|) * (ε * ∑ j : Fin N, |w j|) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (ε / |lam * z|) * ∑ j : Fin N, |w j| := by ring

/-! ### Type-1 NUFFT reduction for gridded targets and modular folding (Section 2.2) -/

/-- Centered regular Cartesian grid point `(h * k₁, h * k₂)` (Section 2.2). -/
def centeredGridPoint (h : ℝ) (k₁ k₂ : ℤ) : ℂ := ⟨h * k₁, h * k₂⟩

theorem centeredGridPoint_def (h : ℝ) (k₁ k₂ : ℤ) :
    centeredGridPoint h k₁ k₂ = ⟨h * k₁, h * k₂⟩ := by rfl

@[simp, grind =]
theorem centeredGridPoint_re (h : ℝ) (k₁ k₂ : ℤ) : (centeredGridPoint h k₁ k₂).re = h * k₁ := by
  rw [centeredGridPoint_def]

@[simp, grind =]
theorem centeredGridPoint_im (h : ℝ) (k₁ k₂ : ℤ) : (centeredGridPoint h k₁ k₂).im = h * k₂ := by
  rw [centeredGridPoint_def]

/-- Rescaled NUFFT Type-1 frequency $(\tilde{x}, \tilde{y}) = \frac{2\pi h}{\lambda z} (x, y)$
(Section 2.2). -/
def nufftType1Freq (h lam z : ℝ) (x : ℂ) : ℂ :=
  ((2 * Real.pi * h / (lam * z)) : ℝ) • x

theorem nufftType1Freq_def (h lam z : ℝ) (x : ℂ) :
    nufftType1Freq h lam z x = ((2 * Real.pi * h / (lam * z)) : ℝ) • x := by rfl

@[simp, grind =]
theorem nufftType1Freq_re (h lam z : ℝ) (x : ℂ) :
    (nufftType1Freq h lam z x).re = 2 * Real.pi * h / (lam * z) * x.re := by
  rw [nufftType1Freq_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

@[simp, grind =]
theorem nufftType1Freq_im (h lam z : ℝ) (x : ℂ) :
    (nufftType1Freq h lam z x).im = 2 * Real.pi * h / (lam * z) * x.im := by
  rw [nufftType1Freq_def, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]

/-- Type-1 2D NUFFT exponential sum $\sum_j \exp(-i(k_1 \tilde{x}_j + k_2 \tilde{y}_j)) c_j$
(Section 2.2). -/
def nufftType1Sum {N : ℕ} (x_tilde : Fin N → ℂ) (c : Fin N → ℂ) (k₁ k₂ : ℤ) : ℂ :=
  ∑ j : Fin N,
    Complex.exp (-Complex.I * ((k₁ * (x_tilde j).re + k₂ * (x_tilde j).im : ℝ) : ℂ)) * c j

theorem nufftType1Sum_def {N : ℕ} (x_tilde : Fin N → ℂ) (c : Fin N → ℂ) (k₁ k₂ : ℤ) :
    nufftType1Sum x_tilde c k₁ k₂ =
      ∑ j : Fin N,
        Complex.exp (-Complex.I * ((k₁ * (x_tilde j).re + k₂ * (x_tilde j).im : ℝ) : ℂ)) * c j := by
  rfl

@[simp, grind =]
theorem nufftType1Sum_apply {N : ℕ} (x_tilde : Fin N → ℂ) (c : Fin N → ℂ) (k₁ k₂ : ℤ) :
    nufftType1Sum x_tilde c k₁ k₂ =
      ∑ j : Fin N,
        Complex.exp (-Complex.I * ((k₁ * (x_tilde j).re + k₂ * (x_tilde j).im : ℝ) : ℂ)) * c j := by
  rfl

/-- Exact Type-3 to Type-1 reduction on a centered regular grid (Section 2.2). -/
theorem nufftType3Sum_centeredGridPoint_eq {N : ℕ} (h lam z : ℝ) (x : Fin N → ℂ)
    (c : Fin N → ℂ) (k₁ k₂ : ℤ) :
    nufftType3Sum lam z x c (centeredGridPoint h k₁ k₂) =
      nufftType1Sum (fun j ↦ nufftType1Freq h lam z (x j)) c k₁ k₂ := by
  simp only [nufftType3Sum_apply, nufftType1Sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  simp only [centeredGridPoint_re, centeredGridPoint_im, nufftType1Freq_re, nufftType1Freq_im]
  push_cast
  ring

/-- **Exact Type-1 NUFFT factorization on a centered grid** (Section 2.2, lines 532–551):
evaluating `fresnelType3Eval` on `nufftType1Sum` with rescaled frequencies
`nufftType1Freq h lam z (x j)` recovers `fresnelDirectSum` at `centeredGridPoint h k₁ k₂`. -/
theorem fresnelType1Eval_eq_direct {N : ℕ} (h lam z : ℝ) (x : Fin N → ℂ) (w : Fin N → ℝ)
    (k₁ k₂ : ℤ) :
    fresnelType3Eval lam z (centeredGridPoint h k₁ k₂)
        (nufftType1Sum (fun j ↦ nufftType1Freq h lam z (x j))
          (fun j ↦ nufftPrephaseStrength lam z (x j) (w j)) k₁ k₂) =
      fresnelDirectSum lam z x w (centeredGridPoint h k₁ k₂) := by
  rw [← nufftType3Sum_centeredGridPoint_eq, fresnelType3Eval_eq_direct]

/-- Principal-value wrapping $P(\alpha) \in [-\pi, \pi)$ shifting $\alpha$ by the unique integer
multiple of $2\pi$ landing in $[-\pi, \pi)$ (Sections 2.2 and 3.2). -/
def principalAngle (α : ℝ) : ℝ :=
  α - (2 * Real.pi) * (Int.floor ((α + Real.pi) / (2 * Real.pi)) : ℝ)

theorem principalAngle_def (α : ℝ) :
    principalAngle α = α - (2 * Real.pi) * (Int.floor ((α + Real.pi) / (2 * Real.pi)) : ℝ) := by
  rfl

/-- `principalAngle α` always lies in `[-\pi, \pi)`. -/
theorem principalAngle_mem_Ico (α : ℝ) : principalAngle α ∈ Set.Ico (-Real.pi) Real.pi := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hlo : (Int.floor ((α + Real.pi) / (2 * Real.pi)) : ℝ) ≤ (α + Real.pi) / (2 * Real.pi) :=
    Int.floor_le _
  have hhi : (α + Real.pi) / (2 * Real.pi) <
      (Int.floor ((α + Real.pi) / (2 * Real.pi)) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi] at hlo
  rw [div_lt_iff₀ h2pi] at hhi
  rw [principalAngle_def, Set.mem_Ico]
  constructor <;> linarith

/-- Existence and uniqueness of the integer shift `n : ℤ` placing `α + 2 * π * n ∈ [-π, π)`
(Section 3.2, lines 868–871). -/
theorem existsUnique_principalAngle (α : ℝ) :
    ∃! n : ℤ, α + 2 * Real.pi * (n : ℝ) ∈ Set.Ico (-Real.pi) Real.pi := by
  refine ⟨-Int.floor ((α + Real.pi) / (2 * Real.pi)), ?_, ?_⟩
  · simpa [principalAngle_def, sub_eq_add_neg, mul_neg] using principalAngle_mem_Ico α
  · intro m hm
    have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    rw [Set.mem_Ico] at hm
    have hfl : Int.floor ((α + Real.pi) / (2 * Real.pi)) = -m := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2pi, div_lt_iff₀ h2pi]
      push_cast
      constructor <;> linarith
    omega

/-- `principalAngle α` agrees with `α` itself whenever `α ∈ [-π, π)`. -/
theorem principalAngle_eq_self {α : ℝ} (hα : α ∈ Set.Ico (-Real.pi) Real.pi) :
    principalAngle α = α := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hfl : Int.floor ((α + Real.pi) / (2 * Real.pi)) = 0 := by
    rw [Int.floor_eq_iff, le_div_iff₀ h2pi, div_lt_iff₀ h2pi]
    rcases hα with ⟨h1, h2⟩
    norm_num
    constructor <;> linarith
  simp [principalAngle_def, hfl]

/-- Complex exponential invariance modulo $2\pi$: for every `k : ℤ`,
`cexp (-I * k * principalAngle α) = cexp (-I * k * α)`. -/
theorem cexp_neg_I_mul_principalAngle (k : ℤ) (α : ℝ) :
    Complex.exp (-Complex.I * (k : ℂ) * (principalAngle α : ℂ)) =
      Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) := by
  set n : ℤ := Int.floor ((α + Real.pi) / (2 * Real.pi))
  have hshift : (principalAngle α : ℂ) = (α : ℂ) - (n : ℂ) * (2 * Real.pi) := by
    rw [principalAngle_def]; push_cast; ring
  rw [hshift, mul_sub, Complex.exp_sub]
  have hper : Complex.exp (-Complex.I * (k : ℂ) * ((n : ℂ) * (2 * Real.pi))) = 1 := by
    have hex : -Complex.I * (k : ℂ) * ((n : ℂ) * (2 * Real.pi)) =
        (((-k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast; ring
    rw [hex, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, div_one]

/-- Folding Type-1 NUFFT frequencies modulo $2\pi$ into $[-\pi, \pi)^2$ preserves the Type-1 sum
for every integer grid index `(k₁, k₂) : ℤ × ℤ` (Section 2.2, lines 553–556). -/
theorem nufftType1Sum_fold {N : ℕ} (x_tilde : Fin N → ℂ) (c : Fin N → ℂ) (k₁ k₂ : ℤ) :
    nufftType1Sum
        (fun j ↦ ⟨principalAngle (x_tilde j).re, principalAngle (x_tilde j).im⟩) c k₁ k₂ =
      nufftType1Sum x_tilde c k₁ k₂ := by
  simp only [nufftType1Sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have h1 : Complex.exp (-Complex.I * (k₁ : ℂ) * (principalAngle (x_tilde j).re : ℂ)) =
      Complex.exp (-Complex.I * (k₁ : ℂ) * ((x_tilde j).re : ℂ)) :=
    cexp_neg_I_mul_principalAngle k₁ _
  have h2 : Complex.exp (-Complex.I * (k₂ : ℂ) * (principalAngle (x_tilde j).im : ℂ)) =
      Complex.exp (-Complex.I * (k₂ : ℂ) * ((x_tilde j).im : ℂ)) :=
    cexp_neg_I_mul_principalAngle k₂ _
  have hsplit (a b : ℝ) : Complex.exp (-Complex.I * ((k₁ * a + k₂ * b : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (k₁ : ℂ) * (a : ℂ)) *
        Complex.exp (-Complex.I * (k₂ : ℂ) * (b : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, hsplit, h1, h2]

/-- No-folding Nyquist criterion (Section 2.2, lines 557–560): if `h > 0`, `lam * z > 0`,
and `|x.re|, |x.im| < (lam * z) / (2 * h)` (equivalently for grid width `L = n * h` and
source radius `R`, `n > 2 * L * R / (lam * z)`), then `nufftType1Freq h lam z x` already lies in
`[-π, π)^2` so folding is the identity. -/
theorem principalAngle_nufftType1Freq_eq_self {h lam z : ℝ} (hh : 0 < h) (hκ : 0 < lam * z)
    {x : ℂ} (hx : |x.re| < (lam * z) / (2 * h)) (hy : |x.im| < (lam * z) / (2 * h)) :
    principalAngle (nufftType1Freq h lam z x).re = (nufftType1Freq h lam z x).re ∧
      principalAngle (nufftType1Freq h lam z x).im = (nufftType1Freq h lam z x).im := by
  have hbound : ∀ t : ℝ, |t| < (lam * z) / (2 * h) →
      (2 * Real.pi * h / (lam * z) * t) ∈ Set.Ico (-Real.pi) Real.pi := by
    intro t ht
    rw [abs_lt] at ht
    have hfac : 0 < 2 * Real.pi * h / (lam * z) := by positivity
    have hlo : -Real.pi < 2 * Real.pi * h / (lam * z) * t := by
      have hlt := mul_lt_mul_of_pos_left ht.1 hfac
      have heq : 2 * Real.pi * h / (lam * z) * (-((lam * z) / (2 * h))) = -Real.pi := by
        calc 2 * Real.pi * h / (lam * z) * (-((lam * z) / (2 * h)))
            = -Real.pi * ((2 * h) / (2 * h)) * ((lam * z) / (lam * z)) := by ring
          _ = -Real.pi := by rw [div_self (by positivity), div_self hκ.ne']; ring
      linarith
    have hhi : 2 * Real.pi * h / (lam * z) * t < Real.pi := by
      have hlt := mul_lt_mul_of_pos_left ht.2 hfac
      have heq : 2 * Real.pi * h / (lam * z) * ((lam * z) / (2 * h)) = Real.pi := by
        calc 2 * Real.pi * h / (lam * z) * ((lam * z) / (2 * h))
            = Real.pi * ((2 * h) / (2 * h)) * ((lam * z) / (lam * z)) := by ring
          _ = Real.pi := by rw [div_self (by positivity), div_self hκ.ne']; ring
      linarith
    exact ⟨hlo.le, hhi⟩
  rw [nufftType1Freq_re, nufftType1Freq_im]
  exact ⟨principalAngle_eq_self (hbound x.re hx), principalAngle_eq_self (hbound x.im hy)⟩

/-- Generalization to a translated rectangular target grid `(ξ₀ + h₁ * k₁, η₀ + h₂ * k₂)` via
source pre-phasing (Section 2.2, lines 569–572). -/
theorem nufftType1_translatedGrid_eq {N : ℕ} (lam z : ℝ) (ζ₀ : ℂ) (h₁ h₂ : ℝ)
    (x : Fin N → ℂ) (c : Fin N → ℂ) (k₁ k₂ : ℤ) :
    nufftType3Sum lam z x c ⟨ζ₀.re + h₁ * k₁, ζ₀.im + h₂ * k₂⟩ =
      nufftType1Sum
        (fun j ↦ ⟨(nufftType1Freq h₁ lam z (x j)).re, (nufftType1Freq h₂ lam z (x j)).im⟩)
        (fun j ↦ Complex.exp (-2 * Complex.I * Real.pi / ((lam : ℂ) * z) *
          ((ζ₀.re * (x j).re + ζ₀.im * (x j).im : ℝ) : ℂ)) * c j) k₁ k₂ := by
  simp only [nufftType3Sum_apply, nufftType1Sum_apply, nufftType1Freq_re, nufftType1Freq_im]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Papers.arxiv_2010_05978
