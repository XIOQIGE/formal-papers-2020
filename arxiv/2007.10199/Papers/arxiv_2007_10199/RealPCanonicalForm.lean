module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "P-canonical forms and
   Drazin inverses", arXiv:2007.10199 (v5), https://arxiv.org/abs/2007.10199. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2007_10199.DrazinPCanonicalForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Real Trigonometric $\mathcal{P}$-Canonical Forms, Theorem 4.6, Proposition 4.7, Remarks 4.8–4.9

This module formalizes Section 4 (Part 2, `main.tex` lines 457–509) of Mohammed Mouçouf,
*$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`), under standard Lean
axioms:

* Complex-to-real polar and trigonometric identities (`realPolarComplex`,
  `realCosGeomSeq_eq_half_add_conj`, `realSinGeomSeq_eq_sub_conj`,
  `realCosDualGeomSeq_eq_half_add_conj`, `realSinDualGeomSeq_eq_sub_conj`).
* Partition of $\mathcal{S}^*$ over $\mathbb{C}$ into $\widetilde{S} \sqcup \mathcal{S}^+ \sqcup
  \mathcal{S}^-$, $\mathbb{C}$- and $\mathbb{R}$-linear independence of the trigonometric family
  $\mathbb{S} = \widetilde{S} \cup \mathcal{S}^+_1 \cup \mathcal{S}^+_2$, transcendence of
  $\Gamma = (0, 1, 2, \dots)$ over $\mathbb{R}_{\mathbb{S}}$, and $\mathbb{R}$-linear
  independence of the full real basis $\mathcal{S}^\circ \sqcup (\mathbb{S} \times \mathbb{N})$.
* **Theorem 4.6** (`main.tex:486-491`): Drazin inverse evaluation by plugging $-k$ for $k$
  in the geometric part of a real matrix $A \in M_q(\mathbb{R})$ relative to
  $(\mathbb{S}, (\Gamma^i)_{i \ge 0})$.
* **Proposition 4.7** (`main.tex:493-499`): Stirling numbers of the first kind
  ($\Lambda_n = \sum_{k=0}^n \frac{s(n,k)}{n!} \Gamma^k$) and Drazin inverse evaluation by
  plugging $-k$ for $k$ in the geometric part of a real matrix $A \in M_q(\mathbb{R})$ relative to
  $(\mathbb{S}, \mathcal{T})$.
* **Remark 4.8** (`main.tex:500`): the greatest index $i$ with $\mathcal{A}'_i$ nonzero for
  $\lambda_j$ equals $t_j - 1$, matching $\mathcal{A}_i$ in characteristic $0$.
* **Remark 4.9** (`main.tex:502-509`): $\mathcal{A}_0 = \mathcal{A}'_0$ ($A_s = \mathcal{A}'_0(1)$)
  and Stirling change-of-coordinates formulas between $(\mathcal{S}^*, \mathcal{T})$ and
  $(\mathcal{S}^*, \mathcal{H})$ (with the corrected coefficient $i!\, S(j, i)$ in the inverse
  formula; see `Examples.lean` for the $J_3(1)$ counterexample to `main.tex:504`).
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial Matrix

/-! ### Complex-to-real trigonometric sequence identities (`main.tex:458-466, 490`) -/

section RealComplexTrig

/-- The complex number $\lambda = r(\cos\theta + \mathrm{i}\sin\theta) \in \mathbb{C}$ associated
with polar parameters $r > 0$ and $\theta \in (0, \pi)$. -/
noncomputable def realPolarComplex (r θ : ℝ) : ℂ :=
  (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)

theorem realPolarComplex_def (r θ : ℝ) :
    realPolarComplex r θ = (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by rfl

@[simp]
theorem realPolarComplex_re (r θ : ℝ) : (realPolarComplex r θ).re = r * Real.cos θ := by
  simp [realPolarComplex, Complex.cos_ofReal_re, Complex.sin_ofReal_im]

@[simp]
theorem realPolarComplex_im (r θ : ℝ) : (realPolarComplex r θ).im = r * Real.sin θ := by
  simp [realPolarComplex, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

/-- For $r > 0$ and $\theta \in (0, \pi)$, $\lambda = r(\cos\theta + \mathrm{i}\sin\theta)$ lies in
the open upper half-plane $\mathrm{Im}(\lambda) > 0$. -/
theorem im_realPolarComplex_pos {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    0 < (realPolarComplex r θ).im := by
  rw [realPolarComplex_im]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)

theorem realPolarComplex_ne_zero {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    realPolarComplex r θ ≠ 0 := fun h ↦ by
  have him := im_realPolarComplex_pos hr hθ0 hθπ
  rw [h, Complex.zero_im] at him
  exact lt_irrefl 0 him

/-- Every complex number $z \in \mathbb{C}$ with $\mathrm{Im}(z) > 0$ has a unique polar
representation $z = r(\cos\theta + \mathrm{i}\sin\theta)$ with $r > 0$ and $\theta \in (0, \pi)$. -/
theorem existsUnique_polar_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.pi ∧ realPolarComplex p.1 p.2 = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hsum_pos : 0 < z.re ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hz)
  have hr : 0 < r := Real.sqrt_pos.mpr hsum_pos
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt hsum_pos.le
  have hre_lt : |z.re| < r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hz))
  have hdiv_gt : -1 < z.re / r := (lt_div_iff₀ hr).mpr (by linarith [(abs_lt.mp hre_lt).1])
  have hdiv_lt : z.re / r < 1 := (div_lt_iff₀ hr).mpr (by linarith [(abs_lt.mp hre_lt).2])
  let θ : ℝ := Real.arccos (z.re / r)
  have hθ0 : 0 < θ := Real.arccos_pos.mpr hdiv_lt
  have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hdiv_gt
  have hcos : Real.cos θ = z.re / r := Real.cos_arccos hdiv_gt.le hdiv_lt.le
  have hsin : Real.sin θ = z.im / r := by
    rw [Real.sin_arccos, show 1 - (z.re / r) ^ 2 = (z.im / r) ^ 2 by
      field_simp [hr.ne']; linarith [hr_sq], Real.sqrt_sq (div_nonneg hz.le hr.le)]
  have hpol : realPolarComplex r θ = z := by
    apply Complex.ext
    · rw [realPolarComplex_re, hcos, mul_div_cancel₀ _ hr.ne']
    · rw [realPolarComplex_im, hsin, mul_div_cancel₀ _ hr.ne']
  refine ⟨(r, θ), ⟨hr, hθ0, hθπ, hpol⟩, ?_⟩
  rintro ⟨r', θ'⟩ ⟨hr', hθ'0, hθ'π, hpol'⟩
  have hre' : r' * Real.cos θ' = z.re := by simpa using congrArg Complex.re hpol'
  have him' : r' * Real.sin θ' = z.im := by simpa using congrArg Complex.im hpol'
  have hrr' : r' = r := by
    have hsq : r' ^ 2 = r ^ 2 := by
      calc r' ^ 2 = r' ^ 2 * (Real.cos θ' ^ 2 + Real.sin θ' ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (r' * Real.cos θ') ^ 2 + (r' * Real.sin θ') ^ 2 := by ring
        _ = z.re ^ 2 + z.im ^ 2 := by rw [hre', him']
        _ = r ^ 2 := hr_sq.symm
    nlinarith
  subst hrr'
  have hcos' : Real.cos θ' = z.re / r := (eq_div_iff hr.ne').mpr (by linarith)
  have hθeq : θ' = θ := by
    dsimp [θ]; rw [← hcos', Real.arccos_cos hθ'0.le hθ'π.le]
  exact Prod.ext rfl hθeq

/-- Powers of $\lambda = r(\cos\theta + \mathrm{i}\sin\theta)$ satisfy
$\lambda^k = r^k(\cos(k\theta) + \mathrm{i}\sin(k\theta))$. -/
theorem realPolarComplex_pow (r θ : ℝ) (k : ℕ) :
    realPolarComplex r θ ^ k =
      (r ^ k : ℂ) * ((Real.cos ((k : ℝ) * θ) : ℂ) + (Real.sin ((k : ℝ) * θ) : ℂ) * Complex.I) := by
  have hexp : realPolarComplex r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; rfl
  rw [hexp, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
    show (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Powers of $\overline{\lambda}$ satisfy
$\overline{\lambda}^k = r^k(\cos(k\theta) - \mathrm{i}\sin(k\theta))$. -/
theorem star_realPolarComplex_pow (r θ : ℝ) (k : ℕ) :
    starRingEnd ℂ (realPolarComplex r θ) ^ k =
      (r ^ k : ℂ) * ((Real.cos ((k : ℝ) * θ) : ℂ) - (Real.sin ((k : ℝ) * θ) : ℂ) * Complex.I) := by
  rw [← map_pow, realPolarComplex_pow]
  simp only [map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Powers of $\lambda^{-1}$ for $r \ne 0$:
$(\lambda^{-1})^k = r^{-k}(\cos(-k\theta) + \mathrm{i}\sin(-k\theta))$. -/
theorem inv_realPolarComplex_pow {r : ℝ} (hr : r ≠ 0) (θ : ℝ) (k : ℕ) :
    (realPolarComplex r θ)⁻¹ ^ k =
      ((r⁻¹) ^ k : ℂ) *
        ((Real.cos (-((k : ℝ) * θ)) : ℂ) + (Real.sin (-((k : ℝ) * θ)) : ℂ) * Complex.I) := by
  have hinv : (realPolarComplex r θ)⁻¹ = realPolarComplex r⁻¹ (-θ) := by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [realPolarComplex_def, Real.cos_neg, Real.sin_neg,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
        zero_add, Complex.one_re]
      have h1 := Real.cos_sq_add_sin_sq θ
      calc r * Real.cos θ * (r⁻¹ * Real.cos θ) - r * Real.sin θ * (r⁻¹ * -Real.sin θ)
          = (r * r⁻¹) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hr, h1, mul_one]
    · simp only [realPolarComplex_def, Real.cos_neg, Real.sin_neg,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero,
        Complex.one_im]
      ring
  rw [hinv, realPolarComplex_pow, Real.cos_neg, Real.sin_neg]
  simp

/-- Identity (`main.tex:463`, `490`): $[r, \cos(\theta)] = \frac{1}{2}(\pmb{\lambda} +
\pmb{\overline{\lambda}})$ in $\mathcal{C}_{\mathbb{C}}$. -/
theorem realCosGeomSeq_eq_half_add_conj (r θ : ℝ) (k : ℕ) :
    (realCosGeomSeq r θ k : ℂ) =
      (1 / 2 : ℂ) * (geomSeq (realPolarComplex r θ) k +
        geomSeq (starRingEnd ℂ (realPolarComplex r θ)) k) := by
  simp only [realCosGeomSeq_apply, Complex.ofReal_mul, Complex.ofReal_pow, geomSeq_apply,
    realPolarComplex_pow, star_realPolarComplex_pow]
  ring

/-- Identity (`main.tex:464`, `490`): $[r, \sin(\theta)] = \frac{1}{2\mathrm{i}}(\pmb{\lambda} -
\pmb{\overline{\lambda}})$ in $\mathcal{C}_{\mathbb{C}}$. -/
theorem realSinGeomSeq_eq_sub_conj (r θ : ℝ) (k : ℕ) :
    (realSinGeomSeq r θ k : ℂ) =
      ((2 * Complex.I)⁻¹) * (geomSeq (realPolarComplex r θ) k -
        geomSeq (starRingEnd ℂ (realPolarComplex r θ)) k) := by
  simp only [realSinGeomSeq_apply, Complex.ofReal_mul, Complex.ofReal_pow, geomSeq_apply,
    realPolarComplex_pow, star_realPolarComplex_pow]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply ((inv_mul_eq_iff_eq_mul₀ h2I).mpr _).symm
  ring

/-- Dual identity (`main.tex:490`): plugging $-k$ into $[r, \cos(\theta)]$ gives
$(r^{-k}\cos(-k\theta))_{k \ge 0} =
  \frac{1}{2}(\pmb{\lambda}^{-1} + \pmb{\overline{\lambda}}^{-1})$. -/
theorem realCosDualGeomSeq_eq_half_add_conj {r : ℝ} (hr : r ≠ 0) (θ : ℝ) (k : ℕ) :
    (realCosDualGeomSeq r θ k : ℂ) =
      (1 / 2 : ℂ) * (geomSeq (realPolarComplex r θ)⁻¹ k +
        geomSeq (starRingEnd ℂ (realPolarComplex r θ))⁻¹ k) := by
  simp only [realCosDualGeomSeq_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, geomSeq_apply]
  rw [← map_inv₀ (starRingEnd ℂ), ← map_pow (starRingEnd ℂ), inv_realPolarComplex_pow hr]
  simp only [map_mul, map_add, map_pow, map_inv₀, Complex.ofReal_inv, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- Dual identity (`main.tex:490`): plugging $-k$ into $[r, \sin(\theta)]$ gives
$(r^{-k}\sin(-k\theta))_{k \ge 0} = \frac{1}{2\mathrm{i}}(\pmb{\lambda}^{-1} -
\pmb{\overline{\lambda}}^{-1})$. -/
theorem realSinDualGeomSeq_eq_sub_conj {r : ℝ} (hr : r ≠ 0) (θ : ℝ) (k : ℕ) :
    (realSinDualGeomSeq r θ k : ℂ) =
      ((2 * Complex.I)⁻¹) * (geomSeq (realPolarComplex r θ)⁻¹ k -
        geomSeq (starRingEnd ℂ (realPolarComplex r θ))⁻¹ k) := by
  simp only [realSinDualGeomSeq_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, geomSeq_apply]
  rw [← map_inv₀ (starRingEnd ℂ), ← map_pow (starRingEnd ℂ), inv_realPolarComplex_pow hr]
  simp only [map_mul, map_add, map_pow, map_inv₀, Complex.ofReal_inv, Complex.conj_ofReal,
    Complex.conj_I]
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply ((inv_mul_eq_iff_eq_mul₀ h2I).mpr _).symm
  ring

/-- Every real cosine-geometric sequence $[r, \cos(\theta)]$ ($r > 0, \theta \in (0, \pi)$) maps
into $\mathbb{C}_{\mathcal{S}^*}$. -/
theorem ofReal_realCosGeomSeq_mem_geomSubalgebra {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi) :
    (fun k ↦ (realCosGeomSeq r θ k : ℂ)) ∈ geomSubalgebra ℂ := by
  have hlam := realPolarComplex_ne_zero hr hθ0 hθπ
  have heq : (fun k ↦ (realCosGeomSeq r θ k : ℂ)) =
      ((1 / 2 : ℂ) • (geomSubalgebra_basis ℂ (Units.mk0 _ hlam) +
        geomSubalgebra_basis ℂ (Units.mk0 _ (star_ne_zero.mpr hlam))) : geomSubalgebra ℂ) := by
    ext k
    simp only [Subalgebra.coe_smul, Subalgebra.coe_add, Pi.smul_apply, Pi.add_apply,
      geomSubalgebra_basis_apply, Units.val_mk0, Complex.star_def, smul_eq_mul,
      realCosGeomSeq_eq_half_add_conj]
  rw [heq]; exact SetLike.coe_mem _

/-- Every real sine-geometric sequence $[r, \sin(\theta)]$ ($r > 0, \theta \in (0, \pi)$) maps
into $\mathbb{C}_{\mathcal{S}^*}$. -/
theorem ofReal_realSinGeomSeq_mem_geomSubalgebra {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi) :
    (fun k ↦ (realSinGeomSeq r θ k : ℂ)) ∈ geomSubalgebra ℂ := by
  have hlam := realPolarComplex_ne_zero hr hθ0 hθπ
  have heq : (fun k ↦ (realSinGeomSeq r θ k : ℂ)) =
      (((2 * Complex.I)⁻¹) • (geomSubalgebra_basis ℂ (Units.mk0 _ hlam) -
        geomSubalgebra_basis ℂ (Units.mk0 _ (star_ne_zero.mpr hlam))) : geomSubalgebra ℂ) := by
    ext k
    simp only [Subalgebra.coe_smul, Subalgebra.coe_sub, Pi.smul_apply, Pi.sub_apply,
      geomSubalgebra_basis_apply, Units.val_mk0, Complex.star_def, smul_eq_mul,
      realSinGeomSeq_eq_sub_conj]
  rw [heq]; exact SetLike.coe_mem _

end RealComplexTrig

/-! ### Real trigonometric basis $\mathbb{S}$, linear independence, and transcendence
(`main.tex:466-484`) -/

section RealTrigBasis

/-- Index set of positive-radius upper-half-plane polar parameters
$\{(r, \theta) \in \mathbb{R}_{>0} \times (0, \pi)\}$. -/
abbrev UpperPolarParam : Type := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2 ∧ p.2 < Real.pi}

/-- The index set for the real geometric basis
$\mathbb{S} = \widetilde{S} \sqcup \mathcal{S}^+_1 \sqcup \mathcal{S}^+_2$ (`main.tex:466`). -/
abbrev RealTrigIdx : Type := ℝˣ ⊕ (UpperPolarParam ⊕ UpperPolarParam)

/-- The real geometric basis family
$\mathbb{S} = \{\pmb{\lambda} \mid \lambda \in \mathbb{R}^\times\} \cup
\{[r,\cos(\theta)], [r,\sin(\theta)] \mid r > 0, \theta \in (0,
  \pi)\}$ in $\mathcal{C}_{\mathbb{R}}$. -/
noncomputable def realTrigSeq : RealTrigIdx → ℕ → ℝ
  | Sum.inl a => geomSeq (a : ℝ)
  | Sum.inr (Sum.inl p) => realCosGeomSeq p.1.1 p.1.2
  | Sum.inr (Sum.inr p) => realSinGeomSeq p.1.1 p.1.2

@[simp]
theorem realTrigSeq_inl (a : ℝˣ) : realTrigSeq (Sum.inl a) = geomSeq (a : ℝ) := by rfl

@[simp]
theorem realTrigSeq_inr_inl (p : UpperPolarParam) :
    realTrigSeq (Sum.inr (Sum.inl p)) = realCosGeomSeq p.1.1 p.1.2 := by rfl

@[simp]
theorem realTrigSeq_inr_inr (p : UpperPolarParam) :
    realTrigSeq (Sum.inr (Sum.inr p)) = realSinGeomSeq p.1.1 p.1.2 := by rfl

/-- The dual real geometric family obtained by plugging $-k$ for $k$ into `realTrigSeq`:
$\pmb{\lambda}^{-1}$, $(r^{-k}\cos(-k\theta))_{k \ge 0}$, and $(r^{-k}\sin(-k\theta))_{k \ge 0}$. -/
noncomputable def realDualTrigSeq : RealTrigIdx → ℕ → ℝ
  | Sum.inl a => geomSeq ((a : ℝ)⁻¹)
  | Sum.inr (Sum.inl p) => realCosDualGeomSeq p.1.1 p.1.2
  | Sum.inr (Sum.inr p) => realSinDualGeomSeq p.1.1 p.1.2

@[simp]
theorem realDualTrigSeq_inl (a : ℝˣ) : realDualTrigSeq (Sum.inl a) = geomSeq ((a : ℝ)⁻¹) := by rfl

@[simp]
theorem realDualTrigSeq_inr_inl (p : UpperPolarParam) :
    realDualTrigSeq (Sum.inr (Sum.inl p)) = realCosDualGeomSeq p.1.1 p.1.2 := by rfl

@[simp]
theorem realDualTrigSeq_inr_inr (p : UpperPolarParam) :
    realDualTrigSeq (Sum.inr (Sum.inr p)) = realSinDualGeomSeq p.1.1 p.1.2 := by rfl

/-- Partition of $\mathbb{C}^\times$ into $\mathbb{R}^\times$, the open upper half-plane, and the
open lower half-plane (`main.tex:466`). -/
theorem complex_units_trichotomy (z : ℂˣ) :
    (∃ a : ℝˣ, (z : ℂ) = (a : ℝ)) ∨
      (∃ p : UpperPolarParam, (z : ℂ) = realPolarComplex p.1.1 p.1.2) ∨
      (∃ p : UpperPolarParam, (z : ℂ) = starRingEnd ℂ (realPolarComplex p.1.1 p.1.2)) := by
  rcases lt_trichotomy (z : ℂ).im 0 with him | him | him
  · have hconj : 0 < (starRingEnd ℂ (z : ℂ)).im := by simp [him]
    obtain ⟨q, ⟨hr, hθ0, hθπ, hpol⟩, _⟩ := existsUnique_polar_of_im_pos hconj
    refine Or.inr (Or.inr ⟨⟨q, hr, hθ0, hθπ⟩, ?_⟩)
    rw [hpol, starRingEnd_self_apply]
  · left
    have hre : ((z : ℂ).re : ℂ) = (z : ℂ) := Complex.ext rfl (by simp [him])
    have hne : (z : ℂ).re ≠ 0 := fun h ↦ z.ne_zero (by rw [← hre, h, Complex.ofReal_zero])
    exact ⟨Units.mk0 _ hne, hre.symm⟩
  · obtain ⟨q, ⟨hr, hθ0, hθπ, hpol⟩, _⟩ := existsUnique_polar_of_im_pos him
    exact Or.inr (Or.inl ⟨⟨q, hr, hθ0, hθπ⟩, hpol.symm⟩)

/-- **Linear independence of $\mathbb{S}$ over $\mathbb{C}$** (`main.tex:466`): the complexified
family $\mathbb{S} = \widetilde{S} \cup \mathcal{S}^+_1 \cup \mathcal{S}^+_2$ is
$\mathbb{C}$-linearly independent in $\mathcal{C}_{\mathbb{C}}$. -/
theorem linearIndependent_complex_realTrigSeq :
    LinearIndependent ℂ (fun idx : RealTrigIdx ↦ fun k : ℕ ↦ (realTrigSeq idx k : ℂ)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  let uOf : RealTrigIdx → ℂˣ := fun
    | Sum.inl a => Units.map (algebraMap ℝ ℂ).toMonoidHom a
    | Sum.inr (Sum.inl p) => Units.mk0 _ (realPolarComplex_ne_zero p.2.1 p.2.2.1 p.2.2.2)
    | Sum.inr (Sum.inr p) => Units.mk0 _ (realPolarComplex_ne_zero p.2.1 p.2.2.1 p.2.2.2)
  let t : Finset ℂˣ := s.biUnion fun idx ↦ {uOf idx, star (uOf idx)}
  let d : ℂˣ → ℂ := fun z ↦
    (∑ idx ∈ s.filter (fun idx ↦ uOf idx = z),
        c idx * (match idx with
          | Sum.inl _ => (1 : ℂ)
          | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
          | Sum.inr (Sum.inr _) => (2 * Complex.I)⁻¹)) +
      ∑ idx ∈ s.filter (fun idx ↦ star (uOf idx) = z),
        c idx * (match idx with
          | Sum.inl _ => (0 : ℂ)
          | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
          | Sum.inr (Sum.inr _) => -((2 * Complex.I)⁻¹))
  have hsum : ∑ z ∈ t, d z • geomSeq (z : ℂ) = 0 := by
    ext k
    have hck := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck ⊢
    rw [← hck]
    have hsplit : ∀ idx ∈ s,
        c idx * (realTrigSeq idx k : ℂ) =
          (c idx * (match idx with
            | Sum.inl _ => (1 : ℂ)
            | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
            | Sum.inr (Sum.inr _) => (2 * Complex.I)⁻¹)) * geomSeq ((uOf idx : ℂ)) k +
          (c idx * (match idx with
            | Sum.inl _ => (0 : ℂ)
            | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
            | Sum.inr (Sum.inr _) => -((2 * Complex.I)⁻¹))) *
              geomSeq ((star (uOf idx) : ℂ)) k := fun idx _ ↦ by
      rcases idx with a | p | p
      · simp [realTrigSeq, uOf, geomSeq_apply]
      · simp only [realTrigSeq, uOf, Units.val_mk0, Complex.star_def,
          realCosGeomSeq_eq_half_add_conj]; ring
      · simp only [realTrigSeq, uOf, Units.val_mk0, Complex.star_def,
          realSinGeomSeq_eq_sub_conj]; ring
    simp only [d, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ z ∈ t, (∑ idx ∈ s.filter (fun idx ↦ uOf idx = z),
        c idx * (match idx with
          | Sum.inl _ => (1 : ℂ)
          | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
          | Sum.inr (Sum.inr _) => (2 * Complex.I)⁻¹)) * geomSeq (z : ℂ) k =
        ∑ idx ∈ s, (c idx * (match idx with
          | Sum.inl _ => (1 : ℂ)
          | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
          | Sum.inr (Sum.inr _) => (2 * Complex.I)⁻¹)) * geomSeq ((uOf idx : ℂ)) k := by
      have h1' : ∑ z ∈ t, ∑ idx ∈ s.filter (fun idx ↦ uOf idx = z),
          (c idx * (match idx with
            | Sum.inl _ => (1 : ℂ)
            | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
            | Sum.inr (Sum.inr _) => (2 * Complex.I)⁻¹)) * geomSeq ((uOf idx : ℂ)) k =
          ∑ idx ∈ s, (c idx * (match idx with
            | Sum.inl _ => (1 : ℂ)
            | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
            | Sum.inr (Sum.inr _) => (2 * Complex.I)⁻¹)) * geomSeq ((uOf idx : ℂ)) k :=
        Finset.sum_fiberwise_of_maps_to (g := uOf)
          (fun idx hidx ↦ Finset.mem_biUnion.mpr ⟨idx, hidx, by simp⟩) _
      rw [← h1']
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      rw [(Finset.mem_filter.mp hidx).2]
    have h2 : ∑ z ∈ t, (∑ idx ∈ s.filter (fun idx ↦ star (uOf idx) = z),
        c idx * (match idx with
          | Sum.inl _ => (0 : ℂ)
          | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
          | Sum.inr (Sum.inr _) => -((2 * Complex.I)⁻¹))) * geomSeq (z : ℂ) k =
        ∑ idx ∈ s, (c idx * (match idx with
          | Sum.inl _ => (0 : ℂ)
          | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
          | Sum.inr (Sum.inr _) => -((2 * Complex.I)⁻¹))) * geomSeq ((star (uOf idx) : ℂ)) k := by
      have h2' : ∑ z ∈ t, ∑ idx ∈ s.filter (fun idx ↦ star (uOf idx) = z),
          (c idx * (match idx with
            | Sum.inl _ => (0 : ℂ)
            | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
            | Sum.inr (Sum.inr _) => -((2 * Complex.I)⁻¹))) *
              geomSeq ((star (uOf idx) : ℂ)) k =
          ∑ idx ∈ s, (c idx * (match idx with
            | Sum.inl _ => (0 : ℂ)
            | Sum.inr (Sum.inl _) => (1 / 2 : ℂ)
            | Sum.inr (Sum.inr _) => -((2 * Complex.I)⁻¹))) *
              geomSeq ((star (uOf idx) : ℂ)) k :=
        Finset.sum_fiberwise_of_maps_to (g := fun idx ↦ star (uOf idx))
          (fun idx hidx ↦ Finset.mem_biUnion.mpr ⟨idx, hidx, by simp⟩) _
      rw [← h2']
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      rw [← (Finset.mem_filter.mp hidx).2]; rfl
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun idx hidx ↦ (hsplit idx hidx).symm
  have hd0 : ∀ z ∈ t, d z = 0 := (linearIndependent_iff'.mp (linearIndependent_geomSeq ℂ)) t d hsum
  have hu_inj_real : ∀ a b : ℝˣ, uOf (Sum.inl a) = uOf (Sum.inl b) → a = b := fun a b h ↦
    Units.ext (Complex.ofReal_injective (congrArg Units.val h))
  have hu_inj_polar : ∀ p q : UpperPolarParam,
      uOf (Sum.inr (Sum.inl p)) = uOf (Sum.inr (Sum.inl q)) → p = q := fun p q h ↦ by
    have hval : realPolarComplex p.1.1 p.1.2 = realPolarComplex q.1.1 q.1.2 := congrArg Units.val h
    have hu := (existsUnique_polar_of_im_pos (im_realPolarComplex_pos q.2.1 q.2.2.1 q.2.2.2)).unique
      ⟨p.2.1, p.2.2.1, p.2.2.2, hval⟩ ⟨q.2.1, q.2.2.1, q.2.2.2, rfl⟩
    exact Subtype.ext hu
  have hu_real_ne_polar : ∀ (a : ℝˣ) (p : UpperPolarParam),
      uOf (Sum.inl a) ≠ uOf (Sum.inr (Sum.inl p)) := fun a p h ↦ by
    have him := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h
    have him_eq : (0 : ℝ) = p.1.1 * Real.sin p.1.2 := by simpa [uOf] using him
    linarith [mul_pos p.2.1 (Real.sin_pos_of_pos_of_lt_pi p.2.2.1 p.2.2.2)]
  have hu_real_ne_star : ∀ (a : ℝˣ) (p : UpperPolarParam),
      uOf (Sum.inl a) ≠ star (uOf (Sum.inr (Sum.inl p))) := fun a p h ↦ by
    have him := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h
    have him_eq : (0 : ℝ) = -(p.1.1 * Real.sin p.1.2) := by simpa [uOf] using him
    linarith [mul_pos p.2.1 (Real.sin_pos_of_pos_of_lt_pi p.2.2.1 p.2.2.2)]
  have hu_polar_ne_star : ∀ p q : UpperPolarParam,
      uOf (Sum.inr (Sum.inl p)) ≠ star (uOf (Sum.inr (Sum.inl q))) := fun p q h ↦ by
    have him := congrArg (fun u : ℂˣ ↦ (u : ℂ).im) h
    simp [uOf] at him
    linarith [im_realPolarComplex_pos p.2.1 p.2.2.1 p.2.2.2,
      im_realPolarComplex_pos q.2.1 q.2.2.1 q.2.2.2,
      realPolarComplex_im p.1.1 p.1.2, realPolarComplex_im q.1.1 q.1.2]
  intro idx hidx
  rcases idx with a | p | p
  · have hdz := hd0 (uOf (Sum.inl a)) (Finset.mem_biUnion.mpr ⟨Sum.inl a, hidx, by simp⟩)
    have hf1 : s.filter (fun j ↦ uOf j = uOf (Sum.inl a)) = {Sum.inl a} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun h ↦ ⟨h ▸ hidx, by rw [h]⟩⟩
      rcases j with b | q | q
      · rw [hu_inj_real b a heq]
      · exact (hu_real_ne_polar a q heq.symm).elim
      · exact (hu_real_ne_polar a q heq.symm).elim
    have hf2 : s.filter (fun j ↦ star (uOf j) = uOf (Sum.inl a)) = {Sum.inl a} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun h ↦ ⟨h ▸ hidx, by
        rw [h]; exact Units.ext (by simp [uOf])⟩⟩
      rcases j with b | q | q
      · have hst : star (uOf (Sum.inl b)) = uOf (Sum.inl b) := Units.ext (by simp [uOf])
        rw [hst] at heq; rw [hu_inj_real b a heq]
      · exact (hu_real_ne_star a q heq.symm).elim
      · exact (hu_real_ne_star a q heq.symm).elim
    simp only [d, hf1, hf2, Finset.sum_singleton, mul_one, mul_zero, add_zero] at hdz
    exact hdz
  · have hdz1 := hd0 (uOf (Sum.inr (Sum.inl p)))
      (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl p), hidx, by simp⟩)
    have hdz2 := hd0 (star (uOf (Sum.inr (Sum.inl p))))
      (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inl p), hidx, by simp⟩)
    have hf1 : s.filter (fun j ↦ uOf j = uOf (Sum.inr (Sum.inl p))) =
        s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) := by
      refine Finset.filter_congr fun j _ ↦ ?_
      rcases j with b | q | q
      · exact iff_of_false (hu_real_ne_polar b p) (by simp)
      · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
      · simp only [Sum.inr.injEq, reduceCtorEq, Sum.inr.injEq, false_or]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
    have hf2 : s.filter (fun j ↦ star (uOf j) = uOf (Sum.inr (Sum.inl p))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _
      rcases j with b | q | q
      · intro h
        have hst : star (uOf (Sum.inl b)) = uOf (Sum.inl b) := Units.ext (by simp [uOf])
        rw [hst] at h
        exact hu_real_ne_polar b p h
      · exact (hu_polar_ne_star p q).symm
      · exact (hu_polar_ne_star p q).symm
    have hf3 : s.filter (fun j ↦ uOf j = star (uOf (Sum.inr (Sum.inl p)))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _
      rcases j with b | q | q
      · exact hu_real_ne_star b p
      · exact hu_polar_ne_star q p
      · exact hu_polar_ne_star q p
    have hf4 : s.filter (fun j ↦ star (uOf j) = star (uOf (Sum.inr (Sum.inl p)))) =
        s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) := by
      refine Finset.filter_congr fun j _ ↦ ?_
      rcases j with b | q | q
      · exact iff_of_false (fun h ↦ hu_real_ne_polar b p (star_inj.mp h)) (by simp)
      · simp only [star_inj, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
      · simp only [star_inj, Sum.inr.injEq, reduceCtorEq, Sum.inr.injEq, false_or]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
    simp only [d, hf1, hf2, hf3, hf4, Finset.sum_empty, add_zero, zero_add] at hdz1 hdz2
    by_cases hsin : Sum.inr (Sum.inr p) ∈ s
    · have hp2 : s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) =
          {Sum.inr (Sum.inl p), Sum.inr (Sum.inr p)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (· ▸ hidx) (· ▸ hsin), h⟩⟩
      rw [hp2, Finset.sum_pair (by simp)] at hdz1 hdz2
      linear_combination hdz1 + hdz2
    · have hp1 : s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) =
          {Sum.inr (Sum.inl p)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hj, h⟩ ↦ h.resolve_right fun h' ↦ hsin (h' ▸ hj), fun h ↦ ⟨h ▸ hidx, Or.inl h⟩⟩
      rw [hp1, Finset.sum_singleton] at hdz1
      exact (mul_eq_zero.mp hdz1).resolve_right (by norm_num)
  · have hdz1 := hd0 (uOf (Sum.inr (Sum.inr p)))
      (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inr p), hidx, by simp⟩)
    have hdz2 := hd0 (star (uOf (Sum.inr (Sum.inr p))))
      (Finset.mem_biUnion.mpr ⟨Sum.inr (Sum.inr p), hidx, by simp⟩)
    have hf1 : s.filter (fun j ↦ uOf j = uOf (Sum.inr (Sum.inr p))) =
        s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) := by
      refine Finset.filter_congr fun j _ ↦ ?_
      rcases j with b | q | q
      · exact iff_of_false (hu_real_ne_polar b p) (by simp)
      · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
      · simp only [Sum.inr.injEq, reduceCtorEq, Sum.inr.injEq, false_or]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
    have hf2 : s.filter (fun j ↦ star (uOf j) = uOf (Sum.inr (Sum.inr p))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _
      rcases j with b | q | q
      · intro h
        have hst : star (uOf (Sum.inl b)) = uOf (Sum.inl b) := Units.ext (by simp [uOf])
        rw [hst] at h
        exact hu_real_ne_polar b p h
      · exact (hu_polar_ne_star p q).symm
      · exact (hu_polar_ne_star p q).symm
    have hf3 : s.filter (fun j ↦ uOf j = star (uOf (Sum.inr (Sum.inr p)))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _
      rcases j with b | q | q
      · exact hu_real_ne_star b p
      · exact hu_polar_ne_star q p
      · exact hu_polar_ne_star q p
    have hf4 : s.filter (fun j ↦ star (uOf j) = star (uOf (Sum.inr (Sum.inr p)))) =
        s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) := by
      refine Finset.filter_congr fun j _ ↦ ?_
      rcases j with b | q | q
      · exact iff_of_false (fun h ↦ hu_real_ne_polar b p (star_inj.mp h)) (by simp)
      · simp only [star_inj, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
      · simp only [star_inj, Sum.inr.injEq, reduceCtorEq, Sum.inr.injEq, false_or]
        exact ⟨hu_inj_polar q p, fun h ↦ by rw [h]⟩
    simp only [d, hf1, hf2, hf3, hf4, Finset.sum_empty, add_zero, zero_add] at hdz1 hdz2
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    by_cases hcos : Sum.inr (Sum.inl p) ∈ s
    · have hp2 : s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) =
          {Sum.inr (Sum.inl p), Sum.inr (Sum.inr p)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (· ▸ hcos) (· ▸ hidx), h⟩⟩
      rw [hp2, Finset.sum_pair (by simp)] at hdz1 hdz2
      have hdiff : c (Sum.inr (Sum.inr p)) * (2 * (2 * Complex.I)⁻¹) = 0 := by
        linear_combination hdz1 - hdz2
      exact (mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero two_ne_zero (inv_ne_zero h2I))
    · have hp1 : s.filter (fun j ↦ j = Sum.inr (Sum.inl p) ∨ j = Sum.inr (Sum.inr p)) =
          {Sum.inr (Sum.inr p)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hj, h⟩ ↦ h.resolve_left fun h' ↦ hcos (h' ▸ hj), fun h ↦ ⟨h ▸ hidx, Or.inr h⟩⟩
      rw [hp1, Finset.sum_singleton] at hdz1
      exact (mul_eq_zero.mp hdz1).resolve_right (inv_ne_zero h2I)

/-- **Linear independence of $\mathbb{S}$ over $\mathbb{R}$** (`main.tex:466`). -/
theorem linearIndependent_realTrigSeq : LinearIndependent ℝ realTrigSeq := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hcC : ∑ idx ∈ s, (c idx : ℂ) • (fun k : ℕ ↦ (realTrigSeq idx k : ℂ)) = 0 := by
    ext k
    have h := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    exact_mod_cast h
  have h0 := (linearIndependent_iff'.mp linearIndependent_complex_realTrigSeq) s
    (fun idx ↦ (c idx : ℂ)) hcC i hi
  exact Complex.ofReal_eq_zero.mp h0

/-- The $\mathbb{R}$-subspace $\mathbb{R}_{\mathbb{S}}$ spanned by $\mathbb{S}$ in
$\mathcal{C}_{\mathbb{R}}$ (`main.tex:469`). -/
noncomputable def realTrigSubspace : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ (Set.range realTrigSeq)

theorem realTrigSubspace_def : realTrigSubspace = Submodule.span ℝ (Set.range realTrigSeq) := by
  rfl

/-- The $\mathbb{R}$-subalgebra $\mathbb{R}_{\mathbb{S}}$ generated by $\mathbb{S}$ in
$\mathcal{C}_{\mathbb{R}}$ (`main.tex:470`). -/
noncomputable def realTrigSubalgebra : Subalgebra ℝ (ℕ → ℝ) :=
  Algebra.adjoin ℝ (Set.range realTrigSeq)

theorem realTrigSubalgebra_def :
    realTrigSubalgebra = Algebra.adjoin ℝ (Set.range realTrigSeq) := by rfl

/-- Every element of $\mathbb{S}$ maps into $\mathbb{C}_{\mathcal{S}^*}$. -/
theorem ofReal_realTrigSeq_mem_geomSubalgebra (idx : RealTrigIdx) :
    (fun k ↦ (realTrigSeq idx k : ℂ)) ∈ geomSubalgebra ℂ := by
  rcases idx with a | p | p
  · convert geomSeq_mem_geomSubalgebra ℂ (Units.map (algebraMap ℝ ℂ).toMonoidHom a) using 1
    ext k; simp [realTrigSeq, geomSeq_apply]
  · exact ofReal_realCosGeomSeq_mem_geomSubalgebra p.2.1 p.2.2.1 p.2.2.2
  · exact ofReal_realSinGeomSeq_mem_geomSubalgebra p.2.1 p.2.2.1 p.2.2.2

/-- Every element of $\mathbb{R}_{\mathbb{S}}$ maps into $\mathbb{C}_{\mathcal{S}^*}$. -/
theorem ofReal_mem_geomSubalgebra_of_mem_realTrigSubalgebra {g : ℕ → ℝ}
    (hg : g ∈ realTrigSubalgebra) :
    (fun k ↦ (g k : ℂ)) ∈ geomSubalgebra ℂ := by
  let φ : (ℕ → ℝ) →ₐ[ℝ] (ℕ → ℂ) :=
    { toFun := fun u k ↦ (u k : ℂ)
      map_one' := by ext k; simp
      map_mul' := fun _ _ ↦ by ext k; simp
      map_zero' := by ext k; simp
      map_add' := fun _ _ ↦ by ext k; simp
      commutes' := fun _ ↦ by ext k; simp }
  have hle : realTrigSubalgebra ≤ (Subalgebra.restrictScalars ℝ (geomSubalgebra ℂ)).comap φ := by
    rw [realTrigSubalgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨idx, rfl⟩
    exact ofReal_realTrigSeq_mem_geomSubalgebra idx
  exact hle hg

/-- **Transcendence of $\Gamma$ over $\mathbb{R}_{\mathbb{S}}$** (`main.tex:470, 483`): the sequence
$\Gamma = (0, 1, 2, \dots)$ is transcendental over the ring $\mathbb{R}_{\mathbb{S}}$. -/
theorem transcendental_gammaSeq_realTrigSubalgebra :
    Transcendental realTrigSubalgebra (gammaSeq ℝ) := by
  rw [transcendental_iff]; intro p hp
  let liftC : realTrigSubalgebra → geomSubalgebra ℂ := fun g ↦
    ⟨fun k ↦ (g.1 k : ℂ), ofReal_mem_geomSubalgebra_of_mem_realTrigSubalgebra g.2⟩
  let Q : (geomSubalgebra ℂ)[X] :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (liftC (p.coeff i)) * X ^ i
  have hQ : Polynomial.aeval (gammaSeq ℂ) Q = 0 := by
    ext k
    have hk := congrFun hp k
    rw [Polynomial.aeval_eq_sum_range] at hk
    simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Finset.sum_apply, Pi.zero_apply, liftC] at hk ⊢
    have hcast : ((∑ c ∈ Finset.range (p.natDegree + 1),
        (p.coeff c • gammaSeq ℝ ^ c) k : ℝ) : ℂ) = (0 : ℂ) := by
      rw [hk, Complex.ofReal_zero]
    rw [Complex.ofReal_sum] at hcast
    convert hcast using 2 with c
    simp [Subalgebra.smul_def, Complex.ofReal_mul, Complex.ofReal_pow, gammaSeq_apply]
  have hQ0 : Q = 0 := by
    by_contra hne; exact transcendental_gammaSeq_geomSubalgebra ℂ ⟨Q, hne, hQ⟩
  refine AddMonoidAlgebra.ext (DFunLike.coe_injective (_root_.funext fun i ↦ ?_))
  change p.coeff i = AddMonoidAlgebra.coeff 0 i
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : i < p.natDegree + 1
  · have hcoeff : Q.coeff i = liftC (p.coeff i) := by
      rw [← Polynomial.lcoeff_apply]
      dsimp only [Q]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
        (fun hni ↦ (hni (Finset.mem_range.mpr hi)).elim)]
      simp
    rw [hQ0, Polynomial.coeff_zero] at hcoeff
    exact Subtype.ext (funext fun k ↦
      Complex.ofReal_injective (congrFun (congrArg Subtype.val hcoeff.symm) k))
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Linear independence of the full real basis** (`main.tex:483`):
$\mathcal{S}^\circ \sqcup (\mathbb{S} \times \{\Gamma^i\}_{i \in \mathbb{N}})$ is
$\mathbb{R}$-linearly
independent in $\mathcal{C}_{\mathbb{R}}$. -/
theorem linearIndependent_deltaSeq_sum_realTrig_gammaPow :
    LinearIndependent ℝ
      (Sum.elim (deltaSeq ℝ) (fun p : RealTrigIdx × ℕ ↦ realTrigSeq p.1 * (gammaSeq ℝ) ^ p.2)) := by
  rw [linearIndependent_iff']
  intro s c hc
  have hcC : ∑ x ∈ s, (c x : ℂ) •
      (fun k : ℕ ↦ (Sum.elim (deltaSeq ℝ)
        (fun p : RealTrigIdx × ℕ ↦ realTrigSeq p.1 * (gammaSeq ℝ) ^ p.2) x k : ℂ)) = 0 := by
    ext k
    have h := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    exact_mod_cast h
  have hliC : LinearIndependent ℂ (Sum.elim (deltaSeq ℂ)
      (fun p : RealTrigIdx × ℕ ↦
        (fun k : ℕ ↦ (realTrigSeq p.1 k : ℂ)) * (gammaSeq ℂ) ^ p.2)) := by
    let gAlg : RealTrigIdx → geomSubalgebra ℂ := fun idx ↦
      ⟨fun k ↦ (realTrigSeq idx k : ℂ), ofReal_realTrigSeq_mem_geomSubalgebra idx⟩
    let bAlg : ℕ → binomSubalgebra ℂ := fun i ↦
      ⟨(gammaSeq ℂ) ^ i, pow_mem (adjoin_gammaSeq_eq_binomSubalgebra ℂ ▸
        Algebra.subset_adjoin (Set.mem_singleton _)) i⟩
    have hg_li : LinearIndependent ℂ gAlg :=
      ((geomSubalgebra ℂ).toSubmodule.subtype.linearIndependent_iff_of_injOn
        Subtype.val_injective.injOn).mp linearIndependent_complex_realTrigSeq
    have hb_li : LinearIndependent ℂ bAlg := by
      rw [linearIndependent_iff']; intro t d hd j hj
      let P : ℂ[X] := ∑ i ∈ t, Polynomial.C (d i) * X ^ i
      have hP0 : ∀ k : ℕ, P.eval (k : ℂ) = 0 := fun k ↦ by
        have hk : ((binomSubalgebra ℂ).val (∑ i ∈ t, d i • bAlg i)) k = 0 := by
          rw [hd, map_zero]; rfl
        rw [map_sum] at hk
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Subalgebra.coe_val, Pi.pow_apply,
          gammaSeq_apply, smul_eq_mul, bAlg] at hk
        change (Polynomial.evalRingHom (k : ℂ)) P = 0
        rw [map_sum]; simpa [Polynomial.coe_evalRingHom] using hk
      have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
        (Set.infinite_range_of_injective Nat.cast_injective).mono
          (by rintro _ ⟨k, rfl⟩; simp [Polynomial.IsRoot, hP0 k])
      have hcoeff : (Polynomial.lcoeff ℂ j) P = 0 := by rw [hP, map_zero]
      simpa [P, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj]
        using hcoeff
    have hprod_li : LinearIndependent ℂ (fun p : RealTrigIdx × ℕ ↦
        (gAlg p.1 : ℕ → ℂ) * (bAlg p.2 : ℕ → ℂ)) :=
      (linearDisjoint_binomSubalgebra_geomSubalgebra ℂ).symm.linearIndependent_mul_of_flat_left
        hg_li hb_li
    have hsub : Submodule.span ℂ (Set.range (fun p : RealTrigIdx × ℕ ↦
        (gAlg p.1 : ℕ → ℂ) * (bAlg p.2 : ℕ → ℂ))) ≤ geomBinomSubspace ℂ := by
      rw [Submodule.span_le, ← geomBinomSubalgebra_toSubmodule_eq]
      rintro _ ⟨p, rfl⟩
      change (gAlg p.1 : ℕ → ℂ) * (bAlg p.2 : ℕ → ℂ) ∈ geomBinomSubalgebra ℂ
      rw [geomBinomSubalgebra_def]
      exact mul_mem ((le_sup_left : geomSubalgebra ℂ ≤ _) (gAlg p.1).2)
        ((le_sup_right : binomSubalgebra ℂ ≤ _) (bAlg p.2).2)
    rw [linearIndependent_iff']
    intro t d hd x hx
    let tL : Finset ℕ := t.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
    let tR : Finset (RealTrigIdx × ℕ) := t.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have ht_eq : ∑ y ∈ t, d y • Sum.elim (deltaSeq ℂ)
        (fun p : RealTrigIdx × ℕ ↦
          (fun k : ℕ ↦ (realTrigSeq p.1 k : ℂ)) * (gammaSeq ℂ) ^ p.2) y =
        (∑ i ∈ tL, d (Sum.inl i) • deltaSeq ℂ i) +
          ∑ p ∈ tR, d (Sum.inr p) •
            ((gAlg p.1 : ℕ → ℂ) * (bAlg p.2 : ℕ → ℂ)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not t (fun y : ℕ ⊕ RealTrigIdx × ℕ ↦
        Sum.isLeft y) (fun y ↦ d y • Sum.elim (deltaSeq ℂ)
        (fun p : RealTrigIdx × ℕ ↦
          (fun k : ℕ ↦ (realTrigSeq p.1 k : ℂ)) * (gammaSeq ℂ) ^ p.2) y)).symm
      rw [hpart]; congr 1
      · symm
        refine Finset.sum_nbij (Sum.inl : ℕ → ℕ ⊕ RealTrigIdx × ℕ)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hi, rfl⟩)
          (fun _ _ _ _ h ↦ Sum.inl.inj h)
          (fun y hy ↦ by
            obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
            rcases y with i | p
            · exact ⟨i, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hy1), rfl⟩
            · simp at hy2)
          (fun _ _ ↦ rfl)
      · symm
        refine Finset.sum_nbij (Sum.inr : RealTrigIdx × ℕ → ℕ ⊕ RealTrigIdx × ℕ)
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hp, by simp⟩)
          (fun _ _ _ _ h ↦ Sum.inr.inj h)
          (fun y hy ↦ by
            obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
            rcases y with i | p
            · simp at hy2
            · exact ⟨p, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hy1), rfl⟩)
          (fun _ _ ↦ rfl)
    rw [ht_eq] at hd
    have hLmem : ∑ i ∈ tL, d (Sum.inl i) • deltaSeq ℂ i ∈ nonGeomSubspace ℂ :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (deltaSeq_mem_nonGeomSubspace ℂ i)
    have hRmem : ∑ p ∈ tR, d (Sum.inr p) • ((gAlg p.1 : ℕ → ℂ) * (bAlg p.2 : ℕ → ℂ)) ∈
        geomBinomSubspace ℂ :=
      hsub (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
    have hneg : ∑ i ∈ tL, d (Sum.inl i) • deltaSeq ℂ i =
        -(∑ p ∈ tR, d (Sum.inr p) • ((gAlg p.1 : ℕ → ℂ) * (bAlg p.2 : ℕ → ℂ))) :=
      eq_neg_of_add_eq_zero_left hd
    have hL0 : ∑ i ∈ tL, d (Sum.inl i) • deltaSeq ℂ i = 0 :=
      Submodule.disjoint_def.mp (disjoint_nonGeomSubspace_geomBinomSubspace ℂ) _ hLmem
        (hneg ▸ Submodule.neg_mem _ hRmem)
    have hR0 : ∑ p ∈ tR, d (Sum.inr p) • ((gAlg p.1 : ℕ → ℂ) * (bAlg p.2 : ℕ → ℂ)) = 0 := by
      rw [hL0, zero_add] at hd; exact hd
    rcases x with i | p
    · exact (linearIndependent_iff'.mp (linearIndependent_deltaSeq ℂ)) tL
        (fun i ↦ d (Sum.inl i)) hL0 i (Finset.mem_preimage.mpr hx)
    · exact (linearIndependent_iff'.mp hprod_li) tR
        (fun p ↦ d (Sum.inr p)) hR0 p (Finset.mem_preimage.mpr hx)
  intro x hx
  have h0 := (linearIndependent_iff'.mp hliC) s (fun x ↦ (c x : ℂ)) (by
    convert hcC using 2 with y
    ext k; rcases y with i | p
    · by_cases hk : k = i <;> simp [hk]
    · simp [gammaSeq_apply]) x hx
  exact Complex.ofReal_eq_zero.mp h0

end RealTrigBasis

/-! ### Stirling numbers of the first kind (`main.tex:497-498`) -/

section StirlingFirst

/-- Expansion of the descending Pochhammer polynomial in powers of $X$ via signed Stirling
numbers of the first kind:
$\mathrm{descPochhammer}\;R\;n = \sum_{k=0}^n (-1)^{n - k} c(n, k) X^k$. -/
theorem descPochhammer_eq_sum_stirlingFirst {R : Type*} [CommRing R] (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : R) ^ (n - k) * (Nat.stirlingFirst n k : R)) • (X : R[X]) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, ih, mul_sub, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - k) * (Nat.stirlingFirst n k : R)) • (X : R[X]) ^ k * X) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then 0 else (-1 : R) ^ (n + 1 - k) * (Nat.stirlingFirst n (k - 1) : R)) •
            (X : R[X]) ^ k := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [↓reduceIte, zero_smul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
        Nat.add_sub_add_right, smul_mul_assoc, ← pow_succ]
    have h2 : (∑ k ∈ Finset.range (n + 1),
          ((-1 : R) ^ (n - k) * (Nat.stirlingFirst n k : R)) • (X : R[X]) ^ k * (n : R[X])) =
        ∑ k ∈ Finset.range (n + 2),
          ((-1 : R) ^ (n - k) * ((n : R) * (Nat.stirlingFirst n k : R))) • (X : R[X]) ^ k := by
      rw [Finset.sum_range_succ _ (n + 1), Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Algebra.smul_def, ← Polynomial.C_eq_algebraMap]
      rw [mul_right_comm, ← map_natCast Polynomial.C n, ← map_mul Polynomial.C]
      congr 2
      ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases k with _ | k
    · rcases n with _ | n <;> simp
    · have hkn' : k ≤ n := Nat.succ_le_succ_iff.mp hkn
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.stirlingFirst_succ_succ,
        Nat.cast_add, Nat.cast_mul, ← sub_smul]
      congr 1
      by_cases hkn'' : k = n
      · subst hkn''
        rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp
      · have hlt : k < n := lt_of_le_of_ne hkn' hkn''
        have hpow : (-1 : R) ^ (n - k) = -((-1 : R) ^ (n - (k + 1))) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
        rw [Nat.add_sub_add_right, hpow]; ring

/-- Stirling-number-of-the-first-kind expansion (`main.tex:497-498`):
$\Lambda_n = \sum_{k=0}^n \frac{(-1)^{n - k} c(n, k)}{n!} \Gamma^k$ over any field of
characteristic $0$. -/
theorem binomSeq_eq_sum_stirlingFirst_gammaSeq_pow (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    binomSeq F n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.factorial : F)⁻¹ * (-1 : F) ^ (n - k) * (Nat.stirlingFirst n k : F)) •
          (gammaSeq F) ^ k := by
  ext m
  have heval := congrArg (Polynomial.eval (m : F)) (descPochhammer_eq_sum_stirlingFirst (R := F) n)
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    show (∑ k ∈ Finset.range (n + 1),
        ((-1 : F) ^ (n - k) * (Nat.stirlingFirst n k : F)) • (X : F[X]) ^ k).eval (m : F) =
      (Polynomial.evalRingHom (m : F)) _ from rfl, map_sum] at heval
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul, Nat.cast_mul] at heval
  have hfac : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [binomSeq_apply, Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, gammaSeq_apply,
    smul_eq_mul]
  calc (Nat.choose m n : F)
      = (n.factorial : F)⁻¹ * ((n.factorial : F) * (Nat.choose m n : F)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    _ = (n.factorial : F)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          (-1 : F) ^ (n - k) * (Nat.stirlingFirst n k : F) * (m : F) ^ k := by rw [heval]
    _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring

end StirlingFirst

/-! ### Theorem 4.6 and Proposition 4.7 (`main.tex:486-499`) -/

section Theorem46_Proposition47

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Mapping a real matrix to $\mathbb{C}$ commutes with `drazinInverse`. -/
theorem drazinInverse_map_ofReal (A : Matrix n n ℝ) :
    drazinInverse (A.map Complex.ofReal) = (drazinInverse A).map Complex.ofReal := by
  let mφ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix (algebraMap ℝ ℂ)
  change drazinInverse (mφ A) = mφ (drazinInverse A)
  have hD : IsDrazinInverseOf A (drazinInverse A) (drazinIndex A) :=
    (Matrix.isDrazinInvertible A).isDrazinInverseOf_drazinInverse
  have hDC : IsDrazinInverseOf (mφ A) (mφ (drazinInverse A)) (drazinIndex A) := by
    rw [isDrazinInverseOf_iff] at hD ⊢
    refine ⟨?_, ?_, ?_⟩
    · change mφ A * mφ (drazinInverse A) = mφ (drazinInverse A) * mφ A
      rw [← map_mul, ← map_mul]; exact congrArg mφ hD.1.eq
    · rw [← map_mul, ← map_mul]; exact congrArg mφ hD.2.1
    · rw [← map_pow, ← map_mul, ← map_mul]; exact congrArg mφ hD.2.2
  exact ((Matrix.isDrazinInvertible (mφ A)).isDrazinInverseOf_drazinInverse).unique hDC

/-- Mapping a real matrix to $\mathbb{C}$ sends `drazinSpectralIdempotent A` ($\pi_0$) to
`matrixSpectralProj (A.map Complex.ofReal) 0`. -/
theorem matrixSpectralProj_map_ofReal_zero (A : Matrix n n ℝ) :
    matrixSpectralProj (A.map Complex.ofReal) 0 =
      (drazinSpectralIdempotent A).map Complex.ofReal := by
  let mφ : Matrix n n ℝ →+* Matrix n n ℂ := RingHom.mapMatrix (algebraMap ℝ ℂ)
  have hdi : drazinInverse (mφ A) = mφ (drazinInverse A) := drazinInverse_map_ofReal A
  change matrixSpectralProj (mφ A) 0 = mφ (drazinSpectralIdempotent A)
  rw [matrixSpectralProj_zero_eq_drazinSpectralIdempotent (IsAlgClosed.splits _)]
  have hA := (Matrix.isDrazinInvertible A).isDrazinInverseOf_drazinInverse
  have hAC := (Matrix.isDrazinInvertible (mφ A)).isDrazinInverseOf_drazinInverse
  rw [hA.drazinSpectralIdempotent_eq, hAC.drazinSpectralIdempotent_eq, hdi, map_sub, map_one,
    map_mul]

/-- Every element of the real trigonometric basis `realTrigSeq` maps to $\mathbb{C}_{\mathcal{S}^*}$
and satisfies $\theta_{\mathbb{C}}(\mathrm{realTrigSeq}\;idx) = \mathrm{realDualTrigSeq}\;idx$
(`main.tex:409`). -/
theorem thetaAlgEquiv_realTrigSeq (idx : RealTrigIdx) :
    (thetaAlgEquiv ℂ ⟨fun k ↦ (realTrigSeq idx k : ℂ),
      ofReal_realTrigSeq_mem_geomSubalgebra idx⟩ : ℕ → ℂ) =
      fun k ↦ (realDualTrigSeq idx k : ℂ) := by
  rcases idx with a | p | p
  · have heq : (⟨fun k ↦ (realTrigSeq (Sum.inl a) k : ℂ),
        ofReal_realTrigSeq_mem_geomSubalgebra (Sum.inl a)⟩ : geomSubalgebra ℂ) =
        geomSubalgebra_basis ℂ (Units.map (algebraMap ℝ ℂ).toMonoidHom a) :=
      Subtype.ext (by ext k; simp [realTrigSeq, geomSeq_apply, geomSubalgebra_basis_apply])
    rw [heq, thetaAlgEquiv_geomSeq]
    ext k; simp [realDualTrigSeq, geomSeq_apply]
  · have hlam := realPolarComplex_ne_zero p.2.1 p.2.2.1 p.2.2.2
    have heq : (⟨fun k ↦ (realTrigSeq (Sum.inr (Sum.inl p)) k : ℂ),
        ofReal_realTrigSeq_mem_geomSubalgebra (Sum.inr (Sum.inl p))⟩ : geomSubalgebra ℂ) =
        (1 / 2 : ℂ) • (geomSubalgebra_basis ℂ (Units.mk0 _ hlam) +
          geomSubalgebra_basis ℂ (Units.mk0 _ (star_ne_zero.mpr hlam))) :=
      Subtype.ext (by
        ext k
        change (realCosGeomSeq p.1.1 p.1.2 k : ℂ) = _
        rw [realCosGeomSeq_eq_half_add_conj]
        simp only [Subalgebra.coe_smul, Subalgebra.coe_add, Pi.smul_apply, Pi.add_apply,
          geomSubalgebra_basis_apply, Units.val_mk0, Complex.star_def, smul_eq_mul])
    rw [heq, map_smul, map_add, Subalgebra.coe_smul, Subalgebra.coe_add,
      thetaAlgEquiv_geomSeq, thetaAlgEquiv_geomSeq]
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, Units.val_mk0, smul_eq_mul, realDualTrigSeq]
    exact (realCosDualGeomSeq_eq_half_add_conj p.2.1.ne' p.1.2 k).symm
  · have hlam := realPolarComplex_ne_zero p.2.1 p.2.2.1 p.2.2.2
    have heq : (⟨fun k ↦ (realTrigSeq (Sum.inr (Sum.inr p)) k : ℂ),
        ofReal_realTrigSeq_mem_geomSubalgebra (Sum.inr (Sum.inr p))⟩ : geomSubalgebra ℂ) =
        ((2 * Complex.I)⁻¹) • (geomSubalgebra_basis ℂ (Units.mk0 _ hlam) -
          geomSubalgebra_basis ℂ (Units.mk0 _ (star_ne_zero.mpr hlam))) :=
      Subtype.ext (by
        ext k
        change (realSinGeomSeq p.1.1 p.1.2 k : ℂ) = _
        rw [realSinGeomSeq_eq_sub_conj]
        simp only [Subalgebra.coe_smul, Subalgebra.coe_sub, Pi.smul_apply, Pi.sub_apply,
          geomSubalgebra_basis_apply, Units.val_mk0, Complex.star_def, smul_eq_mul])
    rw [heq, map_smul, map_sub, Subalgebra.coe_smul, Subalgebra.coe_sub,
      thetaAlgEquiv_geomSeq, thetaAlgEquiv_geomSeq]
    ext k
    simp only [Pi.smul_apply, Pi.sub_apply, Units.val_mk0, smul_eq_mul, realDualTrigSeq]
    exact (realSinDualGeomSeq_eq_sub_conj p.2.1.ne' p.1.2 k).symm

/-- **Theorem 4.6 (`main.tex:486-491`)**: For any real square matrix $A \in M_q(\mathbb{R})$,
if $\pmb{A}$ has a real $\mathcal{P}$-canonical form relative to $(\mathbb{S}, (\Gamma^i)_{i \ge
0})$
with non-geometric part $V \in \mathbf{M}_q(\mathbb{R}_{\mathcal{S}^\circ})$ and geometric part
$\sum_{i=0}^m \sum_{\alpha \in s} \alpha_k k^i C_{i, \alpha}$ ($\alpha \in \mathbb{S}$,
$C_{i,\alpha} \in M_q(\mathbb{R})$), then plugging $-k$ for $k$ in the geometric part yields
$\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem real_drazinPowerSeq_sub_deltaZero_of_gammaPow_repr (A : Matrix n n ℝ)
    {m : ℕ} {s : Finset RealTrigIdx} {V : ℕ → Matrix n n ℝ}
    (hV : IsMatrixNonGeomSeq V)
    (C : ℕ → RealTrigIdx → Matrix n n ℝ)
    (hrepr : matrixPowerSeq A = fun k ↦ V k +
      ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
        (realTrigSeq α k * ((gammaSeq ℝ) ^ i) k) • C i α) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
        (realDualTrigSeq α k * (-(k : ℝ)) ^ i) • C i α) =
      drazinPowerSeq A - fun k ↦ deltaSeq ℝ 0 k • drazinSpectralIdempotent A := by
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  let AC : Matrix n n ℂ := A.map φ
  have hsplit : (minpoly ℂ AC).Splits :=
    splits_minpoly_of_splits_charpoly (IsAlgClosed.splits _)
  let BC : ℕ → Matrix n n (geomSubalgebra ℂ) := fun i ↦ Matrix.of fun r c ↦
    ∑ α ∈ s, (C i α r c : ℂ) •
      ⟨fun k ↦ (realTrigSeq α k : ℂ), ofReal_realTrigSeq_mem_geomSubalgebra α⟩
  have hVC : IsMatrixNonGeomSeq (fun k ↦ (V k).map φ) := by
    rw [isMatrixNonGeomSeq_iff] at hV ⊢
    intro r c
    obtain ⟨τ, hτ⟩ := mem_nonGeomSubspace_iff_eventually_zero.mp (hV r c)
    exact mem_nonGeomSubspace_iff_eventually_zero.mpr ⟨τ, fun k hk ↦ by simp [φ, hτ k hk]⟩
  let iB : binomSubalgebra ℂ →ₐ[ℂ] geomBinomSubalgebra ℂ :=
    Subalgebra.inclusion (show binomSubalgebra ℂ ≤ geomBinomSubalgebra ℂ by
      rw [geomBinomSubalgebra_def]; exact le_sup_right)
  let iG : geomSubalgebra ℂ →ₐ[ℂ] geomBinomSubalgebra ℂ :=
    Subalgebra.inclusion (show geomSubalgebra ℂ ≤ geomBinomSubalgebra ℂ by
      rw [geomBinomSubalgebra_def]; exact le_sup_left)
  have hGC : IsPurelyGeometricMatrixSeq
      (fun k ↦ ∑ i ∈ Finset.range (m + 1), ((gammaSeq ℂ) ^ i) k • geomMatrixToSeq (BC i) k) := by
    rw [isPurelyGeometricMatrixSeq_iff]; intro r c; rw [isPurelyGeometric_iff]
    rw [← geomBinomSubalgebra_toSubmodule_eq, Subalgebra.mem_toSubmodule]
    let gElem : geomBinomSubalgebra ℂ := ∑ i ∈ Finset.range (m + 1),
      iB ⟨(gammaSeq ℂ) ^ i, pow_mem (adjoin_gammaSeq_eq_binomSubalgebra ℂ ▸
        Algebra.subset_adjoin (Set.mem_singleton _)) i⟩ * iG (BC i r c)
    have hfun : (fun k ↦ (∑ i ∈ Finset.range (m + 1),
          ((gammaSeq ℂ) ^ i) k • geomMatrixToSeq (BC i) k) r c) = (gElem : ℕ → ℂ) := by
      ext k
      change _ = ((geomBinomSubalgebra ℂ).val gElem) k
      dsimp only [gElem]; rw [map_sum]
      simp only [Matrix.sum_apply, Matrix.smul_apply, geomMatrixToSeq_apply, Finset.sum_apply,
        map_mul, Pi.mul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hfun]; exact gElem.2
  have hpowC : matrixPowerSeq AC =
      (fun k ↦ (V k).map φ) +
        fun k ↦ ∑ i ∈ Finset.range (m + 1), ((gammaSeq ℂ) ^ i) k • geomMatrixToSeq (BC i) k := by
    ext k r c
    have hk := congrFun (congrFun (congrFun hrepr k) r) c
    have hACpow : (AC ^ k) r c = ((A ^ k) r c : ℂ) := by
      change ((A.map φ) ^ k) r c = φ ((A ^ k) r c)
      rw [← Matrix.map_pow]; rfl
    simp only [matrixPowerSeq_apply, hACpow, Pi.add_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, geomMatrixToSeq_apply, smul_eq_mul] at hk ⊢
    change φ ((A ^ k) r c) = φ (V k r c) + _
    rw [hk, map_add, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    have hBC : (BC i r c : ℕ → ℂ) k = ∑ α ∈ s, (C i α r c : ℂ) * (realTrigSeq α k : ℂ) := by
      dsimp only [BC]; rw [Matrix.of_apply]
      change ((geomSubalgebra ℂ).val
        (∑ α ∈ s, (C i α r c : ℂ) •
          ⟨fun k ↦ (realTrigSeq α k : ℂ), ofReal_realTrigSeq_mem_geomSubalgebra α⟩)) k = _
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun α _ ↦ by simp
    rw [hBC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Pi.pow_apply, gammaSeq_apply, map_mul, map_pow, map_natCast, Complex.coe_algebraMap,
      φ]
    ring
  have hVC_eq : (fun k ↦ (V k).map φ) = matrixNonGeomPart AC :=
    matrixNonGeomPart_eq_of_decomp hsplit hVC hGC hpowC
  have hreprC : matrixPowerSeq AC = matrixNonGeomPart AC +
      fun k ↦ ∑ i ∈ Finset.range (m + 1), ((gammaSeq ℂ) ^ i) k • geomMatrixToSeq (BC i) k := by
    rw [← hVC_eq]; exact hpowC
  have hdrazC := drazinPowerSeq_sub_deltaZero_of_gammaPow_repr hsplit BC hreprC
  ext k r c
  apply Complex.ofReal_injective
  have hkC := congrFun (congrFun (congrFun hdrazC k) r) c
  have htheta : (∑ i ∈ Finset.range (m + 1),
      (-(k : ℂ)) ^ i • thetaMatrixSeq ℂ n (BC i) k) r c =
      (((∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
        (realDualTrigSeq α k * (-(k : ℝ)) ^ i) • C i α) r c : ℝ) : ℂ) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, thetaMatrixSeq_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : (thetaAlgEquiv ℂ (BC i r c) : ℕ → ℂ) k =
        ∑ α ∈ s, (C i α r c : ℂ) * (realDualTrigSeq α k : ℂ) := by
      dsimp only [BC]; rw [Matrix.of_apply, map_sum]
      change ((geomSubalgebra ℂ).val
        (∑ x ∈ s, (thetaAlgEquiv ℂ) ((C i x r c : ℂ) •
          ⟨fun k ↦ (realTrigSeq x k : ℂ), ofReal_realTrigSeq_mem_geomSubalgebra x⟩))) k = _
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul]
      change (C i α r c : ℂ) * ((thetaAlgEquiv ℂ) _ : ℕ → ℂ) k = _
      rw [thetaAlgEquiv_realTrigSeq α]
    rw [hBi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  have hdi : drazinInverse AC = (drazinInverse A).map φ := drazinInverse_map_ofReal A
  have hAdpow : (drazinPowerSeq AC k) r c = ((drazinPowerSeq A k) r c : ℂ) := by
    simp only [drazinPowerSeq_apply, hdi]
    change (((drazinInverse A).map φ) ^ k) r c = φ (((drazinInverse A) ^ k) r c)
    rw [← Matrix.map_pow]; rfl
  have hsp : matrixSpectralProj AC 0 = (drazinSpectralIdempotent A).map φ :=
    matrixSpectralProj_map_ofReal_zero A
  rw [← htheta, hkC, Pi.sub_apply, Matrix.sub_apply, hAdpow, hsp]
  simp only [Matrix.smul_apply, deltaSeq_apply, Matrix.map_apply]
  dsimp only [φ]
  split_ifs with hk0 <;> simp [hk0]

/-- **Proposition 4.7 (`main.tex:493-499`)**: For any real square matrix $A \in M_q(\mathbb{R})$,
if $\pmb{A}$ has a real $\mathcal{P}$-canonical form relative to $(\mathbb{S}, \mathcal{T})$ with
non-geometric part $V \in \mathbf{M}_q(\mathbb{R}_{\mathcal{S}^\circ})$ and geometric part
$\sum_{i=0}^m \sum_{\alpha \in s} \alpha_k \binom{k}{i} C_{i, \alpha}$ ($\alpha \in \mathbb{S}$,
$C_{i,\alpha} \in M_q(\mathbb{R})$), then plugging $-k$ for $k$ in the geometric part yields
$\pmb{A}_d - \pmb{0}_0 \pi_0$. -/
theorem real_drazinPowerSeq_sub_deltaZero_of_binomSeq_repr (A : Matrix n n ℝ)
    {m : ℕ} {s : Finset RealTrigIdx} {V : ℕ → Matrix n n ℝ}
    (hV : IsMatrixNonGeomSeq V)
    (C : ℕ → RealTrigIdx → Matrix n n ℝ)
    (hrepr : matrixPowerSeq A = fun k ↦ V k +
      ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
        (realTrigSeq α k * binomSeq ℝ i k) • C i α) :
    (fun k : ℕ ↦ ∑ i ∈ Finset.range (m + 1), ∑ α ∈ s,
        (realDualTrigSeq α k * dualBinomSeq ℝ i k) • C i α) =
      drazinPowerSeq A - fun k ↦ deltaSeq ℝ 0 k • drazinSpectralIdempotent A := by
  let D (i j : ℕ) : ℝ :=
    (i.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (i - j) * (Nat.stirlingFirst i j : ℝ)
  let C' : ℕ → RealTrigIdx → Matrix n n ℝ := fun j α ↦
    ∑ i ∈ Finset.Ico j (m + 1), D i j • C i α
  have hrepr_gamma : matrixPowerSeq A = fun k ↦ V k +
      ∑ j ∈ Finset.range (m + 1), ∑ α ∈ s,
        (realTrigSeq α k * ((gammaSeq ℝ) ^ j) k) • C' j α := by
    ext k r c
    have hk := congrFun (congrFun (congrFun hrepr k) r) c
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hk ⊢
    rw [hk]; congr 1
    have hbin : ∀ i ∈ Finset.range (m + 1),
        (∑ α ∈ s, (realTrigSeq α k * binomSeq ℝ i k) * C i α r c) =
        ∑ j ∈ Finset.range (m + 1),
          if j ≤ i then ∑ α ∈ s,
            (realTrigSeq α k * ((gammaSeq ℝ) ^ j) k) * (D i j * C i α r c) else 0 :=
      fun i hi ↦ by
        rw [binomSeq_eq_sum_stirlingFirst_gammaSeq_pow ℝ i, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
          (fun j _ hnj ↦ by
            have hji : ¬ j ≤ i := by rw [Finset.mem_range] at hnj; omega
            simp [hji])]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [hji, ↓reduceIte]
        exact Finset.sum_congr rfl fun α _ ↦ by dsimp [D]; ring
    rw [Finset.sum_congr rfl hbin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun i ↦ j ≤ i) = Finset.Ico j (m + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [C']; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hgamma := real_drazinPowerSeq_sub_deltaZero_of_gammaPow_repr A hV C' hrepr_gamma
  rw [← hgamma]; ext k r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hdual : ∀ i ∈ Finset.range (m + 1),
      (∑ α ∈ s, (realDualTrigSeq α k * dualBinomSeq ℝ i k) * C i α r c) =
      ∑ j ∈ Finset.range (m + 1),
        if j ≤ i then ∑ α ∈ s,
          (realDualTrigSeq α k * (-(k : ℝ)) ^ j) * (D i j * C i α r c) else 0 :=
    fun i hi ↦ by
      have hdb : dualBinomSeq ℝ i k = ∑ j ∈ Finset.range (i + 1), D i j * (-(k : ℝ)) ^ j := by
        have h1 := binomPoly_eval_neg_natCast (F := ℝ) i k
        rw [binomPoly_def, descPochhammer_eq_sum_stirlingFirst, Polynomial.eval_smul,
          show (∑ j ∈ Finset.range (i + 1),
              ((-1 : ℝ) ^ (i - j) * (Nat.stirlingFirst i j : ℝ)) • (X : ℝ[X]) ^ j).eval
                (-(k : ℝ)) =
            (Polynomial.evalRingHom (-(k : ℝ))) _ from rfl, map_sum] at h1
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_pow,
          Polynomial.eval_X, smul_eq_mul, Finset.mul_sum] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [D]; ring
      simp_rw [hdb, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
        (fun j _ hnj ↦ by
          have hji : ¬ j ≤ i := by rw [Finset.mem_range] at hnj; omega
          simp [hji])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hji, ↓reduceIte]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [Finset.sum_congr rfl hdual, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (m + 1)).filter (fun i ↦ j ≤ i) = Finset.Ico j (m + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  dsimp only [C']; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

end Theorem46_Proposition47

/-! ### Remarks 4.8 and 4.9 (`main.tex:500-509`) -/

section Remarks48_49

section MatrixGammaCoeffs

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- The $i$-th matrix coordinate $\mathcal{A}'_i$ of $A$ relative to the power basis
$(\mathcal{S}^*, (\Gamma^j)_{j \ge 0})$ in characteristic $0$:
$\mathcal{A}'_i = \sum_{j = i}^m \frac{(-1)^{j - i} c(j, i)}{j!} \mathcal{A}_j$. -/
noncomputable def matrixGammaPCfCoeff (A : Matrix n n F) (i : ℕ) : ℕ → Matrix n n F :=
  fun k ↦ ∑ j ∈ Finset.Ico i (maxNonzeroMultPred A + 1),
    ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)) •
      matrixPCfCoeff A j k

theorem matrixGammaPCfCoeff_def (A : Matrix n n F) (i : ℕ) (k : ℕ) :
    matrixGammaPCfCoeff A i k =
      ∑ j ∈ Finset.Ico i (maxNonzeroMultPred A + 1),
        ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)) •
          matrixPCfCoeff A j k := by rfl

/-- Each `matrixGammaPCfCoeff A i` has entries in $F_{\mathcal{S}^*}$. -/
theorem isMatrixGeomSeq_matrixGammaPCfCoeff (A : Matrix n n F) (i : ℕ) :
    IsMatrixGeomSeq (matrixGammaPCfCoeff A i) := by
  rw [isMatrixGeomSeq_iff]; intro r c
  have heq : (fun k ↦ matrixGammaPCfCoeff A i k r c) =
      ∑ j ∈ Finset.Ico i (maxNonzeroMultPred A + 1),
        ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)) •
          (fun k ↦ matrixPCfCoeff A j k r c) := by
    ext k; simp [matrixGammaPCfCoeff_def, Matrix.sum_apply, Matrix.smul_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ ((isMatrixGeomSeq_iff.mp (isMatrixGeomSeq_matrixPCfCoeff A j)) r c)

/-- Explicit formula for $\mathcal{A}'_i(k)$ in terms of the nonzero spectrum:
$\mathcal{A}'_i(k) = \sum_{\mu \in \mathrm{spec}^*(A)} \mu^k \pi_\mu
\sum_{j=i}^m \frac{(-1)^{j-i} c(j,i)}{j! \mu^j} (A - \mu I)^j$. -/
theorem matrixGammaPCfCoeff_eq_sum_nonzeroSpectrum (A : Matrix n n F) (i k : ℕ) :
    matrixGammaPCfCoeff A i k =
      ∑ μ ∈ nonzeroSpectrum A, geomSeq μ k •
        ∑ j ∈ Finset.Ico i (maxNonzeroMultPred A + 1),
          ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)) •
            ((μ ^ j)⁻¹ • ((A - Matrix.scalar n μ) ^ j * matrixSpectralProj A μ)) := by
  simp only [matrixGammaPCfCoeff_def, matrixPCfCoeff_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, mul_assoc]
  congr 1
  ring

/-- Over a field of characteristic $0$, the $\pmb{\mu}$-component of `matrixGammaPCfCoeff A i`
vanishes for every $i \ge t_\mu$. -/
theorem gammaCoeff_component_eq_zero_of_ge {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ : F} {i : ℕ} (hi : rootMult A μ ≤ i) :
    (∑ j ∈ Finset.Ico i (maxNonzeroMultPred A + 1),
      ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)) •
        ((μ ^ j)⁻¹ • ((A - Matrix.scalar n μ) ^ j * matrixSpectralProj A μ))) = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : rootMult A μ ≤ j := le_trans hi (Finset.mem_Ico.mp hj).1
  rw [pow_sub_scalar_mul_proj_eq_zero_of_le hsplit hij, smul_zero, smul_zero]

/-- At $i = t_\mu - 1$, the $\pmb{\mu}$-component of `matrixGammaPCfCoeff A i` equals
$\frac{1}{(t_\mu - 1)!\, \mu^{t_\mu - 1}} (A - \mu I_q)^{t_\mu - 1} \pi_\mu \ne 0$. -/
theorem gammaCoeff_component_top_eq {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ : F} (hμ : μ ∈ nonzeroSpectrum A) :
    (∑ j ∈ Finset.Ico (rootMult A μ - 1) (maxNonzeroMultPred A + 1),
      ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - (rootMult A μ - 1)) *
          (Nat.stirlingFirst j (rootMult A μ - 1) : F)) •
        ((μ ^ j)⁻¹ • ((A - Matrix.scalar n μ) ^ j * matrixSpectralProj A μ))) =
      ((((rootMult A μ - 1).factorial : F)⁻¹) •
        ((μ ^ (rootMult A μ - 1))⁻¹ •
          ((A - Matrix.scalar n μ) ^ (rootMult A μ - 1) * matrixSpectralProj A μ))) := by
  set t := rootMult A μ - 1
  have hmem : t ∈ Finset.Ico t (maxNonzeroMultPred A + 1) := by
    rw [Finset.mem_Ico]
    have hsup : t ≤ maxNonzeroMultPred A := by
      rw [maxNonzeroMultPred_def]
      exact Finset.le_sup (f := fun ν ↦ rootMult A ν - 1) hμ
    exact ⟨le_rfl, Nat.lt_succ_of_le hsup⟩
  rw [Finset.sum_eq_single t]
  · simp [Nat.stirlingFirst_self]
  · intro j hj _
    have hgt : rootMult A μ ≤ j := by
      have hpos := rootMult_pos_of_mem (mem_nonzeroSpectrum_iff.mp hμ).2
      have := (Finset.mem_Ico.mp hj).1
      omega
    rw [pow_sub_scalar_mul_proj_eq_zero_of_le hsplit hgt, smul_zero, smul_zero]
  · intro hnot; exact (hnot hmem).elim

/-- **Remark 4.9 (`main.tex:502`)**: in characteristic $0$, the $0$-th coordinate $\mathcal{A}'_0$
relative to $(\mathcal{S}^*, (\Gamma^i)_{i \ge 0})$ satisfies $\mathcal{A}'_0 = \mathcal{A}_0$
identically because $c(j, 0) = 0$ for all $j \ge 1$ and $c(0, 0) = 1$. -/
theorem matrixGammaPCfCoeff_zero_eq (A : Matrix n n F) :
    matrixGammaPCfCoeff A 0 = matrixPCfCoeff A 0 := by
  ext k r c
  rw [matrixGammaPCfCoeff_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    simp
  · intro hnot
    exact (hnot (Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_pos _⟩)).elim

/-- **Remark 4.9 (`main.tex:502`)**: the diagonalizable part of $A$ satisfies
$A_s = \mathcal{A}'_0(1)$. -/
theorem semisimpleMat_eq_matrixGammaPCfCoeff_zero_one {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    semisimpleMat A = matrixGammaPCfCoeff A 0 1 := by
  rw [matrixGammaPCfCoeff_zero_eq, semisimpleMat_eq_matrixPCfCoeff_zero_one hsplit]

/-- **Remark 4.9 (forward coordinate transformation, `main.tex:506`)**: expressing
$\mathcal{A}'_i$ in terms of $\mathcal{A}_0, \dots, \mathcal{A}_m$:
$\mathcal{A}'_i = \sum_{j=0}^m \frac{(-1)^{j-i} c(j, i)}{j!} \mathcal{A}_j$. -/
theorem matrixGammaPCfCoeff_eq_sum_range_stirlingFirst (A : Matrix n n F) (i : ℕ) :
    matrixGammaPCfCoeff A i =
      fun k ↦ ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
        ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)) •
          matrixPCfCoeff A j k := by
  ext k r c
  rw [matrixGammaPCfCoeff_def, Matrix.sum_apply, Matrix.sum_apply]
  have hsub : Finset.Ico i (maxNonzeroMultPred A + 1) ⊆ Finset.range (maxNonzeroMultPred A + 1) :=
    fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  rw [← Finset.sum_subset hsub]
  · intro j hj hnj
    have hlt : j < i := by
      have h1 := Finset.mem_range.mp hj
      rw [Finset.mem_Ico] at hnj
      omega
    rw [Nat.stirlingFirst_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_smul,
      Matrix.zero_apply]

end MatrixGammaCoeffs

section MatrixGammaCharZero

variable {F n : Type*} [Field F] [CharZero F] [Fintype n] [DecidableEq n]

/-- Expansion of the geometric part of $A$ in the power basis
$(\mathcal{S}^*, (\Gamma^i)_{i \ge 0})$: $W(A) = \sum_{i=0}^m \Gamma^i \mathcal{A}'_i$. -/
theorem matrixGeomPart_eq_sum_gammaPow_mul_matrixGammaPCfCoeff (A : Matrix n n F) :
    matrixGeomPart A =
      fun k ↦ ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        ((gammaSeq F) ^ i) k • matrixGammaPCfCoeff A i k := by
  let D (j i : ℕ) : F :=
    (j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)
  ext k r c
  rw [matrixGeomPart_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
        binomSeq F j k * matrixPCfCoeff A j k r c) =
      ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
        ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
          if i ≤ j then ((gammaSeq F) ^ i) k * (D j i * matrixPCfCoeff A j k r c) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [binomSeq_eq_sum_stirlingFirst_gammaSeq_pow F j, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
      (fun i _ hni ↦ by
        have hij : ¬ i ≤ j := by rw [Finset.mem_range] at hni; omega
        simp [hij])]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hij, ↓reduceIte]; dsimp only [D]; ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (maxNonzeroMultPred A + 1)).filter (fun j ↦ i ≤ j) =
      Finset.Ico i (maxNonzeroMultPred A + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, matrixGammaPCfCoeff_def, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, D]

omit [CharZero F] in
/-- Dual matrix expansion identity (`Remark 4.9`, `main.tex:502-509`): expressing $W(A)$ both as
$\sum_i \binom{k}{i} \mathcal{A}_i$ and via $\Gamma^j = \sum_i i! S(j, i) \Lambda_i$. -/
private theorem matrixGammaPCfCoeff_eq_sum_gammaPow_mul (A : Matrix n n F) :
    (fun k ↦ ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        ((gammaSeq F) ^ i) k • matrixGammaPCfCoeff A i k) =
      fun k ↦ ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        binomSeq F i k •
          (∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
            ((i.factorial : F) * (Nat.stirlingSecond j i : F)) • matrixGammaPCfCoeff A j k) := by
  let M := maxNonzeroMultPred A
  ext k r c
  have hgam : ∀ j ∈ Finset.range (M + 1),
      ((gammaSeq F) ^ j) k * matrixGammaPCfCoeff A j k r c =
      ∑ i ∈ Finset.range (M + 1),
        if i ≤ j then binomSeq F i k *
          (((i.factorial : F) * (Nat.stirlingSecond j i : F)) *
            matrixGammaPCfCoeff A j k r c) else 0 := fun j hj ↦ by
    rw [gammaSeq_pow_eq_sum_stirlingSecond_binomSeq F j, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
      (fun i _ hni ↦ by
        have hij : ¬ i ≤ j := by rw [Finset.mem_range] at hni; omega
        simp [hij])]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hij, ↓reduceIte, Nat.cast_mul]; ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl hgam, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
  · have hlt : j < i := Nat.lt_of_not_ge hij
    simp only [hij, ↓reduceIte, Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero,
      zero_mul]

/-- **Remark 4.8 (`main.tex:500`)**: in characteristic $0$, for every nonzero eigenvalue $\mu$,
the greatest index $i$ such that $\pmb{\mu} \Gamma^i$ appears with a nonzero matrix coefficient
in $\mathcal{A}'_i$ equals $t_\mu - 1$, coinciding with the corresponding bound for $\mathcal{T}$
in Corollary 3.6. -/
theorem rootMult_eq_greatest_gammaCoeff_ne_zero {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ : F} (hμ : μ ∈ nonzeroSpectrum A) :
    IsGreatest
      {i : ℕ |
        (∑ j ∈ Finset.Ico i (maxNonzeroMultPred A + 1),
          ((j.factorial : F)⁻¹ * (-1 : F) ^ (j - i) * (Nat.stirlingFirst j i : F)) •
            ((μ ^ j)⁻¹ • ((A - Matrix.scalar n μ) ^ j * matrixSpectralProj A μ))) ≠ 0}
      (rootMult A μ - 1) := by
  have hne : ((μ ^ (rootMult A μ - 1))⁻¹ •
      ((A - Matrix.scalar n μ) ^ (rootMult A μ - 1) * matrixSpectralProj A μ)) ≠ 0 :=
    (rootMult_eq_greatest_geomCoeff_ne_zero hsplit hμ).1
  have hfac : (((rootMult A μ - 1).factorial : F)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  refine ⟨?_, fun i hi ↦ by_contra fun hgt ↦ ?_⟩
  · change _ ≠ 0
    rw [gammaCoeff_component_top_eq hsplit hμ]
    exact fun h0 ↦ hne ((smul_eq_zero.mp h0).resolve_left hfac)
  · have hge : rootMult A μ ≤ i := by
      have hpos := rootMult_pos_of_mem (mem_nonzeroSpectrum_iff.mp hμ).2
      omega
    exact hi (gammaCoeff_component_eq_zero_of_ge hsplit hge)

/-- **Remark 4.9 (corrected inverse coordinate transformation, `main.tex:504`)**: expressing
$\mathcal{A}_i$ in terms of $\mathcal{A}'_0, \dots, \mathcal{A}'_m$:
$\mathcal{A}_i = \sum_{j=0}^m i!\, S(j, i)\, \mathcal{A}'_j$. (The manuscript at `main.tex:504`
misprints $j!\, S(j, i)$ in place of $i!\, S(j, i)$.) -/
theorem matrixPCfCoeff_eq_sum_factorial_stirlingSecond_gammaPCfCoeff (A : Matrix n n F)
    {i : ℕ} (hi : i ≤ maxNonzeroMultPred A) :
    matrixPCfCoeff A i =
      fun k ↦ ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
        ((i.factorial : F) * (Nat.stirlingSecond j i : F)) • matrixGammaPCfCoeff A j k := by
  let W : ℕ → ℕ → Matrix n n F := fun l k ↦
    ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
      ((l.factorial : F) * (Nat.stirlingSecond j l : F)) • matrixGammaPCfCoeff A j k
  have hW : ∀ l ∈ Finset.range (maxNonzeroMultPred A + 1), IsMatrixGeomSeq (W l) := fun l _ ↦ by
    rw [isMatrixGeomSeq_iff]; intro r c
    have heq : (fun k ↦ W l k r c) =
        ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
          ((l.factorial : F) * (Nat.stirlingSecond j l : F)) •
            (fun k ↦ matrixGammaPCfCoeff A j k r c) := by
      ext k; simp [W, Matrix.sum_apply, Matrix.smul_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      ((isMatrixGeomSeq_iff.mp (isMatrixGeomSeq_matrixGammaPCfCoeff A j)) r c)
  have heq_geom :
      (fun k ↦ ∑ i_1 ∈ Finset.range 1, deltaSeq F i_1 k • (0 : Matrix n n F) +
        ∑ l ∈ Finset.range (maxNonzeroMultPred A + 1),
          binomSeq F l k • matrixPCfCoeff A l k) =
      fun k ↦ ∑ i_1 ∈ Finset.range 1, deltaSeq F i_1 k • (0 : Matrix n n F) +
        ∑ l ∈ Finset.range (maxNonzeroMultPred A + 1), binomSeq F l k • W l k := by
    have hinner :
        (fun k ↦ ∑ l ∈ Finset.range (maxNonzeroMultPred A + 1),
          binomSeq F l k • matrixPCfCoeff A l k) =
        fun k ↦ ∑ l ∈ Finset.range (maxNonzeroMultPred A + 1), binomSeq F l k • W l k := by
      rw [← matrixGeomPart_def, matrixGeomPart_eq_sum_gammaPow_mul_matrixGammaPCfCoeff,
        matrixGammaPCfCoeff_eq_sum_gammaPow_mul]
    ext k r c
    have hk := congrFun hinner k
    simp only [smul_zero, Finset.sum_const_zero, zero_add] at hk ⊢
    rw [hk]
  exact (matrixPCf_coeff_unique (fun l _ ↦ isMatrixGeomSeq_matrixPCfCoeff A l) hW heq_geom).2
    i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

end MatrixGammaCharZero

end Remarks48_49

end Papers.arxiv_2007_10199

end
