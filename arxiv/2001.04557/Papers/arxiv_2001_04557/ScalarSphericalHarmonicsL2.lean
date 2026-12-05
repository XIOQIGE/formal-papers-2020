module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.ScalarSphericalHarmonics

/-!
# Halved-Order Addition Theorem and $L^2(\mathbb{S}^2)$ Completeness of Real Spherical Harmonics

Formalizes the halved-order real spherical harmonic addition theorem, exact $L^2(\mathbb{S}^2)$
orthogonality, the normalization discrepancy in Eq. (9), and $L^2(\mathbb{S}^2)$
orthonormality and Hilbert-basis completeness for `SphericalHarmonic.unitCartesianRealHarmonic` from
Section 2.3 and Section 2.4 of Kathryn P. Drake and Grady B. Wright, *A stable algorithm for
divergence-free radial basis functions in the flat limit* (`arXiv:2001.04557v2`).

## Main declarations

* `SphericalHarmonic.halvedOrderWeight`,
  `SphericalHarmonic.sum_halvedOrderWeight_cartesianRealHarmonic_mul`: halved-order weight and real
  spherical harmonic addition theorem.
* `SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_mul`,
  `SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_one_one_sq`,
  `SphericalHarmonic.tsum_unweighted_cartesianRealHarmonic_one_one_ne_self`: exact
  $L^2(\mathbb{S}^2)$ inner products and counterexample to the unweighted expansion in Eq. (9).
* `SphericalHarmonic.unitCartesianRealHarmonic`,
  `SphericalHarmonic.unitCartesianRealHarmonicSphere`,
  `SphericalHarmonic.unitCartesianRealHarmonicLp`,
  `SphericalHarmonic.integral_toSphere_unitCartesianRealHarmonic_mul`,
  `SphericalHarmonic.linearIndependent_unitCartesianRealHarmonicSphere`,
  `SphericalHarmonic.span_unitCartesianRealHarmonicSphere_eq`,
  `SphericalHarmonic.unitCartesianRealHarmonicHilbertBasis`,
  `SphericalHarmonic.hasSum_degree_unitCartesianRealHarmonicLp`: repaired unit-orthonormal real
  spherical harmonics and $L^2(\mathbb{S}^2)$ completeness.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`):
  * Section 2.3, Eq. (9) (line 500): `integral_toSphere_cartesianRealHarmonic_mul`,
    `unitCartesianRealHarmonic`, `integral_toSphere_unitCartesianRealHarmonic_mul`,
    `unitCartesianRealHarmonicHilbertBasis`, `hasSum_degree_unitCartesianRealHarmonicLp`.
  * Section 2.4, Eq. (13) (line 560): `halvedOrderWeight`,
    `sum_halvedOrderWeight_cartesianRealHarmonic_mul`.

## Formalization notes

* Section 2.3, Eqs. (8)–(9) (lines 490–501) of
  `arXiv:2001.04557v2` omit the $\sqrt{2}$ factor for $\nu \ne 0$ in real spherical harmonics
  $Y_\mu^\nu$, giving $\int_{\mathbb{S}^2} (Y_\mu^\nu)^2\,dS = 1/2 \ne 1$ for $\nu \ne 0$.
  Rescaling $\nu \ne 0$ by $\sqrt{2}$ (`unitCartesianRealHarmonic`) restores orthonormality and
  Eq. (9).
-/

@[expose] public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557
open _root_.SphericalHarmonic
open PaperLib.SphericalHarmonic

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

namespace SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Section 3: Halved-Order Real Addition Theorem -/

/-- Order weight for the halved-order spherical harmonic sum $\sideset{}{'}\sum_{\nu=-\mu}^\mu$,
equal to $1 / 2$ at $\nu = 0$ and $1$ for $\nu \ne 0$. -/
def halvedOrderWeight (ν : ℤ) : ℝ :=
  if ν = 0 then 1 / 2 else 1

/-- Definitional unfolding of `SphericalHarmonic.halvedOrderWeight`. -/
lemma halvedOrderWeight_def (ν : ℤ) :
    halvedOrderWeight ν = if ν = 0 then 1 / 2 else 1 := rfl
@[simp, grind =] theorem halvedOrderWeight_zero : halvedOrderWeight 0 = 1 / 2 := rfl
@[simp, grind =] theorem halvedOrderWeight_of_ne_zero {ν : ℤ} (hν : ν ≠ 0) :
    halvedOrderWeight ν = 1 := by simp [halvedOrderWeight_def, hν]
@[simp, grind =] theorem halvedOrderWeight_neg (ν : ℤ) :
    halvedOrderWeight (-ν) = halvedOrderWeight ν := by simp [halvedOrderWeight_def]

/-- Strict positivity of `SphericalHarmonic.halvedOrderWeight` for every order `ν : ℤ`. -/
theorem halvedOrderWeight_pos (ν : ℤ) : 0 < halvedOrderWeight ν := by
  rw [halvedOrderWeight_def]; split_ifs <;> norm_num
private lemma exists_colatitude_of_sphere (x : S2) :
    ∃ θ : ℝ, ∃ φ ∈ Set.Icc 0 π,
      x.1.ofLp = ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] := by
  obtain ⟨θ, _, ψ, hψ, heq⟩ := exists_sphereParam_eq (norm_eq_of_mem_sphere x)
  refine ⟨θ, π / 2 - ψ, ⟨by linarith [hψ.2], by linarith [hψ.1]⟩, ?_⟩
  have hcol := sphereParam_colatitude θ (π / 2 - ψ)
  rw [show π / 2 - (π / 2 - ψ) = ψ by ring, heq] at hcol
  exact congr_arg WithLp.ofLp hcol
/-- **Halved-order real spherical harmonic addition theorem**: for all $\mu \in \mathbb{N}$ and
$x, y \in \mathbb{S}^2$,
$\sideset{}{'}\sum_{\nu=-\mu}^\mu Y_\mu^\nu(x) Y_\mu^\nu(y) =
\frac{2\mu + 1}{8\pi} P_\mu(\langle x, y \rangle)$. -/
theorem sum_halvedOrderWeight_cartesianRealHarmonic_mul (μ : ℕ) (x y : S2) :
    ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        halvedOrderWeight ν * cartesianRealHarmonic μ ν x.1.ofLp *
          cartesianRealHarmonic μ ν y.1.ofLp =
      (2 * (μ : ℝ) + 1) / (8 * π) *
        (Polynomial.legendre μ).eval ⟪(x : E3), (y : E3)⟫_ℝ := by
  obtain ⟨θ, φ, hφ, hx⟩ := exists_colatitude_of_sphere x
  obtain ⟨θ', φ', hφ', hy⟩ := exists_colatitude_of_sphere y
  have hinner : ⟪(x : E3), (y : E3)⟫_ℝ = sphericalCos θ φ θ' φ' := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change y.1.ofLp 0 * x.1.ofLp 0 + y.1.ofLp 1 * x.1.ofLp 1 + y.1.ofLp 2 * x.1.ofLp 2 = _
    rw [hx, hy, sphericalCos_def, Real.cos_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [hx, hy, hinner]
  set f : ℤ → ℝ := fun ν ↦
    halvedOrderWeight ν *
      cartesianRealHarmonic μ ν ![Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ] *
      cartesianRealHarmonic μ ν
        ![Real.sin φ' * Real.cos θ', Real.sin φ' * Real.sin θ', Real.cos φ']
  have hterm (ν : ℤ) :
      f ν + f (-ν) = (sphericalHarmonic μ ν θ φ * star (sphericalHarmonic μ ν θ' φ')).re := by
    dsimp only [f]
    have hre_star : (sphericalHarmonic μ ν θ φ * star (sphericalHarmonic μ ν θ' φ')).re =
        sphericalHarmonicRe μ ν θ φ * sphericalHarmonicRe μ ν θ' φ' +
          sphericalHarmonicIm μ ν θ φ * sphericalHarmonicIm μ ν θ' φ' := by
      rw [sphericalHarmonic_eq_re_add_im μ ν θ φ, sphericalHarmonic_eq_re_add_im μ ν θ' φ']; simp
    rw [hre_star]
    rcases lt_trichotomy ν 0 with hlt | rfl | hgt
    · have hpos : 0 ≤ -ν := by omega
      rw [halvedOrderWeight_of_ne_zero hlt.ne, halvedOrderWeight_of_ne_zero (by omega),
        cartesianRealHarmonic_polar_of_neg μ hlt θ hφ,
        cartesianRealHarmonic_polar_of_neg μ hlt θ' hφ',
        cartesianRealHarmonic_polar_of_nonneg μ hpos θ hφ,
        cartesianRealHarmonic_polar_of_nonneg μ hpos θ' hφ',
        sphericalHarmonicRe_neg, sphericalHarmonicRe_neg]
      have hsq : (-1 : ℝ) ^ ν * (-1 : ℝ) ^ ν = 1 := by rw [← mul_zpow]; norm_num
      linear_combination sphericalHarmonicRe μ ν θ φ * sphericalHarmonicRe μ ν θ' φ' * hsq
    · simp [cartesianRealHarmonic_polar_of_nonneg μ le_rfl _ hφ,
        cartesianRealHarmonic_polar_of_nonneg μ le_rfl _ hφ']; ring
    · have hneg : -ν < 0 := by omega
      rw [halvedOrderWeight_of_ne_zero hgt.ne', halvedOrderWeight_of_ne_zero hneg.ne,
        cartesianRealHarmonic_polar_of_nonneg μ hgt.le θ hφ,
        cartesianRealHarmonic_polar_of_nonneg μ hgt.le θ' hφ',
        cartesianRealHarmonic_polar_of_neg μ hneg θ hφ,
        cartesianRealHarmonic_polar_of_neg μ hneg θ' hφ',
        sphericalHarmonicIm_neg, sphericalHarmonicIm_neg]
      have hsq : (-1 : ℝ) ^ ν * (-1 : ℝ) ^ ν = 1 := by rw [← mul_zpow]; norm_num
      linear_combination sphericalHarmonicIm μ ν θ φ * sphericalHarmonicIm μ ν θ' φ' * hsq
  have hrev : ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, f (-ν) = ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, f ν :=
    Finset.sum_bij (fun ν _ ↦ -ν) (fun ν hν ↦ by rw [Finset.mem_Icc] at hν ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun ν hν ↦ ⟨-ν, by rw [Finset.mem_Icc] at hν ⊢; omega, neg_neg ν⟩) (fun _ _ ↦ rfl)
  have hdouble : 2 * ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, f ν =
      ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        (sphericalHarmonic μ ν θ φ * star (sphericalHarmonic μ ν θ' φ')).re := by
    rw [two_mul]; nth_rw 2 [← hrev]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ hterm ν
  have hadd := congr_arg Complex.re (legendre_sphericalCos μ θ θ' hφ hφ')
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re, Complex.re_sum, ← hdouble] at hadd
  have hpos1 : (0 : ℝ) < 2 * (μ : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < π := Real.pi_pos
  change ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, f ν = _
  field_simp [hpos1.ne', hpos2.ne'] at hadd ⊢
  linarith

/-! ## Section 4: $L^2(\mathbb{S}^2)$ Inner Products, Normalization Witness, and Completeness -/
private def tesseralScale (ν : ℤ) : ℝ :=
  if ν = 0 then 1 else if 0 < ν then (-1 : ℝ) ^ ν / Real.sqrt 2 else 1 / Real.sqrt 2
private lemma tesseralScale_sq (ν : ℤ) :
    tesseralScale ν * tesseralScale ν = if ν = 0 then 1 else 1 / 2 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [tesseralScale]
  rcases lt_trichotomy ν 0 with hlt | rfl | hgt
  · simp only [hlt.ne, not_lt.mpr hlt.le, ↓reduceIte]
    field_simp [hs_ne]; linear_combination -hs2
  · simp
  · simp only [hgt.ne', hgt, ↓reduceIte]
    have h1 : (-1 : ℝ) ^ ν * (-1 : ℝ) ^ ν = 1 := by rw [← mul_zpow]; norm_num
    field_simp [hs_ne]; linear_combination 2 * h1 - hs2
private lemma cartesianRealHarmonic_sphereParam_colatitude (μ : ℕ) (ν : ℤ) (θ : ℝ) {ψ : ℝ}
    (hψ : ψ ∈ Set.Icc 0 π) :
    cartesianRealHarmonic μ ν (sphereParam θ (π / 2 - ψ)).ofLp =
      tesseralScale ν * realTesseralHarmonic μ ν θ ψ := by
  have hcol : (sphereParam θ (π / 2 - ψ)).ofLp =
      ![Real.sin ψ * Real.cos θ, Real.sin ψ * Real.sin θ, Real.cos ψ] :=
    congr_arg WithLp.ofLp (sphereParam_colatitude θ ψ)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hcol, tesseralScale]
  rcases lt_trichotomy ν 0 with hlt | rfl | hgt
  · simp only [hlt.ne, not_lt.mpr hlt.le, ↓reduceIte]
    rw [cartesianRealHarmonic_polar_of_neg_eq_natAbs μ hlt θ hψ,
      realTesseralHarmonic_of_neg μ hlt θ ψ, show -ν = (ν.natAbs : ℤ) by omega]
    have hzpow : (-1 : ℝ) ^ ν = (-1 : ℝ) ^ ν.natAbs := by
      have hnv : ν = -(ν.natAbs : ℤ) := by omega
      conv_lhs => rw [hnv, zpow_neg, zpow_natCast]
      exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
    rw [hzpow]; field_simp [hs2]
  · simp [cartesianRealHarmonic_polar_of_nonneg μ le_rfl θ hψ]
  · simp only [hgt.ne', hgt, ↓reduceIte]
    rw [cartesianRealHarmonic_polar_of_nonneg μ hgt.le θ hψ,
      realTesseralHarmonic_of_pos μ hgt θ ψ]
    have h1 : ((-1 : ℝ) ^ ν) ^ 2 = 1 := by rw [sq, ← mul_zpow]; norm_num
    field_simp [hs2]; rw [h1]; ring

/-- Exact $L^2(\mathbb{S}^2)$ inner product of `cartesianRealHarmonic` for valid modes
$|\nu_1| \le \mu_1$ and $|\nu_2| \le \mu_2$: modes with $\nu = 0$ have squared norm $1$, while
modes with $\nu \ne 0$ have squared norm $1 / 2$. -/
theorem integral_toSphere_cartesianRealHarmonic_mul {μ₁ μ₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hν₁ : |ν₁| ≤ (μ₁ : ℤ)) (hν₂ : |ν₂| ≤ (μ₂ : ℤ)) :
    ∫ x : S2, cartesianRealHarmonic μ₁ ν₁ x.1.ofLp * cartesianRealHarmonic μ₂ ν₂ x.1.ofLp
        ∂(volume : Measure E3).toSphere =
      if (μ₁, ν₁) = (μ₂, ν₂) then (if ν₁ = 0 then 1 else 1 / 2) else 0 := by
  have hc (μ : ℕ) (ν : ℤ) : Continuous (fun y : E3 ↦ cartesianRealHarmonic μ ν y.ofLp) :=
    (continuous_cartesianRealHarmonic μ ν).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  rw [integral_toSphere_fin_three_mul_eq_sphericalInnerReal (hc μ₁ ν₁) (hc μ₂ ν₂)]
  have hcongr : sphericalInnerReal
        (fun θ ψ ↦ cartesianRealHarmonic μ₁ ν₁ (sphereParam θ (π / 2 - ψ)).ofLp)
        (fun θ ψ ↦ cartesianRealHarmonic μ₂ ν₂ (sphereParam θ (π / 2 - ψ)).ofLp) =
      sphericalInnerReal
        (fun θ ψ ↦ tesseralScale ν₁ * realTesseralHarmonic μ₁ ν₁ θ ψ)
        (fun θ ψ ↦ tesseralScale ν₂ * realTesseralHarmonic μ₂ ν₂ θ ψ) := by
    rw [sphericalInnerReal_def, sphericalInnerReal_def]
    refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hψ
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [cartesianRealHarmonic_sphereParam_colatitude μ₁ ν₁ θ hψ,
        cartesianRealHarmonic_sphereParam_colatitude μ₂ ν₂ θ hψ]
  rw [hcongr, sphericalInnerReal_const_mul, sphericalInnerReal_realTesseralHarmonic hν₁ hν₂]
  by_cases heq : (μ₁, ν₁) = (μ₂, ν₂)
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    simp only [↓reduceIte, mul_one, tesseralScale_sq]
  · simp [heq]

/-- Unconditional $L^2(\mathbb{S}^2)$ orthogonality of distinct modes $(\mu_1, \nu_1) \ne
(\mu_2, \nu_2)$. -/
theorem integral_toSphere_cartesianRealHarmonic_mul_eq_zero_of_ne {μ₁ μ₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hne : (μ₁, ν₁) ≠ (μ₂, ν₂)) :
    ∫ x : S2, cartesianRealHarmonic μ₁ ν₁ x.1.ofLp * cartesianRealHarmonic μ₂ ν₂ x.1.ofLp
        ∂(volume : Measure E3).toSphere = 0 := by
  by_cases h₁ : |ν₁| ≤ (μ₁ : ℤ)
  · by_cases h₂ : |ν₂| ≤ (μ₂ : ℤ)
    · rw [integral_toSphere_cartesianRealHarmonic_mul h₁ h₂, ite_eq_right hne]
    · simp [cartesianRealHarmonic_eq_zero_of_abs_gt (not_le.mp h₂)]
  · simp [cartesianRealHarmonic_eq_zero_of_abs_gt (not_le.mp h₁)]

/-- The squared $L^2(\mathbb{S}^2)$ norm of `cartesianRealHarmonic 1 1` under `volume.toSphere`
equals $1 / 2$. -/
theorem integral_toSphere_cartesianRealHarmonic_one_one_sq :
    ∫ x : S2, (cartesianRealHarmonic 1 1 x.1.ofLp) ^ 2 ∂(volume : Measure E3).toSphere = 1 / 2 := by
  simp_rw [sq]
  rw [integral_toSphere_cartesianRealHarmonic_mul (by norm_num) (by norm_num)]; norm_num
/-- Corollary: `cartesianRealHarmonic 1 1` does not have unit $L^2(\mathbb{S}^2)$ norm under
`volume.toSphere`. -/
theorem integral_toSphere_cartesianRealHarmonic_one_one_sq_ne_one :
    ∫ x : S2, (cartesianRealHarmonic 1 1 x.1.ofLp) ^ 2 ∂(volume : Measure E3).toSphere ≠ 1 := by
  rw [integral_toSphere_cartesianRealHarmonic_one_one_sq]; norm_num
/-- Exact evaluation of the unweighted `cartesianRealHarmonic` projection series on $f = Y_1^1$:
the degree-by-degree series is summable at every $x \in \mathbb{S}^2$ and sums to
$\frac{1}{2} Y_1^1(x)$. -/
theorem hasSum_unweighted_cartesianRealHarmonic_one_one (x : S2) :
    HasSum
      (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        (∫ y : S2, cartesianRealHarmonic 1 1 y.1.ofLp * cartesianRealHarmonic μ ν y.1.ofLp
          ∂(volume : Measure E3).toSphere) * cartesianRealHarmonic μ ν x.1.ofLp)
      ((1 / 2 : ℝ) * cartesianRealHarmonic 1 1 x.1.ofLp) := by
  have hdeg (μ : ℕ) :
      (∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        (∫ y : S2, cartesianRealHarmonic 1 1 y.1.ofLp * cartesianRealHarmonic μ ν y.1.ofLp
          ∂(volume : Measure E3).toSphere) * cartesianRealHarmonic μ ν x.1.ofLp) =
      if μ = 1 then (1 / 2 : ℝ) * cartesianRealHarmonic 1 1 x.1.ofLp else 0 := by
    by_cases hμ : μ = 1
    · subst hμ
      rw [ite_eq_left rfl, Finset.sum_eq_single (1 : ℤ)
        (fun ν _ hν ↦ by
          rw [integral_toSphere_cartesianRealHarmonic_mul_eq_zero_of_ne
            (fun h ↦ hν (Prod.ext_iff.mp h).2.symm), zero_mul])
        (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h1),
        integral_toSphere_cartesianRealHarmonic_mul (by norm_num) (by norm_num)]
      norm_num
    · rw [ite_eq_right hμ]
      exact Finset.sum_eq_zero fun ν _ ↦ by
        rw [integral_toSphere_cartesianRealHarmonic_mul_eq_zero_of_ne
          (fun h ↦ hμ (Prod.ext_iff.mp h).1.symm), zero_mul]
  simp_rw [hdeg]
  exact hasSum_ite_eq (1 : ℕ) ((1 / 2 : ℝ) * cartesianRealHarmonic 1 1 x.1.ofLp)
/-- At the equatorial point $(1, 0, 0) \in \mathbb{S}^2$, the summable unweighted
`cartesianRealHarmonic` projection series applied to $f = Y_1^1$ does not equal $f(1, 0, 0)$. -/
theorem tsum_unweighted_cartesianRealHarmonic_one_one_ne_self :
    let x₀ : S2 := sphereParamSphere 0 0
    Summable (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
      (∫ y : S2, cartesianRealHarmonic 1 1 y.1.ofLp * cartesianRealHarmonic μ ν y.1.ofLp
        ∂(volume : Measure E3).toSphere) * cartesianRealHarmonic μ ν x₀.1.ofLp) ∧
    (∑' μ : ℕ, ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
      (∫ y : S2, cartesianRealHarmonic 1 1 y.1.ofLp * cartesianRealHarmonic μ ν y.1.ofLp
        ∂(volume : Measure E3).toSphere) * cartesianRealHarmonic μ ν x₀.1.ofLp) ≠
      cartesianRealHarmonic 1 1 x₀.1.ofLp := by
  intro x₀
  have hsum := hasSum_unweighted_cartesianRealHarmonic_one_one x₀
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have hx0_val : cartesianRealHarmonic 1 1 x₀.1.ofLp ≠ 0 := by
    rw [cartesianRealHarmonic_one_one]
    have hc0 : x₀.1.ofLp 0 = 1 := by change (sphereParamSphere 0 0 : E3) 0 = 1; simp
    rw [hc0, mul_one, neg_ne_zero]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  exact fun heq ↦ hx0_val (by linarith)
/-- Repaired unit-$L^2(\mathbb{S}^2)$-normalized real Cartesian spherical harmonic
$\widetilde{Y}_\mu^\nu(x)$, multiplying $\nu \ne 0$ modes of `cartesianRealHarmonic` by
$\sqrt{2}$. -/
def unitCartesianRealHarmonic (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) : ℝ :=
  (if ν = 0 then 1 else Real.sqrt 2) * cartesianRealHarmonic μ ν x

/-- Definitional unfolding of `SphericalHarmonic.unitCartesianRealHarmonic`. -/
lemma unitCartesianRealHarmonic_def (μ : ℕ) (ν : ℤ) (x : Fin 3 → ℝ) :
    unitCartesianRealHarmonic μ ν x =
      (if ν = 0 then 1 else Real.sqrt 2) * cartesianRealHarmonic μ ν x := rfl
@[simp, grind =] theorem unitCartesianRealHarmonic_zero_right (μ : ℕ) (x : Fin 3 → ℝ) :
    unitCartesianRealHarmonic μ 0 x = cartesianRealHarmonic μ 0 x := by
  simp [unitCartesianRealHarmonic_def]
/-- Scaling formula for `unitCartesianRealHarmonic` at nonzero order `ν ≠ 0`. -/
theorem unitCartesianRealHarmonic_of_ne_zero (μ : ℕ) {ν : ℤ} (hν : ν ≠ 0) (x : Fin 3 → ℝ) :
    unitCartesianRealHarmonic μ ν x = Real.sqrt 2 * cartesianRealHarmonic μ ν x := by
  simp [unitCartesianRealHarmonic_def, hν]
@[simp, grind =] theorem unitCartesianRealHarmonic_eq_zero_of_lt {μ : ℕ} {ν : ℤ}
    (hν : ν < -(μ : ℤ)) (x : Fin 3 → ℝ) : unitCartesianRealHarmonic μ ν x = 0 := by
  simp [unitCartesianRealHarmonic_def, hν]
@[simp, grind =] theorem unitCartesianRealHarmonic_eq_zero_of_gt {μ : ℕ} {ν : ℤ}
    (hν : (μ : ℤ) < ν) (x : Fin 3 → ℝ) : unitCartesianRealHarmonic μ ν x = 0 := by
  simp [unitCartesianRealHarmonic_def, hν]
/-- Global $C^\infty$ smoothness of `unitCartesianRealHarmonic μ ν` on `Fin 3 → ℝ`. -/
theorem contDiff_unitCartesianRealHarmonic (μ : ℕ) (ν : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (unitCartesianRealHarmonic μ ν) :=
  contDiff_const.mul (contDiff_cartesianRealHarmonic μ ν)

/-- Bundled continuous restriction of `unitCartesianRealHarmonic μ ν` to $\mathbb{S}^2$. -/
def unitCartesianRealHarmonicSphere (μ : ℕ) (ν : ℤ) : C(S2, ℝ) :=
  (if ν = 0 then (1 : ℝ) else Real.sqrt 2) • cartesianRealHarmonicSphere μ ν

/-- Definitional unfolding of `SphericalHarmonic.unitCartesianRealHarmonicSphere`. -/
lemma unitCartesianRealHarmonicSphere_def (μ : ℕ) (ν : ℤ) :
    unitCartesianRealHarmonicSphere μ ν =
      (if ν = 0 then (1 : ℝ) else Real.sqrt 2) • cartesianRealHarmonicSphere μ ν := rfl
@[simp, grind =] theorem unitCartesianRealHarmonicSphere_apply (μ : ℕ) (ν : ℤ) (x : S2) :
    unitCartesianRealHarmonicSphere μ ν x = unitCartesianRealHarmonic μ ν x.1.ofLp := rfl

/-- Membership of `unitCartesianRealHarmonicSphere μ ν` in
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ`. -/
theorem unitCartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule (μ : ℕ) (ν : ℤ) :
    unitCartesianRealHarmonicSphere μ ν ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ := by
  rw [unitCartesianRealHarmonicSphere_def]
  exact Submodule.smul_mem _ _ (cartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule μ ν)
/-- Bundled $L^2(\mathbb{S}^2)$ element for `unitCartesianRealHarmonic μ ν` with respect to
`volume.toSphere`. -/
def unitCartesianRealHarmonicLp (μ : ℕ) (ν : ℤ) : Lp ℝ 2 (volume : Measure E3).toSphere :=
  ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ (unitCartesianRealHarmonicSphere μ ν)

/-- Definitional unfolding of `SphericalHarmonic.unitCartesianRealHarmonicLp`. -/
lemma unitCartesianRealHarmonicLp_def (μ : ℕ) (ν : ℤ) :
    unitCartesianRealHarmonicLp μ ν =
      ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
        (unitCartesianRealHarmonicSphere μ ν) := rfl

/-- Full Kronecker-delta $L^2(\mathbb{S}^2)$ orthonormality of `unitCartesianRealHarmonic` for
$|\nu_1| \le \mu_1$ and $|\nu_2| \le \mu_2$. -/
theorem integral_toSphere_unitCartesianRealHarmonic_mul {μ₁ μ₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hν₁ : |ν₁| ≤ (μ₁ : ℤ)) (hν₂ : |ν₂| ≤ (μ₂ : ℤ)) :
    ∫ x : S2, unitCartesianRealHarmonic μ₁ ν₁ x.1.ofLp * unitCartesianRealHarmonic μ₂ ν₂ x.1.ofLp
        ∂(volume : Measure E3).toSphere =
      if (μ₁, ν₁) = (μ₂, ν₂) then 1 else 0 := by
  simp_rw [unitCartesianRealHarmonic_def,
    show ∀ x : S2, ((if ν₁ = 0 then 1 else Real.sqrt 2) * cartesianRealHarmonic μ₁ ν₁ x.1.ofLp) *
        ((if ν₂ = 0 then 1 else Real.sqrt 2) * cartesianRealHarmonic μ₂ ν₂ x.1.ofLp) =
      ((if ν₁ = 0 then 1 else Real.sqrt 2) * (if ν₂ = 0 then 1 else Real.sqrt 2)) *
        (cartesianRealHarmonic μ₁ ν₁ x.1.ofLp * cartesianRealHarmonic μ₂ ν₂ x.1.ofLp)
      from fun _ ↦ by ring]
  rw [integral_const_mul, integral_toSphere_cartesianRealHarmonic_mul hν₁ hν₂]
  by_cases heq : (μ₁, ν₁) = (μ₂, ν₂)
  · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    by_cases h0 : ν₁ = 0
    · simp [h0]
    · simp only [↓reduceIte, h0]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
  · simp [heq]

/-- Exact $L^2(\mathbb{S}^2)$ inner product of `unitCartesianRealHarmonicLp` for valid modes. -/
theorem inner_unitCartesianRealHarmonicLp {μ₁ μ₂ : ℕ} {ν₁ ν₂ : ℤ}
    (hν₁ : |ν₁| ≤ (μ₁ : ℤ)) (hν₂ : |ν₂| ≤ (μ₂ : ℤ)) :
    ⟪unitCartesianRealHarmonicLp μ₁ ν₁, unitCartesianRealHarmonicLp μ₂ ν₂⟫_ℝ =
      if (μ₁, ν₁) = (μ₂, ν₂) then 1 else 0 := by
  rw [unitCartesianRealHarmonicLp_def, unitCartesianRealHarmonicLp_def, L2.inner_def]
  simp_rw [RCLike.inner_apply, conj_trivial]
  have hcongr : ∫ x : S2,
        (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
            (unitCartesianRealHarmonicSphere μ₂ ν₂)) x *
          (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
            (unitCartesianRealHarmonicSphere μ₁ ν₁)) x
        ∂(volume : Measure E3).toSphere =
      ∫ x : S2, unitCartesianRealHarmonic μ₁ ν₁ x.1.ofLp *
        unitCartesianRealHarmonic μ₂ ν₂ x.1.ofLp ∂(volume : Measure E3).toSphere := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
        (unitCartesianRealHarmonicSphere μ₁ ν₁),
      ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
        (unitCartesianRealHarmonicSphere μ₂ ν₂)] with x h₁ h₂
    rw [h₁, h₂, unitCartesianRealHarmonicSphere_apply, unitCartesianRealHarmonicSphere_apply,
      mul_comm]
  rw [hcongr, integral_toSphere_unitCartesianRealHarmonic_mul hν₁ hν₂]
/-- Orthonormality of the $2\mu + 1$ degree-$\mu$ modes `unitCartesianRealHarmonicLp μ ν` in
$L^2(\mathbb{S}^2)$. -/
theorem orthonormal_unitCartesianRealHarmonicLp_degree (μ : ℕ) :
    Orthonormal ℝ (fun ν : Finset.Icc (-(μ : ℤ)) μ ↦ unitCartesianRealHarmonicLp μ ν.1) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_unitCartesianRealHarmonicLp (abs_le.mpr (Finset.mem_Icc.mp i.2))
    (abs_le.mpr (Finset.mem_Icc.mp j.2))]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (μ, i.1) ≠ (μ, j.1) := fun h ↦ hij (Subtype.ext (Prod.ext_iff.mp h).2)
    rw [ite_eq_right hne, ite_eq_right hij]

/-- Linear independence of $\{ \widetilde{Y}_\mu^\nu : \nu \in [-\mu, \mu] \}$ in
$C(\mathbb{S}^2, \mathbb{R})$. -/
theorem linearIndependent_unitCartesianRealHarmonicSphere (μ : ℕ) :
    LinearIndependent ℝ
      (fun ν : Finset.Icc (-(μ : ℤ)) μ ↦ unitCartesianRealHarmonicSphere μ ν.1) :=
  LinearIndependent.of_comp
    (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ).toLinearMap
    (orthonormal_unitCartesianRealHarmonicLp_degree μ).linearIndependent

/-- The $2\mu + 1$ unit-normalized Cartesian real spherical harmonics of degree $\mu$ span
`MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ`. -/
theorem span_unitCartesianRealHarmonicSphere_eq (μ : ℕ) :
    Submodule.span ℝ
        (Set.range fun ν : Finset.Icc (-(μ : ℤ)) μ ↦ unitCartesianRealHarmonicSphere μ ν.1) =
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ := by
  let b : Finset.Icc (-(μ : ℤ)) μ → MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ :=
    fun ν ↦ ⟨unitCartesianRealHarmonicSphere μ ν.1,
      unitCartesianRealHarmonicSphere_mem_sphericalHarmonicSubmodule μ ν.1⟩
  have hb_li : LinearIndependent ℝ b :=
    LinearIndependent.of_comp (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ).subtype
      (linearIndependent_unitCartesianRealHarmonicSphere μ)
  have hcard : Fintype.card (Finset.Icc (-(μ : ℤ)) μ) =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ) := by
    rw [Fintype.card_coe, Int.card_Icc, MvPolynomial.finrank_sphericalHarmonicSubmodule,
      MvPolynomial.finrank_harmonicSubmodule_fin_three]; omega
  have hmap := congr_arg (Submodule.map (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) μ).subtype)
    (hb_li.span_eq_top_of_card_eq_finrank' hcard)
  rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at hmap
/-- Global $L^2(\mathbb{S}^2)$ orthonormality of `unitCartesianRealHarmonicLp` across all degrees
$\mu \in \mathbb{N}$ and orders $\nu \in [-\mu, \mu]$. -/
theorem orthonormal_unitCartesianRealHarmonicLp :
    Orthonormal ℝ
      (fun i : Σ μ : ℕ, Finset.Icc (-(μ : ℤ)) μ ↦ unitCartesianRealHarmonicLp i.1 i.2.1) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_unitCartesianRealHarmonicLp (abs_le.mpr (Finset.mem_Icc.mp i.2.2))
    (abs_le.mpr (Finset.mem_Icc.mp j.2.2))]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i.1, i.2.1) ≠ (j.1, j.2.1) := fun h ↦ by
      rcases i with ⟨μ₁, ν₁, h₁⟩; rcases j with ⟨μ₂, ν₂, h₂⟩
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      exact hij rfl
    rw [ite_eq_right hne, ite_eq_right hij]

/-- **$L^2(\mathbb{S}^2)$ completeness of `unitCartesianRealHarmonicLp`**: the orthogonal
complement of the span of all modes $(\mu, \nu)$ in `Lp ℝ 2 (volume.toSphere)` is `{0}`. -/
theorem orthogonal_span_unitCartesianRealHarmonicLp_eq_bot :
    (Submodule.span ℝ
      (Set.range fun i : Σ μ : ℕ, Finset.Icc (-(μ : ℤ)) μ ↦
        unitCartesianRealHarmonicLp i.1 i.2.1))ᗮ = ⊥ := by
  have hspan_deg (μ : ℕ) :
      Submodule.span ℝ
          (Set.range fun ν : Finset.Icc (-(μ : ℤ)) μ ↦ unitCartesianRealHarmonicLp μ ν.1) =
        MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) μ := by
    rw [MvPolynomial.sphericalHarmonicToSphereLpSubmodule_def,
      ← span_unitCartesianRealHarmonicSphere_eq μ, Submodule.map_span, ← Set.range_comp]; rfl
  have hspan_all :
      Submodule.span ℝ
          (Set.range fun i : Σ μ : ℕ, Finset.Icc (-(μ : ℤ)) μ ↦
            unitCartesianRealHarmonicLp i.1 i.2.1) =
        ⨆ μ : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) μ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun μ ↦ ?_)
    · rintro _ ⟨⟨μ, ν⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem μ
        (by rw [← hspan_deg μ]; exact Submodule.subset_span ⟨ν, rfl⟩)
    · rw [← hspan_deg μ]; exact Submodule.span_mono fun _ ⟨ν, hν⟩ ↦ ⟨⟨μ, ν⟩, hν⟩
  rw [hspan_all]
  exact MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot
/-- Complete orthonormal `HilbertBasis` of $L^2(\mathbb{S}^2, \mathrm{volume.toSphere})$ formed by
the repaired Cartesian real spherical harmonics `unitCartesianRealHarmonicLp`. -/
def unitCartesianRealHarmonicHilbertBasis :
    HilbertBasis (Σ μ : ℕ, Finset.Icc (-(μ : ℤ)) μ) ℝ (Lp ℝ 2 (volume : Measure E3).toSphere) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_unitCartesianRealHarmonicLp
    orthogonal_span_unitCartesianRealHarmonicLp_eq_bot
@[simp, grind =] theorem unitCartesianRealHarmonicHilbertBasis_apply
    (i : Σ μ : ℕ, Finset.Icc (-(μ : ℤ)) μ) :
    unitCartesianRealHarmonicHilbertBasis i = unitCartesianRealHarmonicLp i.1 i.2.1 := by
  rw [unitCartesianRealHarmonicHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
private lemma inner_unitCartesianRealHarmonicLp_eq_integral (μ : ℕ) (ν : ℤ)
    (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    ⟪unitCartesianRealHarmonicLp μ ν, f⟫_ℝ =
      ∫ x : S2, f x * unitCartesianRealHarmonic μ ν x.1.ofLp ∂(volume : Measure E3).toSphere := by
  rw [unitCartesianRealHarmonicLp_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (volume : Measure E3).toSphere (𝕜 := ℝ)
    (unitCartesianRealHarmonicSphere μ ν)] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, unitCartesianRealHarmonicSphere_apply]
/-- Unconditional modal $L^2(\mathbb{S}^2)$ expansion: every $f \in L^2(\mathbb{S}^2)$ expands
across $(\mu, \nu)$ in terms of `unitCartesianRealHarmonicLp` with Fourier–Laplace coefficients
$\int_{\mathbb{S}^2} f(x) \widetilde{Y}_\mu^\nu(x)\,dS(x)$. -/
theorem hasSum_unitCartesianRealHarmonicLp (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    HasSum
      (fun i : Σ μ : ℕ, Finset.Icc (-(μ : ℤ)) μ ↦
        (∫ x : S2, f x * unitCartesianRealHarmonic i.1 i.2.1 x.1.ofLp
          ∂(volume : Measure E3).toSphere) • unitCartesianRealHarmonicLp i.1 i.2.1)
      f := by
  simpa only [unitCartesianRealHarmonicHilbertBasis.repr_apply_apply,
    unitCartesianRealHarmonicHilbertBasis_apply, inner_unitCartesianRealHarmonicLp_eq_integral]
    using unitCartesianRealHarmonicHilbertBasis.hasSum_repr f

/-- Degree-by-degree $L^2(\mathbb{S}^2)$ spherical harmonic expansion: for every
$f \in L^2(\mathbb{S}^2)$,
$f = \sum_{\mu = 0}^\infty \sum_{\nu = -\mu}^\mu
\left(\int_{\mathbb{S}^2} f(y) \widetilde{Y}_\mu^\nu(y)\,dS(y)\right) \widetilde{Y}_\mu^\nu$ in
$L^2(\mathbb{S}^2)$. -/
theorem hasSum_degree_unitCartesianRealHarmonicLp (f : Lp ℝ 2 (volume : Measure E3).toSphere) :
    HasSum
      (fun μ : ℕ ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        (∫ x : S2, f x * unitCartesianRealHarmonic μ ν x.1.ofLp
          ∂(volume : Measure E3).toSphere) • unitCartesianRealHarmonicLp μ ν)
      f := by
  refine (hasSum_unitCartesianRealHarmonicLp f).sigma fun μ ↦ ?_
  convert hasSum_fintype (fun ν : Finset.Icc (-(μ : ℤ)) μ ↦
    (∫ x : S2, f x * unitCartesianRealHarmonic μ ν.1 x.1.ofLp
      ∂(volume : Measure E3).toSphere) • unitCartesianRealHarmonicLp μ ν.1) using 1
  exact (Finset.sum_coe_sort (Finset.Icc (-(μ : ℤ)) μ) (fun ν ↦
    (∫ x : S2, f x * unitCartesianRealHarmonic μ ν x.1.ofLp
      ∂(volume : Measure E3).toSphere) • unitCartesianRealHarmonicLp μ ν)).symm

end SphericalHarmonic


end

end Papers.arxiv_2001_04557
