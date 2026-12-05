module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "A uniform set with fewer
   than expected arithmetic progressions of length 4", arXiv:2004.07598 (v2),
   https://arxiv.org/abs/2004.07598, DOI: https://doi.org/10.1007/s10474-020-01072-z. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.Fourier.WienerNorm
public import PaperLib.Combinatorics.Additive.UniformProgression

/-!
# Cyclic Fourier Coefficients, Uniform Subsets, and Cyclic Intervals on `ZMod N`

This module develops the foundational Fourier-analytic and combinatorial definitions on
$\mathbb{Z}_N = \mathbb{Z}/N\mathbb{Z}$ (`ZMod N`) used in W. T. Gowers, *A uniform set with fewer
than expected arithmetic progressions of length 4* (`arXiv:2004.07598v2`):

1. **Expectation-normalized cyclic Fourier transform and $c$-uniform sets**:
   `dftCoeff` ($\widehat{f}(r) = \mathbb{E}_{x \in \mathbb{Z}_N} f(x)\,\omega^{-rx}$ with
   $\omega = e^{2\pi i / N}$), bridged to `AddChar.fourierTransform` and `ZMod.dft`, together with
   Parseval, Fourier inversion, product-convolution, subset Fourier coefficients `setDftCoeff`, and
   equivalence with canonical $c$-uniformity `ZMod.IsCyclicFourierUniform`.
2. **Normalized 3-term and 4-term arithmetic progression expectations**:
   `expectAP3`, `expectAP3Set`, `expectAP4`, and `expectAP4Set` for functions and subsets of
   `ZMod N`, bridged to `ZMod.ap4Count`, with basic nonnegativity, $[0, 1]$ bounds, and the
   Section 1 3-AP Fourier estimate for $c$-uniform sets.
3. **Introductory quadratic-difference and Fourier-positivity identities**:
   vanishing of the third forward difference $q(x) - 3q(x+d) + 3q(x+2d) - q(x+3d) = 0$ for every
   quadratic polynomial (`quad_ap4_diff_eq_zero`) and the Fourier positivity identity
   $\mathbb{E}_{x,y,z \in \mathbb{Z}_N} B(x)B(y)B(z)B(x - 3y + 3z) =
   \sum_{r \in \mathbb{Z}_N} |\widehat{B}(r)|^2 |\widehat{B}(3r)|^2 \ge (|B|/N)^4$
   (`expect_linear_quadruple_eq_sum_setDftCoeff`, `pow_four_density_le_expect_linear_quadruple`).
4. **Cyclic intervals and $\pm 1$-combinations of disjoint intervals**:
   `cyclicInterval`, `IsCyclicInterval`, and `IsSignedIntervalComb`, with cardinality, translation,
   disjointness, and pointwise $\{-1, 0, 1\}$-range lemmas.

## Main declarations

* `dftCoeff`, `setDftCoeff`, `isCyclicFourierUniform_iff_setDftCoeff`: expectation-normalized cyclic
  Fourier coefficients and characterization of `ZMod.IsCyclicFourierUniform`.
* `expectAP3`, `expectAP3Set`, `expectAP4`, `expectAP4Set`, `expectAP4Set_eq_ap4Count_div_sq`:
  normalized 3-AP and 4-AP expectations for real-valued functions and subsets of `ZMod N`.
* `quad_ap4_diff_eq_zero`, `expectAP3_eq_sum_dftCoeff`, `abs_expectAP3Set_sub_density_cube_le`,
  `expect_linear_quadruple_eq_sum_setDftCoeff`, `pow_four_density_le_expect_linear_quadruple`:
  Section 1 3-AP uniformity, quadratic-difference, and Fourier-positivity identities.
* `cyclicInterval`, `IsCyclicInterval`, `IsSignedIntervalComb`: cyclic intervals in `ZMod N` and
  $\pm 1$-combinations of characteristic functions of disjoint cyclic intervals.

## Source correspondence

* `quadraticexample.tex` (`arXiv:2004.07598v2`):
  - Section 1, lines 41–51 (Fourier transform $\widehat{f}(r)$ and $c$-uniform sets):
    `dftCoeff`, `setDftCoeff`, `isCyclicFourierUniform_iff_setDftCoeff` (bridging to
    `ZMod.IsCyclicFourierUniform`).
  - Section 1, lines 53–58 (3-AP density of a $c$-uniform set):
    `expectAP3`, `expectAP3Set`, `expectAP3_eq_sum_dftCoeff`,
    `abs_expectAP3Set_sub_density_cube_le`.
  - Section 1, lines 74–76 and Section 2, lines 235, 399, 467 (normalized 4-AP expectations for
    functions and subsets): `expectAP4`, `expectAP4Set`, `expectAP4Set_eq_ap4Count_div_sq`,
    `expectAP4Set_eq_card_div_sq`.
  - Section 1, lines 95 and 289 (quadratic 4-AP identity): `quad_ap4_diff_eq_zero`.
  - Section 1, lines 123–128 (positivity of $\mathbb{E}_{x-3y+3z-w=0} B(x)B(y)B(z)B(w)$):
    `expect_linear_quadruple_eq_sum_setDftCoeff`, `pow_four_density_le_expect_linear_quadruple`.
  - Section 2, lines 233–234 and 300 (cyclic intervals and $\pm 1$-combinations of disjoint
    intervals): `cyclicInterval`, `IsCyclicInterval`, `IsSignedIntervalComb`.
-/

public section

open scoped BigOperators Finset ZMod

namespace Papers.arxiv_2004_07598

open ZMod

/-! ### Expectation-Normalized Cyclic Fourier Transform and Uniform Subsets -/

private lemma ofReal_expect {α : Type*} [Fintype α] (f : α → ℝ) :
    ((𝔼 x : α, f x : ℝ) : ℂ) = 𝔼 x : α, (f x : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_natCast]

section CyclicFourier

variable {N : ℕ} [NeZero N]

/-- Expectation-normalized discrete Fourier coefficient
$\widehat{f}(r) = \mathbb{E}_{x \in \mathbb{Z}_N} f(x)\,\omega^{-rx}$ on `ZMod N`, where
$\omega = e^{2\pi i / N}$ is given by `ZMod.stdAddChar`. -/
noncomputable def dftCoeff (f : ZMod N → ℂ) (r : ZMod N) : ℂ :=
  𝔼 x : ZMod N, f x * stdAddChar (-(r * x))

/-- Function-level definitional formula for `dftCoeff`. -/
theorem dftCoeff_def (f : ZMod N → ℂ) :
    dftCoeff f = fun r : ZMod N ↦ 𝔼 x : ZMod N, f x * stdAddChar (-(r * x)) := by
  rfl

/-- Pointwise evaluation formula for `dftCoeff`. -/
@[simp, grind =]
theorem dftCoeff_apply (f : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff f r = 𝔼 x : ZMod N, f x * stdAddChar (-(r * x)) := by
  rfl

/-- Identification of `dftCoeff` with `AddChar.fourierTransform` along
`ZMod.stdAddCharEquiv N`. -/
theorem dftCoeff_eq_fourierTransform (f : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff f r = AddChar.fourierTransform f (stdAddCharEquiv N r) := by
  rw [dftCoeff_apply, AddChar.fourierTransform_apply]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, neg_mul, mul_comm x r]

/-- Identification of `dftCoeff` with `(N : ℂ)⁻¹ * 𝓕 f r`. -/
theorem dftCoeff_eq_inv_card_mul_dft (f : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff f r = (N : ℂ)⁻¹ * 𝓕 f r := by
  rw [dftCoeff_eq_fourierTransform, AddChar.fourierTransform_apply_eq_inv_card_mul_dft,
    ZMod.card, ← dft_eq_addCharDft]

/-- The zero function has identically zero cyclic Fourier coefficients. -/
@[simp]
theorem dftCoeff_zero_fun : dftCoeff (0 : ZMod N → ℂ) = 0 := by
  ext r
  simp [dftCoeff_apply]

/-- Additivity of `dftCoeff`. -/
theorem dftCoeff_add (f g : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff (f + g) r = dftCoeff f r + dftCoeff g r := by
  rw [dftCoeff_eq_fourierTransform, dftCoeff_eq_fourierTransform, dftCoeff_eq_fourierTransform,
    AddChar.fourierTransform_add, Pi.add_apply]

/-- Negation equivariance of `dftCoeff`. -/
theorem dftCoeff_neg (f : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff (-f) r = -dftCoeff f r := by
  rw [dftCoeff_eq_fourierTransform, dftCoeff_eq_fourierTransform, AddChar.fourierTransform_neg,
    Pi.neg_apply]

/-- Subtraction equivariance of `dftCoeff`. -/
theorem dftCoeff_sub (f g : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff (f - g) r = dftCoeff f r - dftCoeff g r := by
  rw [dftCoeff_eq_fourierTransform, dftCoeff_eq_fourierTransform, dftCoeff_eq_fourierTransform,
    AddChar.fourierTransform_sub, Pi.sub_apply]

/-- Scalar-multiplication equivariance of `dftCoeff`. -/
theorem dftCoeff_const_mul (c : ℂ) (f : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff (fun x ↦ c * f x) r = c * dftCoeff f r := by
  have hsmul : (fun x ↦ c * f x) = c • f := rfl
  rw [hsmul, dftCoeff_eq_fourierTransform, dftCoeff_eq_fourierTransform,
    AddChar.fourierTransform_smul, Pi.smul_apply, smul_eq_mul]

/-- Finite-sum linearity of `dftCoeff`. -/
theorem dftCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N → ℂ) (r : ZMod N) :
    dftCoeff (fun x ↦ ∑ i ∈ s, f i x) r = ∑ i ∈ s, dftCoeff (f i) r := by
  have hfn : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [hfn, dftCoeff_eq_fourierTransform, AddChar.fourierTransform_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (dftCoeff_eq_fourierTransform (f i) r).symm

/-- At frequency `0`, `dftCoeff f 0` equals the uniform expectation `𝔼 x, f x`. -/
theorem dftCoeff_zero (f : ZMod N → ℂ) :
    dftCoeff f 0 = 𝔼 x : ZMod N, f x := by
  simp [dftCoeff_apply]

/-- At frequency `0`, the Fourier coefficient of a real-valued function equals its coerced
expectation. -/
theorem dftCoeff_ofReal_zero (f : ZMod N → ℝ) :
    dftCoeff (fun x ↦ (f x : ℂ)) 0 = ((𝔼 x : ZMod N, f x : ℝ) : ℂ) := by
  rw [dftCoeff_zero, ofReal_expect]

/-- Norm of the zero-frequency Fourier coefficient of a real-valued function. -/
theorem norm_dftCoeff_ofReal_zero (f : ZMod N → ℝ) :
    ‖dftCoeff (fun x ↦ (f x : ℂ)) 0‖ = |𝔼 x : ZMod N, f x| := by
  rw [dftCoeff_ofReal_zero, Complex.norm_real, Real.norm_eq_abs]

/-- Fourier coefficient of a constant function on `ZMod N`. -/
theorem dftCoeff_const (c : ℂ) (r : ZMod N) [Decidable (r = 0)] :
    dftCoeff (fun _ : ZMod N ↦ c) r = if r = 0 then c else 0 := by
  classical
  rw [dftCoeff_eq_fourierTransform, AddChar.fourierTransform_const]
  have hiff : stdAddCharEquiv N r = 0 ↔ r = 0 :=
    map_eq_zero_iff (stdAddCharEquiv N) (stdAddCharEquiv N).injective
  by_cases hr : r = 0
  · subst hr
    simp only [map_zero, ↓reduceIte]
  · have hne : stdAddCharEquiv N r ≠ 0 := mt hiff.mp hr
    simp only [hr, hne, ↓reduceIte]

/-- Nonzero Fourier coefficients of a constant function vanish. -/
theorem dftCoeff_const_of_ne_zero (c : ℂ) {r : ZMod N} (hr : r ≠ 0) :
    dftCoeff (fun _ : ZMod N ↦ c) r = 0 := by
  classical
  rw [dftCoeff_const, ite_eq_right hr]

/-- Pointwise $L^\infty$–$L^1$ bound
$\|\widehat{f}(r)\| \le \mathbb{E}_{x \in \mathbb{Z}_N} \|f(x)\|$. -/
theorem norm_dftCoeff_le_expect_norm (f : ZMod N → ℂ) (r : ZMod N) :
    ‖dftCoeff f r‖ ≤ 𝔼 x : ZMod N, ‖f x‖ := by
  rw [dftCoeff_eq_fourierTransform]
  exact AddChar.norm_fourierTransform_le_expect_norm f (stdAddCharEquiv N r)

/-- Expectation-normalized Parseval identity on `ZMod N`:
$\sum_{r \in \mathbb{Z}_N} \|\widehat{f}(r)\|^2 = \mathbb{E}_{x \in \mathbb{Z}_N} \|f(x)\|^2$. -/
theorem sum_norm_dftCoeff_sq (f : ZMod N → ℂ) :
    ∑ r : ZMod N, ‖dftCoeff f r‖ ^ 2 = 𝔼 x : ZMod N, ‖f x‖ ^ 2 := by
  rw [AddChar.expect_norm_sq_eq_sum_fourierTransform]
  exact Fintype.sum_equiv (stdAddCharEquiv N).toEquiv _ _ fun r ↦ by
    rw [dftCoeff_eq_fourierTransform]; rfl

/-- Real-valued expectation-normalized Parseval identity on `ZMod N`:
$\sum_{r \in \mathbb{Z}_N} \|\widehat{f}(r)\|^2 = \mathbb{E}_{x \in \mathbb{Z}_N} f(x)^2$. -/
theorem sum_norm_dftCoeff_ofReal_sq (f : ZMod N → ℝ) :
    ∑ r : ZMod N, ‖dftCoeff (fun x ↦ (f x : ℂ)) r‖ ^ 2 = 𝔼 x : ZMod N, (f x) ^ 2 := by
  rw [sum_norm_dftCoeff_sq]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Fourier synthesis / inversion on `ZMod N`:
$f(x) = \sum_{r \in \mathbb{Z}_N} \widehat{f}(r)\,\omega^{rx}$. -/
theorem sum_dftCoeff_mul_stdAddChar (f : ZMod N → ℂ) (x : ZMod N) :
    ∑ r : ZMod N, dftCoeff f r * stdAddChar (r * x) = f x := by
  have hinv := congrFun (AddChar.invFourierTransform_fourierTransform f) x
  rw [AddChar.invFourierTransform_apply] at hinv
  refine (Fintype.sum_equiv (stdAddCharEquiv N).toEquiv _
    (fun χ ↦ AddChar.fourierTransform f χ * χ x) fun r ↦ ?_).trans hinv
  rw [dftCoeff_eq_fourierTransform]
  congr 1
  change stdAddChar (r * x) = (stdAddCharEquiv N r) x
  rw [stdAddCharEquiv_apply, stdAddCharHom_apply, mul_comm]

/-- Fourier coefficient of a pointwise product on `ZMod N` equals dual convolution:
$\widehat{f \cdot g}(r) = \sum_{s \in \mathbb{Z}_N} \widehat{f}(s)\,\widehat{g}(r - s)$. -/
theorem dftCoeff_mul (f g : ZMod N → ℂ) (r : ZMod N) :
    dftCoeff (f * g) r = ∑ s : ZMod N, dftCoeff f s * dftCoeff g (r - s) := by
  rw [dftCoeff_eq_fourierTransform, AddChar.fourierTransform_mul]
  refine (Fintype.sum_equiv (stdAddCharEquiv N).toEquiv
    (fun s ↦ dftCoeff f s * dftCoeff g (r - s))
    (fun ψ ↦ AddChar.fourierTransform f ψ *
      AddChar.fourierTransform g (stdAddCharEquiv N r - ψ)) fun s ↦ ?_).symm
  rw [dftCoeff_eq_fourierTransform, dftCoeff_eq_fourierTransform, map_sub]
  rfl

/-- Conjugate symmetry of `dftCoeff` for real-valued functions:
$\widehat{f}(-r) = \overline{\widehat{f}(r)}$. -/
theorem dftCoeff_ofReal_neg (f : ZMod N → ℝ) (r : ZMod N) :
    dftCoeff (fun x ↦ (f x : ℂ)) (-r) = starRingEnd ℂ (dftCoeff (fun x ↦ (f x : ℂ)) r) := by
  rw [dftCoeff_apply, dftCoeff_apply, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, neg_mul]

/-- Normalized Fourier coefficient
$\widehat{A}(r) = \mathbb{E}_{x \in \mathbb{Z}_N} A(x)\,\omega^{-rx}$ of the characteristic
function of a subset `A : Finset (ZMod N)`. -/
noncomputable def setDftCoeff (A : Finset (ZMod N)) (r : ZMod N) : ℂ :=
  dftCoeff ((A : Set (ZMod N)).indicator 1) r

/-- Function-level definitional formula for `setDftCoeff`. -/
theorem setDftCoeff_def (A : Finset (ZMod N)) :
    setDftCoeff A = dftCoeff ((A : Set (ZMod N)).indicator 1) := by
  rfl

/-- Pointwise evaluation formula for `setDftCoeff`. -/
theorem setDftCoeff_eq_dftCoeff (A : Finset (ZMod N)) (r : ZMod N) :
    setDftCoeff A r = dftCoeff ((A : Set (ZMod N)).indicator 1) r := by
  rfl

/-- Identification of `setDftCoeff A r` with `dftCoeff` of the coerced real indicator
of `A`. -/
theorem setDftCoeff_eq_dftCoeff_ofReal (A : Finset (ZMod N)) (r : ZMod N) :
    setDftCoeff A r =
      dftCoeff (fun x ↦ (((A : Set (ZMod N)).indicator (1 : ZMod N → ℝ) x : ℝ) : ℂ)) r := by
  rw [setDftCoeff_eq_dftCoeff]
  congr 1
  ext x
  by_cases hx : x ∈ (A : Set (ZMod N)) <;> simp [hx]

/-- At frequency `0`, `setDftCoeff A 0` equals the density `#A / N` of `A` in `ZMod N`. -/
@[simp]
theorem setDftCoeff_zero (A : Finset (ZMod N)) :
    setDftCoeff A 0 = (#A : ℂ) / (N : ℂ) := by
  rw [setDftCoeff_eq_dftCoeff, dftCoeff_zero, Fintype.expect_eq_sum_div_card, ZMod.card]
  congr 1
  have hsum : ∑ x : ZMod N, ((A : Set (ZMod N)).indicator (1 : ZMod N → ℂ)) x =
      ∑ x ∈ A, (1 : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ A)
      (fun x _ hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _)]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx), Pi.one_apply]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Identification of `setDftCoeff A r` with `AddChar.fourierTransform` of the subset indicator
along `ZMod.stdAddCharEquiv N`. -/
theorem setDftCoeff_eq_fourierTransform (A : Finset (ZMod N)) (r : ZMod N) :
    setDftCoeff A r =
      AddChar.fourierTransform ((A : Set (ZMod N)).indicator 1) (stdAddCharEquiv N r) :=
  dftCoeff_eq_fourierTransform _ r

/-- Characterization of canonical `ZMod.IsCyclicFourierUniform A c` in terms of `setDftCoeff A r`.
-/
theorem isCyclicFourierUniform_iff_setDftCoeff {A : Finset (ZMod N)} {c : ℝ} :
    IsCyclicFourierUniform A c ↔ ∀ r : ZMod N, r ≠ 0 → ‖setDftCoeff A r‖ ≤ c := by
  rw [isCyclicFourierUniform_iff]
  exact forall_congr' fun r ↦ imp_congr_right fun _ ↦ by rw [setDftCoeff_eq_fourierTransform]

end CyclicFourier

/-! ### Normalized 4-Term Arithmetic Progression Expectations -/

section AP4Expectation

variable {N : ℕ} [NeZero N]

/-- Normalized 4-term arithmetic progression expectation
$\mathbb{E}_{x, d \in \mathbb{Z}_N} f(x)\,f(x + d)\,f(x + 2d)\,f(x + 3d)$ on `ZMod N`. -/
noncomputable def expectAP4 (f : ZMod N → ℝ) : ℝ :=
  𝔼 x : ZMod N, 𝔼 d : ZMod N, f x * f (x + d) * f (x + 2 * d) * f (x + 3 * d)

/-- Function-level definitional formula for `ZMod.expectAP4`. -/
theorem expectAP4_def :
    expectAP4 (N := N) =
      fun f : ZMod N → ℝ ↦
        𝔼 x : ZMod N, 𝔼 d : ZMod N, f x * f (x + d) * f (x + 2 * d) * f (x + 3 * d) := by
  rfl

/-- Pointwise evaluation formula for `ZMod.expectAP4`. -/
@[simp, grind =]
theorem expectAP4_apply (f : ZMod N → ℝ) :
    expectAP4 f =
      𝔼 x : ZMod N, 𝔼 d : ZMod N, f x * f (x + d) * f (x + 2 * d) * f (x + 3 * d) := by
  rfl

/-- Nonnegativity of `ZMod.expectAP4 f` whenever `f` is pointwise nonnegative. -/
theorem expectAP4_nonneg_of_nonneg {f : ZMod N → ℝ} (hf : ∀ x : ZMod N, 0 ≤ f x) :
    0 ≤ expectAP4 f := by
  rw [expectAP4_apply]
  refine Finset.expect_nonneg fun x _ ↦ Finset.expect_nonneg fun d _ ↦ ?_
  have h0 := hf x
  have h1 := hf (x + d)
  have h2 := hf (x + 2 * d)
  have h3 := hf (x + 3 * d)
  positivity

/-- Upper bound `ZMod.expectAP4 f ≤ 1` for functions taking values in `[0, 1]`. -/
theorem expectAP4_le_one_of_mem_Icc {f : ZMod N → ℝ}
    (hf : ∀ x : ZMod N, f x ∈ Set.Icc (0 : ℝ) 1) :
    expectAP4 f ≤ 1 := by
  rw [expectAP4_apply]
  calc
    𝔼 x : ZMod N, 𝔼 d : ZMod N, f x * f (x + d) * f (x + 2 * d) * f (x + 3 * d)
      ≤ 𝔼 _x : ZMod N, 𝔼 _d : ZMod N, (1 : ℝ) := by
        refine Finset.expect_le_expect fun x _ ↦ Finset.expect_le_expect fun d _ ↦ ?_
        have h0 := hf x
        have h1 := hf (x + d)
        have h2 := hf (x + 2 * d)
        have h3 := hf (x + 3 * d)
        have h01 : f x * f (x + d) ≤ 1 := by nlinarith [h0.1, h0.2, h1.1, h1.2]
        have h012 : f x * f (x + d) * f (x + 2 * d) ≤ 1 := by
          nlinarith [h0.1, h1.1, h2.1, h2.2, h01]
        nlinarith [h0.1, h1.1, h2.1, h3.1, h3.2, h012]
    _ = 1 := by simp

/-- Normalized 4-term arithmetic progression density
$\mathbb{E}_{x, d \in \mathbb{Z}_N} A(x)\,A(x + d)\,A(x + 2d)\,A(x + 3d)$ of a subset
`A : Finset (ZMod N)`. -/
noncomputable def expectAP4Set (A : Finset (ZMod N)) : ℝ :=
  expectAP4 ((A : Set (ZMod N)).indicator 1)

/-- Function-level definitional formula for `ZMod.expectAP4Set`. -/
theorem expectAP4Set_def :
    expectAP4Set (N := N) =
      fun A : Finset (ZMod N) ↦ expectAP4 ((A : Set (ZMod N)).indicator 1) := by
  rfl

/-- Pointwise identification of `ZMod.expectAP4Set` with `ZMod.expectAP4` of the indicator. -/
theorem expectAP4Set_eq_expectAP4 (A : Finset (ZMod N)) :
    expectAP4Set A = expectAP4 ((A : Set (ZMod N)).indicator 1) := by
  rfl

/-- Nonnegativity of `ZMod.expectAP4Set A`. -/
theorem expectAP4Set_nonneg (A : Finset (ZMod N)) :
    0 ≤ expectAP4Set A := by
  rw [expectAP4Set_eq_expectAP4]
  refine expectAP4_nonneg_of_nonneg fun x ↦ ?_
  by_cases hx : x ∈ (A : Set (ZMod N)) <;> simp [hx]

/-- Upper bound `ZMod.expectAP4Set A ≤ 1`. -/
theorem expectAP4Set_le_one (A : Finset (ZMod N)) :
    expectAP4Set A ≤ 1 := by
  rw [expectAP4Set_eq_expectAP4]
  refine expectAP4_le_one_of_mem_Icc fun x ↦ ?_
  by_cases hx : x ∈ (A : Set (ZMod N)) <;> simp [hx]

end AP4Expectation

/-! ### Section 1 Quadratic-Difference and Fourier-Positivity Identities -/

section SectionOneIdentities

/-- Vanishing of the third forward difference $q(x) - 3q(x+d) + 3q(x+2d) - q(x+3d) = 0$ for any
quadratic polynomial $q(t) = a t^2 + b t + c$ over a commutative ring. -/
theorem quad_ap4_diff_eq_zero {R : Type*} [CommRing R] (a b c x d : R) :
    (a * x ^ 2 + b * x + c) - 3 * (a * (x + d) ^ 2 + b * (x + d) + c) +
      3 * (a * (x + 2 * d) ^ 2 + b * (x + 2 * d) + c) -
      (a * (x + 3 * d) ^ 2 + b * (x + 3 * d) + c) = 0 := by
  ring

/-- Exact Fourier identity for solutions $(x, y, z, w) \in B^4$ to $x - 3y + 3z - w = 0$:
$\mathbb{E}_{x, y, z \in \mathbb{Z}_N} B(x)B(y)B(z)B(x - 3y + 3z) =
\sum_{r \in \mathbb{Z}_N} \|\widehat{B}(r)\|^2 \|\widehat{B}(3r)\|^2$. -/
theorem expect_linear_quadruple_eq_sum_setDftCoeff {N : ℕ} [NeZero N] (B : Finset (ZMod N)) :
    (𝔼 x : ZMod N, 𝔼 y : ZMod N, 𝔼 z : ZMod N,
      ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) x) *
        ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) y) *
        ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) z) *
        ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) (x - 3 * y + 3 * z))) =
      ∑ r : ZMod N, ‖setDftCoeff B r‖ ^ 2 * ‖setDftCoeff B (3 * r)‖ ^ 2 := by
  let bR : ZMod N → ℝ := (B : Set (ZMod N)).indicator 1
  let bC : ZMod N → ℂ := fun x ↦ (bR x : ℂ)
  have hbC_eq : bC = (B : Set (ZMod N)).indicator 1 := by
    ext x
    by_cases hx : x ∈ (B : Set (ZMod N)) <;> simp [bC, bR, hx]
  have hC :
      ((𝔼 x : ZMod N, 𝔼 y : ZMod N, 𝔼 z : ZMod N,
          bR x * bR y * bR z * bR (x - 3 * y + 3 * z) : ℝ) : ℂ) =
        ∑ r : ZMod N, ((‖setDftCoeff B r‖ ^ 2 * ‖setDftCoeff B (3 * r)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [ofReal_expect, Complex.ofReal_mul, Complex.ofReal_pow]
    have hterm (x y z : ZMod N) :
        bC x * bC y * bC z * bC (x - 3 * y + 3 * z) =
          ∑ r : ZMod N, dftCoeff bC r *
            (bC x * stdAddChar (-((-r) * x))) *
            (bC y * stdAddChar (-(3 * r * y))) *
            (bC z * stdAddChar (-(-(3 * r) * z))) := by
      rw [← sum_dftCoeff_mul_stdAddChar bC (x - 3 * y + 3 * z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hchar : stdAddChar (r * (x - 3 * y + 3 * z)) =
          stdAddChar (-((-r) * x)) * stdAddChar (-(3 * r * y)) *
            stdAddChar (-(-(3 * r) * z)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      rw [hchar]
      ring
    change (𝔼 x : ZMod N, 𝔼 y : ZMod N, 𝔼 z : ZMod N,
        bC x * bC y * bC z * bC (x - 3 * y + 3 * z)) = _
    simp_rw [hterm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpull :
        (𝔼 x : ZMod N, 𝔼 y : ZMod N, 𝔼 z : ZMod N,
          dftCoeff bC r * (bC x * stdAddChar (-((-r) * x))) *
            (bC y * stdAddChar (-(3 * r * y))) *
            (bC z * stdAddChar (-(-(3 * r) * z)))) =
          dftCoeff bC r * dftCoeff bC (-r) * dftCoeff bC (3 * r) * dftCoeff bC (-(3 * r)) := by
      simp only [← Finset.mul_expect, ← Finset.expect_mul, ← dftCoeff_apply]
    rw [hpull]
    have hconj1 : dftCoeff bC (-r) = starRingEnd ℂ (dftCoeff bC r) := dftCoeff_ofReal_neg bR r
    have hconj3 : dftCoeff bC (-(3 * r)) = starRingEnd ℂ (dftCoeff bC (3 * r)) :=
      dftCoeff_ofReal_neg bR (3 * r)
    rw [hconj1, hconj3, hbC_eq, ← setDftCoeff_eq_dftCoeff, ← setDftCoeff_eq_dftCoeff]
    have hnorm1 : setDftCoeff B r * starRingEnd ℂ (setDftCoeff B r) =
        ((‖setDftCoeff B r‖ : ℂ) ^ 2) := Complex.mul_conj' (setDftCoeff B r)
    have hnorm3 : setDftCoeff B (3 * r) * starRingEnd ℂ (setDftCoeff B (3 * r)) =
        ((‖setDftCoeff B (3 * r)‖ : ℂ) ^ 2) := Complex.mul_conj' (setDftCoeff B (3 * r))
    calc
      setDftCoeff B r * starRingEnd ℂ (setDftCoeff B r) * setDftCoeff B (3 * r) *
          starRingEnd ℂ (setDftCoeff B (3 * r))
        = (setDftCoeff B r * starRingEnd ℂ (setDftCoeff B r)) *
            (setDftCoeff B (3 * r) * starRingEnd ℂ (setDftCoeff B (3 * r))) := by ring
      _ = ((‖setDftCoeff B r‖ : ℂ) ^ 2) * ((‖setDftCoeff B (3 * r)‖ : ℂ) ^ 2) := by
          rw [hnorm1, hnorm3]
  exact Complex.ofReal_injective (by simpa [bR] using hC)

/-- Fourier-positivity lower bound: for any `B : Finset (ZMod N)` of density $\beta = \#B / N$,
$\mathbb{E}_{x, y, z \in \mathbb{Z}_N} B(x)B(y)B(z)B(x - 3y + 3z) \ge \beta^4$. -/
theorem pow_four_density_le_expect_linear_quadruple {N : ℕ} [NeZero N] (B : Finset (ZMod N)) :
    ((#B : ℝ) / (N : ℝ)) ^ 4 ≤
      𝔼 x : ZMod N, 𝔼 y : ZMod N, 𝔼 z : ZMod N,
        ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) x) *
          ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) y) *
          ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) z) *
          ((B : Set (ZMod N)).indicator (1 : ZMod N → ℝ) (x - 3 * y + 3 * z)) := by
  rw [expect_linear_quadruple_eq_sum_setDftCoeff]
  have hle : ‖setDftCoeff B 0‖ ^ 2 * ‖setDftCoeff B (3 * 0)‖ ^ 2 ≤
      ∑ r : ZMod N, ‖setDftCoeff B r‖ ^ 2 * ‖setDftCoeff B (3 * r)‖ ^ 2 :=
    Finset.single_le_sum (f := fun r : ZMod N ↦ ‖setDftCoeff B r‖ ^ 2 * ‖setDftCoeff B (3 * r)‖ ^ 2)
      (fun r _ ↦ by positivity) (Finset.mem_univ (0 : ZMod N))
  have h0 : ‖setDftCoeff B 0‖ = (#B : ℝ) / (N : ℝ) := by
    rw [setDftCoeff_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [mul_zero, h0] at hle
  linarith [show ((#B : ℝ) / (N : ℝ)) ^ 2 * ((#B : ℝ) / (N : ℝ)) ^ 2 =
    ((#B : ℝ) / (N : ℝ)) ^ 4 by ring]

end SectionOneIdentities

/-! ### Cyclic Intervals and Signed Interval Combinations in `ZMod N` -/

section CyclicIntervals

/-- The cyclic interval $\{a, a + 1, \dots, a + (t - 1)\}$ of length parameter `t` starting at
`a : ZMod N`. -/
def cyclicInterval {N : ℕ} (a : ZMod N) (t : ℕ) : Finset (ZMod N) :=
  (Finset.range t).image (fun j : ℕ ↦ a + (j : ZMod N))

/-- Definitional formula for `cyclicInterval`. -/
theorem cyclicInterval_def {N : ℕ} (a : ZMod N) (t : ℕ) :
    cyclicInterval a t = (Finset.range t).image (fun j : ℕ ↦ a + (j : ZMod N)) := by
  rfl

/-- Membership characterization for `cyclicInterval`. -/
@[simp, grind =]
theorem mem_cyclicInterval_iff {N : ℕ} {a x : ZMod N} {t : ℕ} :
    x ∈ cyclicInterval a t ↔ ∃ j < t, a + (j : ZMod N) = x := by
  simp [cyclicInterval_def]

/-- A cyclic interval of length `0` is empty. -/
@[simp]
theorem cyclicInterval_zero {N : ℕ} (a : ZMod N) :
    cyclicInterval a 0 = ∅ := by
  simp [cyclicInterval_def]

/-- Upper bound `#(cyclicInterval a t) ≤ t` on the cardinality of a cyclic interval. -/
theorem card_cyclicInterval_le {N : ℕ} (a : ZMod N) (t : ℕ) :
    #(cyclicInterval a t) ≤ t := by
  rw [cyclicInterval_def]
  exact Finset.card_image_le.trans_eq (Finset.card_range t)

/-- Exact cardinality `#(cyclicInterval a t) = t` whenever `t ≤ N`. -/
theorem card_cyclicInterval {N : ℕ} (a : ZMod N) {t : ℕ} (ht : t ≤ N) :
    #(cyclicInterval a t) = t := by
  rw [cyclicInterval_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  have hcast : (j₁ : ZMod N) = (j₂ : ZMod N) := add_left_cancel heq
  have hj₁_lt : j₁ < N := lt_of_lt_of_le (Finset.mem_range.mp hj₁) ht
  have hj₂_lt : j₂ < N := lt_of_lt_of_le (Finset.mem_range.mp hj₂) ht
  calc
    j₁ = (j₁ : ZMod N).val := (ZMod.val_natCast_of_lt hj₁_lt).symm
    _ = (j₂ : ZMod N).val := congrArg ZMod.val hcast
    _ = j₂ := ZMod.val_natCast_of_lt hj₂_lt

/-- When `N ≤ t` (`[NeZero N]`), `cyclicInterval a t` covers all of `ZMod N`. -/
theorem cyclicInterval_eq_univ_of_le {N : ℕ} [NeZero N] (a : ZMod N) {t : ℕ} (ht : N ≤ t) :
    cyclicInterval a t = Finset.univ := by
  ext x
  simp only [mem_cyclicInterval_iff, Finset.mem_univ, iff_true]
  refine ⟨(x - a).val, lt_of_lt_of_le (ZMod.val_lt (x - a)) ht, ?_⟩
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- Translating `cyclicInterval a t` by `b` shifts the starting point to `a + b`. -/
theorem cyclicInterval_translate {N : ℕ} (a b : ZMod N) (t : ℕ) :
    (cyclicInterval a t).image (· + b) = cyclicInterval (a + b) t := by
  rw [cyclicInterval_def, cyclicInterval_def, Finset.image_image]
  exact Finset.image_congr fun j _ ↦ add_right_comm a (j : ZMod N) b

/-- Predicate asserting that `I : Finset (ZMod N)` is a cyclic interval in `ZMod N`. -/
def IsCyclicInterval {N : ℕ} (I : Finset (ZMod N)) : Prop :=
  ∃ (a : ZMod N) (t : ℕ), t ≤ N ∧ I = cyclicInterval a t

/-- Definitional formula for `IsCyclicInterval`. -/
theorem isCyclicInterval_def {N : ℕ} (I : Finset (ZMod N)) :
    IsCyclicInterval I = ∃ (a : ZMod N) (t : ℕ), t ≤ N ∧ I = cyclicInterval a t := by
  rfl

/-- Logical characterization of `IsCyclicInterval`. -/
@[simp, grind =]
theorem isCyclicInterval_iff {N : ℕ} {I : Finset (ZMod N)} :
    IsCyclicInterval I ↔ ∃ (a : ZMod N) (t : ℕ), t ≤ N ∧ I = cyclicInterval a t := by
  rfl

/-- Every `cyclicInterval a t` (`[NeZero N]`) satisfies `IsCyclicInterval`. -/
theorem isCyclicInterval_cyclicInterval {N : ℕ} [NeZero N] (a : ZMod N) (t : ℕ) :
    IsCyclicInterval (cyclicInterval a t) := by
  by_cases ht : t ≤ N
  · exact ⟨a, t, ht, rfl⟩
  · refine ⟨a, N, le_rfl, ?_⟩
    rw [cyclicInterval_eq_univ_of_le a (le_of_not_ge ht), cyclicInterval_eq_univ_of_le a le_rfl]

/-- Predicate asserting that `F : ZMod N → ℝ` is a $\pm 1$-linear combination of characteristic
functions of at most `m` pairwise disjoint cyclic intervals in `ZMod N`, each of cardinality at
least `minLen`. -/
def IsSignedIntervalComb {N : ℕ} (F : ZMod N → ℝ) (m : ℕ) (minLen : ℝ) : Prop :=
  ∃ (k : ℕ) (I : Fin k → Finset (ZMod N)) (ε : Fin k → ℝ),
    k ≤ m ∧
    Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
    (∀ i, IsCyclicInterval (I i)) ∧
    (∀ i, minLen ≤ (#(I i) : ℝ)) ∧
    (∀ i, ε i ∈ ({-1, 1} : Set ℝ)) ∧
    ∀ x : ZMod N, F x = ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 x

/-- Definitional formula for `IsSignedIntervalComb`. -/
theorem isSignedIntervalComb_def {N : ℕ} (F : ZMod N → ℝ) (m : ℕ) (minLen : ℝ) :
    IsSignedIntervalComb F m minLen =
      ∃ (k : ℕ) (I : Fin k → Finset (ZMod N)) (ε : Fin k → ℝ),
        k ≤ m ∧
        Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
        (∀ i, IsCyclicInterval (I i)) ∧
        (∀ i, minLen ≤ (#(I i) : ℝ)) ∧
        (∀ i, ε i ∈ ({-1, 1} : Set ℝ)) ∧
        ∀ x : ZMod N, F x = ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 x := by
  rfl

/-- Logical characterization of `IsSignedIntervalComb`. -/
theorem isSignedIntervalComb_iff {N : ℕ} {F : ZMod N → ℝ} {m : ℕ} {minLen : ℝ} :
    IsSignedIntervalComb F m minLen ↔
      ∃ (k : ℕ) (I : Fin k → Finset (ZMod N)) (ε : Fin k → ℝ),
        k ≤ m ∧
        Pairwise (fun i j ↦ Disjoint (I i) (I j)) ∧
        (∀ i, IsCyclicInterval (I i)) ∧
        (∀ i, minLen ≤ (#(I i) : ℝ)) ∧
        (∀ i, ε i ∈ ({-1, 1} : Set ℝ)) ∧
        ∀ x : ZMod N, F x = ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 x := by
  rfl

/-- The zero function is a $\pm 1$-combination of zero intervals for any budget `m` and minimum
length `minLen`. -/
theorem isSignedIntervalComb_zero {N : ℕ} (m : ℕ) (minLen : ℝ) :
    IsSignedIntervalComb (0 : ZMod N → ℝ) m minLen := by
  refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le m, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro x
    simp

/-- Every $\pm 1$-combination of characteristic functions of pairwise disjoint intervals takes
values in $\{-1, 0, 1\}$. -/
theorem IsSignedIntervalComb.mem_signs {N : ℕ} {F : ZMod N → ℝ} {m : ℕ} {minLen : ℝ}
    (hF : IsSignedIntervalComb F m minLen) (x : ZMod N) :
    F x ∈ ({-1, 0, 1} : Set ℝ) := by
  rcases hF with ⟨k, I, ε, _, hdisj, _, _, hε, hF_eq⟩
  rw [hF_eq x]
  by_cases hex : ∃ i : Fin k, x ∈ I i
  · rcases hex with ⟨i₀, hi₀⟩
    have hsum : ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 x = ε i₀ := by
      rw [Finset.sum_eq_single i₀]
      · have hmem : x ∈ (I i₀ : Set (ZMod N)) := hi₀
        simp [hmem]
      · intro j _ hj
        have hnot : x ∉ (I j : Set (ZMod N)) :=
          Finset.disjoint_left.mp (hdisj hj.symm) hi₀
        simp [hnot]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    rw [hsum]
    rcases hε i₀ with hneg | hpos
    · simp [hneg]
    · simp [hpos]
  · push Not at hex
    have hsum : ∑ i : Fin k, ε i * (I i : Set (ZMod N)).indicator 1 x = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : x ∉ (I i : Set (ZMod N)) := hex i
      simp [hnot]
    simp [hsum]

/-- Every $\pm 1$-combination of characteristic functions of pairwise disjoint intervals satisfies
`|F x| ≤ 1` everywhere. -/
theorem IsSignedIntervalComb.abs_le_one {N : ℕ} {F : ZMod N → ℝ} {m : ℕ} {minLen : ℝ}
    (hF : IsSignedIntervalComb F m minLen) (x : ZMod N) :
    |F x| ≤ 1 := by
  have hmem := hF.mem_signs x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> simp [h]

/-- Monotonicity of `IsSignedIntervalComb` in the interval-count upper bound and minimum-length
lower bound. -/
theorem IsSignedIntervalComb.mono {N : ℕ} {F : ZMod N → ℝ} {m₁ m₂ : ℕ} {L₁ L₂ : ℝ}
    (hF : IsSignedIntervalComb F m₁ L₁) (hm : m₁ ≤ m₂) (hL : L₂ ≤ L₁) :
    IsSignedIntervalComb F m₂ L₂ := by
  rcases hF with ⟨k, I, ε, hk, hdisj, hint, hlen, hε, hF_eq⟩
  exact ⟨k, I, ε, hk.trans hm, hdisj, hint, fun i ↦ hL.trans (hlen i), hε, hF_eq⟩

end CyclicIntervals

section AP3AndCount

variable {N : ℕ} [NeZero N]

/-- Characterization of `expectAP4Set A` as the normalized count of 4-term arithmetic
progressions `(x, x + d, x + 2 * d, x + 3 * d)` in `A^4`. -/
theorem expectAP4Set_eq_card_div_sq (A : Finset (ZMod N)) :
    expectAP4Set A =
      (((Finset.univ : Finset (ZMod N × ZMod N)).filter
          (fun p ↦ p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧
            p.1 + 2 * p.2 ∈ A ∧ p.1 + 3 * p.2 ∈ A)).card : ℝ) /
        (N : ℝ) ^ 2 := by
  classical
  rw [expectAP4Set_eq_expectAP4, expectAP4_apply]
  simp_rw [Fintype.expect_eq_sum_div_card, ZMod.card, ← Finset.sum_div, div_div, ← sq,
    ← Finset.sum_product']
  have hind : ∀ p : ZMod N × ZMod N,
      ((A : Set (ZMod N)).indicator (1 : ZMod N → ℝ) p.1) *
        ((A : Set (ZMod N)).indicator (1 : ZMod N → ℝ) (p.1 + p.2)) *
        ((A : Set (ZMod N)).indicator (1 : ZMod N → ℝ) (p.1 + 2 * p.2)) *
        ((A : Set (ZMod N)).indicator (1 : ZMod N → ℝ) (p.1 + 3 * p.2)) =
      if p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.1 + 3 * p.2 ∈ A then 1 else 0 := by
    intro ⟨x, d⟩
    by_cases h0 : x ∈ A <;> by_cases h1 : x + d ∈ A <;>
      by_cases h2 : x + 2 * d ∈ A <;> by_cases h3 : x + 3 * d ∈ A <;>
      simp [h0, h1, h2, h3]
  have huniv : (Finset.univ : Finset (ZMod N)) ×ˢ (Finset.univ : Finset (ZMod N)) =
      (Finset.univ : Finset (ZMod N × ZMod N)) := Finset.univ_product_univ
  rw [huniv, Finset.sum_congr rfl fun p _ ↦ hind p, Finset.sum_boole]

/-- Bridge identifying `expectAP4Set A` with `ZMod.ap4Count A / N ^ 2`. -/
theorem expectAP4Set_eq_ap4Count_div_sq (A : Finset (ZMod N)) :
    expectAP4Set A = (ZMod.ap4Count A : ℝ) / (N : ℝ) ^ 2 := by
  rw [expectAP4Set_eq_card_div_sq, ZMod.ap4Count_def]

/-- Normalized 3-term arithmetic progression expectation
$\mathbb{E}_{x, d \in \mathbb{Z}_N} f(x)\,f(x + d)\,f(x + 2d)$ on `ZMod N`. -/
noncomputable def expectAP3 (f : ZMod N → ℝ) : ℝ :=
  𝔼 x : ZMod N, 𝔼 d : ZMod N, f x * f (x + d) * f (x + 2 * d)

/-- Definitional formula for `expectAP3`. -/
theorem expectAP3_def :
    expectAP3 (N := N) =
      fun f : ZMod N → ℝ ↦
        𝔼 x : ZMod N, 𝔼 d : ZMod N, f x * f (x + d) * f (x + 2 * d) := by
  rfl

/-- Pointwise evaluation formula for `expectAP3`. -/
@[simp, grind =]
theorem expectAP3_apply (f : ZMod N → ℝ) :
    expectAP3 f =
      𝔼 x : ZMod N, 𝔼 d : ZMod N, f x * f (x + d) * f (x + 2 * d) := by
  rfl

/-- Normalized 3-term arithmetic progression density of a subset `A : Finset (ZMod N)`. -/
noncomputable def expectAP3Set (A : Finset (ZMod N)) : ℝ :=
  expectAP3 ((A : Set (ZMod N)).indicator 1)

/-- Definitional formula for `expectAP3Set`. -/
theorem expectAP3Set_def :
    expectAP3Set (N := N) =
      fun A : Finset (ZMod N) ↦ expectAP3 ((A : Set (ZMod N)).indicator 1) := by
  ext A
  rfl

/-- Pointwise identification of `expectAP3Set` with `expectAP3` of the indicator. -/
theorem expectAP3Set_eq_expectAP3 (A : Finset (ZMod N)) :
    expectAP3Set A = expectAP3 ((A : Set (ZMod N)).indicator 1) := by
  rfl

/-- Fourier identity for 3-term arithmetic progressions on `ZMod N`:
$\mathbb{E}_{x, d \in \mathbb{Z}_N} f(x)\,f(x + d)\,f(x + 2d) =
\sum_{r \in \mathbb{Z}_N} \widehat{f}(r)^2 \widehat{f}(-2r)$. -/
theorem expectAP3_eq_sum_dftCoeff (f : ZMod N → ℝ) :
    ((expectAP3 f : ℝ) : ℂ) =
      ∑ r : ZMod N,
        dftCoeff (fun x ↦ (f x : ℂ)) r ^ 2 * dftCoeff (fun x ↦ (f x : ℂ)) (-(2 * r)) := by
  let fC : ZMod N → ℂ := fun x ↦ (f x : ℂ)
  rw [expectAP3_apply, ofReal_expect]
  simp_rw [ofReal_expect, Complex.ofReal_mul]
  change (𝔼 x : ZMod N, 𝔼 d : ZMod N, fC x * fC (x + d) * fC (x + 2 * d)) = _
  have hreidx : ∀ x : ZMod N,
      (𝔼 d : ZMod N, fC x * fC (x + d) * fC (x + 2 * d)) =
        𝔼 y : ZMod N, fC x * fC y * fC (2 * y - x) := fun x ↦ by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft x)
      (fun d ↦ fC x * fC (x + d) * fC (x + 2 * d))
      (fun y ↦ fC x * fC y * fC (2 * y - x)) fun d ↦ ?_
    change fC x * fC (x + d) * fC (x + 2 * d) = fC x * fC (x + d) * fC (2 * (x + d) - x)
    congr 2; ring
  simp_rw [hreidx]
  have hterm (x y : ZMod N) :
      fC x * fC y * fC (2 * y - x) =
        ∑ r : ZMod N, dftCoeff fC r * (fC x * stdAddChar (-(r * x))) *
          (fC y * stdAddChar (-(-(2 * r) * y))) := by
    rw [← sum_dftCoeff_mul_stdAddChar fC (2 * y - x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hchar : stdAddChar (r * (2 * y - x)) =
        stdAddChar (-(r * x)) * stdAddChar (-(-(2 * r) * y)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [hchar]; ring
  simp_rw [hterm, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpull :
      (𝔼 x : ZMod N, 𝔼 y : ZMod N,
        dftCoeff fC r * (fC x * stdAddChar (-(r * x))) *
          (fC y * stdAddChar (-(-(2 * r) * y)))) =
        dftCoeff fC r * dftCoeff fC r * dftCoeff fC (-(2 * r)) := by
    simp only [← Finset.mul_expect, ← Finset.expect_mul, ← dftCoeff_apply]
  rw [hpull, sq]

/-- Expectation-normalized Parseval identity for the indicator of `A : Finset (ZMod N)`:
$\sum_{r \in \mathbb{Z}_N} \|\widehat{A}(r)\|^2 = \#A / N$. -/
theorem sum_norm_setDftCoeff_sq (A : Finset (ZMod N)) :
    ∑ r : ZMod N, ‖setDftCoeff A r‖ ^ 2 = (#A : ℝ) / (N : ℝ) := by
  let aR : ZMod N → ℝ := (A : Set (ZMod N)).indicator 1
  have hsq : ∑ r : ZMod N, ‖setDftCoeff A r‖ ^ 2 = 𝔼 x : ZMod N, aR x ^ 2 := by
    rw [← sum_norm_dftCoeff_ofReal_sq aR]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [setDftCoeff_eq_dftCoeff_ofReal]
  rw [hsq, Fintype.expect_eq_sum_div_card, ZMod.card]
  congr 1
  have hsum : ∑ x : ZMod N, aR x ^ 2 = ∑ _x ∈ A, (1 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ A) fun x _ hx ↦ by
      simp [aR, Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx)]]
    exact Finset.sum_congr rfl fun x hx ↦ by
      simp [aR, Set.indicator_of_mem (Finset.mem_coe.mpr hx)]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Normalized 3-AP counting bound for $c$-uniform subsets of `ZMod N` (`0 ≤ c`):
$|\mathbb{E}_{x, d} A(x)A(x+d)A(x+2d) - (|A|/N)^3| \le c \cdot (|A|/N)$. -/
theorem abs_expectAP3Set_sub_density_cube_le {A : Finset (ZMod N)} {c : ℝ}
    (hc : 0 ≤ c) (hU : IsCyclicFourierUniform A c) :
    |expectAP3Set A - ((#A : ℝ) / (N : ℝ)) ^ 3| ≤ c * ((#A : ℝ) / (N : ℝ)) := by
  classical
  have hU' : ∀ r : ZMod N, r ≠ 0 → ‖setDftCoeff A r‖ ≤ c :=
    isCyclicFourierUniform_iff_setDftCoeff.mp hU
  set α : ℝ := (#A : ℝ) / (N : ℝ)
  have hα0 : 0 ≤ α := by positivity
  have hC :
      ((expectAP3Set A - α ^ 3 : ℝ) : ℂ) =
        ∑ r ∈ Finset.univ.erase (0 : ZMod N),
          setDftCoeff A r ^ 2 * setDftCoeff A (-(2 * r)) := by
    have hα_C : (α : ℂ) = (#A : ℂ) / (N : ℂ) := by
      dsimp only [α]
      push_cast
      rfl
    rw [Complex.ofReal_sub, Complex.ofReal_pow, hα_C, expectAP3Set_eq_expectAP3,
      expectAP3_eq_sum_dftCoeff]
    simp_rw [← setDftCoeff_eq_dftCoeff_ofReal]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N))]
    simp only [mul_zero, neg_zero, setDftCoeff_zero]
    ring
  have hnorm_le :
      |expectAP3Set A - α ^ 3| ≤
        ∑ r ∈ Finset.univ.erase (0 : ZMod N),
          ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖ := by
    calc
      |expectAP3Set A - α ^ 3|
        = ‖((expectAP3Set A - α ^ 3 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ r ∈ Finset.univ.erase (0 : ZMod N),
            setDftCoeff A r ^ 2 * setDftCoeff A (-(2 * r))‖ := by rw [hC]
      _ ≤ ∑ r ∈ Finset.univ.erase (0 : ZMod N),
            ‖setDftCoeff A r ^ 2 * setDftCoeff A (-(2 * r))‖ := norm_sum_le _ _
      _ = ∑ r ∈ Finset.univ.erase (0 : ZMod N),
            ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [norm_mul, norm_pow]
  let S0 : Finset (ZMod N) := (Finset.univ.erase (0 : ZMod N)).filter fun r ↦ (2 : ZMod N) * r = 0
  let S1 : Finset (ZMod N) := (Finset.univ.erase (0 : ZMod N)).filter fun r ↦ (2 : ZMod N) * r ≠ 0
  have hsplit :
      (∑ r ∈ Finset.univ.erase (0 : ZMod N),
          ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖) =
        (∑ r ∈ S0, ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖) +
          ∑ r ∈ S1, ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖ :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS1_le :
      ∑ r ∈ S1, ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖ ≤
        c * ∑ r ∈ S1, ‖setDftCoeff A r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr_ne : (2 : ZMod N) * r ≠ 0 := (Finset.mem_filter.mp hr).2
    have hneg_ne : -(2 * r) ≠ 0 := neg_ne_zero.mpr hr_ne
    calc
      ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖
        ≤ ‖setDftCoeff A r‖ ^ 2 * c :=
          mul_le_mul_of_nonneg_left (hU' (-(2 * r)) hneg_ne) (sq_nonneg _)
      _ = c * ‖setDftCoeff A r‖ ^ 2 := mul_comm _ _
  have hparseval_erase :
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖setDftCoeff A r‖ ^ 2 = α - α ^ 2 := by
    have h0 : ‖setDftCoeff A 0‖ ^ 2 = α ^ 2 := by
      rw [setDftCoeff_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hsum := sum_norm_setDftCoeff_sq A
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N)), h0] at hsum
    linarith
  have hparseval_split :
      (∑ r ∈ S0, ‖setDftCoeff A r‖ ^ 2) + ∑ r ∈ S1, ‖setDftCoeff A r‖ ^ 2 = α - α ^ 2 := by
    rw [Finset.sum_filter_add_sum_filter_not, hparseval_erase]
  have hS0_sub : (S0 : Set (ZMod N)).Subsingleton := by
    intro r₁ hr₁ r₂ hr₂
    simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true] at hr₁ hr₂
    have hval_eq : ∀ {r : ZMod N}, r ≠ 0 → (2 : ZMod N) * r = 0 → 2 * r.val = N := by
      intro r hr0 h2r
      have hpos : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr0 ((ZMod.val_eq_zero r).mp h)
      have hlt : r.val < N := ZMod.val_lt r
      have hcast : ((2 * r.val : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, h2r]
      rcases (ZMod.natCast_eq_zero_iff (2 * r.val) N).mp hcast with ⟨k, hk⟩
      have hk_eq : k = 1 := by nlinarith
      rw [hk, hk_eq, mul_one]
    exact ZMod.val_injective N (by
      have h1 := hval_eq hr₁.1 hr₁.2
      have h2 := hval_eq hr₂.1 hr₂.2
      omega)
  refine hnorm_le.trans ?_
  rw [hsplit]
  rcases S0.eq_empty_or_nonempty with hS0_emp | ⟨r₀, hr₀⟩
  · have hS1_sum : ∑ r ∈ S1, ‖setDftCoeff A r‖ ^ 2 = α - α ^ 2 := by
      rw [hS0_emp, Finset.sum_empty, zero_add] at hparseval_split
      exact hparseval_split
    rw [hS0_emp, Finset.sum_empty, zero_add]
    refine hS1_le.trans ?_
    rw [hS1_sum]
    nlinarith [sq_nonneg α]
  · have hS0_eq : S0 = {r₀} := by
      ext r
      simp only [Finset.mem_singleton]
      exact ⟨fun hr ↦ hS0_sub hr hr₀, fun h ↦ h ▸ hr₀⟩
    have hr₀_mem : r₀ ∈ Finset.univ.erase (0 : ZMod N) ∧ (2 : ZMod N) * r₀ = 0 := by
      simpa [S0] using hr₀
    have hr₀_ne : r₀ ≠ 0 := (Finset.mem_erase.mp hr₀_mem.1).1
    have hneg2r₀ : -(2 * r₀) = 0 := by rw [hr₀_mem.2, neg_zero]
    have h0norm : ‖setDftCoeff A (-(2 * r₀))‖ = α := by
      rw [hneg2r₀, setDftCoeff_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hS1_sum : ∑ r ∈ S1, ‖setDftCoeff A r‖ ^ 2 = α - α ^ 2 - ‖setDftCoeff A r₀‖ ^ 2 := by
      rw [hS0_eq, Finset.sum_singleton] at hparseval_split
      linarith
    have hcomb :
        (∑ r ∈ S0, ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖) +
            ∑ r ∈ S1, ‖setDftCoeff A r‖ ^ 2 * ‖setDftCoeff A (-(2 * r))‖ ≤
          c * (α - α ^ 2) + ‖setDftCoeff A r₀‖ ^ 2 * (α - c) := by
      rw [hS0_eq, Finset.sum_singleton, h0norm]
      rw [hS1_sum] at hS1_le
      linarith
    refine hcomb.trans ?_
    by_cases hαc : α ≤ c
    · have hnonpos : ‖setDftCoeff A r₀‖ ^ 2 * (α - c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hαc)
      nlinarith [sq_nonneg α]
    · have hc_lt : c < α := lt_of_not_ge hαc
      have hr₀_bd : ‖setDftCoeff A r₀‖ ≤ c := hU' r₀ hr₀_ne
      have hsq_bd : ‖setDftCoeff A r₀‖ ^ 2 ≤ c ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hr₀_bd 2
      have hmul_bd : ‖setDftCoeff A r₀‖ ^ 2 * (α - c) ≤ c ^ 2 * (α - c) :=
        mul_le_mul_of_nonneg_right hsq_bd (sub_nonneg.mpr hc_lt.le)
      have hquad : 0 ≤ α ^ 2 - α * c + c ^ 2 := by nlinarith [sq_nonneg (α - c / 2)]
      nlinarith

/-- Normalized 3-AP counting bound for $c$-uniform subsets of `ZMod N` when `1 < N`:
$|\mathbb{E}_{x, d} A(x)A(x+d)A(x+2d) - (|A|/N)^3| \le c \cdot (|A|/N)$. -/
theorem abs_expectAP3Set_sub_density_cube_le_of_one_lt (hN : 1 < N)
    {A : Finset (ZMod N)} {c : ℝ} (hU : IsCyclicFourierUniform A c) :
    |expectAP3Set A - ((#A : ℝ) / (N : ℝ)) ^ 3| ≤ c * ((#A : ℝ) / (N : ℝ)) :=
  abs_expectAP3Set_sub_density_cube_le (hU.nonneg_of_one_lt hN) hU

end AP3AndCount

end Papers.arxiv_2004_07598
