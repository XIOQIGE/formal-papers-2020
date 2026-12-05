module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Ferrari, Isabella Furci, Stefano
   Serra-Capizzano, "Multilevel symmetrized Toeplitz structures and spectral distribution
   results for the related matrix-sequences", arXiv:2011.10835,
   https://arxiv.org/abs/2011.10835v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10835.Examples

/-!
# Source Discrepancies in Ferrari–Furci–Serra-Capizzano (`arXiv:2011.10835v1`)

This module formalizes machine-checked counterexamples and repairs on the shared paper carriers for
three statement discrepancies in the compiled LaTeX source of Paola Ferrari, Isabella Furci, and
Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz structures and spectral distribution
results for the related matrix-sequences* (`arXiv:2011.10835v1`).

## Main declarations

* **Discrepancy 1 (`Papers.arxiv_2011_10835`)**: `expIThetaOne`,
  `expIThetaOne_def`, `expIThetaOne_apply`, `expIThetaOne_eq_tensorProdFun_trigMonomial1D`,
  `isTrigPolyDeg_expIThetaOne`, `integrableOn_expIThetaOne`,
  `torusFourierCoeff_expIThetaOne`, `hasRealFourierCoeffs_expIThetaOne`,
  `torusFourierCoeffPos_expIThetaOne_im_eq_zero`,
  `torusFourierCoeffPos_expIThetaOne_one`,
  `torusFourierCoeffPos_expIThetaOne_neg_one`,
  `torusFourierCoeffPos_series_eval_pi_div_two`,
  `expIThetaOne_pi_div_two`,
  `not_eq_sum_torusFourierCoeffPos_expIThetaOne`, and
  `expIThetaOne_eq_sum_torusFourierCoeff`.
* **Discrepancy 2 (`Papers.arxiv_2011_10835`)**:
  `volume_fullTwoPiBox_sdiff_union`, `constOne_isTrigPolyDeg`,
  `constOne_integrableOn`, `constOne_hasRealFourierCoeffs`,
  `constOne_isPeriodPi2`,
  `not_hasSymbolEigenvalueDist_fullTwoPiBox_of_eqOn_pos_neg_const`,
  `not_hasSymbolEigenvalueDist_fullTwoPiBox_phiAbsSymbol`, and
  `not_areEquidistributed_fullTwoPiBox_phiAbsSymbol_psiAbsSymbol`.
* **Discrepancy 3 (`Papers.arxiv_2011_10835`)**: `printedStencilEx2`,
  `printedStencilEx2_def`, `printedStencilEx2_ne_mul`,
  `stencilColEx2_mul_stencilRowEx2_0_2`,
  `stencilColEx2_mul_stencilRowEx2_2_2`, and
  `torusFourierCoeff_ex2Symbol_ne_printedStencilEx2`.

## Source correspondence

* `multi_symm.tex`:
  * Section 2 (lines 131–133) vs. Section 3 (lines 314–316), Section 4 (,
    lines 517–519), and Section 5 Examples 5.1–5.2 (lines 560–576, 610–628).
  * Corollary 3.5 (, lines 448–472).
  * Example 5.2 (, Eq. , lines 607–628).

## Formalization Notes

1. **Sign convention discrepancy in Fourier coefficients vs. series expansion (lines 131–133 vs.
   314–316 and 517–519)**: Section 2 defines $\hat{f}_{\mathbf{j}}$ with $+\iota$ in the
   integral (`MeasureTheory.torusFourierCoeffPos`), whereas Section 3, Eq. (4.2), and Section 5
   expand trigonometric polynomials with $+\iota$ in the exponential sum and index stencils by the
   coefficient of $\mathrm{e}^{+\iota\langle\mathbf{j},\boldsymbol{\theta}\rangle}$. On the
   non-even univariate polynomial $f(\theta) = \mathrm{e}^{\iota\theta}$ (which has real Fourier
   coefficients under both sign conventions), the $+\iota$ integral yields $\hat{f}_1 = 0$ and
   $\hat{f}_{-1} = 1$, evaluating the series at $\theta = \pi/2$ to $-\iota \neq +\iota = f(\pi/2)$;
   the standard $-\iota$ integral (`MeasureTheory.torusFourierCoeff`) makes the expansion hold
   identically.
2. **Domain discrepancy in Corollary 3.5 (, lines 448–472) for $k \ge 2$**:
   the corollary states $\{Y_{\mathbf{n}} T_{\mathbf{n}}[f]\}_{\mathbf{n}} \sim_\lambda \phi_{|f|}$
   over $[-2\pi, 2\pi]^k$ while defining $\phi_g$ only on $[0, 2\pi]^k$ and $[-2\pi, 0)^k$. For
   $k \ge 2$, $[-2\pi, 2\pi]^k \setminus ([0, 2\pi]^k \cup [-2\pi, 0)^k)$ has positive Lebesgue
   measure $(2^k - 2)(2\pi)^k > 0$. For $k = 2$ and $f \equiv 1$,
   $Y_{\mathbf{n}} T_{\mathbf{n}}[1] = Y_{N(\mathbf{n})}$ has half eigenvalues $+1$ and half
   $-1$ along even sizes, refuting eigenvalue distribution on $[-2\pi, 2\pi]^2$ both directly for
   `phiAbsSymbol (fun _ ↦ 1)` and for every constant completion $c_0 \in \mathbb{C}$ outside
   $[0, 2\pi]^2 \cup [-2\pi, 0)^2$.
3. **Transposed stencil entries in Example 5.2 (, Eq. ,
   lines 607–628)**: in the printed $3 \times 3$ stencil equality, entries $(0, 2)$ and $(2, 2)$
   ($-3$ and $9$) are swapped relative to the outer product $[-3, 10, 1]^T [0, 4, -3]$ and the
   Fourier coefficients $\hat{f}_{(1,1)} = 9$ and $\hat{f}_{(-1,1)} = -3$ of `ex2Symbol`.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2011_10835

/-! ### 1. Sign Convention Discrepancy in Fourier Integrals vs. Series Expansions -/

section FourierSignDiscrepancy

/-- Univariate complex exponential symbol `θ ↦ exp(i * θ 0)` on `Fin 1 → ℝ`. -/
noncomputable def expIThetaOne (θ : Fin 1 → ℝ) : ℂ :=
  Complex.exp (Complex.I * θ 0)

/-- Definitional characterization of `expIThetaOne`. -/
theorem expIThetaOne_def :
    expIThetaOne = fun θ : Fin 1 → ℝ ↦ Complex.exp (Complex.I * θ 0) := rfl

@[simp, grind =]
theorem expIThetaOne_apply (θ : Fin 1 → ℝ) :
    expIThetaOne θ = Complex.exp (Complex.I * θ 0) := rfl

/-- `expIThetaOne` is the 1-level tensor product of the frequency-`1` monomial
`trigMonomial1D 1`. -/
theorem expIThetaOne_eq_tensorProdFun_trigMonomial1D :
    expIThetaOne = tensorProdFun (fun _ : Fin 1 ↦ trigMonomial1D 1) := by
  ext θ
  simp [expIThetaOne_apply, tensorProdFun_apply, trigMonomial1D_apply]

/-- `expIThetaOne` is a univariate trigonometric polynomial of degree at most `1`. -/
theorem isTrigPolyDeg_expIThetaOne :
    IsTrigPolyDeg (fun _ : Fin 1 ↦ 1) expIThetaOne := by
  rw [isTrigPolyDeg_def]
  let j₀ : Fin 1 → ℤ := fun _ ↦ 1
  let c : (Fin 1 → ℤ) → ℂ := fun j ↦ if j = j₀ then 1 else 0
  refine ⟨c, fun θ ↦ ?_⟩
  have hj₀ : j₀ ∈ boxFreqSet (fun _ : Fin 1 ↦ 1) := by
    rw [mem_boxFreqSet_iff]; intro _; dsimp only [j₀]; omega
  rw [Finset.sum_eq_single j₀]
  · simp [c, j₀, expIThetaOne_apply]
  · intro j _ hj; simp [c, hj]
  · intro hmem; exact absurd hj₀ hmem

/-- `expIThetaOne` is integrable on `MeasureTheory.symmPiBox 1`. -/
theorem integrableOn_expIThetaOne :
    IntegrableOn expIThetaOne (symmPiBox 1) volume :=
  isTrigPolyDeg_expIThetaOne.integrableOn_symmPiBox

/-- Standard (`-i`) Fourier coefficients of `expIThetaOne`: `1` at frequency `1`,
`0` elsewhere. -/
theorem torusFourierCoeff_expIThetaOne (j : Fin 1 → ℤ) :
    torusFourierCoeff expIThetaOne j = if j = (fun _ : Fin 1 ↦ 1) then 1 else 0 := by
  rw [expIThetaOne_eq_tensorProdFun_trigMonomial1D, torusFourierCoeff_tensorProdFun,
    Fin.prod_univ_one, fourierCoeff1D_trigMonomial1D]
  by_cases hj : j = fun _ : Fin 1 ↦ 1
  · subst hj; simp
  · have hj0 : j 0 ≠ (1 : ℤ) := fun heq ↦ hj (funext fun i ↦ by fin_cases i; exact heq)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, ite_eq_right_iff.mpr fun h ↦ absurd h hj0]

/-- `expIThetaOne` has real Fourier coefficients under `MeasureTheory.torusFourierCoeff`
(all coefficients are `0` or `1`). -/
theorem hasRealFourierCoeffs_expIThetaOne :
    HasRealFourierCoeffs expIThetaOne := by
  rw [hasRealFourierCoeffs_iff]
  intro j
  rw [torusFourierCoeff_expIThetaOne]
  split_ifs <;> simp

/-- `expIThetaOne` also has real Fourier coefficients under the `+i` integral convention
`MeasureTheory.torusFourierCoeffPos`. -/
theorem torusFourierCoeffPos_expIThetaOne_im_eq_zero (j : Fin 1 → ℤ) :
    (torusFourierCoeffPos expIThetaOne j).im = 0 := by
  rw [torusFourierCoeffPos_eq_torusFourierCoeff_neg, torusFourierCoeff_expIThetaOne]
  split_ifs <;> simp

/-- Under the `+i` integral convention `MeasureTheory.torusFourierCoeffPos`, the frequency-`1`
coefficient of `expIThetaOne` vanishes. -/
theorem torusFourierCoeffPos_expIThetaOne_one :
    torusFourierCoeffPos expIThetaOne (fun _ : Fin 1 ↦ 1) = 0 := by
  rw [torusFourierCoeffPos_eq_torusFourierCoeff_neg, torusFourierCoeff_expIThetaOne]
  have hne : -(fun _ : Fin 1 ↦ (1 : ℤ)) ≠ fun _ : Fin 1 ↦ 1 := by
    intro h; have h0 := congrFun h 0; simp at h0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Under the `+i` integral convention `MeasureTheory.torusFourierCoeffPos`, the frequency-`-1`
coefficient of `expIThetaOne` is `1`. -/
theorem torusFourierCoeffPos_expIThetaOne_neg_one :
    torusFourierCoeffPos expIThetaOne (fun _ : Fin 1 ↦ -1) = 1 := by
  rw [torusFourierCoeffPos_eq_torusFourierCoeff_neg, torusFourierCoeff_expIThetaOne]
  have heq : -(fun _ : Fin 1 ↦ (-1 : ℤ)) = fun _ : Fin 1 ↦ 1 := by ext; simp
  rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]

/-- Evaluating `expIThetaOne` at `(π / 2)` yields `i`. -/
theorem expIThetaOne_pi_div_two :
    expIThetaOne (fun _ : Fin 1 ↦ Real.pi / 2) = Complex.I := by
  rw [expIThetaOne_apply, Complex.ofReal_div, Complex.ofReal_ofNat,
    show Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi / 2 : ℂ) * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- Evaluating the degree-`1` trigonometric expansion using `MeasureTheory.torusFourierCoeffPos`
at `(π / 2)` yields `-i`. -/
theorem torusFourierCoeffPos_series_eval_pi_div_two :
    (∑ j ∈ boxFreqSet (fun _ : Fin 1 ↦ 1),
      torusFourierCoeffPos expIThetaOne j *
        Complex.exp (Complex.I * ∑ i : Fin 1, (j i : ℂ) * ((fun _ : Fin 1 ↦ Real.pi / 2) i))) =
      -Complex.I := by
  let jNeg : Fin 1 → ℤ := fun _ ↦ -1
  have hjNeg : jNeg ∈ boxFreqSet (fun _ : Fin 1 ↦ 1) := by
    rw [mem_boxFreqSet_iff]; intro _; dsimp only [jNeg]; omega
  rw [Finset.sum_eq_single jNeg]
  · rw [show jNeg = fun _ : Fin 1 ↦ -1 from rfl, torusFourierCoeffPos_expIThetaOne_neg_one, one_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul]
    rw [Complex.ofReal_div, Complex.ofReal_ofNat,
      show Complex.I * -((Real.pi : ℂ) / 2) = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  · intro j _ hj
    have hcoeff : torusFourierCoeffPos expIThetaOne j = 0 := by
      rw [torusFourierCoeffPos_eq_torusFourierCoeff_neg, torusFourierCoeff_expIThetaOne]
      have hne : -j ≠ fun _ : Fin 1 ↦ 1 := by
        intro heq; apply hj; ext i; have hi := congrFun heq i; dsimp [jNeg] at hi ⊢; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rw [hcoeff, zero_mul]
  · intro hmem; exact absurd hjNeg hmem

/-- Refutation of the trigonometric polynomial expansion under `MeasureTheory.torusFourierCoeffPos`:
for `expIThetaOne`, the `+i` Fourier coefficient expansion disagrees at `(π / 2)`. -/
theorem not_eq_sum_torusFourierCoeffPos_expIThetaOne :
    ¬ ∀ θ : Fin 1 → ℝ, expIThetaOne θ = ∑ j ∈ boxFreqSet (fun _ : Fin 1 ↦ 1),
      torusFourierCoeffPos expIThetaOne j *
        Complex.exp (Complex.I * ∑ i : Fin 1, (j i : ℂ) * θ i) := by
  intro hall
  have hpi2 := hall (fun _ : Fin 1 ↦ Real.pi / 2)
  rw [expIThetaOne_pi_div_two, torusFourierCoeffPos_series_eval_pi_div_two] at hpi2
  have him := congrArg Complex.im hpi2
  simp only [Complex.I_im, Complex.neg_im] at him
  norm_num at him

/-- With the standard `-i` Fourier integral `MeasureTheory.torusFourierCoeff`,
`expIThetaOne` coincides everywhere with its finite Fourier expansion. -/
theorem expIThetaOne_eq_sum_torusFourierCoeff (θ : Fin 1 → ℝ) :
    expIThetaOne θ = ∑ j ∈ boxFreqSet (fun _ : Fin 1 ↦ 1),
      torusFourierCoeff expIThetaOne j *
        Complex.exp (Complex.I * ∑ i : Fin 1, (j i : ℂ) * θ i) :=
  isTrigPolyDeg_expIThetaOne.eq_sum_torusFourierCoeff θ

end FourierSignDiscrepancy

/-! ### 2. Domain Discrepancy on `[-2π, 2π]^k` for `k ≥ 2` -/

section CorollaryDomainCounterexample

private lemma posPiBox_subset_fullTwoPiBox (k : ℕ) : posPiBox k ⊆ fullTwoPiBox k := by
  intro θ hθ; rw [mem_posPiBox_iff] at hθ; rw [mem_fullTwoPiBox_iff]
  intro i; exact ⟨by linarith [(hθ i).1, Real.pi_pos], (hθ i).2⟩

private lemma negTwoPiBox_subset_fullTwoPiBox (k : ℕ) : negTwoPiBox k ⊆ fullTwoPiBox k := by
  intro θ hθ; rw [mem_negTwoPiBox_iff] at hθ; rw [mem_fullTwoPiBox_iff]
  intro i; exact ⟨(hθ i).1, by linarith [(hθ i).2, Real.pi_pos]⟩

private lemma disjoint_posPiBox_negTwoPiBox {k : ℕ} (hk : 1 ≤ k) :
    Disjoint (posPiBox k) (negTwoPiBox k) := by
  rw [Set.disjoint_left]; intro θ h1 h2
  rw [mem_posPiBox_iff] at h1; rw [mem_negTwoPiBox_iff] at h2
  have h01 := (h1 ⟨0, hk⟩).1; have h02 := (h2 ⟨0, hk⟩).2; linarith

/-- For `k ≥ 2`, the mixed-sign region `[-2π, 2π]^k \ ([0, 2π]^k ∪ [-2π, 0)^k)` has strictly
positive Lebesgue measure `(2^k - 2)(2π)^k`. -/
theorem volume_fullTwoPiBox_sdiff_union {k : ℕ} (hk : 2 ≤ k) :
    volume (fullTwoPiBox k \ (posPiBox k ∪ negTwoPiBox k)) =
      ENNReal.ofReal (((2 : ℝ) ^ k - 2) * (2 * Real.pi) ^ k) ∧
      0 < volume (fullTwoPiBox k \ (posPiBox k ∪ negTwoPiBox k)) := by
  have hsub : posPiBox k ∪ negTwoPiBox k ⊆ fullTwoPiBox k :=
    Set.union_subset (posPiBox_subset_fullTwoPiBox k) (negTwoPiBox_subset_fullTwoPiBox k)
  have hm_union : MeasurableSet (posPiBox k ∪ negTwoPiBox k) :=
    (measurableSet_posPiBox k).union (measurableSet_negTwoPiBox k)
  have hdisj : Disjoint (posPiBox k) (negTwoPiBox k) :=
    disjoint_posPiBox_negTwoPiBox (by omega)
  have hvol_union : volume (posPiBox k ∪ negTwoPiBox k) =
      ENNReal.ofReal (2 * (2 * Real.pi) ^ k) := by
    rw [measure_union hdisj (measurableSet_negTwoPiBox k), volume_posPiBox, volume_negTwoPiBox,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hvol_ne_top : volume (posPiBox k ∪ negTwoPiBox k) ≠ ⊤ := by
    rw [hvol_union]; exact ENNReal.ofReal_ne_top
  have hpow4 : (4 * Real.pi) ^ k = (2 : ℝ) ^ k * (2 * Real.pi) ^ k := by
    rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring, mul_pow]
  have hdiff_eq : (4 * Real.pi) ^ k - 2 * (2 * Real.pi) ^ k =
      ((2 : ℝ) ^ k - 2) * (2 * Real.pi) ^ k := by rw [hpow4]; ring
  have hvol_sdiff : volume (fullTwoPiBox k \ (posPiBox k ∪ negTwoPiBox k)) =
      ENNReal.ofReal (((2 : ℝ) ^ k - 2) * (2 * Real.pi) ^ k) := by
    rw [measure_sdiff hsub hm_union.nullMeasurableSet hvol_ne_top, volume_fullTwoPiBox, hvol_union,
      ← ENNReal.ofReal_sub _ (by positivity), hdiff_eq]
  have h4pow : (2 : ℝ) < (2 : ℝ) ^ k := by
    calc (2 : ℝ) < 2 ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  refine ⟨hvol_sdiff, ?_⟩
  rw [hvol_sdiff, ENNReal.ofReal_pos]
  exact mul_pos (by linarith) (pow_pos Real.two_pi_pos k)

/-- The constant symbol `1` on `Fin 2 → ℝ` is a trigonometric polynomial of degree `0`. -/
theorem constOne_isTrigPolyDeg :
    IsTrigPolyDeg (0 : Fin 2 → ℕ) (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) := by
  rw [isTrigPolyDeg_def]
  refine ⟨fun _ ↦ 1, fun θ ↦ ?_⟩
  have h0 : (0 : Fin 2 → ℤ) ∈ boxFreqSet (0 : Fin 2 → ℕ) := by
    rw [mem_boxFreqSet_iff]; intro i; simp
  rw [Finset.sum_eq_single (0 : Fin 2 → ℤ)]
  · simp
  · intro j hj hne
    rw [mem_boxFreqSet_iff] at hj
    exfalso; apply hne; ext i; have hi := hj i
    change -(0 : ℤ) ≤ j i ∧ j i ≤ (0 : ℤ) at hi
    change j i = 0
    omega
  · intro hmem; exact absurd h0 hmem

/-- The constant symbol `1` on `Fin 2 → ℝ` is integrable on `MeasureTheory.symmPiBox 2`. -/
theorem constOne_integrableOn :
    IntegrableOn (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) (symmPiBox 2) volume :=
  constOne_isTrigPolyDeg.integrableOn_symmPiBox

private lemma torusFourierCoeff_constOne_eq {j : Fin 2 → ℤ} :
    torusFourierCoeff (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) j =
      if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    have h2pi_nn : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 := by positivity
    have h2pi : (2 * (Real.pi : ℂ)) ^ 2 ≠ 0 := by simp [Real.pi_ne_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, torusFourierCoeff_def]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
      Complex.exp_zero, mul_one, setIntegral_const, measureReal_def, volume_symmPiBox,
      ENNReal.toReal_ofReal h2pi_nn, Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ h2pi
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
    exact constOne_isTrigPolyDeg.torusFourierCoeff_eq_zero ⟨i, by simp [abs_pos.mpr hi]⟩

/-- The constant symbol `1` on `Fin 2 → ℝ` has real Fourier coefficients (`1` at `0`, `0`
elsewhere). -/
theorem constOne_hasRealFourierCoeffs :
    HasRealFourierCoeffs (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) := by
  rw [hasRealFourierCoeffs_iff]
  intro j
  rw [torusFourierCoeff_constOne_eq]
  split_ifs <;> simp

/-- The constant symbol `1` on `Fin 2 → ℝ` is `(2π)`-periodic in each coordinate. -/
theorem constOne_isPeriodPi2 :
    IsPeriodPi2 (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) :=
  constOne_isTrigPolyDeg.isPeriodPi2

private lemma multilevelToeplitz_constOne_eq_one (n : Fin 2 → ℕ) :
    multilevelToeplitz n (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) = 1 := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [multilevelToeplitz_apply_multiIdxEquivFin, torusFourierCoeff_constOne_eq, Matrix.one_apply]
  have heq : (fun i : Fin 2 ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) = 0 ↔
      multiIdxEquivFin n a = multiIdxEquivFin n b := by
    rw [(multiIdxEquivFin n).injective.eq_iff, funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [Pi.zero_apply, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]
  by_cases h : (fun i : Fin 2 ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) = 0
  · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h hm,
      ite_eq_left_iff.mpr fun hm ↦ absurd (heq.mp h) hm]
  · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h,
      ite_eq_right_iff.mpr fun hm ↦ absurd (heq.mpr hm) h]

private noncomputable def unitTentAround (a : ℂ) (z : ℂ) : ℂ :=
  ((max (0 : ℝ) (1 - 2 * ‖z - a‖) : ℝ) : ℂ)

private lemma continuous_unitTentAround (a : ℂ) : Continuous (unitTentAround a) := by
  refine Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub ?_))
  exact continuous_const.mul (continuous_norm.comp (continuous_sub_right a))

private lemma hasCompactSupport_unitTentAround (a : ℂ) :
    HasCompactSupport (unitTentAround a) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (‖a‖ + 1)) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hdist : 1 < ‖z - a‖ := by linarith [norm_sub_norm_le z a]
  have hle0 : 1 - 2 * ‖z - a‖ ≤ 0 := by linarith
  apply hz
  simp [unitTentAround, max_eq_left hle0]

private lemma unitTentAround_eval_pm_one {a b : ℂ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) : unitTentAround a b = if a = b then 1 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp [unitTentAround]
  · have hnorm : ‖(-1 : ℂ) - 1‖ = 2 := by
      rw [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    simp only [unitTentAround, hnorm]; norm_num
  · have hnorm : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
      rw [show (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
    simp only [unitTentAround, hnorm]; norm_num
  · simp [unitTentAround]

private lemma antiIdentity_eigenvalues_and_sum {N : ℕ}
    (hY : ((antiIdentity N).map Complex.ofReal).IsHermitian) :
    (∀ j : Fin N, hY.eigenvalues j = 1 ∨ hY.eigenvalues j = -1) ∧
      (Even N → ∑ j : Fin N, (hY.eigenvalues j : ℂ) = 0) := by
  let Y : Matrix (Fin N) (Fin N) ℂ := (antiIdentity N).map Complex.ofReal
  let U : Matrix (Fin N) (Fin N) ℂ := (hY.eigenvectorUnitary : unitaryGroup (Fin N) ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ (hY.eigenvalues i : ℂ)
  have hspec : Y = U * D * Uᴴ := by
    simpa [Y, U, D, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hY.spectral_theorem
  have hU1 : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hY.eigenvectorUnitary.2
  have hYY : Y * Y = 1 := by
    have hmap : ∀ M : Matrix (Fin N) (Fin N) ℝ, M.map Complex.ofReal = M.map Complex.ofRealHom :=
      fun _ ↦ rfl
    rw [show Y = (antiIdentity N).map Complex.ofReal from rfl, hmap, ← Matrix.map_mul,
      antiIdentity_mul_self,
      Matrix.map_one Complex.ofRealHom (RingHom.map_zero _) (RingHom.map_one _)]
  have hDD : D * D = 1 := by
    calc D * D = 1 * D * 1 * D * 1 := by simp only [Matrix.one_mul, Matrix.mul_one]
      _ = (Uᴴ * U) * D * (Uᴴ * U) * D * (Uᴴ * U) := by rw [hU1]
      _ = Uᴴ * ((U * D * Uᴴ) * (U * D * Uᴴ)) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Y * Y) * U := by rw [← hspec]
      _ = Uᴴ * 1 * U := by rw [hYY]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  refine ⟨fun j ↦ ?_, fun hEven ↦ ?_⟩
  · have hjj := congrFun (congrFun hDD j) j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq] at hjj
    rw [← sq] at hjj
    exact sq_eq_one_iff.mp (by exact_mod_cast hjj)
  · have htr0 : Y.trace = 0 := by
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Matrix.diag_apply, show Y = (antiIdentity N).map Complex.ofReal from rfl,
        Matrix.map_apply, antiIdentity_apply]
      have hne : x ≠ x.rev := by
        intro h; have hval := congrArg Fin.val h; rw [Fin.val_rev] at hval
        rcases hEven with ⟨q, hq⟩; have hxlt := x.isLt; omega
      simp [hne]
    have htr : Y.trace = D.trace := by
      calc Y.trace = (U * D * Uᴴ).trace := by rw [hspec]
        _ = (Uᴴ * (U * D)).trace := Matrix.trace_mul_comm (U * D) Uᴴ
        _ = ((Uᴴ * U) * D).trace := by rw [Matrix.mul_assoc]
        _ = D.trace := by rw [hU1, Matrix.one_mul]
    rw [Matrix.trace_diagonal] at htr
    simpa [htr0] using htr.symm

private lemma avg_charpoly_unitTent_even {N : ℕ} (hN : 0 < N) (hEven : Even N)
    {a : ℂ} (ha : a = 1 ∨ a = -1) :
    (N : ℂ)⁻¹ * (((antiIdentity N).map Complex.ofReal).charpoly.roots.map
      (unitTentAround a)).sum = (1 / 2 : ℂ) := by
  let Y : Matrix (Fin N) (Fin N) ℂ := (antiIdentity N).map Complex.ofReal
  have hY : Y.IsHermitian := by
    ext h l
    simp only [Y, conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      antiIdentity_apply]
    have hiff : l = h.rev ↔ h = l.rev := by rw [← Fin.rev_eq_iff, eq_comm]
    simp [hiff]
  obtain ⟨heig, hsum_zero⟩ := antiIdentity_eigenvalues_and_sum hY
  rw [hY.roots_charpoly_eq_eigenvalues, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum]
  have hsum_eigs : ∑ j : Fin N, unitTentAround a (hY.eigenvalues j : ℂ) =
      ∑ j : Fin N, ((1 / 2 : ℂ) + (a / 2) * (hY.eigenvalues j : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : (hY.eigenvalues j : ℂ) = 1 ∨ (hY.eigenvalues j : ℂ) = -1 := by
      rcases heig j with hj | hj <;> simp [hj]
    rw [unitTentAround_eval_pm_one ha hbj]
    rcases ha with rfl | rfl <;> rcases heig j with hj | hj <;> rw [hj] <;> norm_num
  change (N : ℂ)⁻¹ * ∑ j : Fin N, unitTentAround a (hY.eigenvalues j : ℂ) = 1 / 2
  rw [hsum_eigs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hsum_zero hEven, mul_zero, add_zero]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hNc, one_mul]

private lemma symbolIntegralFunctional_fullTwoPiBox_piecewise {c₀ : ℂ} {φ : (Fin 2 → ℝ) → ℂ}
    (hpos : ∀ θ ∈ posPiBox 2, φ θ = 1)
    (hneg : ∀ θ ∈ negTwoPiBox 2, φ θ = -1)
    (hother : ∀ θ ∈ fullTwoPiBox 2 \ (posPiBox 2 ∪ negTwoPiBox 2), φ θ = c₀)
    (F : ℂ → ℂ) :
    MeasureTheory.symbolIntegralFunctional (fullTwoPiBox 2) φ F =
      (1 / 4 : ℂ) * F 1 + (1 / 4 : ℂ) * F (-1) + (1 / 2 : ℂ) * F c₀ := by
  let D : Set (Fin 2 → ℝ) := fullTwoPiBox 2
  let Q₁ : Set (Fin 2 → ℝ) := posPiBox 2
  let Q₂ : Set (Fin 2 → ℝ) := negTwoPiBox 2
  let R : Set (Fin 2 → ℝ) := D \ (Q₁ ∪ Q₂)
  have hsub : Q₁ ∪ Q₂ ⊆ D :=
    Set.union_subset (posPiBox_subset_fullTwoPiBox 2) (negTwoPiBox_subset_fullTwoPiBox 2)
  have hdisj12 : Disjoint Q₁ Q₂ := disjoint_posPiBox_negTwoPiBox (by omega)
  have hdisj_union_R : Disjoint (Q₁ ∪ Q₂) R := disjoint_sdiff_self_right
  have hmQ₁ : MeasurableSet Q₁ := measurableSet_posPiBox 2
  have hmQ₂ : MeasurableSet Q₂ := measurableSet_negTwoPiBox 2
  have hmD : MeasurableSet D := measurableSet_fullTwoPiBox 2
  have hmR : MeasurableSet R := hmD.diff (hmQ₁.union hmQ₂)
  have hvolQ₁ : volume Q₁ = ENNReal.ofReal ((2 * Real.pi) ^ 2) := volume_posPiBox 2
  have hvolQ₂ : volume Q₂ = ENNReal.ofReal ((2 * Real.pi) ^ 2) := volume_negTwoPiBox 2
  have hvolD : volume D = ENNReal.ofReal ((4 * Real.pi) ^ 2) := volume_fullTwoPiBox 2
  have hvol_union : volume (Q₁ ∪ Q₂) = ENNReal.ofReal (2 * (2 * Real.pi) ^ 2) := by
    rw [measure_union hdisj12 hmQ₂, hvolQ₁, hvolQ₂,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hvolR : volume R = ENNReal.ofReal (2 * (2 * Real.pi) ^ 2) := by
    have hne_top : volume (Q₁ ∪ Q₂) ≠ ⊤ := by rw [hvol_union]; exact ENNReal.ofReal_ne_top
    rw [measure_sdiff hsub (hmQ₁.union hmQ₂).nullMeasurableSet hne_top, hvolD, hvol_union,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring
  have hrQ₁ : volume.real Q₁ = (2 * Real.pi) ^ 2 := by
    rw [measureReal_def, hvolQ₁, ENNReal.toReal_ofReal (by positivity)]
  have hrQ₂ : volume.real Q₂ = (2 * Real.pi) ^ 2 := by
    rw [measureReal_def, hvolQ₂, ENNReal.toReal_ofReal (by positivity)]
  have hrD : volume.real D = 4 * (2 * Real.pi) ^ 2 := by
    rw [measureReal_def, hvolD, ENNReal.toReal_ofReal (by positivity)]; ring
  have hrR : volume.real R = 2 * (2 * Real.pi) ^ 2 := by
    rw [measureReal_def, hvolR, ENNReal.toReal_ofReal (by positivity)]
  have hEq1 : Set.EqOn (fun θ ↦ F (φ θ)) (fun _ ↦ F 1) Q₁ :=
    fun θ hθ ↦ by dsimp only; rw [hpos θ hθ]
  have hEq2 : Set.EqOn (fun θ ↦ F (φ θ)) (fun _ ↦ F (-1)) Q₂ :=
    fun θ hθ ↦ by dsimp only; rw [hneg θ hθ]
  have hEqR : Set.EqOn (fun θ ↦ F (φ θ)) (fun _ ↦ F c₀) R :=
    fun θ hθ ↦ by dsimp only; rw [hother θ hθ]
  have hint1 : IntegrableOn (fun θ ↦ F (φ θ)) Q₁ volume :=
    (integrableOn_const (by rw [hvolQ₁]; exact ENNReal.ofReal_ne_top)).congr_fun hEq1.symm hmQ₁
  have hint2 : IntegrableOn (fun θ ↦ F (φ θ)) Q₂ volume :=
    (integrableOn_const (by rw [hvolQ₂]; exact ENNReal.ofReal_ne_top)).congr_fun hEq2.symm hmQ₂
  have hintR : IntegrableOn (fun θ ↦ F (φ θ)) R volume :=
    (integrableOn_const (by rw [hvolR]; exact ENNReal.ofReal_ne_top)).congr_fun hEqR.symm hmR
  have hint12 : IntegrableOn (fun θ ↦ F (φ θ)) (Q₁ ∪ Q₂) volume :=
    hint1.union hint2
  have hD_eq : D = (Q₁ ∪ Q₂) ∪ R := (Set.union_sdiff_cancel hsub).symm
  have hInt : ∫ θ in D, F (φ θ) =
      ((2 * Real.pi) ^ 2 : ℂ) * F 1 + ((2 * Real.pi) ^ 2 : ℂ) * F (-1) +
        ((2 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) * F c₀ := by
    rw [hD_eq, setIntegral_union hdisj_union_R hmR hint12 hintR,
      setIntegral_union hdisj12 hmQ₂ hint1 hint2,
      setIntegral_congr_fun hmQ₁ hEq1, setIntegral_congr_fun hmQ₂ hEq2,
      setIntegral_congr_fun hmR hEqR, setIntegral_const, setIntegral_const, setIntegral_const,
      hrQ₁, hrQ₂, hrR, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    push_cast; rfl
  rw [symbolIntegralFunctional_apply, hInt, hrD]
  have hpi2 : ((2 * Real.pi) ^ 2 : ℂ) ≠ 0 := by
    have hpos2 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
    exact_mod_cast hpos2.ne'
  push_cast
  field_simp [hpi2]
  ring

/-- For every constant `c₀ : ℂ` assigned on `[-2π, 2π]^2 \ ([0, 2π]^2 ∪ [-2π, 0)^2)`, any
completion `φ` of the piecewise reflected symbol of `f ≡ 1` fails to be an asymptotic eigenvalue
symbol for `{Y_n T_n[1]}_n` on `fullTwoPiBox 2` (`[-2π, 2π]^2`). -/
theorem not_hasSymbolEigenvalueDist_fullTwoPiBox_of_eqOn_pos_neg_const
    (c₀ : ℂ) (φ : (Fin 2 → ℝ) → ℂ)
    (hpos : ∀ θ ∈ posPiBox 2,
      φ θ = (‖periodicExtendBox (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) θ‖ : ℂ))
    (hneg : ∀ θ ∈ negTwoPiBox 2,
      φ θ = -(‖periodicExtendBox (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) (-θ)‖ : ℂ))
    (hother : ∀ θ ∈ fullTwoPiBox 2 \ (posPiBox 2 ∪ negTwoPiBox 2), φ θ = c₀) :
    ¬ HasSymbolEigenvalueDist (multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
        multilevelToeplitz n (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)))
      (fullTwoPiBox 2) φ := by
  intro hdist
  have hpos1 : ∀ θ ∈ posPiBox 2, φ θ = 1 := fun θ hθ ↦ by
    rw [hpos θ hθ, periodicExtendBox_def]; simp
  have hneg1 : ∀ θ ∈ negTwoPiBox 2, φ θ = -1 := fun θ hθ ↦ by
    rw [hneg θ hθ, periodicExtendBox_def]; simp
  let nSeq : ℕ → Fin 2 → ℕ := fun m _ ↦ 2 * (m + 1)
  have htend_idx : Tendsto nSeq atTop (multiIndexAtTop 2) := by
    rw [multiIndexAtTop_def, Filter.tendsto_pi]
    intro _
    exact tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ 2 * (m + 1) by omega) tendsto_id
  have htent_eq (a : ℂ) (ha : a = 1 ∨ a = -1) :
      symbolIntegralFunctional (fullTwoPiBox 2) φ (unitTentAround a) = 1 / 2 := by
    have hlim := (hdist (unitTentAround a) (continuous_unitTentAround a)
      (hasCompactSupport_unitTentAround a)).comp htend_idx
    have hconst : (fun m : ℕ ↦ ((∏ i : Fin 2, nSeq m i : ℕ) : ℂ)⁻¹ *
        ((((antiIdentity (∏ i : Fin 2, nSeq m i)).map Complex.ofReal *
          multilevelToeplitz (nSeq m) (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))).charpoly.roots.map
            (unitTentAround a))).sum) = fun _ ↦ (1 / 2 : ℂ) := by
      ext m
      rw [multilevelToeplitz_constOne_eq_one, Matrix.mul_one]
      have hNpos : 0 < ∏ i : Fin 2, nSeq m i := by
        simp only [nSeq, Fin.prod_univ_two]; positivity
      have hNEven : Even (∏ i : Fin 2, nSeq m i) := by
        simp only [nSeq, Fin.prod_univ_two]
        exact ⟨2 * (m + 1) * (m + 1), by ring⟩
      exact avg_charpoly_unitTent_even hNpos hNEven ha
    exact tendsto_nhds_unique (hlim.congr (fun m ↦ congrFun hconst m)) tendsto_const_nhds
  have h1 := htent_eq 1 (Or.inl rfl)
  have hm1 := htent_eq (-1) (Or.inr rfl)
  rw [symbolIntegralFunctional_fullTwoPiBox_piecewise hpos1 hneg1 hother,
    unitTentAround_eval_pm_one (Or.inl rfl) (Or.inl rfl),
    unitTentAround_eval_pm_one (Or.inl rfl) (Or.inr rfl)] at h1
  rw [symbolIntegralFunctional_fullTwoPiBox_piecewise hpos1 hneg1 hother,
    unitTentAround_eval_pm_one (Or.inr rfl) (Or.inl rfl),
    unitTentAround_eval_pm_one (Or.inr rfl) (Or.inr rfl)] at hm1
  norm_num at h1 hm1
  have hnorm_quarter {a : ℂ} (ht : unitTentAround a c₀ = 1 / 2) : ‖c₀ - a‖ = 1 / 4 := by
    have hre : max (0 : ℝ) (1 - 2 * ‖c₀ - a‖) = 1 / 2 := by
      simpa [unitTentAround] using congrArg Complex.re ht
    rcases max_choice (0 : ℝ) (1 - 2 * ‖c₀ - a‖) with h0 | h0 <;> linarith [h0.symm.trans hre]
  have hd1 : ‖c₀ - 1‖ = 1 / 4 := hnorm_quarter (by linear_combination (2 : ℂ) * h1)
  have hdm1 : ‖c₀ - (-1 : ℂ)‖ = 1 / 4 := hnorm_quarter (by linear_combination (2 : ℂ) * hm1)
  have htri : ‖(1 : ℂ) - (-1 : ℂ)‖ ≤ ‖c₀ - (-1 : ℂ)‖ + ‖c₀ - 1‖ := by
    rw [show (1 : ℂ) - (-1 : ℂ) = (c₀ - (-1 : ℂ)) - (c₀ - 1) by ring]; exact norm_sub_le _ _
  have hnorm2 : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
    rw [show (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num
  linarith

/-- Direct refutation on the shared symbol carrier `phiAbsSymbol`: for `k = 2` and `f ≡ 1`,
`{Y_n T_n[1]}_n` (and `{(realSymmetrizedToeplitz n 1).map Complex.ofReal}_n`) fails to have
asymptotic eigenvalue distribution `phiAbsSymbol 1` over `fullTwoPiBox 2` (`[-2π, 2π]^2`). -/
theorem not_hasSymbolEigenvalueDist_fullTwoPiBox_phiAbsSymbol :
    ¬ HasSymbolEigenvalueDist (multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
          multilevelToeplitz n (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)))
        (fullTwoPiBox 2) (phiAbsSymbol (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))) ∧
      ¬ HasSymbolEigenvalueDist (multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
        (fun n ↦ (realSymmetrizedToeplitz n (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))).map Complex.ofReal)
        (fullTwoPiBox 2) (phiAbsSymbol (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))) := by
  have hnot : ¬ HasSymbolEigenvalueDist (multiIndexAtTop 2) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
        multilevelToeplitz n (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)))
      (fullTwoPiBox 2) (phiAbsSymbol (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))) := by
    refine not_hasSymbolEigenvalueDist_fullTwoPiBox_of_eqOn_pos_neg_const (-1)
      (phiAbsSymbol (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))) ?_ ?_ ?_
    · intro θ hθ
      rw [phiAbsSymbol_apply, phiMultilevel_of_mem_posPiBox _ hθ]
    · intro θ hθ
      have hnot_pos : θ ∉ posPiBox 2 := fun hp ↦
        disjoint_left.mp (disjoint_posPiBox_negTwoPiBox (by omega)) hp hθ
      rw [phiAbsSymbol_apply, phiMultilevel_of_notMem_posPiBox _ hnot_pos, Complex.ofReal_neg]
    · intro θ hθ
      have hnot_pos : θ ∉ posPiBox 2 := fun hp ↦ hθ.2 (Or.inl hp)
      rw [phiAbsSymbol_apply, phiMultilevel_of_notMem_posPiBox _ hnot_pos, periodicExtendBox_def]
      simp
  refine ⟨hnot, fun hreal ↦ hnot ?_⟩
  have heq :
      (fun n : Fin 2 → ℕ ↦
          (realSymmetrizedToeplitz n (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))).map Complex.ofReal) =
        fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
          multilevelToeplitz n (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)) :=
    funext fun n ↦ map_ofReal_realSymmetrizedToeplitz n constOne_hasRealFourierCoeffs
  rwa [← heq]

/-- For `k = 2` and `f ≡ 1`, `phiAbsSymbol 1` on `fullTwoPiBox 2` (`[-2π, 2π]^2`) is not
equidistributed with `psiAbsSymbol 1` on `symmSplitBox 2` (`[-2π, 0]^2 ∪ [0, 2π]^2`). -/
theorem not_areEquidistributed_fullTwoPiBox_phiAbsSymbol_psiAbsSymbol :
    ¬ AreEquidistributed (fullTwoPiBox 2) (phiAbsSymbol (fun _ : Fin 2 → ℝ ↦ (1 : ℂ)))
      (symmSplitBox 2) (psiAbsSymbol (fun _ : Fin 2 → ℝ ↦ (1 : ℂ))) := by
  intro heq
  have hpsi := (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz (k := 2) (by decide)
    constOne_integrableOn constOne_hasRealFourierCoeffs).1
  exact not_hasSymbolEigenvalueDist_fullTwoPiBox_phiAbsSymbol.1
    (hpsi.of_areEquidistributed heq.symm)

end CorollaryDomainCounterexample

/-! ### 3. Swapped Stencil Entries (`[-3, 10, 1]^T * [0, 4, -3]`) -/

section StencilEx2Discrepancy

/-- The printed `3 × 3` matrix with `(0, 2)` and `(2, 2)` entries `-3` and `9` (swapped relative to
`stencilColEx2 * stencilRowEx2`). -/
def printedStencilEx2 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, -12, -3], ![0, 40, -30], ![0, 4, 9]]

/-- Definitional characterization of `printedStencilEx2`. -/
theorem printedStencilEx2_def :
    printedStencilEx2 = Matrix.of ![![0, -12, -3], ![0, 40, -30], ![0, 4, 9]] := rfl

/-- The printed `3 × 3` stencil differs from the outer product `stencilColEx2 * stencilRowEx2`. -/
theorem printedStencilEx2_ne_mul :
    printedStencilEx2 ≠ stencilColEx2 * stencilRowEx2 := by
  intro heq
  have h02 := congrFun (congrFun heq 0) 2
  simp [printedStencilEx2_def, stencilColEx2_apply, stencilRowEx2_apply, Matrix.mul_apply] at h02

/-- The `(0, 2)` entry of `stencilColEx2 * stencilRowEx2` is `9 ≠ -3`. -/
theorem stencilColEx2_mul_stencilRowEx2_0_2 :
    (stencilColEx2 * stencilRowEx2) 0 2 = 9 ∧ (stencilColEx2 * stencilRowEx2) 0 2 ≠ -3 := by
  simp [stencilColEx2_apply, stencilRowEx2_apply, Matrix.mul_apply]

/-- The `(2, 2)` entry of `stencilColEx2 * stencilRowEx2` is `-3 ≠ 9`. -/
theorem stencilColEx2_mul_stencilRowEx2_2_2 :
    (stencilColEx2 * stencilRowEx2) 2 2 = -3 ∧ (stencilColEx2 * stencilRowEx2) 2 2 ≠ 9 := by
  simp [stencilColEx2_apply, stencilRowEx2_apply, Matrix.mul_apply]

/-- On the shared symbol `ex2Symbol`, the `(1, 1)` and `(-1, 1)` Fourier coefficients disagree
with the `(0, 2)` and `(2, 2)` entries of `printedStencilEx2`. -/
theorem torusFourierCoeff_ex2Symbol_ne_printedStencilEx2 :
    torusFourierCoeff ex2Symbol ![1, 1] ≠ ((printedStencilEx2 0 2 : ℤ) : ℂ) ∧
      torusFourierCoeff ex2Symbol ![-1, 1] ≠ ((printedStencilEx2 2 2 : ℤ) : ℂ) := by
  rw [torusFourierCoeff_ex2Symbol_1_1, torusFourierCoeff_ex2Symbol_neg_1_1, printedStencilEx2_def]
  norm_num

end StencilEx2Discrepancy

end Papers.arxiv_2011_10835
