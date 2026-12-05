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

public import Papers.arxiv_2011_10835.Main

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Further Results on Separable Symbols, Monomial Stability, and Singular Values

This module formalizes Section 4 (, lines 476–536) of Paola Ferrari,
Isabella Furci, and Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz structures and
spectral distribution results for the related matrix-sequences* (`arXiv:2011.10835v1`).

## Main declarations

* **Separable symmetrized symbol `h_f` and direct rearrangement (`Papers.arxiv_2011_10835`)**:
  - `separableSymmSymbol` (`_def`, `_apply`, `_im_eq_zero`, `_eq_of_periodic`),
    `periodicExtendBox_tensorProdFun`, `norm_separableSymmSymbol`.
  - `areEquidistributed_psiAbsSymbol_separableSymmSymbol`,
    `areEquidistributed_phiAbsSymbol_separableSymmSymbol`, and
    `areEquidistributed_fullTwoPiBox_neg_mul_separableSymmSymbol`.
* **Separable Toeplitz factorization and monomial terms (`Papers.arxiv_2011_10835`)**:
  - `kronProd_antiIdentity_mul_toeplitz1D`,
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable`, and
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable_of_periodic`.
  - `trigMonomial1D` (`_def`, `_apply`, `periodic_trigMonomial1D`,
    `norm_trigMonomial1D`, `integrableOn_trigMonomial1D_Icc`, `fourierCoeff1D_trigMonomial1D`,
    `tensorProdFun_trigMonomial1D`),
    `eq_sum_separable_trigMonomial_of_isTrigPolyDeg`,
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_smul_trigMonomial`, and
    `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_trigMonomial`.
* **Singular-value distributions and modulus rearrangements (`Papers.arxiv_2011_10835`)**:
  - `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_psi`,
    `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_phi`,
    `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_separable`, and
    `exists_perm_singularValues_eq_abs_eigenvalues_symmetrizedToeplitz`.
  - `areEquidistributed_norm_psiAbsSymbol_symmPiBox`,
    `areEquidistributed_norm_phiAbsSymbol_symmPiBox`, and
    `areEquidistributed_norm_separableSymmSymbol_symmPiBox`.

## Source correspondence

Corresponds to Section 4 (, lines 476–536) of
`multi_symm.tex` (`arXiv:2011.10835v1`):

* Equation (, line 491): `separableSymmSymbol`.
* Kronecker factorization (lines 499–503): `kronProd_antiIdentity_mul_toeplitz1D`.
* Proposition 4.1 (, lines 484–513):
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable`,
  `areEquidistributed_psiAbsSymbol_separableSymmSymbol`, and
  `areEquidistributed_phiAbsSymbol_separableSymmSymbol`.
* Trigonometric polynomial expansion (, lines 517–520):
  `eq_sum_separable_trigMonomial_of_isTrigPolyDeg`.
* Termwise monomial spectral distribution (line 524):
  `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_trigMonomial`.
* Singular-value distributions (, lines 527–533):
  `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_psi`,
  `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_phi`, and
  `hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_separable`.
* Singular values as moduli of Hermitian eigenvalues and modulus rearrangements (line 535):
  `exists_perm_singularValues_eq_abs_eigenvalues_symmetrizedToeplitz`,
  `areEquidistributed_norm_psiAbsSymbol_symmPiBox`,
  `areEquidistributed_norm_phiAbsSymbol_symmPiBox`, and
  `areEquidistributed_norm_separableSymmSymbol_symmPiBox`.

## Formalization Notes

* By Discrepancy 1 in `Papers/arxiv_2011_10835/Errata.lean`, the trigonometric polynomial
  expansion (, lines 517–520) uses the standard `-i` Fourier
  coefficient `MeasureTheory.torusFourierCoeff`.
* Line 494 states that `ψ_{|f|}` and `φ_{|f|}` are rearrangements of `h_f`: here `h_f`
  (`separableSymmSymbol`) is supported on `fullTwoPiBox k`
  (`[-2\pi, 2\pi]^k`), whereas `ψ_{|f|}` and `φ_{|f|}` are formalized on
  `symmSplitBox k` (`[-2\pi, 0]^k ∪ [0, 2\pi]^k`), consistent with Discrepancy 2
  in `Papers/arxiv_2011_10835/Errata.lean`.
* Minor LaTeX typos in the source: line 506 writes `\psi_{|f_i|}` for index `j` and lines 520
  and 524 print a stray `1` in `\hat{f}_{j_1,j_2,1\dots,j_k}`.
* Note on sign in line 524: when `\hat{f}_j < 0`,
  `Y_n T_n[\hat{f}_j \mathrm{e}^{i\langle j, \theta\rangle}]` has separable symbol
  `|\hat{f}_j| h_{\mathrm{e}^{i\langle j, \cdot\rangle}}`, which is nevertheless equidistributed
  on `[-2\pi, 2\pi]^k` with `\hat{f}_j h_{\mathrm{e}^{i\langle j, \cdot\rangle}}` because
  `separableSymmSymbol` is symmetric under negation on `[-2\pi, 2\pi]^k`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix

/-! ### 1. Separable Symmetrized Symbol and Direct Rearrangement on `[-2π, 2π]^k` -/

namespace Papers.arxiv_2011_10835

section SeparableSymbol

/-- Separable symmetrized spectral symbol `h_f = ψ_{|f₁|} ⊗ ⋯ ⊗ ψ_{|fₖ|}` associated with
`k` univariate generating symbols `fs : ∀ _ : Fin k, ℝ → ℂ`. -/
def separableSymmSymbol {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) : (Fin k → ℝ) → ℂ :=
  tensorProdFun fun i ↦ psiUnilevelSymbol (fs i)

/-- Definitional formula for `separableSymmSymbol`. -/
theorem separableSymmSymbol_def {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) :
    separableSymmSymbol fs = tensorProdFun fun i ↦ psiUnilevelSymbol (fs i) := rfl

@[simp, grind =]
theorem separableSymmSymbol_apply {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) (θ : Fin k → ℝ) :
    separableSymmSymbol fs θ = ∏ i : Fin k, psiUnilevelSymbol (fs i) (θ i) := by
  rw [separableSymmSymbol_def, tensorProdFun_apply]

/-- `separableSymmSymbol fs` is real-valued everywhere on `Fin k → ℝ`. -/
theorem separableSymmSymbol_im_eq_zero {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) (θ : Fin k → ℝ) :
    (separableSymmSymbol fs θ).im = 0 := by
  rw [separableSymmSymbol_apply]
  have hreal (i : Fin k) : psiUnilevelSymbol (fs i) (θ i) =
      ((psiUnilevel (fun t ↦ ‖periodicExtend1D (fs i) t‖) (θ i) : ℝ) : ℂ) :=
    psiUnilevelSymbol_apply (fs i) (θ i)
  simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_im]

/-- When each univariate symbol `fs i` is `(2π)`-periodic, `separableSymmSymbol fs`
simplifies to the tensor product of `psiUnilevel (fun t ↦ ‖fs i t‖)` without periodic
extension. -/
theorem separableSymmSymbol_eq_of_periodic {k : ℕ} {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, Function.Periodic (fs i) (2 * Real.pi)) (θ : Fin k → ℝ) :
    separableSymmSymbol fs θ =
      ∏ i : Fin k, (psiUnilevel (fun t ↦ ‖fs i t‖) (θ i) : ℂ) := by
  rw [separableSymmSymbol_apply]
  exact Finset.prod_congr rfl fun i _ ↦ psiUnilevelSymbol_eq_of_periodic (hfs i) (θ i)

/-- Periodic box extension distributes coordinatewise over `MeasureTheory.tensorProdFun`. -/
theorem periodicExtendBox_tensorProdFun {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) (θ : Fin k → ℝ) :
    periodicExtendBox (tensorProdFun fs) θ =
      tensorProdFun (fun i ↦ periodicExtend1D (fs i)) θ := by
  rw [periodicExtendBox_def, tensorProdFun_apply, tensorProdFun_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [periodicExtend1D_apply]

/-- Pointwise modulus of `separableSymmSymbol fs`. -/
theorem norm_separableSymmSymbol {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ) (θ : Fin k → ℝ) :
    ‖separableSymmSymbol fs θ‖ =
      ∏ i : Fin k, ‖periodicExtend1D (fs i) (if 0 ≤ θ i then θ i else θ i + 2 * Real.pi)‖ := by
  rw [separableSymmSymbol_apply, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [psiUnilevelSymbol_apply, psiUnilevel_apply]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  · rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

end SeparableSymbol

section SeparableEquidist

private def orthantBox {k : ℕ} (ε : Fin k → Bool) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i ↦ if ε i then Set.Icc 0 (2 * Real.pi) else Set.Ico (-2 * Real.pi) 0

private def posOrthantBox {k : ℕ} (ε : Fin k → Bool) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i ↦ if ε i then Set.Icc 0 (2 * Real.pi) else Set.Ico 0 (2 * Real.pi)

private lemma measurableSet_orthantBox {k : ℕ} (ε : Fin k → Bool) :
    MeasurableSet (orthantBox ε) :=
  MeasurableSet.univ_pi fun i ↦ by cases ε i <;> [exact measurableSet_Ico; exact measurableSet_Icc]

private lemma fullTwoPiBox_eq_iUnion_orthantBox (k : ℕ) :
    fullTwoPiBox k = ⋃ ε : Fin k → Bool, orthantBox ε := by
  ext θ
  simp only [mem_fullTwoPiBox_iff, Set.mem_iUnion, orthantBox, Set.mem_univ_pi]
  constructor
  · intro hθ
    refine ⟨fun i ↦ decide (0 ≤ θ i), fun i ↦ ?_⟩
    by_cases hi : 0 ≤ θ i
    · simp only [decide_eq_true_eq.mpr hi, ↓reduceIte, Set.mem_Icc]
      exact ⟨hi, (hθ i).2⟩
    · simp only [decide_eq_false_iff_not.mpr hi, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico]
      exact ⟨(hθ i).1, lt_of_not_ge hi⟩
  · rintro ⟨ε, hε⟩ i
    have hi := hε i
    cases h : ε i <;> rw [h] at hi
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at hi
      exact ⟨hi.1, by linarith [Real.pi_pos]⟩
    · simp only [↓reduceIte, Set.mem_Icc] at hi
      exact ⟨by linarith [Real.pi_pos], hi.2⟩

private lemma pairwise_disjoint_orthantBox (k : ℕ) :
    Pairwise fun ε₁ ε₂ : Fin k → Bool ↦ Disjoint (orthantBox ε₁) (orthantBox ε₂) := by
  intro ε₁ ε₂ hne
  rw [Set.disjoint_left]
  intro θ h₁ h₂
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h1i := h₁ i (Set.mem_univ i)
  have h2i := h₂ i (Set.mem_univ i)
  dsimp only at h1i h2i
  cases b1 : ε₁ i <;> cases b2 : ε₂ i
  · exact hi (b1.trans b2.symm)
  · simp only [b1, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at h1i
    simp only [b2, ↓reduceIte, Set.mem_Icc] at h2i
    linarith
  · simp only [b1, ↓reduceIte, Set.mem_Icc] at h1i
    simp only [b2, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at h2i
    linarith
  · exact hi (b1.trans b2.symm)

private def orthantShiftEquiv {k : ℕ} (ε : Fin k → Bool) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toFun θ i := θ i + if ε i then 0 else 2 * Real.pi
  invFun u i := u i - if ε i then 0 else 2 * Real.pi
  left_inv θ := by ext i; dsimp only; ring
  right_inv u := by ext i; dsimp only; ring
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add_const _
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub_const _

private lemma measurePreserving_orthantShiftEquiv {k : ℕ} (ε : Fin k → Bool) :
    MeasurePreserving (orthantShiftEquiv ε) volume volume := by
  let c : Fin k → ℝ := fun i ↦ if ε i then 0 else 2 * Real.pi
  change MeasurePreserving (fun θ ↦ θ + c) volume volume
  exact measurePreserving_add_right (volume : Measure (Fin k → ℝ)) c

private lemma preimage_orthantShiftEquiv {k : ℕ} (ε : Fin k → Bool) :
    (orthantShiftEquiv ε) ⁻¹' posOrthantBox ε = orthantBox ε := by
  ext θ
  simp only [Set.mem_preimage, posOrthantBox, orthantBox, Set.mem_univ_pi, orthantShiftEquiv,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  refine forall_congr' fun i ↦ ?_
  cases ε i
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · simp

private lemma posOrthantBox_ae_eq_posPiBox {k : ℕ} (ε : Fin k → Bool) :
    (posOrthantBox ε : Set (Fin k → ℝ)) =ᵐ[volume] posPiBox k := by
  rw [posOrthantBox, posPiBox_def, volume_pi]
  refine Measure.ae_eq_set_pi fun i _ ↦ ?_
  cases ε i
  · simpa using Ico_ae_eq_Icc
  · rfl

private def negSignCount {k : ℕ} (ε : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ ε i = false).card

private lemma separableSymmSymbol_eqOn_orthantBox {k : ℕ} (fs : ∀ _ : Fin k, ℝ → ℂ)
    (ε : Fin k → Bool) {θ : Fin k → ℝ} (hθ : θ ∈ orthantBox ε) :
    separableSymmSymbol fs θ =
      (-1 : ℂ) ^ negSignCount ε *
        (‖periodicExtendBox (tensorProdFun fs) (orthantShiftEquiv ε θ)‖ : ℂ) := by
  rw [separableSymmSymbol_apply, periodicExtendBox_tensorProdFun, tensorProdFun_apply,
    norm_prod, Complex.ofReal_prod]
  have hfactor (i : Fin k) : psiUnilevelSymbol (fs i) (θ i) =
      (if ε i then (1 : ℂ) else (-1 : ℂ)) *
        (‖periodicExtend1D (fs i) ((orthantShiftEquiv ε θ) i)‖ : ℂ) := by
    have hi := hθ i (Set.mem_univ i)
    dsimp only at hi
    cases h : ε i
    · rw [h] at hi
      simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] at hi
      have hsh : (orthantShiftEquiv ε θ) i = θ i + 2 * Real.pi := by
        simp [orthantShiftEquiv, h]
      rw [hsh, psiUnilevelSymbol_apply, psiUnilevel_of_neg _ hi.2, Complex.ofReal_neg]
      simp
    · rw [h] at hi
      simp only [↓reduceIte, Set.mem_Icc] at hi
      have hsh : (orthantShiftEquiv ε θ) i = θ i := by simp [orthantShiftEquiv, h]
      rw [hsh, psiUnilevelSymbol_apply, psiUnilevel_of_nonneg _ hi.1]
      simp
  calc ∏ i : Fin k, psiUnilevelSymbol (fs i) (θ i)
      = ∏ i : Fin k, ((if ε i then (1 : ℂ) else (-1 : ℂ)) *
          (‖periodicExtend1D (fs i) ((orthantShiftEquiv ε θ) i)‖ : ℂ)) :=
        Finset.prod_congr rfl fun i _ ↦ hfactor i
    _ = (∏ i : Fin k, (if ε i then (1 : ℂ) else (-1 : ℂ))) *
          ∏ i : Fin k, (‖periodicExtend1D (fs i) ((orthantShiftEquiv ε θ) i)‖ : ℂ) :=
        Finset.prod_mul_distrib
    _ = (-1 : ℂ) ^ negSignCount ε *
          ∏ i : Fin k, (‖periodicExtend1D (fs i) ((orthantShiftEquiv ε θ) i)‖ : ℂ) := by
        congr 1
        have hif (i : Fin k) :
            (if ε i then (1 : ℂ) else (-1 : ℂ)) = if ε i = false then (-1 : ℂ) else 1 := by
          cases ε i <;> simp
        simp_rw [hif, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl

private lemma integrableOn_comp_norm_periodicExtendBox_posPiBox {k : ℕ}
    {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume)
    {F : ℂ → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) (s : ℝ) :
    IntegrableOn (fun u ↦ F ((s : ℂ) * (‖periodicExtendBox (tensorProdFun fs) u‖ : ℂ)))
      (posPiBox k) volume := by
  have hf_symm : IntegrableOn (tensorProdFun fs) (symmPiBox k) volume :=
    integrableOn_tensorProdFun_symmPiBox fs hfs
  have hf_per : IntegrableOn (periodicExtendBox (tensorProdFun fs)) (posPiBox k) volume :=
    (integrableOn_posPiBox_iff_symmPiBox (isPeriodPi2_periodicExtendBox _)).mpr
      (hf_symm.congr_fun_ae (periodicExtendBox_ae_eq_on_symmPiBox _).symm)
  have hfin : volume (posPiBox k) < ∞ := by
    rw [volume_posPiBox]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (posPiBox k)) := ⟨by simpa using hfin⟩
  obtain ⟨M, hM⟩ := hFs.exists_bound_of_continuous hFc
  have hcont : Continuous fun z : ℂ ↦ F ((s : ℂ) * (‖z‖ : ℂ)) :=
    hFc.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm))
  have hae : AEStronglyMeasurable
      (fun u ↦ F ((s : ℂ) * (‖periodicExtendBox (tensorProdFun fs) u‖ : ℂ)))
      (volume.restrict (posPiBox k)) := by
    simpa [Function.comp_def] using hcont.comp_aestronglyMeasurable hf_per.aestronglyMeasurable
  exact Integrable.of_bound hae (max M 0) (Eventually.of_forall fun u ↦
    (hM _).trans (le_max_left M 0))

private lemma negSignCount_toggle0 {k : ℕ} (hk : 1 ≤ k) (ε : Fin k → Bool) :
    Even (negSignCount (Function.update ε ⟨0, hk⟩ (!(ε ⟨0, hk⟩)))) ↔ ¬ Even (negSignCount ε) := by
  let i0 : Fin k := ⟨0, hk⟩
  let ε' : Fin k → Bool := Function.update ε i0 (!(ε i0))
  let s := Finset.univ.filter fun i : Fin k ↦ ε i = false
  let s' := Finset.univ.filter fun i : Fin k ↦ ε' i = false
  have hcard : s'.card = s.card + 1 ∨ s.card = s'.card + 1 := by
    by_cases h0 : ε i0 = false
    · right
      have hi0_s : i0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, h0⟩
      have hi0_s' : i0 ∉ s' := by
        simp [s', ε', Function.update_self, h0]
      have heq : s = insert i0 s' := by
        ext i
        by_cases hi : i = i0
        · subst hi; simp [hi0_s]
        · simp [s, s', ε', hi]
      rw [heq, Finset.card_insert_of_notMem hi0_s']
    · left
      have h0_true : ε i0 = true := Bool.eq_true_of_not_eq_false h0
      have hi0_s : i0 ∉ s := by simp [s, h0_true]
      have hi0_s' : i0 ∈ s' := Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by
        simp [ε', Function.update_self, h0_true]⟩
      have heq : s' = insert i0 s := by
        ext i
        by_cases hi : i = i0
        · subst hi; simp [hi0_s']
        · simp [s, s', ε', hi]
      rw [heq, Finset.card_insert_of_notMem hi0_s]
  change Even s'.card ↔ ¬ Even s.card
  rcases hcard with h | h
  · rw [h, Nat.even_add_one]
  · rw [h, Nat.even_add_one, not_not]

private lemma integrableOn_and_integral_orthantBox {k : ℕ} {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume)
    {F : ℂ → ℂ} (hFc : Continuous F) (hFs : HasCompactSupport F) (ε : Fin k → Bool) :
    IntegrableOn (fun θ ↦ F (separableSymmSymbol fs θ)) (orthantBox ε) volume ∧
      ∫ θ in orthantBox ε, F (separableSymmSymbol fs θ) =
        if Even (negSignCount ε) then
          ∫ u in posPiBox k, F (‖periodicExtendBox (tensorProdFun fs) u‖ : ℂ)
        else
          ∫ u in posPiBox k, F (-(‖periodicExtendBox (tensorProdFun fs) u‖ : ℂ)) := by
  let f := tensorProdFun fs
  let sε : ℝ := if Even (negSignCount ε) then 1 else -1
  let K : (Fin k → ℝ) → ℂ := fun u ↦ F ((sε : ℂ) * (‖periodicExtendBox f u‖ : ℂ))
  have hK_posPi : IntegrableOn K (posPiBox k) volume :=
    integrableOn_comp_norm_periodicExtendBox_posPiBox hfs hFc hFs sε
  have hK_posOrth : IntegrableOn K (posOrthantBox ε) volume :=
    (integrableOn_congr_set_ae (posOrthantBox_ae_eq_posPiBox ε)).mpr hK_posPi
  have hK_orth : IntegrableOn (fun θ ↦ K (orthantShiftEquiv ε θ)) (orthantBox ε) volume := by
    change IntegrableOn (K ∘ orthantShiftEquiv ε) (orthantBox ε) volume
    rwa [← preimage_orthantShiftEquiv ε,
      (measurePreserving_orthantShiftEquiv ε).integrableOn_comp_preimage
        (orthantShiftEquiv ε).measurableEmbedding]
  have heq : Set.EqOn (fun θ ↦ F (separableSymmSymbol fs θ))
      (fun θ ↦ K (orthantShiftEquiv ε θ)) (orthantBox ε) := fun θ hθ ↦ by
    dsimp only [K]
    rw [separableSymmSymbol_eqOn_orthantBox fs ε hθ]
    congr 2
    by_cases he : Even (negSignCount ε)
    · simp only [sε, he, ↓reduceIte, Complex.ofReal_one, he.neg_one_pow]
    · simp only [sε, he, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one,
        (Nat.not_even_iff_odd.mp he).neg_one_pow]
  have hInt : IntegrableOn (fun θ ↦ F (separableSymmSymbol fs θ)) (orthantBox ε) volume :=
    hK_orth.congr_fun heq.symm (measurableSet_orthantBox ε)
  have hval : ∫ θ in orthantBox ε, F (separableSymmSymbol fs θ) =
      ∫ u in posPiBox k, K u := by
    rw [setIntegral_congr_fun (measurableSet_orthantBox ε) heq,
      ← preimage_orthantShiftEquiv ε,
      (measurePreserving_orthantShiftEquiv ε).setIntegral_preimage_emb
        (orthantShiftEquiv ε).measurableEmbedding K (posOrthantBox ε),
      setIntegral_congr_set (posOrthantBox_ae_eq_posPiBox ε)]
  refine ⟨hInt, ?_⟩
  rw [hval]
  by_cases he : Even (negSignCount ε)
  · simp [K, sε, he, f]
  · simp [K, sε, he, f]

/-- **Direct rearrangement theorem on `[-2\pi, 2\pi]^k`**: for `1 ≤ k` and univariate symbols
`fs i ∈ L¹([-π, π])`, the multilevel symbol `psiAbsSymbol (tensorProdFun fs)` on
`symmSplitBox k` and the separable symbol `separableSymmSymbol fs` on
`fullTwoPiBox k` are equidistributed. -/
theorem areEquidistributed_psiAbsSymbol_separableSymmSymbol {k : ℕ} (hk : 1 ≤ k)
    {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume) :
    AreEquidistributed (symmSplitBox k) (psiAbsSymbol (tensorProdFun fs))
      (fullTwoPiBox k) (separableSymmSymbol fs) := by
  intro F hFc hFs
  let f := tensorProdFun fs
  let I : (Fin k → Bool) → ℂ := fun ε ↦ ∫ θ in orthantBox ε, F (separableSymmSymbol fs θ)
  let Ipos : ℂ := ∫ u in posPiBox k, F (‖periodicExtendBox f u‖ : ℂ)
  let Ineg : ℂ := ∫ u in posPiBox k, F (-(‖periodicExtendBox f u‖ : ℂ))
  have hint_orth (ε : Fin k → Bool) :
      IntegrableOn (fun θ ↦ F (separableSymmSymbol fs θ)) (orthantBox ε) volume :=
    (integrableOn_and_integral_orthantBox hfs hFc hFs ε).1
  have hI_val (ε : Fin k → Bool) : I ε = if Even (negSignCount ε) then Ipos else Ineg :=
    (integrableOn_and_integral_orthantBox hfs hFc hFs ε).2
  have hsum_orth :
      ∫ θ in fullTwoPiBox k, F (separableSymmSymbol fs θ) = ∑ ε : Fin k → Bool, I ε := by
    rw [fullTwoPiBox_eq_iUnion_orthantBox k]
    exact integral_iUnion_fintype measurableSet_orthantBox (pairwise_disjoint_orthantBox k)
      hint_orth
  let tog : (Fin k → Bool) → (Fin k → Bool) := fun ε ↦ Function.update ε ⟨0, hk⟩ (!(ε ⟨0, hk⟩))
  have htog_inv : Function.Involutive tog := fun ε ↦ by
    ext i
    by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp [tog, Function.update_self]
    · simp [tog, Function.update_of_ne hi]
  let eTog : Equiv.Perm (Fin k → Bool) := htog_inv.toPerm tog
  have hpair (ε : Fin k → Bool) : I ε + I (eTog ε) = Ipos + Ineg := by
    have hev : Even (negSignCount (eTog ε)) ↔ ¬ Even (negSignCount ε) :=
      negSignCount_toggle0 hk ε
    rw [hI_val ε, hI_val (eTog ε)]
    by_cases he : Even (negSignCount ε)
    · have hne : ¬ Even (negSignCount (eTog ε)) := fun h ↦ absurd he (hev.mp h)
      simp [he, hne]
    · have he' : Even (negSignCount (eTog ε)) := hev.mpr he
      simp [he, he', add_comm]
  have h2sum : (2 : ℂ) * ∑ ε : Fin k → Bool, I ε = ((2 : ℂ) ^ k) * (Ipos + Ineg) := by
    calc (2 : ℂ) * ∑ ε : Fin k → Bool, I ε
        = (∑ ε : Fin k → Bool, I ε) + ∑ ε : Fin k → Bool, I (eTog ε) := by
          rw [Equiv.sum_comp eTog I, two_mul]
      _ = ∑ ε : Fin k → Bool, (I ε + I (eTog ε)) := (Finset.sum_add_distrib).symm
      _ = ∑ _ε : Fin k → Bool, (Ipos + Ineg) := Finset.sum_congr rfl fun ε _ ↦ hpair ε
      _ = ((2 : ℂ) ^ k) * (Ipos + Ineg) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hI_pos_int : IntegrableOn (fun u ↦ F (‖periodicExtendBox f u‖ : ℂ)) (posPiBox k) volume := by
    simpa using integrableOn_comp_norm_periodicExtendBox_posPiBox hfs hFc hFs 1
  have hI_neg_int :
      IntegrableOn (fun u ↦ F (-(‖periodicExtendBox f u‖ : ℂ))) (posPiBox k) volume := by
    simpa using integrableOn_comp_norm_periodicExtendBox_posPiBox hfs hFc hFs (-1)
  have hf_int : IntegrableOn f (symmPiBox k) volume := integrableOn_tensorProdFun_symmPiBox fs hfs
  have hpsi_split : ∫ θ in symmSplitBox k, F (psiAbsSymbol f θ) = Ipos + Ineg := by
    rw [(integral_symmSplitBox_comp_psiAbsSymbol hk hf_int hFc hFs).1,
      integral_add hI_pos_int hI_neg_int]
  rw [symbolIntegralFunctional_apply, symbolIntegralFunctional_apply, volume_real_symmSplitBox hk,
    volume_real_fullTwoPiBox k, hpsi_split, hsum_orth]
  have hsum_eq : ∑ ε : Fin k → Bool, I ε = (2 : ℂ) ^ k / 2 * (Ipos + Ineg) := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2ne
    rw [h2sum]
    ring
  rw [hsum_eq]
  have h2k : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have hpi : ((2 * Real.pi : ℂ) ^ k) ≠ 0 :=
    pow_ne_zero k (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h4pi : (((4 * Real.pi) ^ k : ℝ) : ℂ) = (2 : ℂ) ^ k * (2 * Real.pi : ℂ) ^ k := by
    push_cast
    rw [show (4 * (Real.pi : ℂ)) = 2 * (2 * Real.pi) by ring, mul_pow]
  rw [h4pi]
  push_cast
  field_simp [h2k, hpi]

/-- For `1 ≤ k` and univariate symbols `fs i ∈ L¹([-π, π])`, the reflected symbol
`phiAbsSymbol (tensorProdFun fs)` on `symmSplitBox k` and
`separableSymmSymbol fs` on `fullTwoPiBox k` are equidistributed. -/
theorem areEquidistributed_phiAbsSymbol_separableSymmSymbol {k : ℕ} (hk : 1 ≤ k)
    {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume) :
    AreEquidistributed (symmSplitBox k) (phiAbsSymbol (tensorProdFun fs))
      (fullTwoPiBox k) (separableSymmSymbol fs) :=
  (areEquidistributed_psiAbsSymbol_phiAbsSymbol hk (tensorProdFun fs)).symm.trans
    (areEquidistributed_psiAbsSymbol_separableSymmSymbol hk hfs)

/-- On `fullTwoPiBox k` (`1 ≤ k`), negating `a * separableSymmSymbol fs` preserves
equidistribution for every `a : ℂ`. -/
theorem areEquidistributed_fullTwoPiBox_neg_mul_separableSymmSymbol {k : ℕ} (hk : 1 ≤ k)
    {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume) (a : ℂ) :
    AreEquidistributed (fullTwoPiBox k) (fun θ ↦ -a * separableSymmSymbol fs θ)
      (fullTwoPiBox k) (fun θ ↦ a * separableSymmSymbol fs θ) := by
  by_cases ha : a = 0
  · subst ha
    intro F _ _
    simp only [neg_zero, zero_mul]
  · intro F hFc hFs
    have hcomp_supp (c : ℂ) (hc : c ≠ 0) : HasCompactSupport fun z : ℂ ↦ F (c * z) := by
      obtain ⟨R, hR⟩ := hFs.isCompact.isBounded.subset_ball (0 : ℂ)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : ℂ) (R / ‖c‖)) fun z hz ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hmul : R < ‖c * z‖ := by
        rw [norm_mul]
        exact (div_lt_iff₀' hcn).mp hgt
      have hnotin : c * z ∉ tsupport F := fun hm ↦ by
        have hb := hR hm
        rw [Metric.mem_ball, dist_zero_right] at hb
        linarith
      exact hz (image_eq_zero_of_notMem_tsupport hnotin)
    have hF1 : Continuous fun z : ℂ ↦ F (-a * z) := hFc.comp (continuous_const.mul continuous_id)
    have hF2 : Continuous fun z : ℂ ↦ F (a * z) := hFc.comp (continuous_const.mul continuous_id)
    have hS1 := hcomp_supp (-a) (neg_ne_zero.mpr ha)
    have hS2 := hcomp_supp a ha
    have heq1 := (areEquidistributed_psiAbsSymbol_separableSymmSymbol hk hfs).symm
      (fun z ↦ F (-a * z)) hF1 hS1
    have heq2 := (areEquidistributed_psiAbsSymbol_separableSymmSymbol hk hfs).symm
      (fun z ↦ F (a * z)) hF2 hS2
    have hf_int : IntegrableOn (tensorProdFun fs) (symmPiBox k) volume :=
      integrableOn_tensorProdFun_symmPiBox fs hfs
    have hsym1 := symbolIntegralFunctional_symmSplitBox_psiAbsSymbol hk hf_int hF1 hS1
    have hsym2 := symbolIntegralFunctional_symmSplitBox_psiAbsSymbol hk hf_int hF2 hS2
    change symbolIntegralFunctional (fullTwoPiBox k) (separableSymmSymbol fs) (fun z ↦ F (-a * z)) =
      symbolIntegralFunctional (fullTwoPiBox k) (separableSymmSymbol fs) (fun z ↦ F (a * z))
    rw [heq1, heq2, hsym1, hsym2]
    congr 1
    refine setIntegral_congr_fun (measurableSet_symmPiBox k) fun θ _ ↦ ?_
    simp only [mul_neg, neg_mul, neg_neg]
    rw [add_comm]

/-- For `1 ≤ k` and `f ∈ L¹([-π, π]^k)`, `|ψ_{|f|}|` on `symmSplitBox k` is
equidistributed with `|f|` on `MeasureTheory.symmPiBox k`. -/
theorem areEquidistributed_norm_psiAbsSymbol_symmPiBox {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume) :
    AreEquidistributed (symmSplitBox k) (fun θ ↦ (‖psiAbsSymbol f θ‖ : ℂ))
      (symmPiBox k) (fun θ ↦ (‖f θ‖ : ℂ)) := by
  intro F hFc hFs
  let G : ℂ → ℂ := fun z ↦ F (‖z‖ : ℂ)
  have hGc : Continuous G := hFc.comp (Complex.continuous_ofReal.comp continuous_norm)
  have hGs : HasCompactSupport G := by
    obtain ⟨R, hR⟩ := hFs.isCompact.isBounded.subset_ball (0 : ℂ)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R)
      fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hnotin : (‖z‖ : ℂ) ∉ tsupport F := fun hm ↦ by
      have hb := hR hm
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        at hb
      linarith
    dsimp only [G] at hz
    exact hz (image_eq_zero_of_notMem_tsupport hnotin)
  have hsym := symbolIntegralFunctional_symmSplitBox_psiAbsSymbol hk hf hGc hGs
  change symbolIntegralFunctional (symmSplitBox k) (psiAbsSymbol f) G =
    symbolIntegralFunctional (symmPiBox k) (fun θ ↦ (‖f θ‖ : ℂ)) F
  rw [hsym, symbolIntegralFunctional_apply, volume_real_symmPiBox]
  have h2eq : ∀ θ : Fin k → ℝ,
      G (‖f θ‖ : ℂ) + G (-(‖f θ‖ : ℂ)) = (2 : ℂ) * F (‖f θ‖ : ℂ) := fun θ ↦ by
    simp only [G, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), two_mul]
  simp_rw [h2eq, integral_const_mul]
  have hpi : ((2 * Real.pi : ℂ) ^ k) ≠ 0 :=
    pow_ne_zero k (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  push_cast
  field_simp [hpi]

/-- For `1 ≤ k` and `f ∈ L¹([-π, π]^k)`, `|φ_{|f|}|` on `symmSplitBox k` is
equidistributed with `|f|` on `MeasureTheory.symmPiBox k`. -/
theorem areEquidistributed_norm_phiAbsSymbol_symmPiBox {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (symmPiBox k) volume) :
    AreEquidistributed (symmSplitBox k) (fun θ ↦ (‖phiAbsSymbol f θ‖ : ℂ))
      (symmPiBox k) (fun θ ↦ (‖f θ‖ : ℂ)) :=
  (areEquidistributed_psiAbsSymbol_phiAbsSymbol hk f).symm.comp_abs.trans
    (areEquidistributed_norm_psiAbsSymbol_symmPiBox hk hf)

/-- For `1 ≤ k` and univariate symbols `fs i ∈ L¹([-π, π])`, `|h_f|` on
`fullTwoPiBox k` is equidistributed with `|tensorProdFun fs|` on
`MeasureTheory.symmPiBox k`. -/
theorem areEquidistributed_norm_separableSymmSymbol_symmPiBox {k : ℕ} (hk : 1 ≤ k)
    {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume) :
    AreEquidistributed (fullTwoPiBox k) (fun θ ↦ (‖separableSymmSymbol fs θ‖ : ℂ))
      (symmPiBox k) (fun θ ↦ (‖tensorProdFun fs θ‖ : ℂ)) :=
  (areEquidistributed_psiAbsSymbol_separableSymmSymbol hk hfs).symm.comp_abs.trans
    (areEquidistributed_norm_psiAbsSymbol_symmPiBox hk
      (integrableOn_tensorProdFun_symmPiBox fs hfs))

end SeparableEquidist

section TrigMonomials

/-- Univariate Fourier exponential monomial `t ↦ exp(i * m * t)` for frequency `m : ℤ`. -/
def trigMonomial1D (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (m : ℂ) * t)

/-- Definitional formula for `trigMonomial1D`. -/
theorem trigMonomial1D_def (m : ℤ) :
    trigMonomial1D m = fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t) := rfl

@[simp, grind =]
theorem trigMonomial1D_apply (m : ℤ) (t : ℝ) :
    trigMonomial1D m t = Complex.exp (Complex.I * (m : ℂ) * t) := rfl

/-- `trigMonomial1D m` is `(2π)`-periodic on `ℝ`. -/
theorem periodic_trigMonomial1D (m : ℤ) :
    Function.Periodic (trigMonomial1D m) (2 * Real.pi) := fun t ↦ by
  rw [trigMonomial1D_apply, trigMonomial1D_apply]
  have harg : Complex.I * (m : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (m : ℂ) * t + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every univariate exponential monomial has unit modulus on `ℝ`. -/
theorem norm_trigMonomial1D (m : ℤ) (t : ℝ) : ‖trigMonomial1D m t‖ = 1 := by
  have harg : Complex.I * (m : ℂ) * t = (((m * t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [trigMonomial1D_apply, harg, Complex.norm_exp_ofReal_mul_I]

/-- `trigMonomial1D m` is integrable on `Set.Icc (-Real.pi) Real.pi`. -/
theorem integrableOn_trigMonomial1D_Icc (m : ℤ) :
    IntegrableOn (trigMonomial1D m) (Set.Icc (-Real.pi) Real.pi) volume := by
  have hcont : Continuous (trigMonomial1D m) := by
    rw [trigMonomial1D_def]
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

/-- 1D Fourier coefficients of `trigMonomial1D m`: `1` at `n = m`, `0` elsewhere. -/
theorem fourierCoeff1D_trigMonomial1D (m n : ℤ) :
    fourierCoeff1D (trigMonomial1D m) n = if n = m then 1 else 0 := by
  rw [fourierCoeff1D_def]
  have hprod : (fun t : ℝ ↦
      trigMonomial1D m t * Complex.exp (-Complex.I * (n : ℂ) * t)) =
      fun t : ℝ ↦ Complex.exp ((Complex.I * ((m - n : ℤ) : ℂ)) * t) := by
    ext t
    rw [trigMonomial1D_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hprod, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hnm : n = m
  · subst hnm
    simp [sub_self, mul_zero, Complex.exp_zero, two_mul, Real.pi_ne_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
    let c : ℂ := Complex.I * ((m - n : ℤ) : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hnm)))
    rw [integral_exp_mul_complex hc]
    have hexp : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + ((m - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self, zero_div, mul_zero]

/-- Product of univariate exponential monomials equals the multivariate exponential monomial
`θ ↦ exp(i * ∑ i, j i * θ i)`. -/
theorem tensorProdFun_trigMonomial1D {k : ℕ} (j : Fin k → ℤ) (θ : Fin k → ℝ) :
    tensorProdFun (fun i ↦ trigMonomial1D (j i)) θ =
      Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := by
  rw [tensorProdFun_apply, Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [trigMonomial1D_apply, mul_assoc]

/-- Every multivariate trigonometric polynomial of degree `r` equals the finite sum of separable
exponential monomials weighted by its Fourier coefficients. -/
theorem eq_sum_separable_trigMonomial_of_isTrigPolyDeg {k : ℕ} {r : Fin k → ℕ}
    {f : (Fin k → ℝ) → ℂ} (hf : IsTrigPolyDeg r f) :
    f = ∑ j ∈ boxFreqSet r,
      torusFourierCoeff f j • tensorProdFun (fun i ↦ trigMonomial1D (j i)) := by
  ext θ
  rw [hf.eq_sum_torusFourierCoeff θ, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, tensorProdFun_trigMonomial1D]

end TrigMonomials

/-! ### 2. Separable Symmetrized Toeplitz Theorems, Monomial Terms, and Singular Values -/

section SeparableDistribution

/-- **Kronecker factorization of symmetrized separable Toeplitz matrices**:
`Y_{N(n)} T_n[f₁ ⊗ ⋯ ⊗ fₖ] = (Y_{n₁} T_{n₁}[f₁]) ⊗ ⋯ ⊗ (Y_{nₖ} T_{nₖ}[fₖ])`. -/
theorem kronProd_antiIdentity_mul_toeplitz1D {k : ℕ} (n : Fin k → ℕ)
    (fs : ∀ _ : Fin k, ℝ → ℂ) :
    (antiIdentity (∏ i : Fin k, n i)).map Complex.ofReal *
        multilevelToeplitz n (MeasureTheory.tensorProdFun fs) =
      kronProd (fun i ↦ (antiIdentity (n i)).map Complex.ofReal * toeplitz1D (n i) (fs i)) := by
  rw [← kronProd_antiIdentity_complex n, multilevelToeplitz_kronProd n fs, ← kronProd_mul]

/-- **Separable multilevel symmetrized Toeplitz spectral distribution**: for `1 ≤ k` and
univariate generating symbols `fs i ∈ L¹([-π, π])` with real Fourier coefficients, both
`{Y_n T_n[tensorProdFun fs]}_n` and `{(realSymmetrizedToeplitz n (tensorProdFun fs)).map
Complex.ofReal}_n` have asymptotic eigenvalue symbol `separableSymmSymbol fs` over
`fullTwoPiBox k` (`[-2\pi, 2\pi]^k`), and `ψ_{|f|}` and `φ_{|f|}` on
`symmSplitBox k` are equidistributed with `separableSymmSymbol fs` on
`fullTwoPiBox k`. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable {k : ℕ}
    (hk : 1 ≤ k) {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume)
    (hfs_real : ∀ (i : Fin k) (m : ℤ), (MeasureTheory.fourierCoeff1D (fs i) m).im = 0) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
          multilevelToeplitz n (MeasureTheory.tensorProdFun fs))
        (fullTwoPiBox k) (separableSymmSymbol fs) ∧
      HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (realSymmetrizedToeplitz n (MeasureTheory.tensorProdFun fs)).map
          Complex.ofReal)
        (fullTwoPiBox k) (separableSymmSymbol fs) ∧
      MeasureTheory.AreEquidistributed (symmSplitBox k)
        (psiAbsSymbol (MeasureTheory.tensorProdFun fs))
        (fullTwoPiBox k) (separableSymmSymbol fs) ∧
      MeasureTheory.AreEquidistributed (symmSplitBox k)
        (phiAbsSymbol (MeasureTheory.tensorProdFun fs))
        (fullTwoPiBox k) (separableSymmSymbol fs) := by
  have hf_int : IntegrableOn (MeasureTheory.tensorProdFun fs) (MeasureTheory.symmPiBox k) volume :=
    MeasureTheory.integrableOn_tensorProdFun_symmPiBox fs hfs
  have hf_real : MeasureTheory.HasRealFourierCoeffs (MeasureTheory.tensorProdFun fs) :=
    MeasureTheory.hasRealFourierCoeffs_tensorProdFun_of_forall fs hfs_real
  obtain ⟨hY, hR⟩ := hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz hk hf_int hf_real
  have hEqPsi := areEquidistributed_psiAbsSymbol_separableSymmSymbol hk hfs
  have hEqPhi := areEquidistributed_phiAbsSymbol_separableSymmSymbol hk hfs
  exact ⟨hY.of_areEquidistributed hEqPsi, hR.of_areEquidistributed hEqPsi, hEqPsi, hEqPhi⟩

/-- Specialization of `hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable`
when each univariate generating symbol `fs i` is `(2π)`-periodic. -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable_of_periodic
    {k : ℕ} (hk : 1 ≤ k) {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume)
    (hfs_real : ∀ (i : Fin k) (m : ℤ), (MeasureTheory.fourierCoeff1D (fs i) m).im = 0)
    (hfs_per : ∀ i : Fin k, Function.Periodic (fs i) (2 * Real.pi)) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
        (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
          multilevelToeplitz n (MeasureTheory.tensorProdFun fs))
        (fullTwoPiBox k)
        (fun θ ↦ ∏ i : Fin k, (psiUnilevel (fun t ↦ ‖fs i t‖) (θ i) : ℂ)) := by
  have heq : separableSymmSymbol fs =
      fun θ ↦ ∏ i : Fin k, (psiUnilevel (fun t ↦ ‖fs i t‖) (θ i) : ℂ) :=
    funext (separableSymmSymbol_eq_of_periodic hfs_per)
  simpa only [← heq] using
    (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable hk hfs hfs_real).1

end SeparableDistribution

section MonomialTerms

/-- Eigenvalue distribution on `fullTwoPiBox k` for a single real-scaled
multilevel Fourier monomial `(c : ℂ) * exp(i * ∑ i, j i * θ i)` (`1 ≤ k`, `c : ℝ`). -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_smul_trigMonomial
    {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (j : Fin k → ℤ) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
        multilevelToeplitz n
          (fun θ ↦ (c : ℂ) * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)))
      (fullTwoPiBox k)
      (fun θ ↦ (c : ℂ) *
        separableSymmSymbol (fun i ↦ trigMonomial1D (j i)) θ) := by
  let i0 : Fin k := ⟨0, hk⟩
  let gs : ∀ _ : Fin k, ℝ → ℂ := fun i t ↦
    if i = i0 then (c : ℂ) * trigMonomial1D (j i) t
    else trigMonomial1D (j i) t
  have hgs_int : ∀ i : Fin k, IntegrableOn (gs i) (Set.Icc (-Real.pi) Real.pi) volume := by
    intro i
    dsimp only [gs]
    split_ifs
    · exact (integrableOn_trigMonomial1D_Icc (j i)).const_mul (c : ℂ)
    · exact integrableOn_trigMonomial1D_Icc (j i)
  have hgs_real : ∀ (i : Fin k) (m : ℤ), (MeasureTheory.fourierCoeff1D (gs i) m).im = 0 := by
    intro i m
    dsimp only [gs]
    split_ifs
    · rw [MeasureTheory.fourierCoeff1D_def]
      have hmul : ((2 * Real.pi : ℂ)⁻¹ *
          ∫ t in Set.Icc (-Real.pi) Real.pi,
            (c : ℂ) * trigMonomial1D (j i) t *
              Complex.exp (-Complex.I * (m : ℂ) * t)) =
          (c : ℂ) * MeasureTheory.fourierCoeff1D (trigMonomial1D (j i)) m := by
        simp only [MeasureTheory.fourierCoeff1D_def, mul_assoc, integral_const_mul]
        ring
      rw [hmul, fourierCoeff1D_trigMonomial1D]
      split_ifs <;> simp
    · rw [fourierCoeff1D_trigMonomial1D]
      split_ifs <;> simp
  have htensor : MeasureTheory.tensorProdFun gs =
      fun θ ↦ (c : ℂ) * Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i) := by
    ext θ
    rw [MeasureTheory.tensorProdFun_apply, ← tensorProdFun_trigMonomial1D,
      MeasureTheory.tensorProdFun_apply]
    have hprod : (∏ i : Fin k, gs i (θ i)) =
        (c : ℂ) * ∏ i : Fin k, trigMonomial1D (j i) (θ i) := by
      have hsplit : (∏ i : Fin k, gs i (θ i)) =
          gs i0 (θ i0) * ∏ i ∈ Finset.univ.erase i0, gs i (θ i) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ gs i (θ i)) (Finset.mem_univ i0)).symm
      have herase : ∏ i ∈ Finset.univ.erase i0, gs i (θ i) =
          ∏ i ∈ Finset.univ.erase i0, trigMonomial1D (j i) (θ i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [gs, hne]
      rw [hsplit, herase, show gs i0 (θ i0) = (c : ℂ) * trigMonomial1D (j i0) (θ i0)
        from by simp [gs], mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun i ↦ trigMonomial1D (j i) (θ i))
          (Finset.mem_univ i0)]
    exact hprod
  have hmain :=
    (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable
      hk hgs_int hgs_real).1
  rw [htensor] at hmain
  have hsym_eq : separableSymmSymbol gs =
      fun θ ↦ ((|c| : ℝ) : ℂ) *
        separableSymmSymbol (fun i ↦ trigMonomial1D (j i)) θ := by
    ext θ
    rw [separableSymmSymbol_apply, separableSymmSymbol_apply]
    have h0 : psiUnilevelSymbol (gs i0) (θ i0) =
        ((|c| : ℝ) : ℂ) *
          psiUnilevelSymbol (trigMonomial1D (j i0)) (θ i0) := by
      have hper : Function.Periodic (gs i0) (2 * Real.pi) := fun t ↦ by
        simp only [gs, ↓reduceIte, periodic_trigMonomial1D (j i0) t]
      rw [psiUnilevelSymbol_eq_of_periodic hper,
        psiUnilevelSymbol_eq_of_periodic
          (periodic_trigMonomial1D (j i0))]
      have hnorm : ∀ t : ℝ, ‖gs i0 t‖ = |c| * ‖trigMonomial1D (j i0) t‖ := fun t ↦ by
        simp [gs, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hnorm, psiUnilevel_apply]
      split_ifs <;> simp
    have hother : ∀ i ∈ Finset.univ.erase i0,
        psiUnilevelSymbol (gs i) (θ i) =
          psiUnilevelSymbol (trigMonomial1D (j i)) (θ i) :=
        fun i hi ↦ by
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      rw [psiUnilevelSymbol_apply, psiUnilevelSymbol_apply]
      have hpe : periodicExtend1D (gs i) =
          periodicExtend1D (trigMonomial1D (j i)) := by
        ext t
        rw [periodicExtend1D_apply, periodicExtend1D_apply]
        simp [gs, hne]
      rw [hpe]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun i ↦ psiUnilevelSymbol (gs i) (θ i)) (Finset.mem_univ i0),
      h0, Finset.prod_congr rfl hother, mul_assoc,
      Finset.mul_prod_erase Finset.univ
        (fun i ↦ psiUnilevelSymbol (trigMonomial1D (j i)) (θ i))
        (Finset.mem_univ i0)]
  rw [hsym_eq] at hmain
  by_cases hc : 0 ≤ c
  · simpa [abs_of_nonneg hc] using hmain
  · have hlt : c < 0 := lt_of_not_ge hc
    have habs : ((|c| : ℝ) : ℂ) = -(c : ℂ) := by rw [abs_of_neg hlt, Complex.ofReal_neg]
    simp_rw [habs] at hmain
    exact hmain.of_areEquidistributed
      (areEquidistributed_fullTwoPiBox_neg_mul_separableSymmSymbol hk
        (fun i ↦ integrableOn_trigMonomial1D_Icc (j i)) (c : ℂ))

/-- Eigenvalue distribution on `fullTwoPiBox k` for the `j`-th Fourier monomial
term of a symbol `f` with real Fourier coefficients (`1 ≤ k`). -/
theorem hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_trigMonomial
    {k : ℕ} (hk : 1 ≤ k) {f : (Fin k → ℝ) → ℂ} (hf_real : MeasureTheory.HasRealFourierCoeffs f)
    (j : Fin k → ℤ) :
    HasSymbolEigenvalueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
        multilevelToeplitz n
          (fun θ ↦ MeasureTheory.torusFourierCoeff f j *
            Complex.exp (Complex.I * ∑ i : Fin k, (j i : ℂ) * θ i)))
      (fullTwoPiBox k)
      (fun θ ↦ MeasureTheory.torusFourierCoeff f j *
        separableSymmSymbol (fun i ↦ trigMonomial1D (j i)) θ) := by
  have hc : ((MeasureTheory.torusFourierCoeff f j).re : ℂ) = MeasureTheory.torusFourierCoeff f j :=
    Complex.ext rfl (hf_real j).symm
  simpa only [hc] using
    hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_smul_trigMonomial
      hk (MeasureTheory.torusFourierCoeff f j).re j

end MonomialTerms

section SingularValueVersions

/-- Singular-value distribution `{Y_n T_n[f]}_n ~_σ ψ_{|f|}` over
`symmSplitBox k` (`1 ≤ k`, `f ∈ L¹([-π, π]^k)` with real Fourier coefficients). -/
theorem hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_psi {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
      (symmSplitBox k) (psiAbsSymbol f) :=
  HasSymbolSingularValueDist.of_hermitian_hasSymbolEigenvalueDist
    (fun n ↦ isHermitian_antiIdentity_mul_multilevelToeplitz n hf_real)
    (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz hk hf hf_real).1

/-- Singular-value distribution `{Y_n T_n[f]}_n ~_σ φ_{|f|}` over
`symmSplitBox k` (`1 ≤ k`, `f ∈ L¹([-π, π]^k)` with real Fourier coefficients). -/
theorem hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_phi {k : ℕ} (hk : 1 ≤ k)
    {f : (Fin k → ℝ) → ℂ} (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f)
      (symmSplitBox k) (phiAbsSymbol f) :=
  HasSymbolSingularValueDist.of_hermitian_hasSymbolEigenvalueDist
    (fun n ↦ isHermitian_antiIdentity_mul_multilevelToeplitz n hf_real)
    (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_phi hk hf hf_real).1

/-- Singular-value distribution `{Y_n T_n[tensorProdFun fs]}_n ~_σ h_f` over
`fullTwoPiBox k` (`1 ≤ k`, `fs i ∈ L¹([-π, π])` with real Fourier coefficients). -/
theorem hasSymbolSingularValueDist_antiIdentity_mul_multilevelToeplitz_separable {k : ℕ}
    (hk : 1 ≤ k) {fs : ∀ _ : Fin k, ℝ → ℂ}
    (hfs : ∀ i : Fin k, IntegrableOn (fs i) (Set.Icc (-Real.pi) Real.pi) volume)
    (hfs_real : ∀ (i : Fin k) (m : ℤ), (MeasureTheory.fourierCoeff1D (fs i) m).im = 0) :
    HasSymbolSingularValueDist (Filter.multiIndexAtTop k) (fun n ↦ ∏ i, n i)
      (fun n ↦ (antiIdentity (∏ i, n i)).map Complex.ofReal *
        multilevelToeplitz n (MeasureTheory.tensorProdFun fs))
      (fullTwoPiBox k) (separableSymmSymbol fs) :=
  HasSymbolSingularValueDist.of_hermitian_hasSymbolEigenvalueDist
    (fun n ↦ isHermitian_antiIdentity_mul_multilevelToeplitz n
      (MeasureTheory.hasRealFourierCoeffs_tensorProdFun_of_forall fs hfs_real))
    (hasSymbolEigenvalueDist_antiIdentity_mul_multilevelToeplitz_separable hk hfs hfs_real).1

/-- Since `Y_n T_n[f]` is Hermitian whenever `f` has real Fourier coefficients, its singular
values are the absolute values of its eigenvalues up to a permutation. -/
theorem exists_perm_singularValues_eq_abs_eigenvalues_symmetrizedToeplitz
    {k : ℕ} (n : Fin k → ℕ) {f : (Fin k → ℝ) → ℂ}
    (hf_real : MeasureTheory.HasRealFourierCoeffs f) :
    ∃ π : Equiv.Perm (Fin (∏ i, n i)), ∀ j : Fin (∏ i, n i),
      (toEuclideanLin ((antiIdentity (∏ i, n i)).map Complex.ofReal *
        multilevelToeplitz n f)).singularValues j =
        |(isHermitian_antiIdentity_mul_multilevelToeplitz n hf_real).eigenvalues (π j)| := by
  let A : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ :=
    (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f
  let hA := isHermitian_antiIdentity_mul_multilevelToeplitz n hf_real
  let σ : Fin (∏ i, n i) → ℝ := fun j ↦ ‖(hA.eigenvalues j : ℂ)‖
  let π : Equiv.Perm (Fin (∏ i, n i)) := Tuple.sortDesc σ
  have hanti : Antitone fun j : Fin (∏ i, n i) ↦ ‖(hA.eigenvalues (π j) : ℂ)‖ :=
    Tuple.antitone_sortDesc σ
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ) *
      diagonal (fun j ↦ (hA.eigenvalues j : ℂ)) *
      ((star hA.eigenvectorUnitary : unitaryGroup (Fin (∏ i, n i)) ℂ) :
        Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  refine ⟨π, fun j ↦ ?_⟩
  change (toEuclideanLin A).singularValues j = |hA.eigenvalues (π j)|
  have hsing : (toEuclideanLin A).singularValues j = ‖(hA.eigenvalues (π j) : ℂ)‖ := by
    conv_lhs => rw [hspec]
    rw [singularValues_toEuclideanLin_mul_unitary _ (star hA.eigenvectorUnitary),
      singularValues_toEuclideanLin_unitary_mul _ hA.eigenvectorUnitary]
    simpa only [toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin (∏ i, n i)) ℂ)
        (fun i ↦ (hA.eigenvalues i : ℂ)) π hanti j
  rwa [Complex.norm_real, Real.norm_eq_abs] at hsing

end SingularValueVersions

end Papers.arxiv_2011_10835
