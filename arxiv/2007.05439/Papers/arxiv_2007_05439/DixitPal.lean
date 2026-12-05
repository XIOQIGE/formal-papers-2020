module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Murugusundaramoorthy and Saurabh Porwal,
   "Univalent functions with positive coefficients involving Touchard polynomials",
   arXiv:2007.05439 (v1), https://arxiv.org/abs/2007.05439. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.DixitPal

/-!
# The Dixit–Pal Class $\mathcal{R}^\tau(A, B)$ and Coefficient Bounds

Re-exports the canonical Dixit–Pal subclass `Complex.IsDixitPalClass`, its Padmanabhan /
Caplinger–Causey specialization `Complex.isDixitPalClass_padmanabhan_iff`, Clunie's sharp
coefficient bound `Complex.norm_taylorCoeffZero_le_of_isDixitPalClass`, and its sharpness witness
`Complex.exists_isDixitPalClass_norm_taylorCoeffZero_eq` from
`PaperLib.Analysis.UnivalentFunctions.DixitPal`, and provides the guarded quotient equivalence
matching Section 4 of `arXiv:2007.05439v1`.

## Main declarations

- `Papers.arxiv_2007_05439.isDixitPalClass_iff_norm_div_lt_one`: guarded quotient characterization
  of `Complex.IsDixitPalClass τ A B` on `Metric.ball (0 : ℂ) 1`.

## Source correspondence

In `main.tex` (`arXiv:2007.05439v1`, Section 4):

- Section 4 definition of $\mathcal{R}^\tau(A, B)$: `Complex.IsDixitPalClass`,
  `Papers.arxiv_2007_05439.isDixitPalClass_iff_norm_div_lt_one`.
- Section 4 Padmanabhan / Caplinger–Causey remark: `Complex.isDixitPalClass_padmanabhan_iff`.
- Lemma 4.3, Equation (4.1): `Complex.norm_taylorCoeffZero_le_of_isDixitPalClass`,
  `Complex.exists_isDixitPalClass_norm_taylorCoeffZero_eq`.
-/

public section

noncomputable section

open Complex

namespace Papers.arxiv_2007_05439

/-- Guarded quotient characterization of `Complex.IsDixitPalClass`, matching the ratio condition
in Section 4 of `arXiv:2007.05439v1` with explicit nonvanishing of the denominator. -/
theorem isDixitPalClass_iff_norm_div_lt_one {τ : ℂ} {A B : ℝ} {f : ℂ → ℂ} :
    IsDixitPalClass τ A B f ↔ IsNormalizedAnalytic f ∧ τ ≠ 0 ∧ -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1) ≠ 0 ∧
        ‖(deriv f z - 1) / (((A - B : ℝ) : ℂ) * τ - (B : ℂ) * (deriv f z - 1))‖ < 1 := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, hf.tau_ne_zero, hf.neg_one_le_B, hf.B_lt_A,
    hf.A_le_one, fun z hz ↦ ⟨hf.denominator_ne_zero hz, hf.norm_div_lt_one hz⟩⟩, ?_⟩
  rintro ⟨hfA, hτ, hB, hBA, hA, hdiv⟩
  refine isDixitPalClass_iff.mpr ⟨hfA, hτ, hB, hBA, hA, fun z hz ↦ ?_⟩
  obtain ⟨hne, hlt⟩ := hdiv z hz
  rwa [norm_div, div_lt_one (norm_pos_iff.mpr hne)] at hlt

end Papers.arxiv_2007_05439
