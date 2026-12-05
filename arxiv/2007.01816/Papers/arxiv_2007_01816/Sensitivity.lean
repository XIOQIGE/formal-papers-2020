module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Sherman-Morrison-Woodbury
   Identity for Tensors", arXiv:2007.01816 (v1), https://arxiv.org/abs/2007.01816. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_01816.InvertibleAndSystems
public import Papers.arxiv_2007_01816.MoorePenroseWoodbury

/-!
# Sensitivity Analysis for Multilinear Tensor Systems

This module formalizes Section 5.1 (Theorem 5.4)
and the mathematical content of Section 5.2 of Shih Yu Chang,
*Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`), under standard Lean
axioms.

In Section 5.1, given a consistent multilinear system `A ⋆_M X = D` with `D ≠ 0` and a perturbed
system `(A + δA) ⋆_M Y = D + δD` whose perturbation admits a Moore–Penrose Woodbury decomposition
`δA = (X₁ + Y₁) ⋆ B ⋆ (X₂ + Y₂)ᴴ`, we establish the intermediate absolute residual bound
(Eqs. (5.15)–(5.16)), the general normalized relative error bound
keeping `‖B†‖` explicit, the invertible-Gram corollary reduction, and the polynomial upper bound of
Theorem 5.4 (lines 1390–1393) under the sharpness bound `‖B†‖ ≤ ε_A ‖A‖` and corrected right-hand
side perturbation assumption `‖δD‖ ≤ ε_D ‖D‖`, over arbitrary `RCLike` scalars (`ℝ` and `ℂ`) and
independent mode dimensions `K`, `I`, `L`, and `J`.

In Section 5.2, we define `normalizedSensitivityBound`, verify the exact Frobenius norms of the
Section 5.2 benchmark tensors `numEvalA`, `numEvalAMpInv`, and `numEvalD`, prove nonzero-scaling
invariance of the tensor condition product `‖A‖ * ‖A†‖`, and establish monotonicity and strict
monotonicity of `normalizedSensitivityBound` in both `ε_A` and `ε_D`.

Hypothesis-sharpness counterexamples and the joint intended-domain non-vacuity witness for
`sensitivity_bound_complex` live in `SensitivityCounterexamples` and `SensitivityWitnesses`.

## Main declarations

- `frobeniusNorm_sub_le_sensitivity_general`, `frobeniusNorm_sub_le_sensitivity`: absolute
  residual perturbation bounds in general (`‖B†‖` explicit) and polynomial right-hand side forms.
- `sensitivity_bound_general`, `sensitivity_bound_general_complex`,
  `sensitivity_bound_general_of_isInvertible`, `sensitivity_bound_general_mpInv`: general sharp
  Theorem 5.4 relative error bounds with `ε_A ^ 2 * frobeniusNorm (mpInv B)` explicit, including
  the invertible-Gram Corollary 4.2 specialization and canonical `mpInv`-solution form.
- `sensitivity_bound`, `sensitivity_bound_complex`, `sensitivity_bound_of_isInvertible`,
  `sensitivity_bound_mpInv`: polynomial-RHS Theorem 5.4 under `‖B†‖ ≤ ε_A ‖A‖` and
  `‖δD‖ ≤ ε_D ‖D‖`.
- `normalizedSensitivityBound`, `numEvalA`, `numEvalAMpInv`, `numEvalD`,
  `frobeniusNorm_numEvalD_ne_seven`: Section 5.2 normalized error bound function and benchmark
  tensors, together with exact Frobenius norm identities, nonzero-scaling invariance
  (`frobeniusNorm_smul_mul_mpInv`), and monotonicity / strict monotonicity theorems in `ε_A` and
  `ε_D`.

## Source correspondence

Corresponds to `TensorSheMorWoodbury_v1.tex`, Section 5
(`\label{sec:Sensitivity Analysis for Multilinear Systems}`):
- Section 5.1 (`\label{sec:Sensitivity Analysis}`), Theorem 5.4
  (`\label{Theorem: sensitivity of AX equal D}`, `\label{eq: AX equal D original}`,
  `\label{eq: AX equal D with pert}`, `\label{delta A decomp}`, `\label{eq: pert proof 3}`,
  `\label{eq: pert proof 4}`): `frobeniusNorm_sub_le_sensitivity_general`,
  `frobeniusNorm_sub_le_sensitivity`, `sensitivity_bound_general`,
  `sensitivity_bound_general_complex`, `sensitivity_bound_general_of_isInvertible`,
  `sensitivity_bound`, `sensitivity_bound_complex`, `sensitivity_bound_of_isInvertible`.
- Section 5.2 (`\label{sec:Numerical Evaluation}`), `\label{eq:num tensor A}`,
  `\label{eq:num tensor A dagger}`, `\label{eq:num tensor D}`,
  `\label{AX_D_Moore_Sensi_epsA_09_05_01}`, and `\label{AX_D_Moore_Sensi_epsD_09_05_01}`:
  `normalizedSensitivityBound`, `numEvalA`, `numEvalAMpInv`, `numEvalD`, `frobeniusNorm_numEvalA`,
  `frobeniusNorm_mpInv_numEvalA`, `frobeniusNorm_numEvalD`, `frobeniusNorm_numEvalD_ne_seven`,
  `frobeniusNorm_smul_mul_mpInv`, and `normalizedSensitivityBound` monotonicity theorems.

## Formalization notes

In Section 5.1, Theorem 5.4 (`arXiv:2007.01816v1`):
1. The hypothesis line (line 1388) prints `‖δD‖ ≤ ε_D ‖B‖`, whereas the proof (line 1436) and
   normalized bound require `‖δD‖ ≤ ε_D ‖D‖`
   (`exists_sensitivity_counterexample_printed_deltaD_bound` in `SensitivityCounterexamples`).
2. The proof sets the free homogeneous parameter `U = 0` (lines 1411–1414), which selects the
   unique minimum-Frobenius-norm solutions `X = A† ⋆_P D` and `Y = (A + δA)† ⋆_P (D + δD)` rather
   than arbitrary solutions of the consistent systems
   (`exists_sensitivity_counterexample_non_minimal_solution` and
   `exists_sensitivity_counterexample_non_minimal_unperturbed_solution` in
   `SensitivityCounterexamples`).
3. The statement omits the six mixed cancellation conditions of Theorem 4.1 needed to expand
   `(A + δA)†` via the Moore–Penrose Sherman–Morrison–Woodbury identity
   (`exists_sensitivity_counterexample_without_woodbury_cond` in `SensitivityCounterexamples`).
4. The statement omits a norm bound `‖B†‖ ≤ ε_A ‖A‖` (comparing Eq. (5.15) on lines 1427–1432
   and Eq. (5.16) on lines 1439–1441, where `‖E₂‖ ‖B†‖ ‖E₁ᴴ‖ ≤ ε_A^3 ‖A‖^3` is substituted without
   bounding `‖B†‖`, with a typographic `=` for `≤` on line 1439); without such a bound on `‖B†‖`,
   only the general bound keeping `ε_A^2 ‖B†‖` explicit holds (`sensitivity_bound_general`, and
   `exists_sensitivity_counterexample_without_mpInvB_bound` in `SensitivityWitnesses`).
5. In Section 5.2, the captions of Figs. 1–2 write that `‖D‖` is `7` for the benchmark tensor
   `D = [[1, 2], [1, 1]]` (Eq. (5.20)), which equals `‖D‖² = 7` rather than
   `‖D‖ = √7` (`frobeniusNorm_numEvalD_sq`, `frobeniusNorm_numEvalD`,
   `frobeniusNorm_numEvalD_ne_seven`).
-/

public section

namespace Papers.arxiv_2007_01816

/-! ### 1. Intermediate residual and Theorem 5.4 sensitivity bounds -/

section SensitivityBounds

variable {P M Q R_mode : ℕ}
variable {K : Fin P → ℕ} {I : Fin M → ℕ} {L : Fin Q → ℕ} {J : Fin R_mode → ℕ}

section GeneralRCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Algebraic expansion of `(A + δA)† ⋆ (D + δD) - A† ⋆ D` under the Moore–Penrose
Sherman–Morrison–Woodbury decomposition of `δA`. -/
theorem mpInv_add_einsteinProd_sub_mpInv_einsteinProd
    {A : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {δA : EinsteinTensor K I 𝕜} (D δD : EinsteinTensor K L 𝕜)
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂) :
    einsteinProd (mpInv (A + δA)) (D + δD) - einsteinProd (mpInv A) D =
      -einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) D)) -
        einsteinProd (mpInv A)
          (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) D)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B) (einsteinProd (conjTranspose (auxTensorE Y₁)) D)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (conjTranspose X₂)
            (einsteinProd (mpInv A)
              (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) D)))) +
        einsteinProd (mpInv A) δD -
        einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) δD)) -
        einsteinProd (mpInv A)
          (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) δD)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B) (einsteinProd (conjTranspose (auxTensorE Y₁)) δD)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (conjTranspose X₂)
            (einsteinProd (mpInv A)
              (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) δD)))) := by
  have hmp := mpInv_add_einsteinProd_woodbury hU hX₁ hY₁ hV hX₂ hY₂ h31 h32 h33 h41 h42 h43
  rw [hδA, hmp]
  simp only [add_einsteinProd, sub_einsteinProd, einsteinProd_add, einsteinProd_assoc]
  abel

/-- Absolute residual perturbation bound for `‖Y - X‖` keeping `ε_A ^ 2 * frobeniusNorm (mpInv B)`
explicit. -/
theorem frobeniusNorm_sub_le_sensitivity_general
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hX_eq : X = einsteinProd (mpInv A) D)
    (hY_eq : Y = einsteinProd (mpInv (A + δA)) (D + δD))
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) ≤
      (1 + ε_D) * frobeniusNorm D *
          (2 * ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv B) +
            ε_A ^ 4 * frobeniusNorm A ^ 4 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm (mpInv A) * frobeniusNorm D := by
  have hDiff : Y - X =
      -einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) D)) -
        einsteinProd (mpInv A)
          (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) D)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B) (einsteinProd (conjTranspose (auxTensorE Y₁)) D)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (conjTranspose X₂)
            (einsteinProd (mpInv A)
              (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) D)))) +
        einsteinProd (mpInv A) δD -
        einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) δD)) -
        einsteinProd (mpInv A)
          (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) δD)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (mpInv B) (einsteinProd (conjTranspose (auxTensorE Y₁)) δD)) +
        einsteinProd (auxTensorE Y₂)
          (einsteinProd (conjTranspose X₂)
            (einsteinProd (mpInv A)
              (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) δD)))) := by
    rw [hY_eq, hX_eq]
    exact mpInv_add_einsteinProd_sub_mpInv_einsteinProd D δD hδA hU hX₁ hY₁ hV hX₂ hY₂
      h31 h32 h33 h41 h42 h43
  set T₁ :=
    einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) D))
  set T₂ :=
    einsteinProd (mpInv A) (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) D))
  set T₃ :=
    einsteinProd (auxTensorE Y₂)
      (einsteinProd (mpInv B) (einsteinProd (conjTranspose (auxTensorE Y₁)) D))
  set T₄ :=
    einsteinProd (auxTensorE Y₂)
      (einsteinProd (conjTranspose X₂)
        (einsteinProd (mpInv A)
          (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) D))))
  set T₅ := einsteinProd (mpInv A) δD
  set T₆ :=
    einsteinProd (auxTensorE Y₂) (einsteinProd (conjTranspose X₂) (einsteinProd (mpInv A) δD))
  set T₇ :=
    einsteinProd (mpInv A) (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) δD))
  set T₈ :=
    einsteinProd (auxTensorE Y₂)
      (einsteinProd (mpInv B) (einsteinProd (conjTranspose (auxTensorE Y₁)) δD))
  set T₉ :=
    einsteinProd (auxTensorE Y₂)
      (einsteinProd (conjTranspose X₂)
        (einsteinProd (mpInv A)
          (einsteinProd X₁ (einsteinProd (conjTranspose (auxTensorE Y₁)) δD))))
  have hTri : frobeniusNorm (Y - X) ≤
      frobeniusNorm T₁ + frobeniusNorm T₂ + frobeniusNorm T₃ + frobeniusNorm T₄ +
        frobeniusNorm T₅ + frobeniusNorm T₆ + frobeniusNorm T₇ + frobeniusNorm T₈ +
        frobeniusNorm T₉ := by
    rw [hDiff]
    have s1 := frobeniusNorm_add_le
      (-T₁ - T₂ + T₃ + T₄ + T₅ - T₆ - T₇ + T₈) T₉
    have s2 := frobeniusNorm_add_le (-T₁ - T₂ + T₃ + T₄ + T₅ - T₆ - T₇) T₈
    have s3 := frobeniusNorm_sub_le (-T₁ - T₂ + T₃ + T₄ + T₅ - T₆) T₇
    have s4 := frobeniusNorm_sub_le (-T₁ - T₂ + T₃ + T₄ + T₅) T₆
    have s5 := frobeniusNorm_add_le (-T₁ - T₂ + T₃ + T₄) T₅
    have s6 := frobeniusNorm_add_le (-T₁ - T₂ + T₃) T₄
    have s7 := frobeniusNorm_add_le (-T₁ - T₂) T₃
    have s8 := frobeniusNorm_sub_le (-T₁) T₂
    rw [frobeniusNorm_neg] at s8
    linarith
  have hA_nn : 0 ≤ frobeniusNorm A := frobeniusNorm_nonneg A
  have hAp_nn : 0 ≤ frobeniusNorm (mpInv A) := frobeniusNorm_nonneg (mpInv A)
  have hBp_nn : 0 ≤ frobeniusNorm (mpInv B) := frobeniusNorm_nonneg (mpInv B)
  have hD_nn : 0 ≤ frobeniusNorm D := frobeniusNorm_nonneg D
  have hδD_nn : 0 ≤ frobeniusNorm δD := frobeniusNorm_nonneg δD
  have hE₁_nn : 0 ≤ frobeniusNorm (auxTensorE Y₁) := frobeniusNorm_nonneg _
  have hE₂_nn : 0 ≤ frobeniusNorm (auxTensorE Y₂) := frobeniusNorm_nonneg _
  have hX₁_nn : 0 ≤ frobeniusNorm X₁ := frobeniusNorm_nonneg X₁
  have hX₂_nn : 0 ≤ frobeniusNorm X₂ := frobeniusNorm_nonneg X₂
  have hεA_A_nn : 0 ≤ ε_A * frobeniusNorm A := le_trans hX₁_nn hNormX₁
  have hεD_D_nn : 0 ≤ ε_D * frobeniusNorm D := le_trans hδD_nn hNormδD
  have hT1 : frobeniusNorm T₁ ≤
      (ε_A * frobeniusNorm A) ^ 2 * frobeniusNorm (mpInv A) * frobeniusNorm D := by
    have hm := frobeniusNorm_einsteinProd4_le (auxTensorE Y₂) (conjTranspose X₂) (mpInv A) D
    rw [frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (auxTensorE Y₂) * frobeniusNorm X₂ *
        frobeniusNorm (mpInv A) * frobeniusNorm D ≤
        (ε_A * frobeniusNorm A) * (ε_A * frobeniusNorm A) *
          frobeniusNorm (mpInv A) * frobeniusNorm D := by
      gcongr
    linarith [hm, hmul]
  have hT2 : frobeniusNorm T₂ ≤
      (ε_A * frobeniusNorm A) ^ 2 * frobeniusNorm (mpInv A) * frobeniusNorm D := by
    have hm := frobeniusNorm_einsteinProd4_le (mpInv A) X₁ (conjTranspose (auxTensorE Y₁)) D
    rw [frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (mpInv A) * frobeniusNorm X₁ *
        frobeniusNorm (auxTensorE Y₁) * frobeniusNorm D ≤
        frobeniusNorm (mpInv A) * (ε_A * frobeniusNorm A) *
          (ε_A * frobeniusNorm A) * frobeniusNorm D := by
      gcongr
    linarith [hm, hmul]
  have hT3 : frobeniusNorm T₃ ≤
      (ε_A * frobeniusNorm A) ^ 2 * frobeniusNorm (mpInv B) * frobeniusNorm D := by
    have hm :=
      frobeniusNorm_einsteinProd4_le (auxTensorE Y₂) (mpInv B) (conjTranspose (auxTensorE Y₁)) D
    rw [frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (auxTensorE Y₂) * frobeniusNorm (mpInv B) *
        frobeniusNorm (auxTensorE Y₁) * frobeniusNorm D ≤
        (ε_A * frobeniusNorm A) * frobeniusNorm (mpInv B) *
          (ε_A * frobeniusNorm A) * frobeniusNorm D := by
      gcongr
    linarith [hm, hmul]
  have hT4 : frobeniusNorm T₄ ≤
      (ε_A * frobeniusNorm A) ^ 4 * frobeniusNorm (mpInv A) * frobeniusNorm D := by
    have hm := frobeniusNorm_einsteinProd6_le
      (auxTensorE Y₂) (conjTranspose X₂) (mpInv A) X₁ (conjTranspose (auxTensorE Y₁)) D
    rw [frobeniusNorm_conjTranspose, frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (auxTensorE Y₂) * frobeniusNorm X₂ * frobeniusNorm (mpInv A) *
        frobeniusNorm X₁ * frobeniusNorm (auxTensorE Y₁) * frobeniusNorm D ≤
        (ε_A * frobeniusNorm A) * (ε_A * frobeniusNorm A) * frobeniusNorm (mpInv A) *
          (ε_A * frobeniusNorm A) * (ε_A * frobeniusNorm A) * frobeniusNorm D := by
      gcongr
    linarith [hm, hmul]
  have hT5 : frobeniusNorm T₅ ≤ frobeniusNorm (mpInv A) * (ε_D * frobeniusNorm D) := by
    have hm := frobeniusNorm_einsteinProd_le (mpInv A) δD
    have hmul : frobeniusNorm (mpInv A) * frobeniusNorm δD ≤
        frobeniusNorm (mpInv A) * (ε_D * frobeniusNorm D) :=
      mul_le_mul_of_nonneg_left hNormδD hAp_nn
    linarith [hm, hmul]
  have hT6 : frobeniusNorm T₆ ≤
      (ε_A * frobeniusNorm A) ^ 2 * frobeniusNorm (mpInv A) * (ε_D * frobeniusNorm D) := by
    have hm := frobeniusNorm_einsteinProd4_le (auxTensorE Y₂) (conjTranspose X₂) (mpInv A) δD
    rw [frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (auxTensorE Y₂) * frobeniusNorm X₂ *
        frobeniusNorm (mpInv A) * frobeniusNorm δD ≤
        (ε_A * frobeniusNorm A) * (ε_A * frobeniusNorm A) *
          frobeniusNorm (mpInv A) * (ε_D * frobeniusNorm D) := by
      gcongr
    linarith [hm, hmul]
  have hT7 : frobeniusNorm T₇ ≤
      (ε_A * frobeniusNorm A) ^ 2 * frobeniusNorm (mpInv A) * (ε_D * frobeniusNorm D) := by
    have hm := frobeniusNorm_einsteinProd4_le (mpInv A) X₁ (conjTranspose (auxTensorE Y₁)) δD
    rw [frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (mpInv A) * frobeniusNorm X₁ *
        frobeniusNorm (auxTensorE Y₁) * frobeniusNorm δD ≤
        frobeniusNorm (mpInv A) * (ε_A * frobeniusNorm A) *
          (ε_A * frobeniusNorm A) * (ε_D * frobeniusNorm D) := by
      gcongr
    linarith [hm, hmul]
  have hT8 : frobeniusNorm T₈ ≤
      (ε_A * frobeniusNorm A) ^ 2 * frobeniusNorm (mpInv B) * (ε_D * frobeniusNorm D) := by
    have hm :=
      frobeniusNorm_einsteinProd4_le (auxTensorE Y₂) (mpInv B) (conjTranspose (auxTensorE Y₁)) δD
    rw [frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (auxTensorE Y₂) * frobeniusNorm (mpInv B) *
        frobeniusNorm (auxTensorE Y₁) * frobeniusNorm δD ≤
        (ε_A * frobeniusNorm A) * frobeniusNorm (mpInv B) *
          (ε_A * frobeniusNorm A) * (ε_D * frobeniusNorm D) := by
      gcongr
    linarith [hm, hmul]
  have hT9 : frobeniusNorm T₉ ≤
      (ε_A * frobeniusNorm A) ^ 4 * frobeniusNorm (mpInv A) * (ε_D * frobeniusNorm D) := by
    have hm := frobeniusNorm_einsteinProd6_le
      (auxTensorE Y₂) (conjTranspose X₂) (mpInv A) X₁ (conjTranspose (auxTensorE Y₁)) δD
    rw [frobeniusNorm_conjTranspose, frobeniusNorm_conjTranspose] at hm
    have hmul : frobeniusNorm (auxTensorE Y₂) * frobeniusNorm X₂ * frobeniusNorm (mpInv A) *
        frobeniusNorm X₁ * frobeniusNorm (auxTensorE Y₁) * frobeniusNorm δD ≤
        (ε_A * frobeniusNorm A) * (ε_A * frobeniusNorm A) * frobeniusNorm (mpInv A) *
          (ε_A * frobeniusNorm A) * (ε_A * frobeniusNorm A) * (ε_D * frobeniusNorm D) := by
      gcongr
    linarith [hm, hmul]
  linarith [hTri, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9]

/-- Intermediate absolute residual perturbation bound in polynomial right-hand side form, adding
`frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A`. -/
theorem frobeniusNorm_sub_le_sensitivity
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hX_eq : X = einsteinProd (mpInv A) D)
    (hY_eq : Y = einsteinProd (mpInv (A + δA)) (D + δD))
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormB : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) ≤
      (1 + ε_D) * frobeniusNorm D *
          (2 * ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A ^ 3 +
            ε_A ^ 4 * frobeniusNorm A ^ 4 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm (mpInv A) * frobeniusNorm D := by
  have hgen := frobeniusNorm_sub_le_sensitivity_general hX_eq hY_eq hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormδD
  have hεA_A_nn : 0 ≤ ε_A * frobeniusNorm A := le_trans (frobeniusNorm_nonneg X₁) hNormX₁
  have hδD_D_nn : 0 ≤ ε_D * frobeniusNorm D := le_trans (frobeniusNorm_nonneg δD) hNormδD
  have hD_nn : 0 ≤ frobeniusNorm D := frobeniusNorm_nonneg D
  have h1pεD_D : 0 ≤ (1 + ε_D) * frobeniusNorm D := by linarith
  have hB_term :
      (1 + ε_D) * frobeniusNorm D * (ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv B)) ≤
        (1 + ε_D) * frobeniusNorm D * (ε_A ^ 3 * frobeniusNorm A ^ 3) := by
    have hpow : ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv B) ≤
        ε_A ^ 3 * frobeniusNorm A ^ 3 := by
      have hsq : 0 ≤ ε_A ^ 2 * frobeniusNorm A ^ 2 := by
        have : ε_A ^ 2 * frobeniusNorm A ^ 2 = (ε_A * frobeniusNorm A) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hNormB hsq
      linarith [hmul, show ε_A ^ 2 * frobeniusNorm A ^ 2 * (ε_A * frobeniusNorm A) =
        ε_A ^ 3 * frobeniusNorm A ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left hpow h1pεD_D
  linarith [hgen, hB_term]

private lemma sensitivity_norm_div_step
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜}
    (hAX : einsteinProd A X = D) (hD_ne : D ≠ 0) (C : ℝ) (hC_nn : 0 ≤ C)
    (hAbs : frobeniusNorm (Y - X) ≤ frobeniusNorm D * C) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤ frobeniusNorm A * C := by
  have hD_pos : 0 < frobeniusNorm D := frobeniusNorm_pos_iff.mpr hD_ne
  have hDX : frobeniusNorm D ≤ frobeniusNorm A * frobeniusNorm X := by
    rw [← hAX]; exact frobeniusNorm_einsteinProd_le A X
  have hA_nn : 0 ≤ frobeniusNorm A := frobeniusNorm_nonneg A
  have hX_nn : 0 ≤ frobeniusNorm X := frobeniusNorm_nonneg X
  have hX_pos : 0 < frobeniusNorm X := by nlinarith
  have h2 : frobeniusNorm (Y - X) ≤ frobeniusNorm X * (frobeniusNorm A * C) := by
    have hmul := mul_le_mul_of_nonneg_right hDX hC_nn
    linarith [hAbs, hmul]
  exact (div_le_iff₀ hX_pos).mpr (by linarith)

/-- Canonical `mpInv`-solution version of the general sharp relative sensitivity bound
(`sensitivity_bound_general`), keeping `ε_A ^ 2 * frobeniusNorm (mpInv B)` explicit without
assuming a norm bound on `mpInv B`. -/
theorem sensitivity_bound_general_mpInv
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D) (hD_ne : D ≠ 0)
    (hX_eq : X = einsteinProd (mpInv A) D)
    (hY_eq : Y = einsteinProd (mpInv (A + δA)) (D + δD))
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 2 * frobeniusNorm (mpInv B) +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
  have hAbs := frobeniusNorm_sub_le_sensitivity_general hX_eq hY_eq hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormδD
  set C :=
    (1 + ε_D) *
        (2 * ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A) +
          ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv B) +
          ε_A ^ 4 * frobeniusNorm A ^ 4 * frobeniusNorm (mpInv A)) +
      ε_D * frobeniusNorm (mpInv A)
  have hD_pos : 0 < frobeniusNorm D := frobeniusNorm_pos_iff.mpr hD_ne
  have hεD_nn : 0 ≤ ε_D := by
    have hδD_nn : 0 ≤ frobeniusNorm δD := frobeniusNorm_nonneg δD
    nlinarith
  have hC_nn : 0 ≤ C := by
    have hAp_nn : 0 ≤ frobeniusNorm (mpInv A) := frobeniusNorm_nonneg (mpInv A)
    have hBp_nn : 0 ≤ frobeniusNorm (mpInv B) := frobeniusNorm_nonneg (mpInv B)
    have hA_nn : 0 ≤ frobeniusNorm A := frobeniusNorm_nonneg A
    dsimp only [C]
    positivity
  have hAbs' : frobeniusNorm (Y - X) ≤ frobeniusNorm D * C := by
    calc frobeniusNorm (Y - X)
        ≤ (1 + ε_D) * frobeniusNorm D *
            (2 * ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A) +
              ε_A ^ 2 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv B) +
              ε_A ^ 4 * frobeniusNorm A ^ 4 * frobeniusNorm (mpInv A)) +
            ε_D * frobeniusNorm (mpInv A) * frobeniusNorm D := hAbs
      _ = frobeniusNorm D * C := by dsimp only [C]; ring
  have hDiv := sensitivity_norm_div_step hAX hD_ne C hC_nn hAbs'
  have hEq : frobeniusNorm A * C =
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 2 * frobeniusNorm (mpInv B) +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
    dsimp only [C]; ring
  rwa [hEq] at hDiv

/-- General sharp relative sensitivity bound for consistent multilinear systems `A ⋆ X = D` and
`(A + δA) ⋆ Y = D + δD` with minimum-Frobenius-norm solutions `X` and `Y`, keeping
`ε_A ^ 2 * frobeniusNorm (mpInv B)` explicit without adding redundant positivity or non-vanishing
binders. -/
theorem sensitivity_bound_general
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D)
    (hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z)
    (hD_ne : D ≠ 0)
    (hPert : einsteinProd (A + δA) Y = D + δD)
    (hY_min : ∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z)
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 2 * frobeniusNorm (mpInv B) +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
  have hSolvX : einsteinProd A (einsteinProd (mpInv A) D) = D := by
    rw [← einsteinProd_assoc]
    exact (exists_einsteinProd_eq_iff A D).mp ⟨X, hAX⟩
  have hX_eq : X = einsteinProd (mpInv A) D :=
    eq_mpInv_einsteinProd_of_frobeniusNorm_le hAX (hX_min _ hSolvX)
  have hSolvY : einsteinProd (A + δA) (einsteinProd (mpInv (A + δA)) (D + δD)) = D + δD := by
    rw [← einsteinProd_assoc]
    exact (exists_einsteinProd_eq_iff (A + δA) (D + δD)).mp ⟨Y, hPert⟩
  have hY_eq : Y = einsteinProd (mpInv (A + δA)) (D + δD) :=
    eq_mpInv_einsteinProd_of_frobeniusNorm_le hPert (hY_min _ hSolvY)
  exact sensitivity_bound_general_mpInv hAX hD_ne hX_eq hY_eq hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormδD

/-- Invertible-Gram variant of `sensitivity_bound_general`, replacing the six mixed Woodbury
cancellation hypotheses `h31..h43` with invertibility of `B`, `Y₁ᴴ ⋆ Y₁`, and `Y₂ᴴ ⋆ Y₂`. -/
theorem sensitivity_bound_general_of_isInvertible
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D)
    (hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z)
    (hD_ne : D ≠ 0)
    (hPert : einsteinProd (A + δA) Y = D + δD)
    (hY_min : ∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z)
    (hB : IsInvertibleTensor B)
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁))
    (hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose Y₂) Y₂))
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 2 * frobeniusNorm (mpInv B) +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
  have hE₁Y₁ : einsteinProd (conjTranspose (auxTensorE Y₁)) Y₁ = identityTensor J 𝕜 :=
    einsteinProd_conjTranspose_auxTensorE_eq_identity hY₁Y₁
  have hY₂E₂ : einsteinProd (conjTranspose Y₂) (auxTensorE Y₂) = identityTensor J 𝕜 :=
    einsteinProd_conjTranspose_self_auxTensorE_eq_identity hY₂Y₂
  have h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ := by
    rw [einsteinProd_assoc (einsteinProd (auxTensorE Y₂) (mpInv B)) _ Y₁, hE₁Y₁,
      einsteinProd_identityTensor, einsteinProd_assoc, hB.mpInv_eq_tensorInv,
      hB.tensorInv_einsteinProd, einsteinProd_identityTensor]
  have h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B := by
    rw [einsteinProd_assoc X₁ _ Y₁, hE₁Y₁, einsteinProd_identityTensor]
  have h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ := by
    rw [einsteinProd_assoc, hE₁Y₁, einsteinProd_identityTensor]
  have h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
      conjTranspose (auxTensorE Y₁) := by
    rw [einsteinProd_assoc B (conjTranspose Y₂) (auxTensorE Y₂), hY₂E₂,
      einsteinProd_identityTensor, hB.mpInv_eq_tensorInv, hB.einsteinProd_tensorInv,
      identityTensor_einsteinProd]
  have h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) := by
    rw [einsteinProd_assoc B (conjTranspose Y₂) (auxTensorE Y₂), hY₂E₂,
      einsteinProd_identityTensor]
  have h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂ := by
    rw [einsteinProd_assoc, hY₂E₂, einsteinProd_identityTensor]
  exact sensitivity_bound_general hAX hX_min hD_ne hPert hY_min hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormδD

/-- Canonical `mpInv`-solution version of the relative sensitivity bound (`sensitivity_bound`),
adding `frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A` to obtain the polynomial bound in `ε_A`
and `ε_D`. -/
theorem sensitivity_bound_mpInv
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D) (hD_ne : D ≠ 0)
    (hX_eq : X = einsteinProd (mpInv A) D)
    (hY_eq : Y = einsteinProd (mpInv (A + δA)) (D + δD))
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormB : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
  have hgen := sensitivity_bound_general_mpInv hAX hD_ne hX_eq hY_eq hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormδD
  have hD_pos : 0 < frobeniusNorm D := frobeniusNorm_pos_iff.mpr hD_ne
  have hεD_nn : 0 ≤ ε_D := by
    have hδD_nn : 0 ≤ frobeniusNorm δD := frobeniusNorm_nonneg δD
    nlinarith
  have hA_nn : 0 ≤ frobeniusNorm A := frobeniusNorm_nonneg A
  have hεA_A_nn : 0 ≤ ε_A * frobeniusNorm A := le_trans (frobeniusNorm_nonneg X₁) hNormX₁
  have hB_le :
      (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 2 * frobeniusNorm (mpInv B)) ≤
        (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 3 * frobeniusNorm A) := by
    have hcoeff : 0 ≤ (1 + ε_D) * frobeniusNorm A ^ 3 * ε_A ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hNormB hcoeff
    linarith [hmul,
      show (1 + ε_D) * frobeniusNorm A ^ 3 * ε_A ^ 2 * (ε_A * frobeniusNorm A) =
        (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 3 * frobeniusNorm A) by ring,
      show (1 + ε_D) * frobeniusNorm A ^ 3 * ε_A ^ 2 * frobeniusNorm (mpInv B) =
        (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 2 * frobeniusNorm (mpInv B)) by ring]
  linarith [hgen, hB_le]

/-- Relative sensitivity bound for consistent multilinear systems `A ⋆ X = D` and
`(A + δA) ⋆ Y = D + δD` with minimum-Frobenius-norm solutions `X` and `Y`, under
`frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A` and `frobeniusNorm δD ≤ ε_D * frobeniusNorm D`. -/
theorem sensitivity_bound
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D)
    (hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z)
    (hD_ne : D ≠ 0)
    (hPert : einsteinProd (A + δA) Y = D + δD)
    (hY_min : ∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z)
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormB : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
  have hSolvX : einsteinProd A (einsteinProd (mpInv A) D) = D := by
    rw [← einsteinProd_assoc]
    exact (exists_einsteinProd_eq_iff A D).mp ⟨X, hAX⟩
  have hX_eq : X = einsteinProd (mpInv A) D :=
    eq_mpInv_einsteinProd_of_frobeniusNorm_le hAX (hX_min _ hSolvX)
  have hSolvY : einsteinProd (A + δA) (einsteinProd (mpInv (A + δA)) (D + δD)) = D + δD := by
    rw [← einsteinProd_assoc]
    exact (exists_einsteinProd_eq_iff (A + δA) (D + δD)).mp ⟨Y, hPert⟩
  have hY_eq : Y = einsteinProd (mpInv (A + δA)) (D + δD) :=
    eq_mpInv_einsteinProd_of_frobeniusNorm_le hPert (hY_min _ hSolvY)
  exact sensitivity_bound_mpInv hAX hD_ne hX_eq hY_eq hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormB hNormδD

/-- Invertible-Gram variant of `sensitivity_bound`, replacing the six mixed Woodbury cancellation
hypotheses `h31..h43` with invertibility of `B`, `Y₁ᴴ ⋆ Y₁`, and `Y₂ᴴ ⋆ Y₂`. -/
theorem sensitivity_bound_of_isInvertible
    {A δA : EinsteinTensor K I 𝕜} {B : EinsteinTensor J J 𝕜}
    {U X₁ Y₁ : EinsteinTensor K J 𝕜} {V : EinsteinTensor J I 𝕜} {X₂ Y₂ : EinsteinTensor I J 𝕜}
    {D δD : EinsteinTensor K L 𝕜} {X Y : EinsteinTensor I L 𝕜} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D)
    (hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z)
    (hD_ne : D ≠ 0)
    (hPert : einsteinProd (A + δA) Y = D + δD)
    (hY_min : ∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z)
    (hB : IsInvertibleTensor B)
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (hY₁Y₁ : IsInvertibleTensor (einsteinProd (conjTranspose Y₁) Y₁))
    (hY₂Y₂ : IsInvertibleTensor (einsteinProd (conjTranspose Y₂) Y₂))
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormB : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) := by
  have hgen := sensitivity_bound_general_of_isInvertible hAX hX_min hD_ne hPert hY_min hB hδA hU
    hX₁ hY₁ hV hX₂ hY₂ hY₁Y₁ hY₂Y₂ hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormδD
  have hD_pos : 0 < frobeniusNorm D := frobeniusNorm_pos_iff.mpr hD_ne
  have hεD_nn : 0 ≤ ε_D := by
    have hδD_nn : 0 ≤ frobeniusNorm δD := frobeniusNorm_nonneg δD
    nlinarith
  have hA_nn : 0 ≤ frobeniusNorm A := frobeniusNorm_nonneg A
  have hB_le :
      (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 2 * frobeniusNorm (mpInv B)) ≤
        (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 3 * frobeniusNorm A) := by
    have hcoeff : 0 ≤ (1 + ε_D) * frobeniusNorm A ^ 3 * ε_A ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hNormB hcoeff
    linarith [hmul,
      show (1 + ε_D) * frobeniusNorm A ^ 3 * ε_A ^ 2 * (ε_A * frobeniusNorm A) =
        (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 3 * frobeniusNorm A) by ring,
      show (1 + ε_D) * frobeniusNorm A ^ 3 * ε_A ^ 2 * frobeniusNorm (mpInv B) =
        (1 + ε_D) * frobeniusNorm A ^ 3 * (ε_A ^ 2 * frobeniusNorm (mpInv B)) by ring]
  linarith [hgen, hB_le]

end GeneralRCLike

section ComplexSpecializations

/-- Complex-scalar specialization of `sensitivity_bound_general`. -/
theorem sensitivity_bound_general_complex
    {A δA : EinsteinTensor K I ℂ} {B : EinsteinTensor J J ℂ}
    {U X₁ Y₁ : EinsteinTensor K J ℂ} {V : EinsteinTensor J I ℂ} {X₂ Y₂ : EinsteinTensor I J ℂ}
    {D δD : EinsteinTensor K L ℂ} {X Y : EinsteinTensor I L ℂ} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D)
    (hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z)
    (hD_ne : D ≠ 0)
    (hPert : einsteinProd (A + δA) Y = D + δD)
    (hY_min : ∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z)
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 2 * frobeniusNorm (mpInv B) +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) :=
  sensitivity_bound_general hAX hX_min hD_ne hPert hY_min hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormδD

/-- Complex-scalar specialization of `sensitivity_bound`. -/
theorem sensitivity_bound_complex
    {A δA : EinsteinTensor K I ℂ} {B : EinsteinTensor J J ℂ}
    {U X₁ Y₁ : EinsteinTensor K J ℂ} {V : EinsteinTensor J I ℂ} {X₂ Y₂ : EinsteinTensor I J ℂ}
    {D δD : EinsteinTensor K L ℂ} {X Y : EinsteinTensor I L ℂ} {ε_A ε_D : ℝ}
    (hAX : einsteinProd A X = D)
    (hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z)
    (hD_ne : D ≠ 0)
    (hPert : einsteinProd (A + δA) Y = D + δD)
    (hY_min : ∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z)
    (hδA : δA = einsteinProd U (einsteinProd B V))
    (hU : U = X₁ + Y₁) (hX₁ : ColsInColSpace A X₁) (hY₁ : ColsOrthogonalToColSpace A Y₁)
    (hV : conjTranspose V = X₂ + Y₂)
    (hX₂ : ColsInColSpace (conjTranspose A) X₂)
    (hY₂ : ColsOrthogonalToColSpace (conjTranspose A) Y₂)
    (h31 : einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
      (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂)
    (h32 : einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
      einsteinProd X₁ B)
    (h33 : einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁)
    (h41 : einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
      (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) = conjTranspose (auxTensorE Y₁))
    (h42 : einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
      (conjTranspose X₂) = einsteinProd B (conjTranspose X₂))
    (h43 : einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
      auxTensorE Y₂)
    (hNormX₁ : frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A)
    (hNormX₂ : frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A)
    (hNormE₁ : frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A)
    (hNormE₂ : frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A)
    (hNormB : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A)
    (hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm D) :
    frobeniusNorm (Y - X) / frobeniusNorm X ≤
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) :=
  sensitivity_bound hAX hX_min hD_ne hPert hY_min hδA hU hX₁ hY₁ hV hX₂ hY₂
    h31 h32 h33 h41 h42 h43 hNormX₁ hNormX₂ hNormE₁ hNormE₂ hNormB hNormδD

end ComplexSpecializations

end SensitivityBounds


/-! ### 2. Numerical evaluation: benchmark tensors and monotonicity -/

private lemma fin11_eq (a b : (k : Fin 2) → Fin (![1, 1] k)) : a = b := by
  funext k; apply Fin.ext
  fin_cases k
  · have ha : (a 0).1 = 0 := Nat.lt_one_iff.mp (a 0).isLt
    have hb : (b 0).1 = 0 := Nat.lt_one_iff.mp (b 0).isLt
    exact ha.trans hb.symm
  · have ha : (a 1).1 = 0 := Nat.lt_one_iff.mp (a 1).isLt
    have hb : (b 1).1 = 0 := Nat.lt_one_iff.mp (b 1).isLt
    exact ha.trans hb.symm

private def idx22 (a b : ℕ) (ha : a < 2) (hb : b < 2) : (m : Fin 2) → Fin (![2, 2] m)
  | ⟨0, _⟩ => ⟨a, ha⟩
  | ⟨1, _⟩ => ⟨b, hb⟩

private lemma idx22_0 (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (idx22 a b ha hb 0 : ℕ) = a := rfl

private lemma idx22_1 (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (idx22 a b ha hb 1 : ℕ) = b := rfl

private def idx11 : (k : Fin 2) → Fin (![1, 1] k)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_one⟩
  | ⟨1, _⟩ => ⟨0, Nat.zero_lt_one⟩

section NumericalEvaluation

/-- Normalized relative sensitivity upper-bound polynomial as a function of `‖A‖`, `‖A†‖`, and
perturbation degrees `ε_A`, `ε_D`. -/
noncomputable def normalizedSensitivityBound (normA normAp ε_A ε_D : ℝ) : ℝ :=
  (1 + ε_D) * normA ^ 3 *
      (2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp) +
    ε_D * normA * normAp

/-- Unfolding equation for `normalizedSensitivityBound`. -/
theorem normalizedSensitivityBound_def (normA normAp ε_A ε_D : ℝ) :
    normalizedSensitivityBound normA normAp ε_A ε_D =
      (1 + ε_D) * normA ^ 3 *
          (2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp) +
        ε_D * normA * normAp := by
  rfl

private lemma mkIdx22_sum {R : Type*} [AddCommMonoid R]
    (g : ((m : Fin 2) → Fin (![2, 2] m)) → R) :
    (∑ x : (m : Fin 2) → Fin (![2, 2] m), g x) =
      ∑ a : Fin 2, ∑ b : Fin 2, g (idx22 a.1 b.1 a.isLt b.isLt) := by
  let e : Fin 2 × Fin 2 ≃ ((m : Fin 2) → Fin (![2, 2] m)) :=
    { toFun := fun p ↦ idx22 p.1.1 p.2.1 p.1.isLt p.2.isLt
      invFun := fun x ↦ (⟨(x 0).1, (x 0).isLt⟩, ⟨(x 1).1, (x 1).isLt⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> rfl
      right_inv := fun x ↦ by
        ext m; fin_cases m
        · rfl
        · rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

private lemma tensor22_frobeniusNorm_sq {𝕜 : Type*} [RCLike 𝕜]
    (T : EinsteinTensor ![2, 2] ![2, 2] 𝕜) :
    frobeniusNorm T ^ 2 =
      ∑ i₀ : Fin 2, ∑ i₁ : Fin 2, ∑ j₀ : Fin 2, ∑ j₁ : Fin 2,
        ‖T.entry (idx22 i₀.1 i₁.1 i₀.isLt i₁.isLt)
          (idx22 j₀.1 j₁.1 j₀.isLt j₁.isLt)‖ ^ 2 := by
  rw [frobeniusNorm_sq, mkIdx22_sum]
  refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
  exact mkIdx22_sum _

/-- Benchmark order-4 real tensor `A ∈ ℝ^{2×2×2×2}` (matching `exampleA`), whose column-major
`4 × 4` block matrix unfolding via `row = 2 * j₀ + i₀`, `col = 2 * j₁ + i₁` is
`[[1, -1, 0, 0], [0, 0, -1, 0], [0, 1, 0, 0], [0, 0, 1, 0]]`. -/
noncomputable def numEvalA : EinsteinTensor ![2, 2] ![2, 2] ℝ where
  entry i j :=
    match (i 0 : ℕ), (i 1 : ℕ), (j 0 : ℕ), (j 1 : ℕ) with
    | 0, 0, 0, 0 => 1
    | 0, 1, 0, 0 => -1
    | 0, 1, 1, 0 => 1
    | 1, 0, 0, 1 => -1
    | 1, 0, 1, 1 => 1
    | _, _, _, _ => 0

/-- Benchmark right-hand side tensor `D ∈ ℝ^{2×2}` with entries `[[1, 2], [1, 1]]`, having
squared Frobenius norm `7` and Frobenius norm `√7`. -/
noncomputable def numEvalD : EinsteinTensor ![2, 2] ![1, 1] ℝ where
  entry i _ :=
    match (i 0 : ℕ), (i 1 : ℕ) with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 1
    | 1, 1 => 1
    | _, _ => 0

/-- Squared Frobenius norm `‖numEvalA‖ ^ 2 = 5`. -/
theorem frobeniusNorm_numEvalA_sq : frobeniusNorm numEvalA ^ 2 = 5 := by
  rw [tensor22_frobeniusNorm_sq]
  simp only [Fin.sum_univ_two, numEvalA, idx22_0, idx22_1, Fin.val_zero, Fin.val_one]
  norm_num

/-- Exact Frobenius norm `‖numEvalA‖ = √5`. -/
theorem frobeniusNorm_numEvalA : frobeniusNorm numEvalA = Real.sqrt 5 := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg numEvalA), frobeniusNorm_numEvalA_sq]

private lemma sum_idx11 {R : Type*} [AddCommMonoid R]
    (g : ((m : Fin 2) → Fin (![1, 1] m)) → R) :
    (∑ x : (m : Fin 2) → Fin (![1, 1] m), g x) = g idx11 := by
  rw [Finset.sum_eq_single idx11]
  · intro l _ hl; exact absurd (fin11_eq l idx11) hl
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Squared Frobenius norm `‖numEvalD‖ ^ 2 = 7`. -/
theorem frobeniusNorm_numEvalD_sq : frobeniusNorm numEvalD ^ 2 = 7 := by
  rw [frobeniusNorm_sq, mkIdx22_sum]
  simp only [sum_idx11, Fin.sum_univ_two, numEvalD, idx22_0, idx22_1]
  norm_num

/-- Exact Frobenius norm `‖numEvalD‖ = √7`. -/
theorem frobeniusNorm_numEvalD : frobeniusNorm numEvalD = Real.sqrt 7 := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg numEvalD), frobeniusNorm_numEvalD_sq]

/-- The Frobenius norm of `numEvalD` is `√7`, hence distinct from its squared norm `7`. -/
theorem frobeniusNorm_numEvalD_ne_seven : frobeniusNorm numEvalD ≠ 7 := by
  intro h
  have hsq : frobeniusNorm numEvalD ^ 2 = 49 := by rw [h]; norm_num
  linarith [frobeniusNorm_numEvalD_sq]

/-- Explicit Moore–Penrose inverse tensor `numEvalAMpInv` of `numEvalA`. -/
noncomputable def numEvalAMpInv : EinsteinTensor ![2, 2] ![2, 2] ℝ where
  entry i j :=
    match (i 0 : ℕ), (i 1 : ℕ), (j 0 : ℕ), (j 1 : ℕ) with
    | 0, 0, 0, 0 => 1
    | 0, 1, 1, 0 => -(1 / 2 : ℝ)
    | 1, 0, 0, 0 => 1
    | 1, 0, 0, 1 => 1
    | 1, 1, 1, 0 => (1 / 2 : ℝ)
    | _, _, _, _ => 0

private lemma idx22_mk_eta (i : (m : Fin 2) → Fin (![2, 2] m)) :
    ∃ a b : Fin 2, i = idx22 a.1 b.1 a.isLt b.isLt := by
  refine ⟨⟨(i 0).1, (i 0).isLt⟩, ⟨(i 1).1, (i 1).isLt⟩, ?_⟩
  ext m; fin_cases m <;> rfl

/-- Exact verification that `numEvalAMpInv` is the Moore–Penrose inverse of `numEvalA`. -/
theorem mpInv_numEvalA : mpInv numEvalA = numEvalAMpInv := by
  have hAAp : ∀ a0 a1 b0 b1 : Fin 2,
      (einsteinProd numEvalA numEvalAMpInv).entry
        (idx22 a0.1 a1.1 a0.isLt a1.isLt) (idx22 b0.1 b1.1 b0.isLt b1.isLt) =
        if a0 = b0 ∧ a1 = b1 ∧ ¬(a0 = 1 ∧ a1 = 1) then 1 else 0 := by
    intro a0 a1 b0 b1
    rw [einsteinProd_entry, mkIdx22_sum]
    simp only [Fin.sum_univ_two, numEvalA, numEvalAMpInv, idx22_0, idx22_1]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> norm_num
  have hApA : ∀ a0 a1 b0 b1 : Fin 2,
      (einsteinProd numEvalAMpInv numEvalA).entry
        (idx22 a0.1 a1.1 a0.isLt a1.isLt) (idx22 b0.1 b1.1 b0.isLt b1.isLt) =
        if (a0 = 0 ∧ a1 = 0 ∧ b0 = 0 ∧ b1 = 0) ∨
            (a0 = 1 ∧ a1 = 0 ∧ b0 = 1 ∧ b1 = 0) then 1
        else if (a0 = 0 ∧ a1 = 1 ∧ b0 = 0 ∧ b1 = 1) ∨
            (a0 = 1 ∧ a1 = 1 ∧ b0 = 1 ∧ b1 = 1) then (1 / 2 : ℝ)
        else if (a0 = 0 ∧ a1 = 1 ∧ b0 = 1 ∧ b1 = 1) ∨
            (a0 = 1 ∧ a1 = 1 ∧ b0 = 0 ∧ b1 = 1) then -(1 / 2 : ℝ)
        else 0 := by
    intro a0 a1 b0 b1
    rw [einsteinProd_entry, mkIdx22_sum]
    simp only [Fin.sum_univ_two, numEvalA, numEvalAMpInv, idx22_0, idx22_1]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> norm_num
  have h1 : einsteinProd (einsteinProd numEvalA numEvalAMpInv) numEvalA = numEvalA := by
    ext i k
    obtain ⟨a0, a1, rfl⟩ := idx22_mk_eta i
    obtain ⟨b0, b1, rfl⟩ := idx22_mk_eta k
    rw [einsteinProd_entry, mkIdx22_sum]
    simp only [Fin.sum_univ_two]
    rw [hAAp a0 a1 0 0, hAAp a0 a1 0 1, hAAp a0 a1 1 0, hAAp a0 a1 1 1]
    simp only [numEvalA, idx22_0, idx22_1]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> norm_num
  have h2 : einsteinProd (einsteinProd numEvalAMpInv numEvalA) numEvalAMpInv =
      numEvalAMpInv := by
    ext i k
    obtain ⟨a0, a1, rfl⟩ := idx22_mk_eta i
    obtain ⟨b0, b1, rfl⟩ := idx22_mk_eta k
    rw [einsteinProd_entry, mkIdx22_sum]
    simp only [Fin.sum_univ_two]
    rw [hApA a0 a1 0 0, hApA a0 a1 0 1, hApA a0 a1 1 0, hApA a0 a1 1 1]
    simp only [numEvalAMpInv, idx22_0, idx22_1]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> norm_num
  have h3 : conjTranspose (einsteinProd numEvalA numEvalAMpInv) =
      einsteinProd numEvalA numEvalAMpInv := by
    ext i k
    obtain ⟨a0, a1, rfl⟩ := idx22_mk_eta i
    obtain ⟨b0, b1, rfl⟩ := idx22_mk_eta k
    rw [conjTranspose_entry, star_trivial, hAAp, hAAp]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp
  have h4 : conjTranspose (einsteinProd numEvalAMpInv numEvalA) =
      einsteinProd numEvalAMpInv numEvalA := by
    ext i k
    obtain ⟨a0, a1, rfl⟩ := idx22_mk_eta i
    obtain ⟨b0, b1, rfl⟩ := idx22_mk_eta k
    rw [conjTranspose_entry, star_trivial, hApA, hApA]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> simp
  exact mpInv_eq_iff_isMoorePenroseTensor.mpr
    (isMoorePenroseTensor_iff.mpr ⟨h1, h2, h3, h4⟩)

/-- Squared Frobenius norm `‖mpInv numEvalA‖ ^ 2 = 7 / 2`. -/
theorem frobeniusNorm_mpInv_numEvalA_sq : frobeniusNorm (mpInv numEvalA) ^ 2 = 7 / 2 := by
  rw [mpInv_numEvalA, tensor22_frobeniusNorm_sq]
  simp only [Fin.sum_univ_two, numEvalAMpInv, idx22_0, idx22_1, Fin.val_zero, Fin.val_one]
  norm_num

/-- Exact Frobenius norm `‖mpInv numEvalA‖ = √(7 / 2)`. -/
theorem frobeniusNorm_mpInv_numEvalA : frobeniusNorm (mpInv numEvalA) = Real.sqrt (7 / 2) := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_mpInv_numEvalA_sq]

/-- Nonzero scalar invariance of the Frobenius condition product `‖c • A‖ * ‖(c • A)†‖ =
‖A‖ * ‖A†‖` for every `c ≠ 0` and arbitrary tensor `A`. -/
theorem frobeniusNorm_smul_mul_mpInv {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}
    {𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0) (A : EinsteinTensor I J 𝕜) :
    frobeniusNorm (c • A) * frobeniusNorm (mpInv (c • A)) =
      frobeniusNorm A * frobeniusNorm (mpInv A) := by
  rw [mpInv_smul, frobeniusNorm_smul, frobeniusNorm_smul, norm_inv]
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp [hcn]

/-- Monotonicity of `normalizedSensitivityBound` in `ε_A` for `0 ≤ normA`, `0 ≤ normAp`,
`0 ≤ ε_D`, and `0 ≤ ε₁ ≤ ε₂`. -/
theorem normalizedSensitivityBound_mono_epsA
    {normA normAp ε_D ε₁ ε₂ : ℝ}
    (hA : 0 ≤ normA) (hAp : 0 ≤ normAp) (hεD : 0 ≤ ε_D)
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    normalizedSensitivityBound normA normAp ε₁ ε_D ≤
      normalizedSensitivityBound normA normAp ε₂ ε_D := by
  simp only [normalizedSensitivityBound]
  gcongr

/-- Monotonicity of `normalizedSensitivityBound` in `ε_D` for `0 ≤ normA`, `0 ≤ normAp`,
`0 ≤ ε_A`, and `ε₁ ≤ ε₂`. -/
theorem normalizedSensitivityBound_mono_epsD
    {normA normAp ε_A ε₁ ε₂ : ℝ}
    (hA : 0 ≤ normA) (hAp : 0 ≤ normAp) (hεA : 0 ≤ ε_A) (hε : ε₁ ≤ ε₂) :
    normalizedSensitivityBound normA normAp ε_A ε₁ ≤
      normalizedSensitivityBound normA normAp ε_A ε₂ := by
  simp only [normalizedSensitivityBound]
  have hPoly : 0 ≤ 2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp := by
    positivity
  have hA3 : 0 ≤ normA ^ 3 := pow_nonneg hA 3
  have h1 : (1 + ε₁) * normA ^ 3 *
      (2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp) ≤
      (1 + ε₂) * normA ^ 3 *
        (2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp) := by
    gcongr
  have h2 : ε₁ * normA * normAp ≤ ε₂ * normA * normAp := by gcongr
  linarith

/-- Strict monotonicity of `normalizedSensitivityBound` in `ε_A` when `0 < normA`, `0 ≤ normAp`,
`0 ≤ ε_D`, and `0 ≤ ε₁ < ε₂`. -/
theorem normalizedSensitivityBound_strictMono_epsA
    {normA normAp ε_D ε₁ ε₂ : ℝ}
    (hA : 0 < normA) (hAp : 0 ≤ normAp) (hεD : 0 ≤ ε_D)
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ < ε₂) :
    normalizedSensitivityBound normA normAp ε₁ ε_D <
      normalizedSensitivityBound normA normAp ε₂ ε_D := by
  simp only [normalizedSensitivityBound]
  have hε₂ : 0 < ε₂ := lt_of_le_of_lt hε₁ hε
  have h1 : ε₁ ^ 2 * normAp ≤ ε₂ ^ 2 * normAp := by gcongr
  have h2 : ε₁ ^ 3 * normA < ε₂ ^ 3 * normA := by
    gcongr
  have h3 : ε₁ ^ 4 * normA ^ 2 * normAp ≤ ε₂ ^ 4 * normA ^ 2 * normAp := by gcongr
  have hinner :
      2 * ε₁ ^ 2 * normAp + ε₁ ^ 3 * normA + ε₁ ^ 4 * normA ^ 2 * normAp <
        2 * ε₂ ^ 2 * normAp + ε₂ ^ 3 * normA + ε₂ ^ 4 * normA ^ 2 * normAp := by linarith
  have hc : 0 < (1 + ε_D) * normA ^ 3 := by positivity
  linarith [mul_lt_mul_of_pos_left hinner hc]

/-- Strict monotonicity of `normalizedSensitivityBound` in `ε_D` when `0 < normA`, `0 < normAp`,
`0 ≤ ε_A`, and `ε₁ < ε₂`. -/
theorem normalizedSensitivityBound_strictMono_epsD
    {normA normAp ε_A ε₁ ε₂ : ℝ}
    (hA : 0 < normA) (hAp : 0 < normAp) (hεA : 0 ≤ ε_A) (hε : ε₁ < ε₂) :
    normalizedSensitivityBound normA normAp ε_A ε₁ <
      normalizedSensitivityBound normA normAp ε_A ε₂ := by
  simp only [normalizedSensitivityBound]
  have hPoly : 0 ≤ 2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp := by
    positivity
  have hA3 : 0 ≤ normA ^ 3 := pow_nonneg hA.le 3
  have h1 : (1 + ε₁) * normA ^ 3 *
      (2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp) ≤
      (1 + ε₂) * normA ^ 3 *
        (2 * ε_A ^ 2 * normAp + ε_A ^ 3 * normA + ε_A ^ 4 * normA ^ 2 * normAp) := by
    gcongr
  have h2 : ε₁ * normA * normAp < ε₂ * normA * normAp := by
    have hAAp : 0 < normA * normAp := mul_pos hA hAp
    linarith [mul_lt_mul_of_pos_right hε hAAp]
  linarith

end NumericalEvaluation

end Papers.arxiv_2007_01816

