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

public import Papers.arxiv_2007_01816.Preliminaries

/-!
# Sherman–Morrison–Woodbury Identity for Invertible Tensors and Multilinear Systems

This module formalizes Section 3 (`Identity for Invertible Tensors`) and the multilinear system
preparation of Section 5.1 (`Sensitivity Analysis`) of Shih Yu Chang,
*Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`), under standard Lean
axioms.

In Section 3, we prove the Sherman–Morrison–Woodbury identity for invertible tensors over any
associative unital ring `R`, allowing independent mode-dimension families `I : Fin M → ℕ` for the
ambient tensor `A : EinsteinTensor I I R` and `L : Fin K → ℕ` for the core update tensor
`B : EinsteinTensor L L R`. Following the paper's two-sided algebraic verification, we establish
both right and left cancellation against the candidate Woodbury inverse, deduce invertibility of
`A + U ⋆_K B ⋆_K V`, prove the dual capacitance invertibility equivalence
`IsInvertibleTensor (A + U ⋆ B ⋆ V) ↔ IsInvertibleTensor (B⁻¹ + V ⋆ A⁻¹ ⋆ U)`, specialize to
complex scalars `ℂ` and to one-mode matrices, and construct a non-degenerate complex order-4
witness.

In Section 5.1 (preparation), building on the two-factor Frobenius norm submultiplicativity and
triangle inequality established in `Preliminaries.lean`, we develop multi-factor Frobenius norm
bounds (3-, 4-, 5-, and 6-fold Einstein products and finite sums) and formalize the solvability
criterion, parameterized general solution, minimum-norm Pythagorean optimality, and invertible
reduction for multilinear systems `A ⋆_M X = D`, together with a rank-deficient complex order-4
witness admitting multiple solutions.

## Main declarations

- `einsteinProd_woodbury_right`, `einsteinProd_woodbury_left`,
  `isTensorInverse_add_einsteinProd_woodbury`, `isInvertibleTensor_add_einsteinProd`: two-sided
  algebraic verification of the Woodbury inverse over any `Ring R`.
- `tensorInv_add_einsteinProd_woodbury`, `tensorInv_add_einsteinProd_woodbury_complex`:
  Sherman–Morrison–Woodbury formula for invertible tensors over any `Ring R` and over `ℂ`.
- `isInvertibleTensor_add_einsteinProd_iff`, `tensorInv_capacitance_eq`,
  `tensorInv_add_einsteinProd_woodbury_identity`: dual capacitance invertibility equivalence,
  dual capacitance inverse formula, and identity-core Sherman–Morrison specialization.
- `exists_invertible_woodbury_order_four_complex_witness`: non-degenerate complex order-4 witness
  verifying the invertible tensor Sherman–Morrison–Woodbury identity.
- `frobeniusNorm_sum_le`, `frobeniusNorm_einsteinProd3_le`, `frobeniusNorm_einsteinProd4_le`,
  `frobeniusNorm_einsteinProd5_le`, `frobeniusNorm_einsteinProd6_le`: finite-sum triangle
  inequality and multi-factor Frobenius norm submultiplicativity bounds over `RCLike` scalars.
- `exists_einsteinProd_eq_iff`, `multilinearGenSol`, `einsteinProd_mpInv_add_sub_einsteinProd`,
  `einsteinProd_eq_iff_exists_param`: solvability criterion and parameterized general solution of
  `A ⋆_M X = D` via the Moore–Penrose tensor inverse `mpInv`.
- `frobeniusNorm_sq_mpInv_einsteinProd_add_sub`, `frobeniusNorm_mpInv_einsteinProd_le`,
  `eq_mpInv_einsteinProd_of_frobeniusNorm_le`: Pythagorean identity and unique minimum-Frobenius-
  norm characterization of `A† ⋆_P D`.
- `multilinearGenSol_of_isInvertibleTensor`, `einsteinProd_eq_iff_of_isInvertibleTensor`:
  reduction of the multilinear system solution to `A⁻¹ ⋆_P D` when `A` is invertible.
- `exists_multilinear_system_order_four_complex_witness`: rank-deficient complex order-4 witness
  for `A ⋆_M X = D` with distinct solutions and strict minimum-norm separation.

## Source correspondence

Corresponds to `TensorSheMorWoodbury_v1.tex`:
- Section 3 (`\label{sec:Identity for Invertible Tensors}`), Theorem 3.1
  (`\label{thm:InvertibleWoodbury}`,
  `\label{eq: Sherman Morrison Woodbury identity for invertible tensors}`):
  `einsteinProd_woodbury_right`, `einsteinProd_woodbury_left`,
  `isInvertibleTensor_add_einsteinProd`, `tensorInv_add_einsteinProd_woodbury`,
  `tensorInv_add_einsteinProd_woodbury_complex`, `isInvertibleTensor_add_einsteinProd_iff`
  (generalized to independent mode-dimension families `I : Fin M → ℕ` and `L : Fin K → ℕ` over any
  ring `R`, matching both the general low-rank update setting and Examples 1–2).
- Section 5.1 (`\label{sec:Sensitivity Analysis}`), Lemma 5.1
  (`\label{Submultiplicative of Frobenius Norm}`): `frobeniusNorm_einsteinProd_le` (in
  `Preliminaries.lean`), with multi-factor extensions `frobeniusNorm_einsteinProd3_le`,
  `frobeniusNorm_einsteinProd4_le`, `frobeniusNorm_einsteinProd5_le`, and
  `frobeniusNorm_einsteinProd6_le`.
- Section 5.1, Lemma 5.2 (`\label{Triangle Inequality of Frobenius Norm}`): `frobeniusNorm_add_le`
  and `frobeniusNorm_sub_le` (in `Preliminaries.lean`), with finite-sum extension
  `frobeniusNorm_sum_le`.
- Section 5.1, Theorem 5.3 (`\label{Theorem: AX equal D Moore}`,
  `\label{eq: Theorem AX equal D Moore}`, `\label{eq: Theorem AX equal D Standard sol Moore}`,
  `\label{eq: Theorem AX equal D Standard sol}`): `exists_einsteinProd_eq_iff`,
  `exists_einsteinProd_eq_iff_complex`, `multilinearGenSol`,
  `einsteinProd_mpInv_add_sub_einsteinProd`, `einsteinProd_eq_iff_exists_param`,
  `einsteinProd_eq_iff_exists_param_complex`, `frobeniusNorm_mpInv_einsteinProd_le`,
  `eq_mpInv_einsteinProd_of_frobeniusNorm_le`, `multilinearGenSol_of_isInvertibleTensor`,
  `multilinearGenSol_of_isInvertibleTensor_complex`, `einsteinProd_eq_iff_of_isInvertibleTensor`,
  `einsteinProd_eq_iff_of_isInvertibleTensor_complex`.
-/

public section

namespace Papers.arxiv_2007_01816

open scoped Matrix

/-! ### 1. Sherman–Morrison–Woodbury identity for invertible tensors -/

section InvertibleWoodbury

variable {M K : ℕ} {I : Fin M → ℕ} {L : Fin K → ℕ} {R : Type*} [Ring R]

/-- Right capacitance factorization `U + U ⋆ B ⋆ V ⋆ A⁻¹ ⋆ U = U ⋆ B ⋆ (B⁻¹ + V ⋆ A⁻¹ ⋆ U)` for an
invertible core tensor `B`. -/
theorem einsteinProd_self_tensorInv_capacitance_right
    (A : EinsteinTensor I I R) {B : EinsteinTensor L L R}
    (U : EinsteinTensor I L R) (V : EinsteinTensor L I R) (hB : IsInvertibleTensor B) :
    U + einsteinProd U (einsteinProd B (einsteinProd V (einsteinProd (tensorInv A) U))) =
      einsteinProd U
        (einsteinProd B (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) := by
  rw [einsteinProd_add, hB.einsteinProd_tensorInv, einsteinProd_add, einsteinProd_identityTensor]

/-- Left capacitance factorization `V + (V ⋆ A⁻¹ ⋆ U) ⋆ B ⋆ V = (B⁻¹ + V ⋆ A⁻¹ ⋆ U) ⋆ B ⋆ V` for
an invertible core tensor `B`. -/
theorem einsteinProd_capacitance_self_tensorInv_left
    (A : EinsteinTensor I I R) {B : EinsteinTensor L L R}
    (U : EinsteinTensor I L R) (V : EinsteinTensor L I R) (hB : IsInvertibleTensor B) :
    V + einsteinProd (einsteinProd V (einsteinProd (tensorInv A) U)) (einsteinProd B V) =
      einsteinProd (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))
        (einsteinProd B V) := by
  rw [add_einsteinProd, ← einsteinProd_assoc (tensorInv B) B V, hB.tensorInv_einsteinProd,
    identityTensor_einsteinProd]

/-- Right-multiplication verification for the Sherman–Morrison–Woodbury tensor identity: if `A`,
`B`, and the capacitance tensor `B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` are invertible, then multiplying
`A + U ⋆_K B ⋆_K V` on the right by the Woodbury candidate yields `identityTensor I R`. -/
theorem einsteinProd_woodbury_right
    {A : EinsteinTensor I I R} {B : EinsteinTensor L L R}
    {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hCap : IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) :
    einsteinProd (A + einsteinProd U (einsteinProd B V))
      (tensorInv A -
        einsteinProd (tensorInv A)
          (einsteinProd U
            (einsteinProd
              (tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)))
              (einsteinProd V (tensorInv A))))) =
      identityTensor I R := by
  set C := tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)
  set M_right := einsteinProd (tensorInv C) (einsteinProd V (tensorInv A))
  have hAW : einsteinProd A (tensorInv A - einsteinProd (tensorInv A) (einsteinProd U M_right)) =
      identityTensor I R - einsteinProd U M_right := by
    rw [einsteinProd_sub, ← einsteinProd_assoc A (tensorInv A), hA.einsteinProd_tensorInv,
      identityTensor_einsteinProd]
  have hUBVW : einsteinProd (einsteinProd U (einsteinProd B V))
      (tensorInv A - einsteinProd (tensorInv A) (einsteinProd U M_right)) =
      einsteinProd U (einsteinProd B (einsteinProd V (tensorInv A))) -
        einsteinProd (einsteinProd U
          (einsteinProd B (einsteinProd V (einsteinProd (tensorInv A) U)))) M_right := by
    rw [einsteinProd_sub]
    simp only [einsteinProd_assoc]
  have hCancel : einsteinProd U M_right +
      einsteinProd (einsteinProd U
        (einsteinProd B (einsteinProd V (einsteinProd (tensorInv A) U)))) M_right =
      einsteinProd U (einsteinProd B (einsteinProd V (tensorInv A))) := by
    rw [← add_einsteinProd, einsteinProd_self_tensorInv_capacitance_right A U V hB]
    calc einsteinProd (einsteinProd U (einsteinProd B C)) M_right
        = einsteinProd U (einsteinProd B
            (einsteinProd (einsteinProd C (tensorInv C)) (einsteinProd V (tensorInv A)))) := by
          simp only [M_right, einsteinProd_assoc]
      _ = einsteinProd U (einsteinProd B (einsteinProd V (tensorInv A))) := by
          rw [hCap.einsteinProd_tensorInv, identityTensor_einsteinProd]
  rw [add_einsteinProd, hAW, hUBVW, sub_add_sub_comm, hCancel, add_sub_cancel_right]

/-- Left-multiplication verification for the Sherman–Morrison–Woodbury tensor identity: if `A`,
`B`, and the capacitance tensor `B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` are invertible, then multiplying
`A + U ⋆_K B ⋆_K V` on the left by the Woodbury candidate yields `identityTensor I R`. -/
theorem einsteinProd_woodbury_left
    {A : EinsteinTensor I I R} {B : EinsteinTensor L L R}
    {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hCap : IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) :
    einsteinProd
      (tensorInv A -
        einsteinProd (tensorInv A)
          (einsteinProd U
            (einsteinProd
              (tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)))
              (einsteinProd V (tensorInv A)))))
      (A + einsteinProd U (einsteinProd B V)) =
      identityTensor I R := by
  set C := tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)
  set M_left := einsteinProd (tensorInv A) (einsteinProd U (tensorInv C))
  have hW_eq : tensorInv A -
      einsteinProd (tensorInv A)
        (einsteinProd U (einsteinProd (tensorInv C) (einsteinProd V (tensorInv A)))) =
      tensorInv A - einsteinProd M_left (einsteinProd V (tensorInv A)) := by
    simp only [M_left, einsteinProd_assoc]
  have hWA : einsteinProd (tensorInv A - einsteinProd M_left (einsteinProd V (tensorInv A))) A =
      identityTensor I R - einsteinProd M_left V := by
    rw [sub_einsteinProd, hA.tensorInv_einsteinProd, einsteinProd_assoc M_left,
      einsteinProd_assoc V (tensorInv A) A, hA.tensorInv_einsteinProd, einsteinProd_identityTensor]
  have hWUBV : einsteinProd (tensorInv A - einsteinProd M_left (einsteinProd V (tensorInv A)))
      (einsteinProd U (einsteinProd B V)) =
      einsteinProd (tensorInv A) (einsteinProd U (einsteinProd B V)) -
        einsteinProd M_left
          (einsteinProd (einsteinProd V (einsteinProd (tensorInv A) U)) (einsteinProd B V)) := by
    rw [sub_einsteinProd]
    simp only [einsteinProd_assoc]
  have hCancel : einsteinProd M_left V +
      einsteinProd M_left
        (einsteinProd (einsteinProd V (einsteinProd (tensorInv A) U)) (einsteinProd B V)) =
      einsteinProd (tensorInv A) (einsteinProd U (einsteinProd B V)) := by
    rw [← einsteinProd_add, einsteinProd_capacitance_self_tensorInv_left A U V hB]
    calc einsteinProd M_left (einsteinProd C (einsteinProd B V))
        = einsteinProd (tensorInv A)
            (einsteinProd U (einsteinProd (einsteinProd (tensorInv C) C) (einsteinProd B V))) := by
          simp only [M_left, einsteinProd_assoc]
      _ = einsteinProd (tensorInv A) (einsteinProd U (einsteinProd B V)) := by
          rw [hCap.tensorInv_einsteinProd, identityTensor_einsteinProd]
  rw [hW_eq, einsteinProd_add, hWA, hWUBV, sub_add_sub_comm, hCancel, add_sub_cancel_right]

/-- The Woodbury tensor expression is a two-sided Einstein inverse of `A + U ⋆_K B ⋆_K V` whenever
`A`, `B`, and `B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` are invertible. -/
theorem isTensorInverse_add_einsteinProd_woodbury
    {A : EinsteinTensor I I R} {B : EinsteinTensor L L R}
    {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hCap : IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) :
    IsTensorInverse (A + einsteinProd U (einsteinProd B V))
      (tensorInv A -
        einsteinProd (tensorInv A)
          (einsteinProd U
            (einsteinProd
              (tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)))
              (einsteinProd V (tensorInv A))))) :=
  isTensorInverse_iff.mpr
    ⟨einsteinProd_woodbury_right hA hB hCap, einsteinProd_woodbury_left hA hB hCap⟩

/-- If `A`, `B`, and the capacitance tensor `B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` are invertible, then the
updated tensor `A + U ⋆_K B ⋆_K V` is invertible. -/
theorem isInvertibleTensor_add_einsteinProd
    {A : EinsteinTensor I I R} {B : EinsteinTensor L L R}
    {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hCap : IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) :
    IsInvertibleTensor (A + einsteinProd U (einsteinProd B V)) :=
  (isInvertibleTensor_def _).mpr ⟨_, isTensorInverse_add_einsteinProd_woodbury hA hB hCap⟩

/-- Sherman–Morrison–Woodbury identity for invertible tensors over any associative ring `R`: if
`A : EinsteinTensor I I R`, `B : EinsteinTensor L L R`, and the capacitance tensor
`B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` are invertible, then
`(A + U ⋆_K B ⋆_K V)⁻¹ = A⁻¹ - A⁻¹ ⋆_M U ⋆_K (B⁻¹ + V ⋆_M A⁻¹ ⋆_M U)⁻¹ ⋆_K V ⋆_M A⁻¹`. -/
theorem tensorInv_add_einsteinProd_woodbury
    {A : EinsteinTensor I I R} {B : EinsteinTensor L L R}
    {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hCap : IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) :
    tensorInv (A + einsteinProd U (einsteinProd B V)) =
      tensorInv A -
        einsteinProd (tensorInv A)
          (einsteinProd U
            (einsteinProd
              (tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)))
              (einsteinProd V (tensorInv A)))) :=
  (isTensorInverse_add_einsteinProd_woodbury hA hB hCap).eq_tensorInv.symm

/-- Complex-scalar Sherman–Morrison–Woodbury identity for invertible tensors: for invertible
complex tensors `A : EinsteinTensor I I ℂ` and `B : EinsteinTensor L L ℂ` and arbitrary complex
tensors `U : EinsteinTensor I L ℂ` and `V : EinsteinTensor L I ℂ`, if
`B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` is invertible, then
`(A + U ⋆_K B ⋆_K V)⁻¹ = A⁻¹ - A⁻¹ ⋆_M U ⋆_K (B⁻¹ + V ⋆_M A⁻¹ ⋆_M U)⁻¹ ⋆_K V ⋆_M A⁻¹`. -/
theorem tensorInv_add_einsteinProd_woodbury_complex
    {A : EinsteinTensor I I ℂ} {B : EinsteinTensor L L ℂ}
    {U : EinsteinTensor I L ℂ} {V : EinsteinTensor L I ℂ}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hCap : IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) :
    tensorInv (A + einsteinProd U (einsteinProd B V)) =
      tensorInv A -
        einsteinProd (tensorInv A)
          (einsteinProd U
            (einsteinProd
              (tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)))
              (einsteinProd V (tensorInv A)))) :=
  tensorInv_add_einsteinProd_woodbury hA hB hCap

/-- Dual capacitance invertibility equivalence: when `A` and `B` are invertible tensors over any
ring `R`, the updated tensor `A + U ⋆_K B ⋆_K V` is invertible if and only if the capacitance
tensor `B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` is invertible. -/
theorem isInvertibleTensor_add_einsteinProd_iff
    {A : EinsteinTensor I I R} {B : EinsteinTensor L L R}
    {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B) :
    IsInvertibleTensor (A + einsteinProd U (einsteinProd B V)) ↔
      IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)) := by
  refine ⟨fun hUpd ↦ ?_, isInvertibleTensor_add_einsteinProd hA hB⟩
  have hCapDual : IsInvertibleTensor
      (tensorInv (tensorInv A) +
        einsteinProd U (einsteinProd (tensorInv (tensorInv B)) V)) := by
    rwa [hA.tensorInv_tensorInv, hB.tensorInv_tensorInv]
  exact isInvertibleTensor_add_einsteinProd hB.tensorInv hA.tensorInv hCapDual

/-- Dual Woodbury formula expressing the inverse of the capacitance tensor
`B⁻¹ + V ⋆_M A⁻¹ ⋆_M U` in terms of `(A + U ⋆_K B ⋆_K V)⁻¹`. -/
theorem tensorInv_capacitance_eq
    {A : EinsteinTensor I I R} {B : EinsteinTensor L L R}
    {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hUpd : IsInvertibleTensor (A + einsteinProd U (einsteinProd B V))) :
    tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)) =
      B - einsteinProd B
        (einsteinProd V
          (einsteinProd (tensorInv (A + einsteinProd U (einsteinProd B V)))
            (einsteinProd U B))) := by
  have hCapDual : IsInvertibleTensor
      (tensorInv (tensorInv A) +
        einsteinProd U (einsteinProd (tensorInv (tensorInv B)) V)) := by
    rwa [hA.tensorInv_tensorInv, hB.tensorInv_tensorInv]
  have h := tensorInv_add_einsteinProd_woodbury (U := V) (V := U)
    hB.tensorInv hA.tensorInv hCapDual
  simpa only [hA.tensorInv_tensorInv, hB.tensorInv_tensorInv] using h

/-- Identity-core Sherman–Morrison invertibility equivalence: for invertible `A`, `A + U ⋆_K V` is
invertible if and only if `ℐ + V ⋆_M A⁻¹ ⋆_M U` is invertible. -/
theorem isInvertibleTensor_add_einsteinProd_identity_iff
    {A : EinsteinTensor I I R} (U : EinsteinTensor I L R) (V : EinsteinTensor L I R)
    (hA : IsInvertibleTensor A) :
    IsInvertibleTensor (A + einsteinProd U V) ↔
      IsInvertibleTensor
        (identityTensor L R + einsteinProd V (einsteinProd (tensorInv A) U)) := by
  have h := isInvertibleTensor_add_einsteinProd_iff (U := U) (V := V) hA
    (isInvertibleTensor_identityTensor L R)
  simpa only [identityTensor_einsteinProd, tensorInv_identityTensor] using h

/-- Identity-core Sherman–Morrison formula for invertible tensors: when `A` and
`ℐ + V ⋆_M A⁻¹ ⋆_M U` are invertible,
`(A + U ⋆_K V)⁻¹ = A⁻¹ - A⁻¹ ⋆_M U ⋆_K (ℐ + V ⋆_M A⁻¹ ⋆_M U)⁻¹ ⋆_K V ⋆_M A⁻¹`. -/
theorem tensorInv_add_einsteinProd_woodbury_identity
    {A : EinsteinTensor I I R} {U : EinsteinTensor I L R} {V : EinsteinTensor L I R}
    (hA : IsInvertibleTensor A)
    (hCap : IsInvertibleTensor
      (identityTensor L R + einsteinProd V (einsteinProd (tensorInv A) U))) :
    tensorInv (A + einsteinProd U V) =
      tensorInv A -
        einsteinProd (tensorInv A)
          (einsteinProd U
            (einsteinProd
              (tensorInv (identityTensor L R + einsteinProd V (einsteinProd (tensorInv A) U)))
              (einsteinProd V (tensorInv A)))) := by
  have hCap' : IsInvertibleTensor
      (tensorInv (identityTensor L R) + einsteinProd V (einsteinProd (tensorInv A) U)) := by
    rwa [tensorInv_identityTensor]
  have h := tensorInv_add_einsteinProd_woodbury hA
    (isInvertibleTensor_identityTensor L R) hCap'
  simpa only [identityTensor_einsteinProd, tensorInv_identityTensor] using h

/-- Unipotent tensor inversion: if `N : EinsteinTensor I I R` satisfies `N ⋆_M N = 0`, then
`identityTensor I R - N` is the two-sided Einstein inverse of `identityTensor I R + N`. -/
theorem isTensorInverse_identityTensor_add_of_sq_eq_zero
    {N : EinsteinTensor I I R} (hN : einsteinProd N N = 0) :
    IsTensorInverse (identityTensor I R + N) (identityTensor I R - N) := by
  refine isTensorInverse_iff.mpr ⟨?_, ?_⟩
  · rw [add_einsteinProd, identityTensor_einsteinProd, einsteinProd_sub,
      einsteinProd_identityTensor, hN, sub_zero, sub_add_cancel]
  · rw [sub_einsteinProd, identityTensor_einsteinProd, einsteinProd_add,
      einsteinProd_identityTensor, hN, add_zero, add_sub_cancel_right]

/-- If `N ⋆_M N = 0`, then `identityTensor I R + N` is invertible and its tensor inverse is
`identityTensor I R - N`. -/
theorem tensorInv_identityTensor_add_of_sq_eq_zero
    {N : EinsteinTensor I I R} (hN : einsteinProd N N = 0) :
    tensorInv (identityTensor I R + N) = identityTensor I R - N :=
  (isTensorInverse_identityTensor_add_of_sq_eq_zero hN).eq_tensorInv.symm

/-- When `M = K = 1`, the tensor Sherman–Morrison–Woodbury formula maps under `matrixOneModeEquiv`
to the matrix Sherman–Morrison–Woodbury identity over any field `𝔽`. -/
theorem matrixOneModeEquiv_tensorInv_add_einsteinProd_woodbury
    {n k : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A : EinsteinTensor (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ n) 𝔽}
    {B : EinsteinTensor (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ k) 𝔽}
    {U : EinsteinTensor (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ k) 𝔽}
    {V : EinsteinTensor (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ n) 𝔽}
    (hA : IsInvertibleTensor A) (hB : IsInvertibleTensor B)
    (hCap : IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) :
    matrixOneModeEquiv 𝔽 (tensorInv (A + einsteinProd U (einsteinProd B V))) =
      matrixOneModeEquiv 𝔽 (tensorInv A) -
        matrixOneModeEquiv 𝔽 (tensorInv A) * matrixOneModeEquiv 𝔽 U *
          matrixOneModeEquiv 𝔽
            (tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U))) *
          matrixOneModeEquiv 𝔽 V * matrixOneModeEquiv 𝔽 (tensorInv A) := by
  rw [tensorInv_add_einsteinProd_woodbury hA hB hCap, map_sub]
  simp only [matrixOneModeEquiv_einsteinProd, Matrix.mul_assoc]

end InvertibleWoodbury

/-! ### 2. Concrete order-4 complex witness for the invertible tensor Woodbury identity -/

section InvertibleWoodburyWitness

private lemma ext_fin22 {i j : (m : Fin 2) → Fin (![2, 2] m)}
    (h0 : (i 0 : ℕ) = (j 0 : ℕ)) (h1 : (i 1 : ℕ) = (j 1 : ℕ)) : i = j := by
  funext m
  apply Fin.ext
  fin_cases m
  · exact h0
  · exact h1

private lemma ext_fin21 {a b : (k : Fin 2) → Fin (![2, 1] k)}
    (h0 : (a 0 : ℕ) = (b 0 : ℕ)) : a = b := by
  have ha1 : (a 1 : ℕ) < 1 := by simpa using (a 1).isLt
  have hb1 : (b 1 : ℕ) < 1 := by simpa using (b 1).isLt
  funext k
  apply Fin.ext
  fin_cases k
  · exact h0
  · change (a 1 : ℕ) = (b 1 : ℕ)
    omega

private def woodburyNilpotentA : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  ⟨fun i j ↦
    if (i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 1 ∧ (j 0 : ℕ) = 1 ∧ (j 1 : ℕ) = 0 then Complex.I else 0⟩

private lemma woodburyNilpotentA_entry (i j : (m : Fin 2) → Fin (![2, 2] m)) :
    woodburyNilpotentA.entry i j =
      if (i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 1 ∧ (j 0 : ℕ) = 1 ∧ (j 1 : ℕ) = 0 then Complex.I else 0 :=
  rfl

private def woodburyWitnessA : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  identityTensor ![2, 2] ℂ + woodburyNilpotentA

private lemma woodburyWitnessA_entry (i j : (m : Fin 2) → Fin (![2, 2] m)) :
    woodburyWitnessA.entry i j =
      (identityTensor ![2, 2] ℂ).entry i j + woodburyNilpotentA.entry i j :=
  rfl

private def woodburyNilpotentB : EinsteinTensor ![2, 1] ![2, 1] ℂ :=
  ⟨fun l₁ l₂ ↦ if (l₁ 0 : ℕ) = 0 ∧ (l₂ 0 : ℕ) = 1 then Complex.I else 0⟩

private lemma woodburyNilpotentB_entry (l₁ l₂ : (k : Fin 2) → Fin (![2, 1] k)) :
    woodburyNilpotentB.entry l₁ l₂ =
      if (l₁ 0 : ℕ) = 0 ∧ (l₂ 0 : ℕ) = 1 then Complex.I else 0 :=
  rfl

private def woodburyWitnessB : EinsteinTensor ![2, 1] ![2, 1] ℂ :=
  identityTensor ![2, 1] ℂ + woodburyNilpotentB

private lemma woodburyWitnessB_entry (l₁ l₂ : (k : Fin 2) → Fin (![2, 1] k)) :
    woodburyWitnessB.entry l₁ l₂ =
      (identityTensor ![2, 1] ℂ).entry l₁ l₂ + woodburyNilpotentB.entry l₁ l₂ :=
  rfl

private def woodburyWitnessU : EinsteinTensor ![2, 2] ![2, 1] ℂ :=
  ⟨fun i l ↦
    if ((i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 0 ∧ (l 0 : ℕ) = 1) ∨
        ((i 0 : ℕ) = 1 ∧ (i 1 : ℕ) = 1 ∧ (l 0 : ℕ) = 0)
      then 1 + Complex.I else 0⟩

private lemma woodburyWitnessU_entry
    (i : (m : Fin 2) → Fin (![2, 2] m)) (l : (k : Fin 2) → Fin (![2, 1] k)) :
    woodburyWitnessU.entry i l =
      if ((i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 0 ∧ (l 0 : ℕ) = 1) ∨
          ((i 0 : ℕ) = 1 ∧ (i 1 : ℕ) = 1 ∧ (l 0 : ℕ) = 0)
        then 1 + Complex.I else 0 :=
  rfl

private def woodburyWitnessV : EinsteinTensor ![2, 1] ![2, 2] ℂ :=
  ⟨fun l j ↦ if (l 0 : ℕ) = 0 ∧ (j 0 : ℕ) = 0 ∧ (j 1 : ℕ) = 0 then 2 - Complex.I else 0⟩

private lemma woodburyWitnessV_entry
    (l : (k : Fin 2) → Fin (![2, 1] k)) (j : (m : Fin 2) → Fin (![2, 2] m)) :
    woodburyWitnessV.entry l j =
      if (l 0 : ℕ) = 0 ∧ (j 0 : ℕ) = 0 ∧ (j 1 : ℕ) = 0 then 2 - Complex.I else 0 :=
  rfl

private lemma woodburyNilpotentA_sq :
    einsteinProd woodburyNilpotentA woodburyNilpotentA = 0 := by
  ext i k
  rw [einsteinProd_entry, zero_entry]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [woodburyNilpotentA_entry, woodburyNilpotentA_entry]
  by_cases hj : (j 0 : ℕ) = 0 <;> simp [hj]

private lemma woodburyNilpotentB_sq :
    einsteinProd woodburyNilpotentB woodburyNilpotentB = 0 := by
  ext l₁ l₃
  rw [einsteinProd_entry, zero_entry]
  refine Finset.sum_eq_zero fun l₂ _ ↦ ?_
  rw [woodburyNilpotentB_entry, woodburyNilpotentB_entry]
  by_cases hl : (l₂ 0 : ℕ) = 0 <;> simp [hl]

private lemma woodburyNilpotentA_mul_U :
    einsteinProd woodburyNilpotentA woodburyWitnessU = 0 := by
  ext i l
  rw [einsteinProd_entry, zero_entry]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [woodburyNilpotentA_entry, woodburyWitnessU_entry]
  by_cases hj : (j 0 : ℕ) = 1 ∧ (j 1 : ℕ) = 0
  · obtain ⟨hj0, hj1⟩ := hj
    simp [hj0, hj1]
  · have hnot : ¬((i 0 : ℕ) = 0 ∧ (i 1 : ℕ) = 1 ∧ (j 0 : ℕ) = 1 ∧ (j 1 : ℕ) = 0) :=
      fun h ↦ hj h.2.2
    simp [hnot]

private lemma woodburyWitnessV_mul_U_entry (a b : (k : Fin 2) → Fin (![2, 1] k)) :
    (einsteinProd woodburyWitnessV woodburyWitnessU).entry a b =
      if (a 0 : ℕ) = 0 ∧ (b 0 : ℕ) = 1 then (2 - Complex.I) * (1 + Complex.I) else 0 := by
  let idx00 : (m : Fin 2) → Fin (![2, 2] m) := fun m ↦ ⟨0, by fin_cases m <;> simp⟩
  rw [einsteinProd_entry, Finset.sum_eq_single idx00]
  · rw [woodburyWitnessV_entry, woodburyWitnessU_entry]
    by_cases ha : (a 0 : ℕ) = 0 <;> by_cases hb : (b 0 : ℕ) = 1 <;> simp [idx00, ha, hb]
  · intro j _ hj
    have hj_not : ¬((j 0 : ℕ) = 0 ∧ (j 1 : ℕ) = 0) :=
      fun ⟨hj0, hj1⟩ ↦ hj (ext_fin22 hj0 hj1)
    rw [woodburyWitnessV_entry]
    by_cases ha : (a 0 : ℕ) = 0 <;> simp [ha, hj_not]
  · intro hmem
    exact absurd (Finset.mem_univ idx00) hmem

private lemma woodburyWitness_cap_inv :
    IsInvertibleTensor
      (tensorInv woodburyWitnessB +
        einsteinProd woodburyWitnessV
          (einsteinProd (tensorInv woodburyWitnessA) woodburyWitnessU)) := by
  have hAinv_eq : tensorInv woodburyWitnessA = identityTensor ![2, 2] ℂ - woodburyNilpotentA :=
    tensorInv_identityTensor_add_of_sq_eq_zero woodburyNilpotentA_sq
  have hBinv_eq : tensorInv woodburyWitnessB = identityTensor ![2, 1] ℂ - woodburyNilpotentB :=
    tensorInv_identityTensor_add_of_sq_eq_zero woodburyNilpotentB_sq
  have hAinvU : einsteinProd (tensorInv woodburyWitnessA) woodburyWitnessU = woodburyWitnessU := by
    rw [hAinv_eq, sub_einsteinProd, identityTensor_einsteinProd, woodburyNilpotentA_mul_U,
      sub_zero]
  let capNilp : EinsteinTensor ![2, 1] ![2, 1] ℂ :=
    einsteinProd woodburyWitnessV woodburyWitnessU - woodburyNilpotentB
  have hCap_eq :
      tensorInv woodburyWitnessB +
        einsteinProd woodburyWitnessV
          (einsteinProd (tensorInv woodburyWitnessA) woodburyWitnessU) =
        identityTensor ![2, 1] ℂ + capNilp := by
    rw [hBinv_eq, hAinvU]
    dsimp only [capNilp]
    abel
  have hCapNilp_sq : einsteinProd capNilp capNilp = 0 := by
    ext a c
    rw [einsteinProd_entry, zero_entry]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [sub_entry, sub_entry, woodburyWitnessV_mul_U_entry a b, woodburyWitnessV_mul_U_entry b c,
      woodburyNilpotentB_entry, woodburyNilpotentB_entry]
    by_cases hb : (b 0 : ℕ) = 0 <;> simp [hb]
  rw [hCap_eq]
  exact (isInvertibleTensor_def _).mpr
    ⟨_, isTensorInverse_identityTensor_add_of_sq_eq_zero hCapNilp_sq⟩

/-- Non-degenerate higher-order complex witness for the invertible Sherman–Morrison–Woodbury
identity: there exist explicit order-4 complex tensors `A : EinsteinTensor ![2, 2] ![2, 2] ℂ`,
`B : EinsteinTensor ![2, 1] ![2, 1] ℂ`, `U : EinsteinTensor ![2, 2] ![2, 1] ℂ`, and
`V : EinsteinTensor ![2, 1] ![2, 2] ℂ` with non-real complex entries, `U ≠ 0`, `V ≠ 0`,
`V ⋆ A⁻¹ ⋆ U ≠ 0`, and `A + U ⋆ B ⋆ V ≠ A`, such that `A`, `B`, `B⁻¹ + V ⋆ A⁻¹ ⋆ U`, and
`A + U ⋆ B ⋆ V` are all invertible and satisfy the Woodbury identity. -/
theorem exists_invertible_woodbury_order_four_complex_witness :
    ∃ (A : EinsteinTensor ![2, 2] ![2, 2] ℂ) (B : EinsteinTensor ![2, 1] ![2, 1] ℂ)
      (U : EinsteinTensor ![2, 2] ![2, 1] ℂ) (V : EinsteinTensor ![2, 1] ![2, 2] ℂ),
      U ≠ 0 ∧ V ≠ 0 ∧
      ¬IsHermitianTensor A ∧
      einsteinProd V (einsteinProd (tensorInv A) U) ≠ 0 ∧
      A + einsteinProd U (einsteinProd B V) ≠ A ∧
      IsInvertibleTensor A ∧
      IsInvertibleTensor B ∧
      IsInvertibleTensor (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)) ∧
      IsInvertibleTensor (A + einsteinProd U (einsteinProd B V)) ∧
      tensorInv (A + einsteinProd U (einsteinProd B V)) =
        tensorInv A -
          einsteinProd (tensorInv A)
            (einsteinProd U
              (einsteinProd
                (tensorInv (tensorInv B + einsteinProd V (einsteinProd (tensorInv A) U)))
                (einsteinProd V (tensorInv A)))) := by
  refine ⟨woodburyWitnessA, woodburyWitnessB, woodburyWitnessU, woodburyWitnessV, ?_⟩
  let idx00 : (m : Fin 2) → Fin (![2, 2] m) := fun m ↦ ⟨0, by fin_cases m <;> simp⟩
  let idx01 : (m : Fin 2) → Fin (![2, 2] m) :=
    fun m ↦ ⟨if (m : ℕ) = 0 then 0 else 1, by fin_cases m <;> simp⟩
  let idx10 : (m : Fin 2) → Fin (![2, 2] m) :=
    fun m ↦ ⟨if (m : ℕ) = 0 then 1 else 0, by fin_cases m <;> simp⟩
  let idx11 : (m : Fin 2) → Fin (![2, 2] m) := fun m ↦ ⟨1, by fin_cases m <;> simp⟩
  let l0 : (k : Fin 2) → Fin (![2, 1] k) := fun k ↦ ⟨0, by fin_cases k <;> simp⟩
  let l1 : (k : Fin 2) → Fin (![2, 1] k) :=
    fun k ↦ ⟨if (k : ℕ) = 0 then 1 else 0, by fin_cases k <;> simp⟩
  have h1pI_ne : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have h2mI_ne : (2 - Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have hU_ne : woodburyWitnessU ≠ 0 := fun h ↦ by
    have hent := congrArg (fun T ↦ T.entry idx00 l1) h
    simp only [woodburyWitnessU_entry, idx00, l1, zero_entry] at hent
    norm_num at hent; exact h1pI_ne hent
  have hV_ne : woodburyWitnessV ≠ 0 := fun h ↦ by
    have hent := congrArg (fun T ↦ T.entry l0 idx00) h
    simp only [woodburyWitnessV_entry, l0, idx00, zero_entry] at hent
    norm_num at hent; exact h2mI_ne hent
  have hNotHermA : ¬IsHermitianTensor woodburyWitnessA := by
    rw [isHermitianTensor_iff]
    intro h
    have hent := congrArg (fun T ↦ T.entry idx01 idx10) h
    have hne01_10 : idx01 ≠ idx10 := fun heq ↦ by
      have h0 := congrArg (fun v : Fin (![2, 2] 0) ↦ (v : ℕ)) (congrFun heq 0)
      simp [idx01, idx10] at h0
    rw [conjTranspose_entry, woodburyWitnessA_entry, woodburyWitnessA_entry,
      identityTensor_entry_of_ne (Ne.symm hne01_10), identityTensor_entry_of_ne hne01_10,
      woodburyNilpotentA_entry, woodburyNilpotentA_entry] at hent
    simp only [idx01, idx10] at hent
    norm_num at hent
    exact Complex.I_ne_zero hent.symm
  have hInvA : IsInvertibleTensor woodburyWitnessA :=
    (isInvertibleTensor_def _).mpr
      ⟨_, isTensorInverse_identityTensor_add_of_sq_eq_zero woodburyNilpotentA_sq⟩
  have hInvB : IsInvertibleTensor woodburyWitnessB :=
    (isInvertibleTensor_def _).mpr
      ⟨_, isTensorInverse_identityTensor_add_of_sq_eq_zero woodburyNilpotentB_sq⟩
  have hVAinvU_ne :
      einsteinProd woodburyWitnessV (einsteinProd (tensorInv woodburyWitnessA) woodburyWitnessU) ≠
        0 := by
    have hAinv_eq : tensorInv woodburyWitnessA = identityTensor ![2, 2] ℂ - woodburyNilpotentA :=
      tensorInv_identityTensor_add_of_sq_eq_zero woodburyNilpotentA_sq
    rw [hAinv_eq, sub_einsteinProd, identityTensor_einsteinProd, woodburyNilpotentA_mul_U,
      sub_zero]
    intro h
    have hent := congrArg (fun T ↦ T.entry l0 l1) h
    rw [woodburyWitnessV_mul_U_entry l0 l1, zero_entry] at hent
    simp only [l0, l1] at hent
    norm_num at hent
    exact hent.elim h2mI_ne h1pI_ne
  have hInvCap := woodburyWitness_cap_inv
  have hUBV_ne :
      woodburyWitnessA +
        einsteinProd woodburyWitnessU (einsteinProd woodburyWitnessB woodburyWitnessV) ≠
        woodburyWitnessA := by
    intro h
    have hent := congrArg (fun T ↦ T.entry idx11 idx00) (add_eq_left.mp h)
    rw [einsteinProd_entry, zero_entry, Finset.sum_eq_single l0] at hent
    · rw [einsteinProd_entry, Finset.sum_eq_single l0] at hent
      · rw [woodburyWitnessU_entry, woodburyWitnessB_entry, identityTensor_entry_self,
          woodburyNilpotentB_entry, woodburyWitnessV_entry] at hent
        simp only [idx11, idx00, l0] at hent
        norm_num at hent
        exact hent.elim h1pI_ne h2mI_ne
      · intro b _ hb
        rw [woodburyWitnessV_entry]
        simp [show (b 0 : ℕ) ≠ 0 from fun h0 ↦ hb (ext_fin21 h0)]
      · exact fun hmem ↦ absurd (Finset.mem_univ l0) hmem
    · intro a _ ha
      rw [woodburyWitnessU_entry]
      simp [idx11, show (a 0 : ℕ) ≠ 0 from fun h0 ↦ ha (ext_fin21 h0)]
    · exact fun hmem ↦ absurd (Finset.mem_univ l0) hmem
  exact ⟨hU_ne, hV_ne, hNotHermA, hVAinvU_ne, hUBV_ne, hInvA, hInvB, hInvCap,
    isInvertibleTensor_add_einsteinProd hInvA hInvB hInvCap,
    tensorInv_add_einsteinProd_woodbury_complex hInvA hInvB hInvCap⟩

end InvertibleWoodburyWitness

/-! ### 3. Multi-factor Frobenius norm calculus and multilinear systems `A ⋆_M X = D` -/

section MultilinearSystems

section FrobeniusCalculus

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Finite-sum triangle inequality `frobeniusNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, frobeniusNorm (f a)`
for the tensor Frobenius norm over `RCLike` scalars. -/
theorem frobeniusNorm_sum_le {α : Type*} {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}
    (s : Finset α) (f : α → EinsteinTensor I J 𝕜) :
    frobeniusNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, frobeniusNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [frobeniusNorm_add_le (f a) (∑ x ∈ s, f x)]

/-- Three-factor Frobenius norm submultiplicativity
`frobeniusNorm (A ⋆ B ⋆ C) ≤ frobeniusNorm A * frobeniusNorm B * frobeniusNorm C`. -/
theorem frobeniusNorm_einsteinProd3_le
    {N₁ N₂ N₃ N₄ : ℕ} {I₁ : Fin N₁ → ℕ} {I₂ : Fin N₂ → ℕ}
    {I₃ : Fin N₃ → ℕ} {I₄ : Fin N₄ → ℕ}
    (A : EinsteinTensor I₁ I₂ 𝕜) (B : EinsteinTensor I₂ I₃ 𝕜) (C : EinsteinTensor I₃ I₄ 𝕜) :
    frobeniusNorm (einsteinProd A (einsteinProd B C)) ≤
      frobeniusNorm A * frobeniusNorm B * frobeniusNorm C :=
  calc frobeniusNorm (einsteinProd A (einsteinProd B C))
      ≤ frobeniusNorm A * frobeniusNorm (einsteinProd B C) :=
        frobeniusNorm_einsteinProd_le A _
    _ ≤ frobeniusNorm A * (frobeniusNorm B * frobeniusNorm C) :=
        mul_le_mul_of_nonneg_left (frobeniusNorm_einsteinProd_le B C) (frobeniusNorm_nonneg A)
    _ = frobeniusNorm A * frobeniusNorm B * frobeniusNorm C := (mul_assoc _ _ _).symm

/-- Four-factor Frobenius norm submultiplicativity
`frobeniusNorm (A ⋆ B ⋆ C ⋆ D) ≤ frobeniusNorm A * frobeniusNorm B * frobeniusNorm C *
frobeniusNorm D`. -/
theorem frobeniusNorm_einsteinProd4_le
    {N₁ N₂ N₃ N₄ N₅ : ℕ} {I₁ : Fin N₁ → ℕ} {I₂ : Fin N₂ → ℕ}
    {I₃ : Fin N₃ → ℕ} {I₄ : Fin N₄ → ℕ} {I₅ : Fin N₅ → ℕ}
    (A : EinsteinTensor I₁ I₂ 𝕜) (B : EinsteinTensor I₂ I₃ 𝕜)
    (C : EinsteinTensor I₃ I₄ 𝕜) (D : EinsteinTensor I₄ I₅ 𝕜) :
    frobeniusNorm (einsteinProd A (einsteinProd B (einsteinProd C D))) ≤
      frobeniusNorm A * frobeniusNorm B * frobeniusNorm C * frobeniusNorm D :=
  calc frobeniusNorm (einsteinProd A (einsteinProd B (einsteinProd C D)))
      ≤ frobeniusNorm A * frobeniusNorm (einsteinProd B (einsteinProd C D)) :=
        frobeniusNorm_einsteinProd_le A _
    _ ≤ frobeniusNorm A * (frobeniusNorm B * frobeniusNorm C * frobeniusNorm D) :=
        mul_le_mul_of_nonneg_left (frobeniusNorm_einsteinProd3_le B C D) (frobeniusNorm_nonneg A)
    _ = frobeniusNorm A * frobeniusNorm B * frobeniusNorm C * frobeniusNorm D := by ring

/-- Five-factor Frobenius norm submultiplicativity
`frobeniusNorm (A ⋆ B ⋆ C ⋆ D ⋆ E) ≤ frobeniusNorm A * frobeniusNorm B * frobeniusNorm C *
frobeniusNorm D * frobeniusNorm E`. -/
theorem frobeniusNorm_einsteinProd5_le
    {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {I₁ : Fin N₁ → ℕ} {I₂ : Fin N₂ → ℕ}
    {I₃ : Fin N₃ → ℕ} {I₄ : Fin N₄ → ℕ} {I₅ : Fin N₅ → ℕ} {I₆ : Fin N₆ → ℕ}
    (A : EinsteinTensor I₁ I₂ 𝕜) (B : EinsteinTensor I₂ I₃ 𝕜)
    (C : EinsteinTensor I₃ I₄ 𝕜) (D : EinsteinTensor I₄ I₅ 𝕜) (E : EinsteinTensor I₅ I₆ 𝕜) :
    frobeniusNorm (einsteinProd A (einsteinProd B (einsteinProd C (einsteinProd D E)))) ≤
      frobeniusNorm A * frobeniusNorm B * frobeniusNorm C * frobeniusNorm D * frobeniusNorm E :=
  calc frobeniusNorm (einsteinProd A (einsteinProd B (einsteinProd C (einsteinProd D E))))
      ≤ frobeniusNorm A * frobeniusNorm (einsteinProd B (einsteinProd C (einsteinProd D E))) :=
        frobeniusNorm_einsteinProd_le A _
    _ ≤ frobeniusNorm A *
          (frobeniusNorm B * frobeniusNorm C * frobeniusNorm D * frobeniusNorm E) :=
        mul_le_mul_of_nonneg_left (frobeniusNorm_einsteinProd4_le B C D E)
          (frobeniusNorm_nonneg A)
    _ = frobeniusNorm A * frobeniusNorm B * frobeniusNorm C * frobeniusNorm D * frobeniusNorm E :=
        by ring

/-- Six-factor Frobenius norm submultiplicativity
`frobeniusNorm (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) ≤ frobeniusNorm A * frobeniusNorm B * frobeniusNorm C *
frobeniusNorm D * frobeniusNorm E * frobeniusNorm F`. -/
theorem frobeniusNorm_einsteinProd6_le
    {N₁ N₂ N₃ N₄ N₅ N₆ N₇ : ℕ} {I₁ : Fin N₁ → ℕ} {I₂ : Fin N₂ → ℕ}
    {I₃ : Fin N₃ → ℕ} {I₄ : Fin N₄ → ℕ} {I₅ : Fin N₅ → ℕ} {I₆ : Fin N₆ → ℕ}
    {I₇ : Fin N₇ → ℕ}
    (A : EinsteinTensor I₁ I₂ 𝕜) (B : EinsteinTensor I₂ I₃ 𝕜)
    (C : EinsteinTensor I₃ I₄ 𝕜) (D : EinsteinTensor I₄ I₅ 𝕜)
    (E : EinsteinTensor I₅ I₆ 𝕜) (F : EinsteinTensor I₆ I₇ 𝕜) :
    frobeniusNorm
        (einsteinProd A (einsteinProd B (einsteinProd C (einsteinProd D (einsteinProd E F))))) ≤
      frobeniusNorm A * frobeniusNorm B * frobeniusNorm C * frobeniusNorm D *
        frobeniusNorm E * frobeniusNorm F :=
  calc frobeniusNorm
        (einsteinProd A (einsteinProd B (einsteinProd C (einsteinProd D (einsteinProd E F)))))
      ≤ frobeniusNorm A *
          frobeniusNorm (einsteinProd B (einsteinProd C (einsteinProd D (einsteinProd E F)))) :=
        frobeniusNorm_einsteinProd_le A _
    _ ≤ frobeniusNorm A *
          (frobeniusNorm B * frobeniusNorm C * frobeniusNorm D * frobeniusNorm E *
            frobeniusNorm F) :=
        mul_le_mul_of_nonneg_left (frobeniusNorm_einsteinProd5_le B C D E F)
          (frobeniusNorm_nonneg A)
    _ = frobeniusNorm A * frobeniusNorm B * frobeniusNorm C * frobeniusNorm D *
          frobeniusNorm E * frobeniusNorm F := by ring

/-- Frobenius norm of `identityTensor I 𝕜` equals `√(∏ m, I m)`. -/
theorem frobeniusNorm_identityTensor {M : ℕ} (I : Fin M → ℕ) :
    frobeniusNorm (identityTensor I 𝕜) = Real.sqrt (∏ m, I m : ℝ) := by
  rw [frobeniusNorm_eq_sqrt_sum_norm_sq]
  congr 1
  have hrow : ∀ i : (m : Fin M) → Fin (I m),
      (∑ j : (m : Fin M) → Fin (I m), ‖(identityTensor I 𝕜).entry i j‖ ^ 2) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [identityTensor_entry_of_ne hj.symm]
      simp
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_prod]

end FrobeniusCalculus

section SystemSolutions

variable {P M Q : ℕ} {K : Fin P → ℕ} {I : Fin M → ℕ} {L : Fin Q → ℕ}

/-- Over any semiring `R`, if `A : EinsteinTensor I I R` is invertible, then the multilinear
equation `A ⋆_M X = D` holds if and only if `X = A⁻¹ ⋆_M D`. -/
theorem einsteinProd_eq_iff_of_isInvertibleTensor {R : Type*} [Semiring R]
    {A : EinsteinTensor I I R} (hA : IsInvertibleTensor A)
    (D X : EinsteinTensor I L R) :
    einsteinProd A X = D ↔ X = einsteinProd (tensorInv A) D := by
  refine ⟨fun hAX ↦ ?_, fun hX ↦ ?_⟩
  · calc X = einsteinProd (identityTensor I R) X := (identityTensor_einsteinProd X).symm
      _ = einsteinProd (einsteinProd (tensorInv A) A) X := by rw [hA.tensorInv_einsteinProd]
      _ = einsteinProd (tensorInv A) (einsteinProd A X) := einsteinProd_assoc _ A X
      _ = einsteinProd (tensorInv A) D := by rw [hAX]
  · rw [hX, ← einsteinProd_assoc, hA.einsteinProd_tensorInv, identityTensor_einsteinProd]

/-- Complex-scalar specialization: for an invertible tensor `A : EinsteinTensor I I ℂ`, the
multilinear system `A ⋆_M X = D` has the unique solution `X = A⁻¹ ⋆_M D`. -/
theorem einsteinProd_eq_iff_of_isInvertibleTensor_complex
    {A : EinsteinTensor I I ℂ} (hA : IsInvertibleTensor A)
    (D X : EinsteinTensor I L ℂ) :
    einsteinProd A X = D ↔ X = einsteinProd (tensorInv A) D :=
  einsteinProd_eq_iff_of_isInvertibleTensor hA D X

section RCLikeSystems

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Solvability criterion for a multilinear system `A ⋆_M X = D` over `RCLike` scalars: a solution
`X : EinsteinTensor I L 𝕜` exists if and only if `(A ⋆_M A†) ⋆_P D = D`. -/
theorem exists_einsteinProd_eq_iff
    (A : EinsteinTensor K I 𝕜) (D : EinsteinTensor K L 𝕜) :
    (∃ X : EinsteinTensor I L 𝕜, einsteinProd A X = D) ↔
      einsteinProd (einsteinProd A (mpInv A)) D = D := by
  refine ⟨?_, fun hD ↦ ⟨einsteinProd (mpInv A) D, ?_⟩⟩
  · rintro ⟨X, rfl⟩
    rw [← einsteinProd_assoc, einsteinProd_mpInv_einsteinProd]
  · rw [← einsteinProd_assoc, hD]

/-- Complex-scalar solvability criterion: `A ⋆_M X = D` has a solution `X : EinsteinTensor I L ℂ`
if and only if `(A ⋆_M A†) ⋆_P D = D`. -/
theorem exists_einsteinProd_eq_iff_complex
    (A : EinsteinTensor K I ℂ) (D : EinsteinTensor K L ℂ) :
    (∃ X : EinsteinTensor I L ℂ, einsteinProd A X = D) ↔
      einsteinProd (einsteinProd A (mpInv A)) D = D :=
  exists_einsteinProd_eq_iff A D

/-- Parameterized general solution `A† ⋆_P D + (ℐ - A† ⋆_P A) ⋆_M U` of the multilinear system
`A ⋆_M X = D` over `RCLike` scalars. -/
noncomputable def multilinearGenSol
    (A : EinsteinTensor K I 𝕜) (D : EinsteinTensor K L 𝕜) (U : EinsteinTensor I L 𝕜) :
    EinsteinTensor I L 𝕜 :=
  einsteinProd (mpInv A) D + einsteinProd (identityTensor I 𝕜 - einsteinProd (mpInv A) A) U

/-- Definitional expansion of `multilinearGenSol`. -/
theorem multilinearGenSol_def
    (A : EinsteinTensor K I 𝕜) (D : EinsteinTensor K L 𝕜) (U : EinsteinTensor I L 𝕜) :
    multilinearGenSol A D U =
      einsteinProd (mpInv A) D +
        einsteinProd (identityTensor I 𝕜 - einsteinProd (mpInv A) A) U := by
  rfl

/-- Setting the free parameter `U = 0` in `multilinearGenSol A D U` yields the canonical
Moore–Penrose solution `A† ⋆_P D`. -/
@[simp, grind =] theorem multilinearGenSol_zero
    (A : EinsteinTensor K I 𝕜) (D : EinsteinTensor K L 𝕜) :
    multilinearGenSol A D 0 = einsteinProd (mpInv A) D := by
  rw [multilinearGenSol_def, einsteinProd_zero, add_zero]

/-- Kernel annihilation `A ⋆_M ((ℐ - A† ⋆_P A) ⋆_M U) = 0` for the right orthogonal projector
complement `ℐ - A† ⋆_P A`. -/
theorem einsteinProd_self_sub_mpInv_einsteinProd
    (A : EinsteinTensor K I 𝕜) (U : EinsteinTensor I L 𝕜) :
    einsteinProd A (einsteinProd (identityTensor I 𝕜 - einsteinProd (mpInv A) A) U) = 0 := by
  rw [← einsteinProd_assoc, einsteinProd_sub, einsteinProd_identityTensor,
    ← einsteinProd_assoc A (mpInv A) A, einsteinProd_mpInv_einsteinProd, sub_self,
    zero_einsteinProd]

/-- For every parameter tensor `U`, applying `A ⋆_M ·` to `multilinearGenSol A D U` produces the
orthogonal column-space projection `(A ⋆_M A†) ⋆_P D`. -/
theorem einsteinProd_multilinearGenSol
    (A : EinsteinTensor K I 𝕜) (D : EinsteinTensor K L 𝕜) (U : EinsteinTensor I L 𝕜) :
    einsteinProd A (multilinearGenSol A D U) = einsteinProd (einsteinProd A (mpInv A)) D := by
  rw [multilinearGenSol_def, einsteinProd_add, ← einsteinProd_assoc A (mpInv A) D,
    einsteinProd_self_sub_mpInv_einsteinProd, add_zero]

/-- When `D` satisfies the consistency condition `(A ⋆_M A†) ⋆_P D = D`, `multilinearGenSol A D U`
solves `A ⋆_M X = D` for every parameter tensor `U : EinsteinTensor I L 𝕜`. -/
theorem einsteinProd_mpInv_add_sub_einsteinProd
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜}
    (hD : einsteinProd (einsteinProd A (mpInv A)) D = D)
    (U : EinsteinTensor I L 𝕜) :
    einsteinProd A (multilinearGenSol A D U) = D := by
  rw [einsteinProd_multilinearGenSol, hD]

/-- Parameterized solution set characterization: under the consistency condition
`(A ⋆_M A†) ⋆_P D = D`, a tensor `X : EinsteinTensor I L 𝕜` satisfies `A ⋆_M X = D` if and only if
`X = multilinearGenSol A D U` for some `U : EinsteinTensor I L 𝕜`. -/
theorem einsteinProd_eq_iff_exists_param
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜}
    (hD : einsteinProd (einsteinProd A (mpInv A)) D = D)
    (X : EinsteinTensor I L 𝕜) :
    einsteinProd A X = D ↔ ∃ U : EinsteinTensor I L 𝕜, X = multilinearGenSol A D U := by
  refine ⟨fun hAX ↦ ⟨X, ?_⟩, ?_⟩
  · rw [multilinearGenSol_def, sub_einsteinProd, identityTensor_einsteinProd,
      einsteinProd_assoc (mpInv A) A X, hAX, add_sub_cancel]
  · rintro ⟨U, rfl⟩
    exact einsteinProd_mpInv_add_sub_einsteinProd hD U

/-- Complex-scalar parameterized solution characterization: when `(A ⋆_M A†) ⋆_P D = D`, the
solutions of `A ⋆_M X = D` over `ℂ` are precisely `multilinearGenSol A D U` as `U` ranges over
`EinsteinTensor I L ℂ`. -/
theorem einsteinProd_eq_iff_exists_param_complex
    {A : EinsteinTensor K I ℂ} {D : EinsteinTensor K L ℂ}
    (hD : einsteinProd (einsteinProd A (mpInv A)) D = D)
    (X : EinsteinTensor I L ℂ) :
    einsteinProd A X = D ↔ ∃ U : EinsteinTensor I L ℂ, X = multilinearGenSol A D U :=
  einsteinProd_eq_iff_exists_param hD X

/-- Orthogonality of the canonical Moore–Penrose solution `A† ⋆_P D` and the homogeneous residual
`X - A† ⋆_P D` with respect to `tensorInner` for any solution `X` of `A ⋆_M X = D`. -/
theorem tensorInner_mpInv_einsteinProd_sub_eq_zero
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜} {X : EinsteinTensor I L 𝕜}
    (hAX : einsteinProd A X = D) :
    tensorInner (einsteinProd (mpInv A) D) (X - einsteinProd (mpInv A) D) = 0 := by
  have hProjX : einsteinProd (mpInv A) D = einsteinProd (einsteinProd (mpInv A) A) X := by
    rw [← hAX, einsteinProd_assoc]
  have hConj : conjTranspose (einsteinProd (mpInv A) D) =
      einsteinProd (conjTranspose X) (einsteinProd (mpInv A) A) := by
    rw [hProjX, conjTranspose_einsteinProd, conjTranspose_mpInv_einsteinProd]
  have hKill : einsteinProd (einsteinProd (mpInv A) A) (X - einsteinProd (mpInv A) D) = 0 := by
    rw [hProjX, einsteinProd_sub,
      ← einsteinProd_assoc (einsteinProd (mpInv A) A) (einsteinProd (mpInv A) A) X,
      ← einsteinProd_assoc (einsteinProd (mpInv A) A) (mpInv A) A,
      mpInv_einsteinProd_mpInv, sub_self]
  rw [tensorInner_def, hConj, einsteinProd_assoc, hKill, einsteinProd_zero, tensorTrace_zero]

/-- Pythagorean Frobenius-norm decomposition for solutions of `A ⋆_M X = D`: for every solution
`X`, `‖A† ⋆_P D‖² + ‖X - A† ⋆_P D‖² = ‖X‖²`. -/
theorem frobeniusNorm_sq_mpInv_einsteinProd_add_sub
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜} {X : EinsteinTensor I L 𝕜}
    (hAX : einsteinProd A X = D) :
    frobeniusNorm (einsteinProd (mpInv A) D) ^ 2 +
      frobeniusNorm (X - einsteinProd (mpInv A) D) ^ 2 =
      frobeniusNorm X ^ 2 := by
  set X₀ := einsteinProd (mpInv A) D
  set Z := X - X₀
  have hXZ : X = X₀ + Z := (add_sub_cancel X₀ X).symm
  have hOrth₁ : tensorInner X₀ Z = 0 := tensorInner_mpInv_einsteinProd_sub_eq_zero hAX
  have hOrth₂ : tensorInner Z X₀ = 0 := by
    rw [← star_tensorInner, hOrth₁, star_zero]
  have hInner : tensorInner X X = tensorInner X₀ X₀ + tensorInner Z Z := by
    rw [hXZ, tensorInner_add_left, tensorInner_add_right, tensorInner_add_right, hOrth₁, hOrth₂,
      add_zero, zero_add]
  have hSq : ∀ T : EinsteinTensor I L 𝕜, frobeniusNorm T ^ 2 = RCLike.re (tensorInner T T) :=
    fun T ↦ (frobeniusNorm_sq T).trans (re_tensorInner_self_eq_sum_norm_sq T).symm
  rw [hSq X₀, hSq Z, hSq X, hInner, map_add]

/-- Minimum-Frobenius-norm property of the Moore–Penrose solution: for every solution `X` of
`A ⋆_M X = D`, `frobeniusNorm (A† ⋆_P D) ≤ frobeniusNorm X`. -/
theorem frobeniusNorm_mpInv_einsteinProd_le
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜} {X : EinsteinTensor I L 𝕜}
    (hAX : einsteinProd A X = D) :
    frobeniusNorm (einsteinProd (mpInv A) D) ≤ frobeniusNorm X := by
  have hPyth := frobeniusNorm_sq_mpInv_einsteinProd_add_sub hAX
  have hZ : 0 ≤ frobeniusNorm (X - einsteinProd (mpInv A) D) ^ 2 := sq_nonneg _
  have hX₀ : 0 ≤ frobeniusNorm (einsteinProd (mpInv A) D) := frobeniusNorm_nonneg _
  have hX : 0 ≤ frobeniusNorm X := frobeniusNorm_nonneg X
  nlinarith

/-- Uniqueness of the minimum-norm solution: if `X` solves `A ⋆_M X = D` and
`frobeniusNorm X ≤ frobeniusNorm (A† ⋆_P D)`, then `X = A† ⋆_P D`. -/
theorem eq_mpInv_einsteinProd_of_frobeniusNorm_le
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜} {X : EinsteinTensor I L 𝕜}
    (hAX : einsteinProd A X = D)
    (hle : frobeniusNorm X ≤ frobeniusNorm (einsteinProd (mpInv A) D)) :
    X = einsteinProd (mpInv A) D := by
  have hge := frobeniusNorm_mpInv_einsteinProd_le hAX
  have heq : frobeniusNorm X = frobeniusNorm (einsteinProd (mpInv A) D) := le_antisymm hle hge
  have hPyth := frobeniusNorm_sq_mpInv_einsteinProd_add_sub hAX
  rw [heq] at hPyth
  have hsq0 : frobeniusNorm (X - einsteinProd (mpInv A) D) ^ 2 = 0 := by linarith
  have hn0 : frobeniusNorm (X - einsteinProd (mpInv A) D) = 0 := sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (frobeniusNorm_eq_zero_iff.mp hn0)

/-- Equality characterization in the minimum-norm inequality: for any solution `X` of
`A ⋆_M X = D`, `frobeniusNorm X = frobeniusNorm (A† ⋆_P D)` holds if and only if
`X = A† ⋆_P D`. -/
theorem frobeniusNorm_eq_mpInv_einsteinProd_iff
    {A : EinsteinTensor K I 𝕜} {D : EinsteinTensor K L 𝕜} {X : EinsteinTensor I L 𝕜}
    (hAX : einsteinProd A X = D) :
    frobeniusNorm X = frobeniusNorm (einsteinProd (mpInv A) D) ↔
      X = einsteinProd (mpInv A) D :=
  ⟨fun h ↦ eq_mpInv_einsteinProd_of_frobeniusNorm_le hAX h.le, fun h ↦ h ▸ rfl⟩

/-- Invertible reduction of `multilinearGenSol`: when `A : EinsteinTensor I I 𝕜` is invertible,
the homogeneous projector `ℐ - A† ⋆_M A` vanishes and `multilinearGenSol A D U = A⁻¹ ⋆_M D` for
every parameter tensor `U`. -/
theorem multilinearGenSol_of_isInvertibleTensor
    {A : EinsteinTensor I I 𝕜} (hA : IsInvertibleTensor A)
    (D U : EinsteinTensor I L 𝕜) :
    multilinearGenSol A D U = einsteinProd (tensorInv A) D := by
  rw [multilinearGenSol_def, hA.mpInv_eq_tensorInv, hA.tensorInv_einsteinProd, sub_self,
    zero_einsteinProd, add_zero]

/-- Complex-scalar invertible reduction: when `A : EinsteinTensor I I ℂ` is invertible,
`multilinearGenSol A D U = A⁻¹ ⋆_M D` for all `D, U : EinsteinTensor I L ℂ`. -/
theorem multilinearGenSol_of_isInvertibleTensor_complex
    {A : EinsteinTensor I I ℂ} (hA : IsInvertibleTensor A)
    (D U : EinsteinTensor I L ℂ) :
    multilinearGenSol A D U = einsteinProd (tensorInv A) D :=
  multilinearGenSol_of_isInvertibleTensor hA D U

end RCLikeSystems

end SystemSolutions

end MultilinearSystems

/-! ### 4. Concrete order-4 complex witness for rank-deficient multilinear systems -/

section MultilinearSystemWitness

private lemma sys_ext_fin22 {i j : (m : Fin 2) → Fin (![2, 2] m)}
    (h0 : (i 0 : ℕ) = (j 0 : ℕ)) (h1 : (i 1 : ℕ) = (j 1 : ℕ)) : i = j := by
  funext m
  apply Fin.ext
  fin_cases m
  · exact h0
  · exact h1

private def systemWitnessProj : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  ⟨fun i j ↦ if (i 0 : ℕ) = 0 ∧ (j 0 : ℕ) = 0 ∧ (i 1 : ℕ) = (j 1 : ℕ) then 1 else 0⟩

private lemma systemWitnessProj_entry (i j : (m : Fin 2) → Fin (![2, 2] m)) :
    systemWitnessProj.entry i j =
      if (i 0 : ℕ) = 0 ∧ (j 0 : ℕ) = 0 ∧ (i 1 : ℕ) = (j 1 : ℕ) then 1 else 0 :=
  rfl

private def systemWitnessA : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  (1 + Complex.I) • systemWitnessProj

private lemma systemWitnessA_entry (k i : (m : Fin 2) → Fin (![2, 2] m)) :
    systemWitnessA.entry k i = (1 + Complex.I) * systemWitnessProj.entry k i :=
  rfl

private def systemWitnessD : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  ⟨fun k l ↦
    if (k 0 : ℕ) = 0 ∧ (k 1 : ℕ) = 0 ∧ (l 0 : ℕ) = 1 ∧ (l 1 : ℕ) = 1 then 2 - Complex.I else 0⟩

private lemma systemWitnessD_entry (k l : (m : Fin 2) → Fin (![2, 2] m)) :
    systemWitnessD.entry k l =
      if (k 0 : ℕ) = 0 ∧ (k 1 : ℕ) = 0 ∧ (l 0 : ℕ) = 1 ∧ (l 1 : ℕ) = 1 then 2 - Complex.I else 0 :=
  rfl

private def systemWitnessU : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  ⟨fun i l ↦
    if (i 0 : ℕ) = 1 ∧ (i 1 : ℕ) = 0 ∧ (l 0 : ℕ) = 0 ∧ (l 1 : ℕ) = 0 then Complex.I else 0⟩

private lemma systemWitnessU_entry (i l : (m : Fin 2) → Fin (![2, 2] m)) :
    systemWitnessU.entry i l =
      if (i 0 : ℕ) = 1 ∧ (i 1 : ℕ) = 0 ∧ (l 0 : ℕ) = 0 ∧ (l 1 : ℕ) = 0 then Complex.I else 0 :=
  rfl

private lemma systemWitness_one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private lemma systemWitnessProj_mul_of_row_zero (T : EinsteinTensor ![2, 2] ![2, 2] ℂ)
    (hT : ∀ k j, (k 0 : ℕ) ≠ 0 → T.entry k j = 0) :
    einsteinProd systemWitnessProj T = T := by
  ext k j
  rw [einsteinProd_entry]
  by_cases hk0 : (k 0 : ℕ) = 0
  · rw [Finset.sum_eq_single k]
    · simp [systemWitnessProj_entry, hk0]
    · intro i _ hi
      have hnot : ¬((k 0 : ℕ) = 0 ∧ (i 0 : ℕ) = 0 ∧ (k 1 : ℕ) = (i 1 : ℕ)) :=
        fun ⟨_, hi0, hi1⟩ ↦ hi (sys_ext_fin22 (hi0.trans hk0.symm) hi1.symm)
      rw [systemWitnessProj_entry]
      simp [hnot]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem
  · rw [hT k j hk0]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [systemWitnessProj_entry]
    simp [hk0]

private lemma systemWitnessProj_idem :
    einsteinProd systemWitnessProj systemWitnessProj = systemWitnessProj :=
  systemWitnessProj_mul_of_row_zero systemWitnessProj fun k j hk0 ↦ by
    simp [systemWitnessProj_entry, hk0]

private lemma systemWitnessProj_conjTranspose :
    conjTranspose systemWitnessProj = systemWitnessProj := by
  ext i j
  rw [conjTranspose_entry, systemWitnessProj_entry, systemWitnessProj_entry]
  by_cases h : (i 0 : ℕ) = 0 ∧ (j 0 : ℕ) = 0 ∧ (i 1 : ℕ) = (j 1 : ℕ)
  · obtain ⟨hi0, hj0, hij⟩ := h
    simp [hi0, hj0, hij]
  · have h' : ¬((j 0 : ℕ) = 0 ∧ (i 0 : ℕ) = 0 ∧ (j 1 : ℕ) = (i 1 : ℕ)) :=
      fun ⟨hj0, hi0, hji⟩ ↦ h ⟨hi0, hj0, hji.symm⟩
    simp [h, h']

private lemma systemWitnessProj_mpInv : mpInv systemWitnessProj = systemWitnessProj := by
  refine mpInv_eq_iff_isMoorePenroseTensor.mpr ?_
  rw [isMoorePenroseTensor_iff, systemWitnessProj_idem, systemWitnessProj_idem,
    systemWitnessProj_conjTranspose]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma systemWitnessA_mpInv :
    mpInv systemWitnessA = (1 + Complex.I)⁻¹ • systemWitnessProj := by
  change mpInv ((1 + Complex.I) • systemWitnessProj) = _
  rw [mpInv_smul, systemWitnessProj_mpInv]

private lemma systemWitnessA_mul_mpInv :
    einsteinProd systemWitnessA (mpInv systemWitnessA) = systemWitnessProj := by
  rw [systemWitnessA_mpInv]
  change einsteinProd ((1 + Complex.I) • systemWitnessProj)
      ((1 + Complex.I)⁻¹ • systemWitnessProj) = systemWitnessProj
  rw [smul_einsteinProd, einsteinProd_smul, smul_smul,
    mul_inv_cancel₀ systemWitness_one_add_I_ne_zero, one_smul, systemWitnessProj_idem]

private lemma systemWitness_mpInv_mul_A :
    einsteinProd (mpInv systemWitnessA) systemWitnessA = systemWitnessProj := by
  rw [systemWitnessA_mpInv]
  change einsteinProd ((1 + Complex.I)⁻¹ • systemWitnessProj)
      ((1 + Complex.I) • systemWitnessProj) = systemWitnessProj
  rw [smul_einsteinProd, einsteinProd_smul, smul_smul,
    inv_mul_cancel₀ systemWitness_one_add_I_ne_zero, one_smul, systemWitnessProj_idem]

/-- Non-degenerate rank-deficient order-4 complex witness for multilinear systems `A ⋆_M X = D`:
there exist non-zero order-4 complex tensors `A, D, U : EinsteinTensor ![2, 2] ![2, 2] ℂ` such
that `A` is singular (`¬IsInvertibleTensor A`), `D` satisfies `(A ⋆ A†) ⋆ D = D`, both
`multilinearGenSol A D 0` and `multilinearGenSol A D U` solve `A ⋆ X = D`, they are distinct, and
`multilinearGenSol A D 0` has strictly smaller Frobenius norm than `multilinearGenSol A D U`. -/
theorem exists_multilinear_system_order_four_complex_witness :
    ∃ (A D U : EinsteinTensor ![2, 2] ![2, 2] ℂ),
      A ≠ 0 ∧
      ¬IsInvertibleTensor A ∧
      D ≠ 0 ∧
      einsteinProd (einsteinProd A (mpInv A)) D = D ∧
      einsteinProd A (multilinearGenSol A D 0) = D ∧
      einsteinProd A (multilinearGenSol A D U) = D ∧
      multilinearGenSol A D 0 ≠ multilinearGenSol A D U ∧
      frobeniusNorm (multilinearGenSol A D 0) < frobeniusNorm (multilinearGenSol A D U) := by
  refine ⟨systemWitnessA, systemWitnessD, systemWitnessU, ?_⟩
  let idx00 : (m : Fin 2) → Fin (![2, 2] m) := fun m ↦ ⟨0, by fin_cases m <;> simp⟩
  let idx10 : (m : Fin 2) → Fin (![2, 2] m) :=
    fun m ↦ ⟨if (m : ℕ) = 0 then 1 else 0, by fin_cases m <;> simp⟩
  let idx11 : (m : Fin 2) → Fin (![2, 2] m) := fun m ↦ ⟨1, by fin_cases m <;> simp⟩
  have hA_ne : systemWitnessA ≠ 0 := by
    intro h
    have hent := congrArg (fun T ↦ T.entry idx00 idx00) h
    simp only [systemWitnessA_entry, systemWitnessProj_entry, idx00, zero_entry] at hent
    norm_num at hent
    exact systemWitness_one_add_I_ne_zero hent
  have hNotInvA : ¬IsInvertibleTensor systemWitnessA := by
    rw [isInvertibleTensor_iff]
    rintro ⟨Y, hAY, _⟩
    have hent := congrArg (fun T ↦ T.entry idx10 idx10) hAY
    rw [einsteinProd_entry, identityTensor_entry_self] at hent
    have hzero : (∑ j, systemWitnessA.entry idx10 j * Y.entry j idx10) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [systemWitnessA_entry, systemWitnessProj_entry, idx10]
    rw [hzero] at hent
    exact zero_ne_one hent
  have h2mI_ne : (2 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hD_ne : systemWitnessD ≠ 0 := by
    intro h
    have hent := congrArg (fun T ↦ T.entry idx00 idx11) h
    simp only [systemWitnessD_entry, idx00, idx11, zero_entry] at hent
    norm_num at hent
    exact h2mI_ne hent
  have hCons : einsteinProd (einsteinProd systemWitnessA (mpInv systemWitnessA))
      systemWitnessD = systemWitnessD := by
    rw [systemWitnessA_mul_mpInv]
    exact systemWitnessProj_mul_of_row_zero systemWitnessD fun k l hk0 ↦ by
      simp [systemWitnessD_entry, hk0]
  have hSol0 : einsteinProd systemWitnessA
      (multilinearGenSol systemWitnessA systemWitnessD 0) = systemWitnessD :=
    einsteinProd_mpInv_add_sub_einsteinProd hCons 0
  have hSolU : einsteinProd systemWitnessA
      (multilinearGenSol systemWitnessA systemWitnessD systemWitnessU) = systemWitnessD :=
    einsteinProd_mpInv_add_sub_einsteinProd hCons systemWitnessU
  have hProjU : einsteinProd (einsteinProd (mpInv systemWitnessA) systemWitnessA)
      systemWitnessU = 0 := by
    rw [systemWitness_mpInv_mul_A]
    ext i l
    rw [einsteinProd_entry, zero_entry]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [systemWitnessProj_entry, systemWitnessU_entry]
    by_cases hj : (j 0 : ℕ) = 0 <;> simp [hj]
  have hU_ne : systemWitnessU ≠ 0 := by
    intro h
    have hent := congrArg (fun T ↦ T.entry idx10 idx00) h
    simp only [systemWitnessU_entry, idx10, idx00, zero_entry] at hent
    norm_num at hent
  have hGenSolU_eq : multilinearGenSol systemWitnessA systemWitnessD systemWitnessU =
      einsteinProd (mpInv systemWitnessA) systemWitnessD + systemWitnessU := by
    rw [multilinearGenSol_def, sub_einsteinProd, identityTensor_einsteinProd, hProjU, sub_zero]
  have hNeSol : multilinearGenSol systemWitnessA systemWitnessD 0 ≠
      multilinearGenSol systemWitnessA systemWitnessD systemWitnessU := by
    rw [multilinearGenSol_zero, hGenSolU_eq]
    intro h
    exact hU_ne (left_eq_add.mp h)
  have hStrictNorm : frobeniusNorm (multilinearGenSol systemWitnessA systemWitnessD 0) <
      frobeniusNorm (multilinearGenSol systemWitnessA systemWitnessD systemWitnessU) := by
    rw [multilinearGenSol_zero]
    have hle := frobeniusNorm_mpInv_einsteinProd_le hSolU
    refine lt_of_le_of_ne hle fun heq ↦ hNeSol ?_
    rw [multilinearGenSol_zero]
    exact ((frobeniusNorm_eq_mpInv_einsteinProd_iff hSolU).mp heq.symm).symm
  exact ⟨hA_ne, hNotInvA, hD_ne, hCons, hSol0, hSolU, hNeSol, hStrictNorm⟩

end MultilinearSystemWitness

end Papers.arxiv_2007_01816
