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

public import Papers.arxiv_2007_01816.Sensitivity

/-!
# Sensitivity Counterexamples for Multilinear Tensor Systems

This module proves four hypothesis-sharpness counterexamples on genuine order-4 complex tensors
(`EinsteinTensor ![2, 2] ![2, 2] ℂ`) showing the necessity of the repaired hypotheses in
Theorem 5.4 (`\label{Theorem: sensitivity of AX equal D}`) of Shih Yu Chang,
*Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`), under standard Lean
axioms.

## Main declarations

- `exists_sensitivity_counterexample_printed_deltaD_bound`: shows the printed RHS condition
  `‖δD‖ ≤ ε_D ‖B‖` cannot replace `‖δD‖ ≤ ε_D ‖D‖`.
- `exists_sensitivity_counterexample_non_minimal_solution`: shows minimum-norm optimality of `Y`
  cannot be dropped for rank-deficient perturbed systems.
- `exists_sensitivity_counterexample_non_minimal_unperturbed_solution`: shows minimum-norm
  optimality of `X` cannot be dropped for rank-deficient unperturbed systems even when `Y` is
  minimum-norm.
- `exists_sensitivity_counterexample_without_woodbury_cond`: shows the six mixed Moore–Penrose
  Woodbury cancellation conditions cannot be omitted even when all norm and Gram assumptions hold.

## Source correspondence

Corresponds to the hypothesis-sharpness analysis for Section 5.1, Theorem 5.4
(`\label{Theorem: sensitivity of AX equal D}`) in
`TensorSheMorWoodbury_v1.tex`.
-/

public section

namespace Papers.arxiv_2007_01816

section SensitivityCounterexamples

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


private def basisTensor22 (a b c d : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    EinsteinTensor ![2, 2] ![2, 2] ℂ :=
  ⟨fun i j ↦ if i = idx22 a b ha hb ∧ j = idx22 c d hc hd then 1 else 0⟩

private lemma basisTensor22_entry (a b c d : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2)
    (i j : (m : Fin 2) → Fin (![2, 2] m)) :
    (basisTensor22 a b c d ha hb hc hd).entry i j =
      if i = idx22 a b ha hb ∧ j = idx22 c d hc hd then 1 else 0 := rfl

private lemma basisTensor22_ne_zero (a b c d : ℕ)
    (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    basisTensor22 a b c d ha hb hc hd ≠ 0 := by
  intro h
  have hent := congrArg (fun T ↦ T.entry (idx22 a b ha hb) (idx22 c d hc hd)) h
  simp [basisTensor22_entry] at hent

private lemma basisTensor22_conjTranspose (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    conjTranspose (basisTensor22 a b a b ha hb ha hb) = basisTensor22 a b a b ha hb ha hb := by
  ext i j
  rw [conjTranspose_entry, basisTensor22_entry, basisTensor22_entry]
  by_cases hi : i = idx22 a b ha hb <;> by_cases hj : j = idx22 a b ha hb <;> simp [hi, hj]

private lemma basisTensor22_mul (a b c d e f : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : d < 2) (he : e < 2) (hf : f < 2) :
    einsteinProd (basisTensor22 a b c d ha hb hc hd)
      (basisTensor22 c d e f hc hd he hf) =
      basisTensor22 a b e f ha hb he hf := by
  ext i k
  rw [einsteinProd_entry, Finset.sum_eq_single (idx22 c d hc hd)]
  · by_cases hi : i = idx22 a b ha hb <;> by_cases hk : k = idx22 e f he hf <;>
      simp [basisTensor22_entry, hi, hk]
  · intro j _ hj; simp [basisTensor22_entry, hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma basisTensor22_mul_zero (a b c d e f g h : ℕ) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : d < 2) (he : e < 2) (hf : f < 2) (hg : g < 2) (hh : h < 2)
    (hne : idx22 c d hc hd ≠ idx22 e f he hf) :
    einsteinProd (basisTensor22 a b c d ha hb hc hd)
      (basisTensor22 e f g h he hf hg hh) = 0 := by
  ext i k
  rw [einsteinProd_entry, zero_entry]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [basisTensor22_entry, basisTensor22_entry]
  by_cases hj : j = idx22 c d hc hd
  · simp [hj, hne]
  · simp [hj]

private lemma basisTensor22_sq (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    einsteinProd (basisTensor22 a b a b ha hb ha hb) (basisTensor22 a b a b ha hb ha hb) =
      basisTensor22 a b a b ha hb ha hb :=
  basisTensor22_mul a b a b a b ha hb ha hb ha hb

private lemma basisTensor22_mpInv (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    mpInv (basisTensor22 a b a b ha hb ha hb) = basisTensor22 a b a b ha hb ha hb := by
  refine mpInv_eq_iff_isMoorePenroseTensor.mpr ?_
  rw [isMoorePenroseTensor_iff, basisTensor22_sq, basisTensor22_sq, basisTensor22_conjTranspose]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma basisTensor22_00_minNorm (Z : EinsteinTensor ![2, 2] ![2, 2] ℂ)
    (hZ : einsteinProd (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)) Z =
      basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)) :
    frobeniusNorm (basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)) ≤
      frobeniusNorm Z := by
  have hmp := frobeniusNorm_mpInv_einsteinProd_le hZ
  rwa [basisTensor22_mpInv, basisTensor22_sq] at hmp

private lemma frobeniusNorm_basisTensor22 (a b c d : ℕ) (ha : a < 2) (hb : b < 2)
    (hc : c < 2) (hd : d < 2) :
    frobeniusNorm (basisTensor22 a b c d ha hb hc hd) = 1 := by
  rw [frobeniusNorm_eq_sqrt_sum_norm_sq, Finset.sum_eq_single (idx22 a b ha hb)]
  · rw [Finset.sum_eq_single (idx22 c d hc hd)]
    · simp [basisTensor22_entry]
    · intro j _ hj; simp [basisTensor22_entry, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [basisTensor22_entry, hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma frobeniusNorm_identityTensor_22 :
    frobeniusNorm (identityTensor ![2, 2] ℂ) = 2 := by
  rw [frobeniusNorm_identityTensor]
  simp [Fin.prod_univ_two]

private lemma frobeniusNorm_identityTensor_11 :
    frobeniusNorm (identityTensor ![1, 1] ℂ) = 1 := by
  rw [frobeniusNorm_identityTensor]
  simp [Fin.prod_univ_two]

/-- Hypothesis-sharpness counterexample showing `‖δD‖ ≤ ε_D ‖B‖` cannot replace `‖δD‖ ≤ ε_D ‖D‖`:
with `A = ℐ`, `D = P_{00,00} ≠ 0`, `B = 100 • ℐ_{1×1}`, `X₁ = Y₁ = X₂ = Y₂ = 0`, `δA = 0`,
`δD = 100 • D`, `ε_A = 1/10`, and `ε_D = 1`, minimum-norm optimality of `X` and `Y`, all six mixed
Moore–Penrose Woodbury cancellation equations, `‖B†‖ ≤ ε_A ‖A‖`, and `‖δD‖ ≤ ε_D ‖B‖` hold, yet
`‖Y - X‖ / ‖X‖ = 100` strictly exceeds the normalized sensitivity bound `2`. -/
theorem exists_sensitivity_counterexample_printed_deltaD_bound :
    ∃ (A δA : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (B : EinsteinTensor ![1, 1] ![1, 1] ℂ)
      (U X₁ Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (V : EinsteinTensor ![1, 1] ![2, 2] ℂ)
      (X₂ Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (D δD X Y : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (ε_A ε_D : ℝ),
      einsteinProd A X = D ∧
      (∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z) ∧
      D ≠ 0 ∧
      einsteinProd (A + δA) Y = D + δD ∧
      (∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z) ∧
      δA = einsteinProd U (einsteinProd B V) ∧
      U = X₁ + Y₁ ∧ ColsInColSpace A X₁ ∧ ColsOrthogonalToColSpace A Y₁ ∧
      conjTranspose V = X₂ + Y₂ ∧
      ColsInColSpace (conjTranspose A) X₂ ∧ ColsOrthogonalToColSpace (conjTranspose A) Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
        (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
        einsteinProd X₁ B ∧
      einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
        (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
        conjTranspose (auxTensorE Y₁) ∧
      einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
        (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) ∧
      einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
        auxTensorE Y₂ ∧
      frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm B ∧
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) <
        frobeniusNorm (Y - X) / frobeniusNorm X := by
  let A := identityTensor ![2, 2] ℂ
  let B : EinsteinTensor ![1, 1] ![1, 1] ℂ := (100 : ℂ) • identityTensor ![1, 1] ℂ
  let D := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let δD : EinsteinTensor ![2, 2] ![2, 2] ℂ := (100 : ℂ) • D
  let X := D
  let Y := D + δD
  let ε_A : ℝ := 1 / 10
  let ε_D : ℝ := 1
  refine ⟨A, 0, B, 0, 0, 0, 0, 0, 0, D, δD, X, Y, ε_A, ε_D, ?_⟩
  have hAX : einsteinProd A X = D := identityTensor_einsteinProd D
  have hX_min : ∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z := by
    intro Z hZ; rw [identityTensor_einsteinProd] at hZ; rw [hZ]
  have hD_ne : D ≠ 0 :=
    basisTensor22_ne_zero 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  have hPert : einsteinProd (A + 0) Y = D + δD := by rw [add_zero, identityTensor_einsteinProd]
  have hY_min : ∀ Z, einsteinProd (A + 0) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z := by
    intro Z hZ; rw [add_zero, identityTensor_einsteinProd] at hZ; rw [hZ]
  have hNormA : frobeniusNorm A = 2 := frobeniusNorm_identityTensor_22
  have hNormAp : frobeniusNorm (mpInv A) = 2 := by
    rw [show mpInv A = A from mpInv_identityTensor ![2, 2]]
    exact hNormA
  have hNormD : frobeniusNorm D = 1 := frobeniusNorm_basisTensor22 0 0 0 0 _ _ _ _
  have hNormB : frobeniusNorm B = 100 := by
    rw [frobeniusNorm_smul, frobeniusNorm_identityTensor_11]
    norm_num
  have hmpInvB : mpInv B = ((100 : ℂ)⁻¹) • identityTensor ![1, 1] ℂ := by
    dsimp only [B]; rw [mpInv_smul, mpInv_identityTensor]
  have hNormBp : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A := by
    rw [hmpInvB, frobeniusNorm_smul, frobeniusNorm_identityTensor_11, hNormA]
    norm_num [ε_A]
  have hNormδD : frobeniusNorm δD ≤ ε_D * frobeniusNorm B := by
    dsimp only [δD]; rw [frobeniusNorm_smul, hNormD, hNormB]
    norm_num [ε_D]
  have hX_norm : frobeniusNorm X = 1 := hNormD
  have hYX_norm : frobeniusNorm (Y - X) = 100 := by
    dsimp only [X, Y, δD]
    rw [add_sub_cancel_left, frobeniusNorm_smul, hNormD]
    norm_num
  refine ⟨hAX, hX_min, hD_ne, hPert, hY_min, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hNormBp, hNormδD, ?_⟩
  · simp
  · simp
  · exact colsInColSpace_zero A
  · exact colsOrthogonalToColSpace_zero A
  · simp
  · exact colsInColSpace_zero (conjTranspose A)
  · exact colsOrthogonalToColSpace_zero (conjTranspose A)
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hNormA, ε_A]
  · simp [hNormA, ε_A]
  · simp [hNormA, ε_A]
  · simp [hNormA, ε_A]
  · rw [hNormA, hNormAp, hX_norm, hYX_norm]
    norm_num [ε_A, ε_D]

private lemma basisTensor22_00_setup :
    let A := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
    einsteinProd A A = A ∧
      (∀ Z, einsteinProd A Z = A → frobeniusNorm A ≤ frobeniusNorm Z) ∧
      A ≠ 0 :=
  ⟨basisTensor22_sq 0 0 (by decide) (by decide), basisTensor22_00_minNorm,
    basisTensor22_ne_zero 0 0 0 0 (by decide) (by decide) (by decide) (by decide)⟩

/-- Hypothesis-sharpness counterexample for minimum-norm optimality of the perturbed solution `Y`:
with `A = P_{00,00}`, `D = P_{00,00} ≠ 0`, `B = 0`, `X₁ = Y₁ = X₂ = Y₂ = 0`, `δA = 0`, `δD = 0`,
`ε_A = 0`, `ε_D = 0`, and minimum-norm unperturbed solution `X = D`, choosing the non-minimal
perturbed solution `Y = D + P_{10,00}` solves `(A + δA) ⋆ Y = D + δD` and satisfies all remaining
hypotheses (including both `‖δD‖ ≤ ε_D ‖D‖` and `‖δD‖ ≤ ε_D ‖B‖`), yet
`‖Y - X‖ / ‖X‖ = 1 > 0`. -/
theorem exists_sensitivity_counterexample_non_minimal_solution :
    ∃ (A δA : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (B : EinsteinTensor ![1, 1] ![1, 1] ℂ)
      (U X₁ Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (V : EinsteinTensor ![1, 1] ![2, 2] ℂ)
      (X₂ Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (D δD X Y : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (ε_A ε_D : ℝ),
      einsteinProd A X = D ∧
      (∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z) ∧
      D ≠ 0 ∧
      einsteinProd (A + δA) Y = D + δD ∧
      δA = einsteinProd U (einsteinProd B V) ∧
      U = X₁ + Y₁ ∧ ColsInColSpace A X₁ ∧ ColsOrthogonalToColSpace A Y₁ ∧
      conjTranspose V = X₂ + Y₂ ∧
      ColsInColSpace (conjTranspose A) X₂ ∧ ColsOrthogonalToColSpace (conjTranspose A) Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
        (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
        einsteinProd X₁ B ∧
      einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
        (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
        conjTranspose (auxTensorE Y₁) ∧
      einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
        (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) ∧
      einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
        auxTensorE Y₂ ∧
      frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm D ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm B ∧
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) <
        frobeniusNorm (Y - X) / frobeniusNorm X := by
  let A := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let D := A
  let X := A
  let H := basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let Y := A + H
  refine ⟨A, 0, 0, 0, 0, 0, 0, 0, 0, D, 0, X, Y, 0, 0, ?_⟩
  obtain ⟨hAX, hX_min, hD_ne⟩ := basisTensor22_00_setup
  have hAH : einsteinProd A H = 0 := by
    ext i k
    rw [einsteinProd_entry, zero_entry]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [basisTensor22_entry, basisTensor22_entry]
    by_cases hj : j = idx22 0 0 (by decide) (by decide)
    · have hne : idx22 0 0 (by decide) (by decide) ≠ idx22 1 0 (by decide) (by decide) := by
        intro heq
        have h0 := congrArg (fun v ↦ (v 0 : ℕ)) heq
        simp [idx22_0] at h0
      simp [hj, hne]
    · simp [hj]
  have hPert : einsteinProd (A + 0) Y = D + 0 := by
    rw [add_zero]; dsimp only [Y]; rw [einsteinProd_add, hAX, hAH, add_zero]
  have hX_norm : frobeniusNorm X = 1 := frobeniusNorm_basisTensor22 0 0 0 0 _ _ _ _
  have hYX_norm : frobeniusNorm (Y - X) = 1 := by
    dsimp only [X, Y]
    rw [add_sub_cancel_left]
    exact frobeniusNorm_basisTensor22 1 0 0 0 _ _ _ _
  refine ⟨hAX, hX_min, hD_ne, hPert, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact colsInColSpace_zero A
  · exact colsOrthogonalToColSpace_zero A
  · simp
  · exact colsInColSpace_zero (conjTranspose A)
  · exact colsOrthogonalToColSpace_zero (conjTranspose A)
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [hX_norm, hYX_norm]; norm_num

/-- Hypothesis-sharpness counterexample for minimum-norm optimality of the unperturbed solution `X`
even when the perturbed solution `Y` has minimum Frobenius norm: with `A = P_{00,00}`,
`D = P_{00,00} ≠ 0`, `B = 0`, `X₁ = Y₁ = X₂ = Y₂ = 0`, `δA = 0`, `δD = 0`, `ε_A = 0`, `ε_D = 0`,
non-minimal unperturbed solution `X = D + P_{10,00}`, and minimum-norm perturbed solution `Y = D`,
all remaining hypotheses hold, yet `0 < ‖Y - X‖ / ‖X‖` while the upper bound evaluates to `0`. -/
theorem exists_sensitivity_counterexample_non_minimal_unperturbed_solution :
    ∃ (A δA : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (B : EinsteinTensor ![1, 1] ![1, 1] ℂ)
      (U X₁ Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (V : EinsteinTensor ![1, 1] ![2, 2] ℂ)
      (X₂ Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (D δD X Y : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (ε_A ε_D : ℝ),
      einsteinProd A X = D ∧
      D ≠ 0 ∧
      einsteinProd (A + δA) Y = D + δD ∧
      (∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z) ∧
      δA = einsteinProd U (einsteinProd B V) ∧
      U = X₁ + Y₁ ∧ ColsInColSpace A X₁ ∧ ColsOrthogonalToColSpace A Y₁ ∧
      conjTranspose V = X₂ + Y₂ ∧
      ColsInColSpace (conjTranspose A) X₂ ∧ ColsOrthogonalToColSpace (conjTranspose A) Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd (auxTensorE Y₂) (mpInv B))
        (conjTranspose (auxTensorE Y₁))) Y₁) B = auxTensorE Y₂ ∧
      einsteinProd (einsteinProd (einsteinProd X₁ (conjTranspose (auxTensorE Y₁))) Y₁) B =
        einsteinProd X₁ B ∧
      einsteinProd (einsteinProd Y₁ (conjTranspose (auxTensorE Y₁))) Y₁ = Y₁ ∧
      einsteinProd (einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂))
        (auxTensorE Y₂)) (mpInv B)) (conjTranspose (auxTensorE Y₁)) =
        conjTranspose (auxTensorE Y₁) ∧
      einsteinProd (einsteinProd (einsteinProd B (conjTranspose Y₂)) (auxTensorE Y₂))
        (conjTranspose X₂) = einsteinProd B (conjTranspose X₂) ∧
      einsteinProd (einsteinProd (auxTensorE Y₂) (conjTranspose Y₂)) (auxTensorE Y₂) =
        auxTensorE Y₂ ∧
      frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm D ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm B ∧
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) <
        frobeniusNorm (Y - X) / frobeniusNorm X := by
  let A := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let D := A
  let H := basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let X := A + H
  let Y := A
  refine ⟨A, 0, 0, 0, 0, 0, 0, 0, 0, D, 0, X, Y, 0, 0, ?_⟩
  obtain ⟨hAY, hY_min_base, hD_ne⟩ := basisTensor22_00_setup
  have hAH : einsteinProd A H = 0 := by
    ext i k
    rw [einsteinProd_entry, zero_entry]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [basisTensor22_entry, basisTensor22_entry]
    by_cases hj : j = idx22 0 0 (by decide) (by decide)
    · have hne : idx22 0 0 (by decide) (by decide) ≠ idx22 1 0 (by decide) (by decide) := by
        intro heq
        have h0 := congrArg (fun v ↦ (v 0 : ℕ)) heq
        simp [idx22_0] at h0
      simp [hj, hne]
    · simp [hj]
  have hAX : einsteinProd A X = D := by
    dsimp only [X]; rw [einsteinProd_add, hAY, hAH, add_zero]
  have hPert : einsteinProd (A + 0) Y = D + 0 := by
    rw [add_zero]; exact hAY
  have hY_min : ∀ Z, einsteinProd (A + 0) Z = D + 0 → frobeniusNorm Y ≤ frobeniusNorm Z := by
    intro Z hZ; rw [add_zero] at hZ; exact hY_min_base Z hZ
  have hX_ne : X ≠ 0 := by
    rintro h0; rw [h0, einsteinProd_zero] at hAX; exact hD_ne hAX.symm
  have hX_pos : 0 < frobeniusNorm X := frobeniusNorm_pos_iff.mpr hX_ne
  have hYX_norm : frobeniusNorm (Y - X) = 1 := by
    have hsub : Y - X = -H := by dsimp only [X, Y]; abel
    rw [hsub, frobeniusNorm_neg]
    exact frobeniusNorm_basisTensor22 1 0 0 0 _ _ _ _
  refine ⟨hAX, hD_ne, hPert, hY_min, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact colsInColSpace_zero A
  · exact colsOrthogonalToColSpace_zero A
  · simp
  · exact colsInColSpace_zero (conjTranspose A)
  · exact colsOrthogonalToColSpace_zero (conjTranspose A)
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [hYX_norm]
    have hdiv : 0 < 1 / frobeniusNorm X := div_pos zero_lt_one hX_pos
    linarith

/-- Hypothesis-sharpness counterexample for omitting the six mixed Moore–Penrose Woodbury
cancellation conditions: with `A = P_{00,00}`, `D = P_{00,00} ≠ 0`, `δD = 0`, `ε_D = 0`,
`ε_A = 1/10`, `B = 10 • ℐ_{1×1}`, `X₁ = (1/10) • e_{00}`, `Y₁ = 0`, `X₂ = 0`, `Y₂ = 10 • e_{10}`,
and minimum-norm solutions `X` and `Y`, all norm bounds `‖X_i‖ ≤ ε_A ‖A‖`, `‖E_i‖ ≤ ε_A ‖A‖`,
`‖B†‖ ≤ ε_A ‖A‖`, and `‖δD‖ ≤ ε_D ‖D‖` hold, yet `‖Y - X‖ / ‖X‖ = 10 / √101 > 211 / 10000`. -/
theorem exists_sensitivity_counterexample_without_woodbury_cond :
    ∃ (A δA : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (B : EinsteinTensor ![1, 1] ![1, 1] ℂ)
      (U X₁ Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (V : EinsteinTensor ![1, 1] ![2, 2] ℂ)
      (X₂ Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ)
      (D δD X Y : EinsteinTensor ![2, 2] ![2, 2] ℂ)
      (ε_A ε_D : ℝ),
      einsteinProd A X = D ∧
      (∀ Z, einsteinProd A Z = D → frobeniusNorm X ≤ frobeniusNorm Z) ∧
      D ≠ 0 ∧
      einsteinProd (A + δA) Y = D + δD ∧
      (∀ Z, einsteinProd (A + δA) Z = D + δD → frobeniusNorm Y ≤ frobeniusNorm Z) ∧
      δA = einsteinProd U (einsteinProd B V) ∧
      U = X₁ + Y₁ ∧ ColsInColSpace A X₁ ∧ ColsOrthogonalToColSpace A Y₁ ∧
      conjTranspose V = X₂ + Y₂ ∧
      ColsInColSpace (conjTranspose A) X₂ ∧ ColsOrthogonalToColSpace (conjTranspose A) Y₂ ∧
      frobeniusNorm X₁ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm X₂ ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₁) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (auxTensorE Y₂) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm D ∧
      frobeniusNorm δD ≤ ε_D * frobeniusNorm B ∧
      (1 + ε_D) * frobeniusNorm A ^ 3 *
          (2 * ε_A ^ 2 * frobeniusNorm (mpInv A) +
            ε_A ^ 3 * frobeniusNorm A +
            ε_A ^ 4 * frobeniusNorm A ^ 2 * frobeniusNorm (mpInv A)) +
        ε_D * frobeniusNorm A * frobeniusNorm (mpInv A) <
        frobeniusNorm (Y - X) / frobeniusNorm X := by
  let A := basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let D := A
  let B : EinsteinTensor ![1, 1] ![1, 1] ℂ := (10 : ℂ) • identityTensor ![1, 1] ℂ
  let e00 : EinsteinTensor ![2, 2] ![1, 1] ℂ :=
    ⟨fun i _ ↦ if i = idx22 0 0 (by decide) (by decide) then 1 else 0⟩
  let e10 : EinsteinTensor ![2, 2] ![1, 1] ℂ :=
    ⟨fun i _ ↦ if i = idx22 1 0 (by decide) (by decide) then 1 else 0⟩
  let X₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ := ((1 / 10 : ℝ) : ℂ) • e00
  let Y₁ : EinsteinTensor ![2, 2] ![1, 1] ℂ := 0
  let X₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ := 0
  let Y₂ : EinsteinTensor ![2, 2] ![1, 1] ℂ := (10 : ℂ) • e10
  let U := X₁ + Y₁
  let V := conjTranspose (X₂ + Y₂)
  let δA := einsteinProd U (einsteinProd B V)
  let X := D
  let Y : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
    ((1 / 101 : ℝ) : ℂ) • basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
      ((10 / 101 : ℝ) : ℂ) • basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)
  let ε_A : ℝ := 1 / 10
  let ε_D : ℝ := 0
  refine ⟨A, δA, B, U, X₁, Y₁, V, X₂, Y₂, D, 0, X, Y, ε_A, ε_D, ?_⟩
  have h00_ne_10 : idx22 0 0 (by decide) (by decide) ≠ idx22 1 0 (by decide) (by decide) := by
    intro heq; have h0 := congrArg (fun v ↦ (v 0 : ℕ)) heq; simp [idx22_0] at h0
  have he00_norm : frobeniusNorm e00 = 1 := by
    rw [frobeniusNorm_eq_sqrt_sum_norm_sq, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · rw [Finset.sum_eq_single idx11]
      · simp [e00]
      · intro j _ hj; exact absurd (fin11_eq j idx11) hj
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [e00, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have he10_norm : frobeniusNorm e10 = 1 := by
    rw [frobeniusNorm_eq_sqrt_sum_norm_sq, Finset.sum_eq_single (idx22 1 0 (by decide) (by decide))]
    · rw [Finset.sum_eq_single idx11]
      · simp [e10]
      · intro j _ hj; exact absurd (fin11_eq j idx11) hj
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [e10, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have he10_sq : einsteinProd (conjTranspose e10) e10 = identityTensor ![1, 1] ℂ := by
    ext l₁ l₂
    rw [fin11_eq l₁ idx11, fin11_eq l₂ idx11, einsteinProd_entry, identityTensor_entry_self,
      Finset.sum_eq_single (idx22 1 0 (by decide) (by decide))]
    · simp [e10]
    · intro i _ hi; simp [e10, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hY₂_gram : einsteinProd (conjTranspose Y₂) Y₂ = (100 : ℂ) • identityTensor ![1, 1] ℂ := by
    dsimp only [Y₂]
    rw [conjTranspose_smul, smul_einsteinProd, einsteinProd_smul, smul_smul, he10_sq]
    congr 1; norm_num
  have hE₂_eq : auxTensorE Y₂ = ((1 / 10 : ℝ) : ℂ) • e10 := by
    rw [auxTensorE_def, hY₂_gram, mpInv_smul, mpInv_identityTensor, einsteinProd_smul,
      einsteinProd_identityTensor]
    dsimp only [Y₂]
    rw [smul_smul]
    congr 1; norm_num
  have hδA_eq :
      δA = (10 : ℂ) • basisTensor22 0 0 1 0 (by decide) (by decide) (by decide) (by decide) := by
    have hU' : U = ((1 / 10 : ℝ) : ℂ) • e00 := by dsimp only [U, X₁, Y₁]; rw [add_zero]
    have hV' : V = (10 : ℂ) • conjTranspose e10 := by
      dsimp only [V, X₂, Y₂]; rw [zero_add, conjTranspose_smul]; simp
    dsimp only [δA]
    rw [hU', hV']
    dsimp only [B]
    rw [smul_einsteinProd, einsteinProd_smul, smul_einsteinProd, einsteinProd_smul,
      identityTensor_einsteinProd]
    rw [show (10 : ℂ) • einsteinProd e00 ((10 : ℂ) • conjTranspose e10) =
      ((10 : ℂ) * 10) • einsteinProd e00 (conjTranspose e10) by
        rw [einsteinProd_smul, smul_smul]]
    rw [smul_smul]
    have hsc : ((1 / 10 : ℝ) : ℂ) * ((10 : ℂ) * (10 : ℂ)) = 10 := by norm_num
    rw [hsc]
    congr 1
    ext i j
    rw [einsteinProd_entry, basisTensor22_entry, Finset.sum_eq_single idx11]
    · simp only [e00, conjTranspose_entry, e10, apply_ite star, star_one, star_zero, mul_ite,
        mul_one, mul_zero]
      by_cases hi : i = idx22 0 0 (by decide) (by decide) <;>
        by_cases hj : j = idx22 1 0 (by decide) (by decide) <;> simp [hi, hj]
    · intro l _ hl; exact absurd (fin11_eq l idx11) hl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hS_entry : ∀ i j, (A + δA).entry i j =
      if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 0 0 (by decide) (by decide) then 1
      else if i = idx22 0 0 (by decide) (by decide) ∧ j = idx22 1 0 (by decide) (by decide) then 10
      else 0 := by
    intro i j
    rw [add_entry, hδA_eq, smul_entry, basisTensor22_entry, basisTensor22_entry]
    split_ifs with h1 h2
    · exfalso; exact h00_ne_10 (h1.2.symm.trans h2.2)
    · simp
    · simp
    · simp
  have hS_mpInv :
      mpInv (A + δA) =
        ((1 / 101 : ℝ) : ℂ) •
            basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          ((10 / 101 : ℝ) : ℂ) •
            basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide) := by
    set S := A + δA
    set T : EinsteinTensor ![2, 2] ![2, 2] ℂ :=
      ((1 / 101 : ℝ) : ℂ) •
          basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
        ((10 / 101 : ℝ) : ℂ) •
          basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)
    have hT_entry : ∀ j k, T.entry j k =
        if j = idx22 0 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
        then ((1 / 101 : ℝ) : ℂ)
        else if j = idx22 1 0 (by decide) (by decide) ∧ k = idx22 0 0 (by decide) (by decide)
        then ((10 / 101 : ℝ) : ℂ)
        else 0 := by
      intro j k
      simp only [T, add_entry, smul_entry, basisTensor22_entry]
      split_ifs with h1 h2 <;> simp_all [h00_ne_10.symm]
    have hST : einsteinProd S T =
        basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) := by
      ext i k
      rw [einsteinProd_entry, basisTensor22_entry]
      have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
          j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} : Finset _) →
          S.entry i j * T.entry j k = 0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hS_entry, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj.2), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hin,
        Finset.sum_pair h00_ne_10, hS_entry, hS_entry, hT_entry, hT_entry]
      by_cases hi : i = idx22 0 0 (by decide) (by decide) <;>
        by_cases hk : k = idx22 0 0 (by decide) (by decide)
      · simp [hi, hk, h00_ne_10.symm]; norm_num
      · simp [hi, hk]
      · simp [hi, hk]
      · simp [hi, hk]
    have hTS : einsteinProd T S =
        ((1 / 101 : ℝ) : ℂ) •
            basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          ((10 / 101 : ℝ) : ℂ) •
            basisTensor22 0 0 1 0 (by decide) (by decide) (by decide) (by decide) +
          ((10 / 101 : ℝ) : ℂ) •
            basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          ((100 / 101 : ℝ) : ℂ) •
            basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide) := by
      ext j k
      rw [einsteinProd_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
      · rw [hT_entry, hS_entry]
        simp only [add_entry, smul_entry, basisTensor22_entry]
        by_cases hj0 : j = idx22 0 0 (by decide) (by decide) <;>
          by_cases hj1 : j = idx22 1 0 (by decide) (by decide) <;>
          by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
          by_cases hk1 : k = idx22 1 0 (by decide) (by decide) <;>
          simp_all [h00_ne_10.symm] <;> norm_num
      · intro i _ hi
        rw [hS_entry, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hi), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hIsMP : IsMoorePenroseTensor S T := by
      rw [isMoorePenroseTensor_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hST]
        ext i k
        rw [einsteinProd_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
        · rw [basisTensor22_entry, hS_entry, hS_entry]
          by_cases hi : i = idx22 0 0 (by decide) (by decide) <;> simp [hi]
        · intro j _ hj; rw [basisTensor22_entry]; simp [hj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [hTS]
        ext i k
        rw [einsteinProd_entry]
        have hinT : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
            j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} :
              Finset _) →
            (((1 / 101 : ℝ) : ℂ) •
                  basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
                ((10 / 101 : ℝ) : ℂ) •
                  basisTensor22 0 0 1 0 (by decide) (by decide) (by decide) (by decide) +
                ((10 / 101 : ℝ) : ℂ) •
                  basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide) +
                ((100 / 101 : ℝ) : ℂ) •
                  basisTensor22 1 0 1 0 (by decide) (by decide) (by decide) (by decide)).entry i j *
              T.entry j k = 0 := by
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hT_entry, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hj.1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hj.2), mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ
          {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hinT,
          Finset.sum_pair h00_ne_10, hT_entry, hT_entry, hT_entry]
        simp only [add_entry, smul_entry, basisTensor22_entry]
        by_cases hi0 : i = idx22 0 0 (by decide) (by decide)
        · subst hi0; by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
            simp [hk0, h00_ne_10, h00_ne_10.symm]; norm_num
        · by_cases hi1 : i = idx22 1 0 (by decide) (by decide)
          · subst hi1; by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
              simp [hk0, h00_ne_10, h00_ne_10.symm]; norm_num
          · by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
              simp [hi0, hi1, hk0, h00_ne_10]
      · rw [hST, basisTensor22_conjTranspose]
      · rw [hTS]
        ext j k
        simp only [conjTranspose_entry, add_entry, smul_entry, basisTensor22_entry]
        simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal]
        by_cases hj0 : j = idx22 0 0 (by decide) (by decide) <;>
          by_cases hj1 : j = idx22 1 0 (by decide) (by decide) <;>
          by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
          by_cases hk1 : k = idx22 1 0 (by decide) (by decide) <;>
          simp [hj0, hj1, hk0, hk1, h00_ne_10, h00_ne_10.symm]
    exact mpInv_eq_iff_isMoorePenroseTensor.mpr hIsMP
  have hY_eq_mp : Y = einsteinProd (mpInv (A + δA)) (D + 0) := by
    rw [add_zero, hS_mpInv]
    ext j k
    rw [einsteinProd_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · simp only [Y, D, A, add_entry, smul_entry, basisTensor22_entry]
      by_cases hj0 : j = idx22 0 0 (by decide) (by decide) <;>
        by_cases hj1 : j = idx22 1 0 (by decide) (by decide) <;>
        by_cases hk0 : k = idx22 0 0 (by decide) (by decide) <;>
        simp [hj0, hj1, hk0, h00_ne_10, h00_ne_10.symm]
    · intro i _ hi
      simp [D, A, basisTensor22_entry, hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  obtain ⟨hAX, hX_min, hD_ne⟩ := basisTensor22_00_setup
  have hPert : einsteinProd (A + δA) Y = D + 0 := by
    rw [hY_eq_mp, ← einsteinProd_assoc, add_zero]
    rw [show einsteinProd (A + δA) (mpInv (A + δA)) =
        basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) by
      rw [hS_mpInv]
      ext i k
      rw [einsteinProd_entry]
      have hin : ∀ j ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
          j ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} : Finset _) →
          (A + δA).entry i j *
            (((1 / 101 : ℝ) : ℂ) •
                basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
              ((10 / 101 : ℝ) : ℂ) •
                basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)).entry j k =
            0 := by
        intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hS_entry, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj.2), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hin,
        Finset.sum_pair h00_ne_10, hS_entry, hS_entry]
      simp only [add_entry, smul_entry, basisTensor22_entry]
      by_cases hi : i = idx22 0 0 (by decide) (by decide) <;>
        by_cases hk : k = idx22 0 0 (by decide) (by decide) <;>
        simp [hi, hk, h00_ne_10, h00_ne_10.symm]; norm_num]
    exact basisTensor22_sq 0 0 (by decide) (by decide)
  have hY_min : ∀ Z, einsteinProd (A + δA) Z = D + 0 → frobeniusNorm Y ≤ frobeniusNorm Z := by
    intro Z hZ
    rw [hY_eq_mp]
    exact frobeniusNorm_mpInv_einsteinProd_le hZ
  have hX₁_col : ColsInColSpace A X₁ := by
    refine colsInColSpace_iff_exists_einsteinProd.mpr ⟨X₁, ?_⟩
    ext i l
    rw [einsteinProd_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · simp only [A, X₁, smul_entry, basisTensor22_entry, e00]
      by_cases hi : i = idx22 0 0 (by decide) (by decide) <;> simp [hi]
    · intro j _ hj; simp [A, basisTensor22_entry, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hY₂_orth : ColsOrthogonalToColSpace (conjTranspose A) Y₂ := by
    rw [colsOrthogonalToColSpace_iff_einsteinProd_conjTranspose_eq_zero,
      conjTranspose_conjTranspose]
    ext i l
    rw [einsteinProd_entry, zero_entry, Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
    · simp [A, Y₂, basisTensor22_entry, e10, h00_ne_10]
    · intro j _ hj; simp [A, basisTensor22_entry, hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hNormA : frobeniusNorm A = 1 := frobeniusNorm_basisTensor22 0 0 0 0 _ _ _ _
  have hNormAp : frobeniusNorm (mpInv A) = 1 := by
    dsimp only [A]; rw [basisTensor22_mpInv]; exact hNormA
  have hNormBp : frobeniusNorm (mpInv B) ≤ ε_A * frobeniusNorm A := by
    dsimp only [B]; rw [mpInv_smul, mpInv_identityTensor, frobeniusNorm_smul,
      frobeniusNorm_identityTensor_11, hNormA]
    norm_num [ε_A]
  have hX_norm : frobeniusNorm X = 1 := hNormA
  have hYX_norm : frobeniusNorm (Y - X) = Real.sqrt (100 / 101) := by
    have hsub : Y - X =
        ((-100 / 101 : ℝ) : ℂ) •
            basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
          ((10 / 101 : ℝ) : ℂ) •
            basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide) := by
      ext i j
      simp only [Y, X, D, A, sub_entry, add_entry, smul_entry, basisTensor22_entry]
      by_cases hi0 : i = idx22 0 0 (by decide) (by decide) <;>
        by_cases hi1 : i = idx22 1 0 (by decide) (by decide) <;>
        by_cases hj0 : j = idx22 0 0 (by decide) (by decide) <;>
        simp [hi0, hi1, hj0, h00_ne_10, h00_ne_10.symm] <;> norm_num
    rw [frobeniusNorm_eq_sqrt_sum_norm_sq, hsub]
    have hsum_i :
        (∑ i : (m : Fin 2) → Fin (![2, 2] m),
          ∑ j : (m : Fin 2) → Fin (![2, 2] m),
            ‖(((-100 / 101 : ℝ) : ℂ) •
                basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
              ((10 / 101 : ℝ) : ℂ) •
                basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)).entry
                i j‖ ^ 2) =
          100 / 101 := by
      have hin : ∀ i ∈ (Finset.univ : Finset ((m : Fin 2) → Fin (![2, 2] m))),
          i ∉ ({idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)} : Finset _) →
          (∑ j : (m : Fin 2) → Fin (![2, 2] m),
            ‖(((-100 / 101 : ℝ) : ℂ) •
                basisTensor22 0 0 0 0 (by decide) (by decide) (by decide) (by decide) +
              ((10 / 101 : ℝ) : ℂ) •
                basisTensor22 1 0 0 0 (by decide) (by decide) (by decide) (by decide)).entry
                i j‖ ^ 2) = 0 := by
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [basisTensor22_entry, hi.1, hi.2]
      rw [← Finset.sum_subset (Finset.subset_univ
        {idx22 0 0 (by decide) (by decide), idx22 1 0 (by decide) (by decide)}) hin,
        Finset.sum_pair h00_ne_10,
        Finset.sum_eq_single (idx22 0 0 (by decide) (by decide)),
        Finset.sum_eq_single (idx22 0 0 (by decide) (by decide))]
      · simp only [add_entry, smul_entry, basisTensor22_entry, smul_eq_mul,
          h00_ne_10, h00_ne_10.symm, ↓reduceIte, and_self, false_and, mul_one, mul_zero,
          add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      · intro j _ hj; simp [basisTensor22_entry, hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j _ hj; simp [basisTensor22_entry, hj]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum_i]
  refine ⟨hAX, hX_min, hD_ne, hPert, hY_min, rfl, rfl, hX₁_col, ?_, ?_, ?_, hY₂_orth,
    ?_, ?_, ?_, ?_, hNormBp, ?_, ?_, ?_⟩
  · simp [Y₁]
  · simp [V]
  · simp [X₂]
  · dsimp only [X₁]; rw [frobeniusNorm_smul, he00_norm, hNormA]; norm_num [ε_A]
  · simp [X₂, hNormA, ε_A]
  · simp [Y₁, hNormA, ε_A]
  · rw [hE₂_eq, frobeniusNorm_smul, he10_norm, hNormA]; norm_num [ε_A]
  · simp [ε_D]
  · simp [ε_D]
  · dsimp only [X]
    rw [hNormA, hNormAp, hYX_norm, div_one]
    norm_num [ε_A, ε_D]
    rw [← Real.sqrt_div (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)


end SensitivityCounterexamples

end Papers.arxiv_2007_01816
