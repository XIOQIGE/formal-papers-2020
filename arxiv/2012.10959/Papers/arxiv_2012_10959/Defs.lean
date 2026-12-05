module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Kun Wang, Xin Wang,
   "Physical Implementability of Linear Maps and Its Application in Error Mitigation",
   arXiv:2012.10959 (v1), https://arxiv.org/abs/2012.10959v1, DOI:
   https://doi.org/10.22331/q-2021-12-07-600. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Preliminaries and Physical Implementability Definition

Section 2.1 and Section 3.1 of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`).

## Main declarations

- Superoperator predicates (`IsHP`, `IsPositive`, `IsCP`, `IsTP`, `IsTN`, `IsCPTP`, `IsCPTN`,
  `IsHPTP`) and bridges to `Matrix.IsCompletelyPositive`, `Matrix.IsTracePreserving`, and
  `Matrix.IsCPTP` on endomorphisms.
- Standard channels (`unitaryChannel`, `constantChannel`, `completelyDepolarizingChannel`).
- Quasiprobability decomposition cost and physical implementability (`quasiprobCostSet`, `gamma`,
  `nu`) together with basic lower/upper bounds.

## Source correspondence

- Section 2.1: linear map classes (`IsHP`, `IsPositive`, `IsCP`, `IsTP`, `IsTN`, `IsCPTP`,
  `IsCPTN`, `IsHPTP`), unitary channels, constant channels, and the completely depolarizing
  channel.
-  (Section 3.1): `quasiprobCostSet`, `gamma`, `nu`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2012_10959

/-! ### Linear map predicates -/

section UnboundedPredicates

variable {A B C : Type*}

/-- Conjugating a linear map `Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ` to `CStarMatrix`. -/
def toCStarLinearMap (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ :=
  CStarMatrix.ofMatrixₗ.toLinearMap ∘ₗ Φ ∘ₗ CStarMatrix.ofMatrixₗ.symm.toLinearMap

theorem toCStarLinearMap_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    toCStarLinearMap Φ =
      CStarMatrix.ofMatrixₗ.toLinearMap ∘ₗ Φ ∘ₗ CStarMatrix.ofMatrixₗ.symm.toLinearMap := by rfl

@[simp, grind =]
theorem toCStarLinearMap_apply (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (M : CStarMatrix A A ℂ) :
    toCStarLinearMap Φ M = CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm M)) := by rfl

/-- Hermitian preservation (`HP`) of a linear map: `Φ(X)` is Hermitian whenever `X` is. -/
def IsHP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, X.IsHermitian → (Φ X).IsHermitian

theorem isHP_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHP Φ = ∀ X : Matrix A A ℂ, X.IsHermitian → (Φ X).IsHermitian := by rfl

theorem isHP_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsHP Φ ↔ ∀ X : Matrix A A ℂ, X.IsHermitian → (Φ X).IsHermitian := by rfl

theorem IsHP.apply {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHP Φ) {X : Matrix A A ℂ}
    (hX : X.IsHermitian) : (Φ X).IsHermitian := hΦ X hX

/-- Positivity of a linear map: `Φ(X)` is positive semidefinite whenever `X` is. -/
def IsPositive (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).PosSemidef

theorem isPositive_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsPositive Φ = ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).PosSemidef := by rfl

theorem isPositive_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsPositive Φ ↔ ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).PosSemidef := by rfl

theorem IsPositive.apply {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsPositive Φ)
    {X : Matrix A A ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef := hΦ X hX

@[simp]
theorem isHP_id : IsHP (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := fun _ h ↦ h

theorem IsHP.comp {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΨ : IsHP Ψ) (hΦ : IsHP Φ) :
    IsHP (Ψ ∘ₗ Φ) := fun X hX ↦ hΨ (Φ X) (hΦ X hX)

theorem IsHP.add {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHP Φ) (hΨ : IsHP Ψ) :
    IsHP (Φ + Ψ) := fun X hX ↦ (hΦ X hX).add (hΨ X hX)

theorem IsHP.neg {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHP Φ) :
    IsHP (-Φ) := fun X hX ↦ (hΦ X hX).neg

theorem IsHP.sub {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHP Φ) (hΨ : IsHP Ψ) :
    IsHP (Φ - Ψ) := fun X hX ↦ (hΦ X hX).sub (hΨ X hX)

theorem IsHP.smul_real {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHP Φ) (c : ℝ) :
    IsHP ((c : ℂ) • Φ) := fun X hX ↦ by
  rw [LinearMap.smul_apply, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, (hΦ X hX).eq]

theorem IsHP.sum_real {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (O : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (hO : ∀ i ∈ s, IsHP (O i)) :
    IsHP (∑ i ∈ s, (c i : ℂ) • O i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsHP]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hO i (Finset.mem_insert_self i s)).smul_real (c i)).add
      (ih fun j hj ↦ hO j (Finset.mem_insert_of_mem hj))

/-- Any Hermitian-preserving linear map commutes with conjugate transposition. -/
theorem IsHP.map_conjTranspose {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHP Φ)
    (Z : Matrix A A ℂ) : Φ Zᴴ = (Φ Z)ᴴ := by
  let H₁ : Matrix A A ℂ := (1 / 2 : ℂ) • (Z + Zᴴ)
  let H₂ : Matrix A A ℂ := (-Complex.I / 2 : ℂ) • (Z - Zᴴ)
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_one, map_ofNat]
    dsimp; ring
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_neg, Complex.conj_I,
      map_ofNat]
    dsimp; ring
  have hZ : Z = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (norm := ring_nf) ((Z i j - Zᴴ i j) / 2) * Complex.I_sq
  have hZs : Zᴴ = H₁ - Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination (norm := ring_nf) ((Zᴴ i j - Z i j) / 2) * Complex.I_sq
  calc Φ Zᴴ = Φ (H₁ - Complex.I • H₂) := by rw [hZs]
    _ = Φ H₁ - Complex.I • Φ H₂ := by rw [map_sub Φ H₁ _, map_smul Φ Complex.I H₂]
    _ = (Φ H₁)ᴴ + (-Complex.I) • (Φ H₂)ᴴ := by
        rw [(hΦ H₁ hH₁).eq, (hΦ H₂ hH₂).eq, neg_smul, sub_eq_add_neg]
    _ = (Φ (H₁ + Complex.I • H₂))ᴴ := by
        rw [map_add Φ H₁ _, map_smul Φ Complex.I H₂, Matrix.conjTranspose_add,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I]
    _ = (Φ Z)ᴴ := by rw [← hZ]

end UnboundedPredicates

section MapPredicates

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Complete positivity (`CP`) of a linear map between finite-dimensional matrix spaces. -/
def IsCP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix A A ℂ)),
    0 ≤ M → 0 ≤ M.map (toCStarLinearMap Φ)

theorem isCP_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCP Φ = ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix A A ℂ)),
      0 ≤ M → 0 ≤ M.map (toCStarLinearMap Φ) := by rfl

theorem isCP_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsCP Φ ↔ ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix A A ℂ)),
      0 ≤ M → 0 ≤ M.map (toCStarLinearMap Φ) := by rfl

theorem IsCP.apply {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCP Φ) (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix A A ℂ)) (hM : 0 ≤ M) :
    0 ≤ M.map (toCStarLinearMap Φ) := hΦ k M hM

/-- For endomorphisms on `Matrix A A ℂ`, `IsCP` coincides with `Matrix.IsCompletelyPositive`. -/
theorem isCP_end_iff_isCompletelyPositive (Φ : Module.End ℂ (Matrix A A ℂ)) :
    IsCP Φ ↔ Matrix.IsCompletelyPositive Φ := by rfl

/-- Trace preservation (`TP`) of a linear map: `Tr(Φ(X)) = Tr(X)` for all `X`. -/
def IsTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, (Φ X).trace = X.trace

theorem isTP_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTP Φ = ∀ X : Matrix A A ℂ, (Φ X).trace = X.trace := by rfl

theorem isTP_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsTP Φ ↔ ∀ X : Matrix A A ℂ, (Φ X).trace = X.trace := by rfl

theorem IsTP.apply {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTP Φ) (X : Matrix A A ℂ) :
    (Φ X).trace = X.trace := hΦ X

/-- For endomorphisms on `Matrix A A ℂ`, `IsTP` coincides with `Matrix.IsTracePreserving`. -/
theorem isTP_end_iff_isTracePreserving (Φ : Module.End ℂ (Matrix A A ℂ)) :
    IsTP Φ ↔ Matrix.IsTracePreserving Φ := by rfl

/-- If `Φ : M_A(ℂ) →ₗ[ℂ] M_B(ℂ)` is trace-preserving and `A` is nonempty, then `B` is nonempty. -/
theorem nonempty_codomain_of_isTP [Nonempty A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hTP : IsTP Φ) : Nonempty B := by
  classical
  by_contra hB
  have : IsEmpty B := not_nonempty_iff.mp hB
  have h1 := hTP (1 : Matrix A A ℂ)
  have h0 : (Φ 1).trace = 0 := by simp [Matrix.trace]
  rw [h0, Matrix.trace_one] at h1
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h1.symm

/-- Trace non-increasing (`TN`) property on positive semidefinite operators (`Tr(Φ(X)) ≤ Tr(X)`
for all `X ≥ 0` in `ComplexOrder`). -/
def IsTN (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace

theorem isTN_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTN Φ = ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace := by rfl

theorem isTN_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsTN Φ ↔ ∀ X : Matrix A A ℂ, X.PosSemidef → (Φ X).trace ≤ X.trace := by rfl

theorem IsTN.apply {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTN Φ) {X : Matrix A A ℂ}
    (hX : X.PosSemidef) : (Φ X).trace ≤ X.trace := hΦ X hX

/-- Completely positive and trace-preserving (`CPTP`, quantum channel). -/
def IsCPTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCP Φ ∧ IsTP Φ

theorem isCPTP_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTP Φ = (IsCP Φ ∧ IsTP Φ) := by rfl

theorem isCPTP_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsCPTP Φ ↔ IsCP Φ ∧ IsTP Φ := by rfl

theorem IsCPTP.isCP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsCP Φ := hΦ.1

theorem IsCPTP.isTP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsTP Φ := hΦ.2

/-- For endomorphisms on `Matrix A A ℂ`, `IsCPTP` coincides with `Matrix.IsCPTP`. -/
theorem isCPTP_end_iff (Φ : Module.End ℂ (Matrix A A ℂ)) :
    IsCPTP Φ ↔ Matrix.IsCPTP Φ := by rfl

/-- Completely positive and trace non-increasing (`CPTN`, quantum subchannel). -/
def IsCPTN (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsCP Φ ∧ IsTN Φ

theorem isCPTN_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTN Φ = (IsCP Φ ∧ IsTN Φ) := by rfl

theorem isCPTN_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsCPTN Φ ↔ IsCP Φ ∧ IsTN Φ := by rfl

theorem IsCPTN.isCP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ) : IsCP Φ := hΦ.1

theorem IsCPTN.isTN {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTN Φ) : IsTN Φ := hΦ.2

/-- Hermitian- and trace-preserving (`HPTP`) linear map. -/
def IsHPTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  IsHP Φ ∧ IsTP Φ

theorem isHPTP_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHPTP Φ = (IsHP Φ ∧ IsTP Φ) := by rfl

theorem isHPTP_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    IsHPTP Φ ↔ IsHP Φ ∧ IsTP Φ := by rfl

theorem IsHPTP.isHP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) : IsHP Φ := hΦ.1

theorem IsHPTP.isTP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) : IsTP Φ := hΦ.2

@[simp]
theorem isCP_id : IsCP (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :=
  Matrix.isCompletelyPositive_id

@[simp]
theorem isTP_id : IsTP (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := fun _ ↦ rfl

@[simp]
theorem isCPTP_id : IsCPTP (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :=
  ⟨isCP_id, isTP_id⟩

@[simp]
theorem isHPTP_id : IsHPTP (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :=
  ⟨isHP_id, isTP_id⟩

theorem IsTP.isTN {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsTP Φ) : IsTN Φ :=
  fun X _ ↦ (hΦ X).le

theorem IsCPTP.isCPTN {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsCPTN Φ :=
  ⟨hΦ.1, hΦ.2.isTN⟩

theorem IsCP.comp {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΨ : IsCP Ψ) (hΦ : IsCP Φ) :
    IsCP (Ψ ∘ₗ Φ) := fun k M hM ↦ by
  have hmap : M.map (toCStarLinearMap (Ψ ∘ₗ Φ)) =
      (M.map (toCStarLinearMap Φ)).map (toCStarLinearMap Ψ) := by ext; rfl
  exact hmap ▸ hΨ k _ (hΦ k M hM)

theorem IsTP.comp {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΨ : IsTP Ψ) (hΦ : IsTP Φ) :
    IsTP (Ψ ∘ₗ Φ) := fun X ↦ (hΨ (Φ X)).trans (hΦ X)

theorem IsCPTP.comp {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΨ : IsCPTP Ψ) (hΦ : IsCPTP Φ) :
    IsCPTP (Ψ ∘ₗ Φ) := ⟨hΨ.1.comp hΦ.1, hΨ.2.comp hΦ.2⟩

theorem IsHPTP.comp {Ψ : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ}
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΨ : IsHPTP Ψ) (hΦ : IsHPTP Φ) :
    IsHPTP (Ψ ∘ₗ Φ) := ⟨hΨ.1.comp hΦ.1, hΨ.2.comp hΦ.2⟩

theorem IsCP.add {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCP Φ) (hΨ : IsCP Ψ) :
    IsCP (Φ + Ψ) := fun k M hM ↦ by
  have hmap : M.map (toCStarLinearMap (Φ + Ψ)) =
      M.map (toCStarLinearMap Φ) + M.map (toCStarLinearMap Ψ) := by ext; rfl
  exact hmap ▸ add_nonneg (hΦ k M hM) (hΨ k M hM)

theorem IsCP.smul {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCP Φ)
    {c : ℝ} (hc : 0 ≤ c) : IsCP (c • Φ) := fun k M hM ↦ by
  have hmap : M.map (toCStarLinearMap (c • Φ)) = c • M.map (toCStarLinearMap Φ) := by ext; rfl
  exact hmap ▸ smul_nonneg hc (hΦ k M hM)

theorem IsCP.smul_complex {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCP Φ)
    {c : ℝ} (hc : 0 ≤ c) : IsCP ((c : ℂ) • Φ) := by
  have heq : (c : ℂ) • Φ = c • Φ := by ext X i j; simp [Complex.real_smul]
  exact heq ▸ hΦ.smul hc

theorem IsCP.sum_nonneg {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (O : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (hO : ∀ i ∈ s, IsCP (O i)) :
    IsCP (∑ i ∈ s, (c i : ℂ) • O i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro k M _
    have hmap : M.map (toCStarLinearMap (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) = 0 := by
      ext; rfl
    exact hmap ▸ le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hO i (Finset.mem_insert_self i s)).smul_complex
      (hc i (Finset.mem_insert_self i s))).add
      (ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hO j (Finset.mem_insert_of_mem hj)))

theorem IsTP.affine_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (hsum : ∑ i ∈ s, c i = 1)
    (O : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) (hO : ∀ i ∈ s, IsTP (O i)) :
    IsTP (∑ i ∈ s, c i • O i) := fun X ↦ by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]
  calc ∑ i ∈ s, c i * (O i X).trace = ∑ i ∈ s, c i * X.trace :=
        Finset.sum_congr rfl fun i hi ↦ congrArg (c i * ·) (hO i hi X)
    _ = (∑ i ∈ s, c i) * X.trace := (Finset.sum_mul s c X.trace).symm
    _ = X.trace := by rw [hsum, one_mul]

/-- Convex combinations of CPTP maps are CPTP. -/
theorem IsCPTP.convex_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hsum : ∑ i ∈ s, c i = 1) (O : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ))
    (hO : ∀ i ∈ s, IsCPTP (O i)) :
    IsCPTP (∑ i ∈ s, (c i : ℂ) • O i) := by
  refine ⟨IsCP.sum_nonneg s c hc O fun i hi ↦ (hO i hi).1,
    IsTP.affine_sum s (fun i ↦ (c i : ℂ)) ?_ O fun i hi ↦ (hO i hi).2⟩
  rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- Two-term convex combinations of CPTP maps are CPTP. -/
theorem IsCPTP.convex_add {O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (h₁ : IsCPTP O₁) (h₂ : IsCPTP O₂) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht : t₁ + t₂ = 1) : IsCPTP ((t₁ : ℂ) • O₁ + (t₂ : ℂ) • O₂) :=
  ⟨(h₁.1.smul_complex ht₁).add (h₂.1.smul_complex ht₂), fun X ↦ by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, h₁.2 X, h₂.2 X, ← add_mul, ← Complex.ofReal_add, ht, Complex.ofReal_one,
      one_mul]⟩

end MapPredicates

/-! ### Standard quantum channels -/

section StandardChannels

/-- The unitary channel `ρ ↦ U ρ Uᴴ` for `U : Matrix.unitaryGroup A ℂ`. -/
def unitaryChannel {A : Type*} [Fintype A] [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun ρ := (U : Matrix A A ℂ) * ρ * (U : Matrix A A ℂ)ᴴ
  map_add' ρ₁ ρ₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem unitaryChannel_def {A : Type*} [Fintype A] [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) :
    ⇑(unitaryChannel U) = fun ρ ↦ (U : Matrix A A ℂ) * ρ * (U : Matrix A A ℂ)ᴴ := by rfl

@[simp, grind =]
theorem unitaryChannel_apply {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) (ρ : Matrix A A ℂ) :
    unitaryChannel U ρ = (U : Matrix A A ℂ) * ρ * (U : Matrix A A ℂ)ᴴ := by rfl

@[simp]
theorem unitaryChannel_one {A : Type*} [Fintype A] [DecidableEq A] :
    unitaryChannel (1 : Matrix.unitaryGroup A ℂ) = LinearMap.id := by
  ext ρ i j; simp

theorem unitaryChannel_mul {A : Type*} [Fintype A] [DecidableEq A]
    (U V : Matrix.unitaryGroup A ℂ) :
    unitaryChannel (U * V) = unitaryChannel U ∘ₗ unitaryChannel V := by
  ext ρ i j
  simp only [unitaryChannel_apply, LinearMap.comp_apply, Submonoid.coe_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

@[simp]
theorem unitaryChannel_star_comp {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) :
    unitaryChannel (star U) ∘ₗ unitaryChannel U = LinearMap.id := by
  rw [← unitaryChannel_mul, Unitary.star_mul_self, unitaryChannel_one]

@[simp]
theorem unitaryChannel_comp_star {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) :
    unitaryChannel U ∘ₗ unitaryChannel (star U) = LinearMap.id := by
  rw [← unitaryChannel_mul, Unitary.mul_star_self, unitaryChannel_one]

/-- Constant quantum map `ρ ↦ Tr(ρ) • σ` mapping every state to `σ`. -/
def constantChannel {A B : Type*} [Fintype A] (σ : Matrix B B ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := ρ.trace • σ
  map_add' _ _ := by rw [Matrix.trace_add, add_smul]
  map_smul' _ _ := by rw [Matrix.trace_smul, smul_eq_mul, mul_smul]; rfl

theorem constantChannel_def {A B : Type*} [Fintype A] (σ : Matrix B B ℂ) :
    ⇑(constantChannel (A := A) σ) = fun ρ ↦ ρ.trace • σ := by rfl

@[simp, grind =]
theorem constantChannel_apply {A B : Type*} [Fintype A] (σ : Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    constantChannel (A := A) σ ρ = ρ.trace • σ := by rfl

/-- The completely depolarizing channel `ρ ↦ (Tr ρ / d_B) • I_B` from `A` to `B`. -/
def completelyDepolarizingChannel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := (ρ.trace / (Fintype.card B : ℂ)) • (1 : Matrix B B ℂ)
  map_add' ρ₁ ρ₂ := by rw [Matrix.trace_add, add_div, add_smul]
  map_smul' c ρ := by
    rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_smul]; rfl

theorem completelyDepolarizingChannel_def {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] :
    ⇑(completelyDepolarizingChannel (A := A) (B := B)) =
      fun ρ ↦ (ρ.trace / (Fintype.card B : ℂ)) • (1 : Matrix B B ℂ) := by rfl

@[simp, grind =]
theorem completelyDepolarizingChannel_apply {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (ρ : Matrix A A ℂ) :
    completelyDepolarizingChannel (A := A) (B := B) ρ =
      (ρ.trace / (Fintype.card B : ℂ)) • (1 : Matrix B B ℂ) := by rfl

end StandardChannels

/-! ### Physical implementability measure -/

section Measure

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Set of $\ell_1$-norms $\sum_\alpha |\eta_\alpha|$ of CPTP quasiprobability decompositions
$\Phi = \sum_\alpha \eta_\alpha \mathcal{O}_\alpha$ (`eq:implementability`). -/
def quasiprobCostSet (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Set ℝ :=
  {r : ℝ | ∃ (m : ℕ) (η : Fin m → ℝ) (O : Fin m → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)),
    (∀ i, IsCPTP (O i)) ∧ Φ = ∑ i, (η i : ℂ) • O i ∧ r = ∑ i, |η i|}

theorem quasiprobCostSet_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    quasiprobCostSet Φ =
      {r : ℝ | ∃ (m : ℕ) (η : Fin m → ℝ) (O : Fin m → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)),
        (∀ i, IsCPTP (O i)) ∧ Φ = ∑ i, (η i : ℂ) • O i ∧ r = ∑ i, |η i|} := by rfl

theorem mem_quasiprobCostSet_iff {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {r : ℝ} :
    r ∈ quasiprobCostSet Φ ↔
      ∃ (m : ℕ) (η : Fin m → ℝ) (O : Fin m → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)),
        (∀ i, IsCPTP (O i)) ∧ Φ = ∑ i, (η i : ℂ) • O i ∧ r = ∑ i, |η i| := by rfl

/-- Exponentiated physical implementability $\gamma(\Phi) = 2^{\nu(\Phi)}$ as the infimum of
quasiprobability $\ell_1$-costs over CPTP decompositions. -/
def gamma (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sInf (quasiprobCostSet Φ)

theorem gamma_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    gamma Φ = sInf (quasiprobCostSet Φ) := by rfl

/-- Physical implementability $\nu(\Phi) = \log_2 \gamma(\Phi)$ (`eq:implementability`). -/
def nu (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  Real.logb 2 (gamma Φ)

theorem nu_def (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    nu Φ = Real.logb 2 (gamma Φ) := by rfl

theorem bddBelow_quasiprobCostSet (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    BddBelow (quasiprobCostSet Φ) :=
  ⟨0, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩

theorem gamma_nonneg (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : 0 ≤ gamma Φ :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem gamma_le_of_mem {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {r : ℝ}
    (hr : r ∈ quasiprobCostSet Φ) : gamma Φ ≤ r :=
  csInf_le (bddBelow_quasiprobCostSet Φ) hr

theorem one_le_of_mem_quasiprobCostSet [Nonempty A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hTP : IsTP Φ) {r : ℝ} (hr : r ∈ quasiprobCostSet Φ) : 1 ≤ r := by
  classical
  rcases hr with ⟨m, η, O, hO, hdecomp, rfl⟩
  let a₀ : A := Classical.arbitrary A
  let E : Matrix A A ℂ := Matrix.single a₀ a₀ 1
  have hEtr : E.trace = 1 := Matrix.trace_single_eq_same a₀ (1 : ℂ)
  have hsum_c : (∑ i : Fin m, (η i : ℂ)) = 1 := by
    have htr := congrArg Matrix.trace (congrArg (fun L ↦ L E) hdecomp)
    rw [hTP E, hEtr, LinearMap.sum_apply, Matrix.trace_sum] at htr
    have hOtr : ∀ i : Fin m, ((η i : ℂ) • O i E).trace = (η i : ℂ) := fun i ↦ by
      rw [Matrix.trace_smul, smul_eq_mul, (hO i).2 E, hEtr, mul_one]
    have htr' : (1 : ℂ) = ∑ i : Fin m, (η i : ℂ) := by
      simpa only [LinearMap.smul_apply, hOtr] using htr
    exact htr'.symm
  have hsum_r : ∑ i : Fin m, η i = 1 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hsum_c)
  calc (1 : ℝ) = ∑ i : Fin m, η i := hsum_r.symm
    _ ≤ ∑ i : Fin m, |η i| := Finset.sum_le_sum fun i _ ↦ le_abs_self (η i)

theorem one_le_gamma_of_isTP [Nonempty A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hTP : IsTP Φ) (hne : (quasiprobCostSet Φ).Nonempty) : 1 ≤ gamma Φ :=
  le_csInf hne fun _ hr ↦ one_le_of_mem_quasiprobCostSet hTP hr

theorem two_rpow_nu_eq_gamma {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hpos : 0 < gamma Φ) :
    (2 : ℝ) ^ nu Φ = gamma Φ := by
  rw [nu_def, Real.rpow_logb (by norm_num) (by norm_num) hpos]

theorem nu_nonneg_of_one_le_gamma {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (h1 : 1 ≤ gamma Φ) :
    0 ≤ nu Φ :=
  Real.logb_nonneg (by norm_num) h1

theorem gamma_le_one_of_isCPTP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) :
    gamma Φ ≤ 1 := by
  refine gamma_le_of_mem ⟨1, (fun _ ↦ 1), (fun _ ↦ Φ), fun _ ↦ hΦ, ?_, by simp⟩
  ext X i j; simp

theorem gamma_eq_one_of_isCPTP [Nonempty A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsCPTP Φ) : gamma Φ = 1 :=
  le_antisymm (gamma_le_one_of_isCPTP hΦ)
    (one_le_gamma_of_isTP hΦ.2 ⟨1, 1, (fun _ ↦ 1), (fun _ ↦ Φ), fun _ ↦ hΦ,
      by ext X i j; simp, by simp⟩)

theorem nu_eq_zero_of_isCPTP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) :
    nu Φ = 0 := by
  by_cases hne : Nonempty A
  · rw [nu_def, gamma_eq_one_of_isCPTP hΦ, Real.logb_one]
  · have : IsEmpty A := not_nonempty_iff.mp hne
    have h0mem : (0 : ℝ) ∈ quasiprobCostSet Φ := by
      refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_, by simp⟩
      ext X b₁ b₂
      have hX : X = 0 := by ext a; exact isEmptyElim a
      simp [hX]
    have hgamma0 : gamma Φ = 0 := le_antisymm (gamma_le_of_mem h0mem) (gamma_nonneg Φ)
    rw [nu_def, hgamma0, Real.logb_zero]

end Measure

end Papers.arxiv_2012_10959
