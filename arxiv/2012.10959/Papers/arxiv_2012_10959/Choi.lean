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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2012_10959.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Choi–Jamiołkowski Isomorphism, Tensor Products, and Invertible CPTP Maps

Section 2.1 (Choi–Jamiołkowski isomorphism and tensor products of superoperators) and Section 2.2
(invertible CPTP maps and Property 1) of Jiaqing Jiang, Kun Wang, and Xin Wang,
*"Physical Implementability of Linear Maps and Its Application in Error Mitigation"*
(`arXiv:2012.10959v1`).

## Main declarations

- Choi operator `choiOp`, reconstruction `ofChoiOp` / `apply_eq_partialTraceLeft_choiOp`, linear
  equivalence `choiEquiv`, and Choi–Jamiołkowski characterizations (`isCP_iff_choiOp_posSemidef`,
  `isCP_iff_exists_kraus`, `isTP_iff_choiOp_partialTraceRight`,
  `isTN_iff_choiOp_partialTraceRight_le`, `isHP_iff_choiOp_isHermitian`, `isCPTP_iff_choiOp`,
  `isHPTP_iff_choiOp`).
- Tensor product `tensorMap` of superoperators and preservation of `IsCP`, `IsHP`, `IsTP`,
  `IsCPTP`, `IsHPTP`.
- CPTP verifications for `unitaryChannel`, `constantChannel` (on `Matrix.IsDensityMatrix`), and
  `completelyDepolarizingChannel`.
- Invertible CPTP maps (`IsInvertibleMap`, `IsStrictlyInvertibleMap`), two-sided inverse in finite
  dimensions (`IsInvertibleMap.comp_eq_id_right`), and Property 1 (`isHPTP_inverse_of_isCPTP`).

## Source correspondence

- ,  (Section 2.1): `choiOp`,
  `apply_eq_partialTraceLeft_choiOp`, `choiEquiv`, and Choi–Jamiołkowski characterizations.
-  (Section 2.2): `IsInvertibleMap`, `IsStrictlyInvertibleMap`,
  `not_isInvertibleMap_constantChannel`.
-  (Section 2.2, Property 1): `isHP_inverse_of_isHP`,
  `isTP_inverse_of_isTP`, `isHPTP_inverse_of_isCPTP`.

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2012_10959

/-! ### Choi operator and Choi–Jamiołkowski isomorphism -/

section ChoiBasic

variable {A B : Type*}

/-- The Choi operator $J_\Phi = \sum_{i,j} |i\rangle\langle j| \otimes \Phi(|i\rangle\langle j|)$
of a linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ (`eq:Choi`). -/
def choiOp [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2

theorem choiOp_def [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiOp Φ = Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

@[simp, grind =]
theorem choiOp_apply [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (p q : A × B) :
    choiOp Φ p q = Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl

@[simp]
theorem choiOp_zero [DecidableEq A] :
    choiOp (0 : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) = 0 := by ext; simp

@[simp]
theorem choiOp_add [DecidableEq A] (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiOp (Φ + Ψ) = choiOp Φ + choiOp Ψ := by ext; simp

@[simp]
theorem choiOp_sub [DecidableEq A] (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiOp (Φ - Ψ) = choiOp Φ - choiOp Ψ := by ext; simp

@[simp]
theorem choiOp_neg [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiOp (-Φ) = -choiOp Φ := by ext; simp

@[simp]
theorem choiOp_smul [DecidableEq A] (c : ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiOp (c • Φ) = c • choiOp Φ := by ext; simp

@[simp]
theorem choiOp_smul_real [DecidableEq A] (c : ℝ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choiOp (c • Φ) = (c : ℂ) • choiOp Φ := by ext; simp [Complex.real_smul]

@[simp]
theorem choiOp_sum [DecidableEq A] {ι : Type*} (s : Finset ι)
    (F : ι → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    choiOp (∑ i ∈ s, F i) = ∑ i ∈ s, choiOp (F i) := by
  ext p q; simp [Matrix.sum_apply]

end ChoiBasic

section Choi

variable {A B : Type*} [Fintype A] [Fintype B]

private lemma matrix_eq_sum_single [DecidableEq A] (ρ : Matrix A A ℂ) :
    ρ = ∑ i : A, ∑ j : A, ρ i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single a fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi],
    Fintype.sum_eq_single b fun j hj ↦ by simp [hj]]
  simp

private lemma partialTraceLeft_transpose_kronecker_one_mul [DecidableEq B]
    (Y : Matrix A A ℂ) (J : Matrix (A × B) (A × B) ℂ) (c₁ c₂ : B) :
    Matrix.partialTraceLeft ((Yᵀ ⊗ₖ (1 : Matrix B B ℂ)) * J) c₁ c₂ =
      ∑ a₂ : A, ∑ a₁ : A, Y a₁ a₂ * J (a₁, c₁) (a₂, c₂) := by
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Fintype.sum_eq_single c₁ fun y hy ↦ by simp [hy.symm]]
  simp

/-- Reconstruction of a linear map from its Choi operator:
`Φ(ρ) = Tr₁[(ρᵀ ⊗ I_B) J_Φ]` (`eq:Choi-output`). -/
theorem apply_eq_partialTraceLeft_choiOp [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    Φ ρ = Matrix.partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ) := by
  ext b₁ b₂
  rw [partialTraceLeft_transpose_kronecker_one_mul]
  conv_lhs => rw [matrix_eq_sum_single ρ]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiOp_apply]
  rw [Finset.sum_comm]

/-- Linear map reconstructed from a bipartite operator `J : Matrix (A × B) (A × B) ℂ` via
`ρ ↦ Tr₁[(ρᵀ ⊗ I_B) J]` (`eq:Choi-output`). -/
def ofChoiOp [DecidableEq B] (J : Matrix (A × B) (A × B) ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := Matrix.partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix B B ℂ)) * J)
  map_add' ρ₁ ρ₂ := by
    rw [Matrix.transpose_add, Matrix.add_kronecker, Matrix.add_mul, Matrix.partialTraceLeft_add]
  map_smul' c ρ := by
    rw [Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.partialTraceLeft_smul]
    rfl

theorem ofChoiOp_def [DecidableEq B] (J : Matrix (A × B) (A × B) ℂ) :
    ⇑(ofChoiOp J) = fun ρ ↦ Matrix.partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix B B ℂ)) * J) := by rfl

@[simp, grind =]
theorem ofChoiOp_apply [DecidableEq B] (J : Matrix (A × B) (A × B) ℂ) (ρ : Matrix A A ℂ) :
    ofChoiOp J ρ = Matrix.partialTraceLeft ((ρᵀ ⊗ₖ (1 : Matrix B B ℂ)) * J) := by rfl

@[simp]
theorem ofChoiOp_choiOp [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ofChoiOp (choiOp Φ) = Φ := by
  ext ρ b₁ b₂
  exact congrArg (fun M ↦ M b₁ b₂) (apply_eq_partialTraceLeft_choiOp Φ ρ).symm

@[simp]
theorem choiOp_ofChoiOp [DecidableEq A] [DecidableEq B]
    (J : Matrix (A × B) (A × B) ℂ) : choiOp (ofChoiOp J) = J := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [choiOp_apply, ofChoiOp_apply, partialTraceLeft_transpose_kronecker_one_mul]
  rw [Fintype.sum_eq_single a₂ fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]]
  rw [Fintype.sum_eq_single a₁ fun y hy ↦ by simp [hy.symm]]
  simp

/-- The Choi–Jamiołkowski `ℂ`-linear equivalence between superoperators `M_A(ℂ) →ₗ[ℂ] M_B(ℂ)` and
bipartite matrices `M_{A × B}(ℂ)`. -/
def choiEquiv [DecidableEq A] [DecidableEq B] :
    (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) ≃ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun := choiOp
  invFun := ofChoiOp
  left_inv := ofChoiOp_choiOp
  right_inv := choiOp_ofChoiOp
  map_add' := choiOp_add
  map_smul' := choiOp_smul

@[simp]
theorem choiEquiv_apply [DecidableEq A] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choiEquiv Φ = choiOp Φ := by rfl

@[simp]
theorem choiEquiv_symm_apply [DecidableEq A] [DecidableEq B]
    (J : Matrix (A × B) (A × B) ℂ) : choiEquiv.symm J = ofChoiOp J := by rfl

/-- Dual trace identity `Tr[(N ⊗ I_B) J_Φ] = Tr[Φ(Nᵀ)]`. -/
theorem trace_kronecker_one_mul_choiOp [DecidableEq A] [DecidableEq B]
    (N : Matrix A A ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    ((N ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ).trace = (Φ Nᵀ).trace := by
  rw [apply_eq_partialTraceLeft_choiOp Φ Nᵀ, Matrix.trace_partialTraceLeft,
    Matrix.transpose_transpose]

/-- Alternative form of the dual trace identity: `Tr[(Nᵀ ⊗ I_B) J_Φ] = Tr[Φ(N)]`. -/
theorem trace_transpose_kronecker_one_mul_choiOp [DecidableEq A] [DecidableEq B]
    (N : Matrix A A ℂ) (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    ((Nᵀ ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ).trace = (Φ N).trace := by
  rw [← Matrix.trace_partialTraceLeft, ← apply_eq_partialTraceLeft_choiOp Φ N]

/-- **Choi's Theorem**: `Φ` is completely positive iff `choiOp Φ` is positive semidefinite. -/
theorem isCP_iff_choiOp_posSemidef [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCP Φ ↔ (choiOp Φ).PosSemidef := by
  rw [isCP_iff, CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
  have hmat : CStarMatrix.ofMatrix.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix (toCStarLinearMap Φ))) =
      choiOp Φ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
      CStarMatrix.stdBasis_def]
  rw [hmat]

/-- Any finite Kraus sum `ρ ↦ ∑ s, L s * ρ * (L s)ᴴ` is completely positive. -/
theorem isCP_of_eq_sum_mul_conjTranspose {ι : Type*} [Fintype ι]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (L : ι → Matrix B A ℂ)
    (hΦ : ∀ ρ, Φ ρ = ∑ s : ι, L s * ρ * (L s)ᴴ) : IsCP Φ := by
  let K : ι → CStarMatrix A B ℂ := fun s ↦ CStarMatrix.ofMatrix ((L s)ᴴ)
  have heq : toCStarLinearMap Φ = (CStarMatrix.krausMap K).toLinearMap := by
    ext X i j
    have hX := congrArg (fun Z ↦ Z i j) (hΦ (CStarMatrix.ofMatrix.symm X))
    simp only [toCStarLinearMap_apply, CStarMatrix.ofMatrix_apply, hX, Matrix.sum_apply,
      CStarMatrix.toLinearMap_krausMap, CStarMatrix.krausLinearMap_apply, CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hK₁ : CStarMatrix.ofMatrix.symm (K s).conjTranspose = L s := by ext a b; simp [K]
    have hK₂ : CStarMatrix.ofMatrix.symm (K s) = (L s)ᴴ := rfl
    have hmul : CStarMatrix.ofMatrix.symm ((K s).conjTranspose * X * K s) =
        L s * CStarMatrix.ofMatrix.symm X * (L s)ᴴ := by
      change CStarMatrix.ofMatrix.symm (K s).conjTranspose * CStarMatrix.ofMatrix.symm X *
          CStarMatrix.ofMatrix.symm (K s) = L s * CStarMatrix.ofMatrix.symm X * (L s)ᴴ
      rw [hK₁, hK₂]
    exact (congrArg (fun M : Matrix B B ℂ ↦ M i j) hmul).symm
  rw [isCP_iff]
  exact fun k M hM ↦ heq ▸ (CStarMatrix.krausMap K).map_cstarMatrix_nonneg M hM

/-- **Kraus Representation Theorem** for maps `M_A(ℂ) →ₗ[ℂ] M_B(ℂ)`. -/
theorem isCP_iff_exists_kraus (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCP Φ ↔ ∃ L : (A × B) → Matrix B A ℂ, ∀ ρ, Φ ρ = ∑ s : A × B, L s * ρ * (L s)ᴴ := by
  refine ⟨fun hΦ ↦ ?_, fun ⟨L, hL⟩ ↦ isCP_of_eq_sum_mul_conjTranspose L hL⟩
  obtain ⟨K, hK⟩ :=
    (CStarMatrix.forall_map_cstarMatrix_nonneg_iff_exists_kraus (toCStarLinearMap Φ)).mp
      (isCP_iff.mp hΦ)
  refine ⟨fun s ↦ (CStarMatrix.ofMatrix.symm (K s))ᴴ, fun ρ ↦ ?_⟩
  have hρ := congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix ρ))
  simp only [toCStarLinearMap_apply, Equiv.symm_apply_apply] at hρ
  rw [hρ]; ext i j
  simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hKs : CStarMatrix.ofMatrix.symm (K s).conjTranspose =
      (CStarMatrix.ofMatrix.symm (K s))ᴴ := by ext; rfl
  have hmul : CStarMatrix.ofMatrix.symm ((K s).conjTranspose * CStarMatrix.ofMatrix ρ * K s) =
      (CStarMatrix.ofMatrix.symm (K s))ᴴ * ρ * (CStarMatrix.ofMatrix.symm (K s))ᴴᴴ := by
    change CStarMatrix.ofMatrix.symm (K s).conjTranspose * ρ * CStarMatrix.ofMatrix.symm (K s) =
      (CStarMatrix.ofMatrix.symm (K s))ᴴ * ρ * (CStarMatrix.ofMatrix.symm (K s))ᴴᴴ
    rw [hKs, Matrix.conjTranspose_conjTranspose]
  exact congrArg (fun M : Matrix B B ℂ ↦ M i j) hmul

theorem IsCP.isPositive {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCP Φ) :
    IsPositive Φ := isPositive_iff.mpr fun ρ hρ ↦ by
  obtain ⟨L, hL⟩ := (isCP_iff_exists_kraus Φ).mp hΦ
  rw [hL ρ]
  exact Matrix.posSemidef_sum _ fun s _ ↦ hρ.mul_mul_conjTranspose_same (L s)

private lemma trace_eq_trace_transpose_mul_partialTraceRight [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (X : Matrix A A ℂ) :
    (Φ X).trace = (Xᵀ * Matrix.partialTraceRight (choiOp Φ)).trace := by
  classical
  calc (Φ X).trace
      = (Matrix.partialTraceLeft ((Xᵀ ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ)).trace := by
        rw [apply_eq_partialTraceLeft_choiOp Φ X]
    _ = ((Xᵀ ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ).trace := Matrix.trace_partialTraceLeft _
    _ = (Matrix.partialTraceRight ((Xᵀ ⊗ₖ (1 : Matrix B B ℂ)) * choiOp Φ)).trace :=
        (Matrix.trace_partialTraceRight _).symm
    _ = (Xᵀ * Matrix.partialTraceRight (choiOp Φ)).trace := by
        rw [Matrix.partialTraceRight_kronecker_one_mul]

/-- `Φ` is trace-preserving iff `Tr_B(choiOp Φ) = I_A`. -/
theorem isTP_iff_choiOp_partialTraceRight [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTP Φ ↔ Matrix.partialTraceRight (choiOp Φ) = 1 := by
  rw [isTP_iff]
  constructor
  · intro htp
    ext i j
    have htr := htp (Matrix.single i j (1 : ℂ))
    simp only [Matrix.partialTraceRight_apply, choiOp_apply]
    change (Φ (Matrix.single i j 1)).trace = (1 : Matrix A A ℂ) i j
    rw [htr]
    by_cases hij : i = j
    · subst hij; simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne i j (1 : ℂ) hij, hij]
  · intro hpt X
    rw [trace_eq_trace_transpose_mul_partialTraceRight Φ X, hpt, Matrix.mul_one,
      Matrix.trace_transpose]

private lemma isHermitian_of_forall_im_dot_eq_zero {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (hpos : ∀ v : n → ℂ, (star v ⬝ᵥ M *ᵥ v).im = 0) : M.IsHermitian := by
  classical
  have hconj : ∀ v : n → ℂ, star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v := fun v ↦
    Complex.conj_eq_iff_im.mpr (hpos v)
  have hidot (a b : n → ℂ) : star (a + b) ⬝ᵥ M *ᵥ (a + b) =
      star a ⬝ᵥ M *ᵥ a + star a ⬝ᵥ M *ᵥ b + star b ⬝ᵥ M *ᵥ a + star b ⬝ᵥ M *ᵥ b := by
    simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
  have hP : ∀ u v : n → ℂ,
      star (star u ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ u := fun u v ↦ by
    have hstI : star Complex.I = -Complex.I := by simp
    have hstnegI : star (-Complex.I) = Complex.I := by simp
    have h₁ := hconj (u + v)
    rw [hidot, star_add, star_add, star_add, hconj u, hconj v] at h₁
    have h₂ := hconj (u + Complex.I • v)
    rw [hidot] at h₂
    simp only [star_smul, hstI, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      star_add, star_mul, hstnegI, hconj u, hconj v] at h₂
    linear_combination (norm := ring_nf) (1 / 2 : ℂ) * h₁ + (Complex.I / 2) * h₂ +
      ((star (star u ⬝ᵥ M *ᵥ v) - star (star v ⬝ᵥ M *ᵥ u) + star u ⬝ᵥ M *ᵥ v -
        star v ⬝ᵥ M *ᵥ u) / 2) * Complex.I_sq
  ext i j
  have hp := hP (Pi.single j 1) (Pi.single i 1)
  simpa [← Pi.single_star, single_dotProduct, Matrix.mulVec_single,
    Matrix.conjTranspose_apply] using hp

/-- For positive semidefinite complex matrices `M, N`, `0 ≤ (M * N).trace`. -/
theorem trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] {M N : Matrix n n ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ (M * N).trace := by
  classical
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hN.nonneg
  rw [hR, Matrix.star_eq_conjTranspose, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.trace_mul_comm Rᴴ]
  exact (hM.mul_mul_conjTranspose_same R).trace_nonneg

/-- `Φ` is trace non-increasing iff `Tr_B(choiOp Φ) ≤ I_A` (i.e. `(1 - Tr_B J_Φ).PosSemidef`). -/
theorem isTN_iff_choiOp_partialTraceRight_le [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTN Φ ↔ (1 - Matrix.partialTraceRight (choiOp Φ)).PosSemidef := by
  rw [isTN_iff]
  constructor
  · intro htn
    have hvec (v : A → ℂ) :
        star v ⬝ᵥ (1 - Matrix.partialTraceRight (choiOp Φ)) *ᵥ v ≥ 0 := by
      let u : A → ℂ := star v
      let X : Matrix A A ℂ := Matrix.vecMulVec u (star u)
      have hX : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star u
      have hle := htn X hX
      have hXtr : X.trace = star v ⬝ᵥ (1 : Matrix A A ℂ) *ᵥ v := by
        simp [X, u, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.one_mulVec, mul_comm]
      have hXT : Xᵀ = Matrix.vecMulVec v (star v) := by
        ext i j; simp [X, u, Matrix.vecMulVec_apply, mul_comm]
      have hMtr : (Φ X).trace = star v ⬝ᵥ Matrix.partialTraceRight (choiOp Φ) *ᵥ v := by
        rw [trace_eq_trace_transpose_mul_partialTraceRight Φ X, hXT]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Matrix.sub_mulVec, dotProduct_sub, ge_iff_le, sub_nonneg, ← hMtr, ← hXtr]
      exact hle
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_forall_im_dot_eq_zero _ fun v ↦ (Complex.nonneg_iff.mp (hvec v)).2.symm) hvec
  · intro hpsd X hX
    have hXT : Xᵀ.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX.isHermitian.transpose fun v ↦ ?_
      have heq : star v ⬝ᵥ Xᵀ *ᵥ v = star (star v) ⬝ᵥ X *ᵥ (star v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      exact heq ▸ hX.dotProduct_mulVec_nonneg (star v)
    have hdiff : X.trace - (Φ X).trace =
        (Xᵀ * (1 - Matrix.partialTraceRight (choiOp Φ))).trace := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_transpose,
        trace_eq_trace_transpose_mul_partialTraceRight]
    exact sub_nonneg.mp (hdiff ▸ trace_mul_nonneg_of_posSemidef hXT hpsd)

/-- Matrix-order form of `isTN_iff_choiOp_partialTraceRight_le`. -/
theorem isTN_iff_choiOp_partialTraceRight_le_matrixOrder [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsTN Φ ↔ Matrix.partialTraceRight (choiOp Φ) ≤ 1 := by
  rw [isTN_iff_choiOp_partialTraceRight_le, ← Matrix.le_iff]

/-- Choi characterization of CPTP maps. -/
theorem isCPTP_iff_choiOp [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTP Φ ↔ (choiOp Φ).PosSemidef ∧ Matrix.partialTraceRight (choiOp Φ) = 1 :=
  isCPTP_iff.trans (and_congr (isCP_iff_choiOp_posSemidef Φ) (isTP_iff_choiOp_partialTraceRight Φ))

/-- Choi characterization of CPTN maps. -/
theorem isCPTN_iff_choiOp [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsCPTN Φ ↔ (choiOp Φ).PosSemidef ∧ (1 - Matrix.partialTraceRight (choiOp Φ)).PosSemidef :=
  isCPTN_iff.trans
    (and_congr (isCP_iff_choiOp_posSemidef Φ) (isTN_iff_choiOp_partialTraceRight_le Φ))

theorem isCPTP_ofChoiOp_iff [DecidableEq A] [DecidableEq B]
    (J : Matrix (A × B) (A × B) ℂ) :
    IsCPTP (ofChoiOp J) ↔ J.PosSemidef ∧ Matrix.partialTraceRight J = 1 := by
  rw [isCPTP_iff_choiOp, choiOp_ofChoiOp]

end Choi

section ChoiFinite

variable {A B : Type*} [Finite A] [Finite B]

/-- `Φ` is Hermitian-preserving iff `choiOp Φ` is Hermitian. -/
theorem isHP_iff_choiOp_isHermitian [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHP Φ ↔ (choiOp Φ).IsHermitian := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  constructor
  · intro hhp
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [Matrix.conjTranspose_apply, choiOp_apply, choiOp_apply]
    have hsing : (Matrix.single a₂ a₁ (1 : ℂ))ᴴ = Matrix.single a₁ a₂ 1 := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    have hconj := congrArg (fun M : Matrix B B ℂ ↦ M b₁ b₂)
      (hhp.map_conjTranspose (Matrix.single a₂ a₁ 1))
    rw [hsing] at hconj
    simpa [Matrix.conjTranspose_apply] using hconj.symm
  · intro hJ
    rw [isHP_iff]
    intro X hX
    ext b₁ b₂
    rw [Matrix.conjTranspose_apply, apply_eq_partialTraceLeft_choiOp Φ X]
    simp_rw [partialTraceLeft_transpose_kronecker_one_mul, star_sum, star_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have hXentry : star (X a₁ a₂) = X a₂ a₁ := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M a₂ a₁) hX.eq
    have hJentry : star (choiOp Φ (a₁, b₂) (a₂, b₁)) = choiOp Φ (a₂, b₁) (a₁, b₂) := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M ↦ M (a₂, b₁) (a₁, b₂)) hJ.eq
    rw [hXentry, hJentry, mul_comm]

theorem choiOp_injective [DecidableEq A] : Function.Injective
    (choiOp : (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) → Matrix (A × B) (A × B) ℂ) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  exact (choiEquiv (A := A) (B := B)).injective

@[simp]
theorem choiOp_inj [DecidableEq A] {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} :
    choiOp Φ = choiOp Ψ ↔ Φ = Ψ :=
  choiOp_injective.eq_iff

end ChoiFinite

section ChoiHPTP

variable {A B : Type*} [Fintype A] [Fintype B]

theorem IsCP.isHP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCP Φ) : IsHP Φ := by
  classical
  exact (isHP_iff_choiOp_isHermitian Φ).mpr ((isCP_iff_choiOp_posSemidef Φ).mp hΦ).isHermitian

theorem IsCPTP.isHPTP {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsCPTP Φ) : IsHPTP Φ :=
  isHPTP_iff.mpr ⟨hΦ.isCP.isHP, hΦ.isTP⟩

/-- Choi characterization of HPTP maps. -/
theorem isHPTP_iff_choiOp [DecidableEq A] (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    IsHPTP Φ ↔ (choiOp Φ).IsHermitian ∧ Matrix.partialTraceRight (choiOp Φ) = 1 :=
  isHPTP_iff.trans
    (and_congr (isHP_iff_choiOp_isHermitian Φ) (isTP_iff_choiOp_partialTraceRight Φ))

theorem isHPTP_ofChoiOp_iff [DecidableEq A] [DecidableEq B]
    (J : Matrix (A × B) (A × B) ℂ) :
    IsHPTP (ofChoiOp J) ↔ J.IsHermitian ∧ Matrix.partialTraceRight J = 1 := by
  rw [isHPTP_iff_choiOp, choiOp_ofChoiOp]

end ChoiHPTP

/-! ### Tensor products and standard channel CPTP properties -/

section TensorAndStandardChannels

/-- Equivalence rearranging `(A₁ × A₂) × (B₁ × B₂)` to `(A₁ × B₁) × (A₂ × B₂)`. -/
def prodSwap₂₃ {A₁ A₂ B₁ B₂ : Type*} :
    (A₁ × A₂) × (B₁ × B₂) ≃ (A₁ × B₁) × (A₂ × B₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem prodSwap₂₃_apply {A₁ A₂ B₁ B₂ : Type*} (a₁ : A₁) (a₂ : A₂) (b₁ : B₁) (b₂ : B₂) :
    prodSwap₂₃ ((a₁, a₂), (b₁, b₂)) = ((a₁, b₁), (a₂, b₂)) := by rfl

@[simp]
theorem prodSwap₂₃_symm_apply {A₁ A₂ B₁ B₂ : Type*} (a₁ : A₁) (b₁ : B₁) (a₂ : A₂) (b₂ : B₂) :
    prodSwap₂₃.symm ((a₁, b₁), (a₂, b₂)) = ((a₁, a₂), (b₁, b₂)) := by rfl

/-- Tensor product `Φ ⊗ Ψ` of two linear superoperators `M_{A₁}(ℂ) → M_{B₁}(ℂ)` and
`M_{A₂}(ℂ) → M_{B₂}(ℂ)`. -/
def tensorMap {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    Matrix (A₁ × A₂) (A₁ × A₂) ℂ →ₗ[ℂ] Matrix (B₁ × B₂) (B₁ × B₂) ℂ :=
  ofChoiOp ((choiOp Φ ⊗ₖ choiOp Ψ).submatrix prodSwap₂₃ prodSwap₂₃)

theorem tensorMap_def {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
    [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    tensorMap Φ Ψ = ofChoiOp ((choiOp Φ ⊗ₖ choiOp Ψ).submatrix prodSwap₂₃ prodSwap₂₃) := by rfl

private lemma single_prod_eq_kronecker {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
    (a₁ a₁' : A₁) (a₂ a₂' : A₂) :
    Matrix.single (a₁, a₂) (a₁', a₂') (1 : ℂ) =
      Matrix.single a₁ a₁' (1 : ℂ) ⊗ₖ Matrix.single a₂ a₂' (1 : ℂ) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.single_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  by_cases ha1 : a₁ = x₁ <;> by_cases ha1' : a₁' = y₁ <;>
    by_cases ha2 : a₂ = x₂ <;> by_cases ha2' : a₂' = y₂ <;>
    simp [ha1, ha1', ha2, ha2']

section TensorProps

variable {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
  [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]

@[simp]
theorem choiOp_tensorMap
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    choiOp (tensorMap Φ Ψ) = (choiOp Φ ⊗ₖ choiOp Ψ).submatrix prodSwap₂₃ prodSwap₂₃ := by
  rw [tensorMap_def, choiOp_ofChoiOp]

@[simp]
theorem tensorMap_kronecker
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ)
    (X : Matrix A₁ A₁ ℂ) (Y : Matrix A₂ A₂ ℂ) :
    tensorMap Φ Ψ (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y := by
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  have h1 : (Φ X) b₁ b₁' = ∑ a₁' : A₁, ∑ a₁ : A₁, X a₁ a₁' * choiOp Φ (a₁, b₁) (a₁', b₁') := by
    rw [apply_eq_partialTraceLeft_choiOp Φ X, partialTraceLeft_transpose_kronecker_one_mul]
  have h2 : (Ψ Y) b₂ b₂' = ∑ a₂' : A₂, ∑ a₂ : A₂, Y a₂ a₂' * choiOp Ψ (a₂, b₂) (a₂', b₂') := by
    rw [apply_eq_partialTraceLeft_choiOp Ψ Y, partialTraceLeft_transpose_kronecker_one_mul]
  rw [tensorMap_def, ofChoiOp_apply, partialTraceLeft_transpose_kronecker_one_mul]
  simp only [Matrix.submatrix_apply, prodSwap₂₃_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [h1, h2]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
    Finset.sum_congr rfl fun y₂ _ ↦ by ring

theorem tensorMap_add_left
    (Φ₁ Φ₂ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    tensorMap (Φ₁ + Φ₂) Ψ = tensorMap Φ₁ Ψ + tensorMap Φ₂ Ψ := by
  apply choiOp_injective
  simp only [choiOp_tensorMap, choiOp_add]
  ext p q
  simp [Matrix.kroneckerMap_apply]
  ring

theorem tensorMap_add_right
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ₁ Ψ₂ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    tensorMap Φ (Ψ₁ + Ψ₂) = tensorMap Φ Ψ₁ + tensorMap Φ Ψ₂ := by
  apply choiOp_injective
  simp only [choiOp_tensorMap, choiOp_add]
  ext p q
  simp [Matrix.kroneckerMap_apply]
  ring

theorem tensorMap_smul_left (c : ℂ)
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    tensorMap (c • Φ) Ψ = c • tensorMap Φ Ψ := by
  apply choiOp_injective
  simp only [choiOp_tensorMap, choiOp_smul]
  ext p q
  simp [Matrix.kroneckerMap_apply, mul_assoc]

theorem tensorMap_smul_right (c : ℂ)
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    tensorMap Φ (c • Ψ) = c • tensorMap Φ Ψ := by
  apply choiOp_injective
  simp only [choiOp_tensorMap, choiOp_smul]
  ext p q
  simp [Matrix.kroneckerMap_apply, mul_left_comm]

theorem tensorMap_sum_left {ι : Type*} (s : Finset ι)
    (Φ : ι → (Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ))
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    tensorMap (∑ i ∈ s, Φ i) Ψ = ∑ i ∈ s, tensorMap (Φ i) Ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply choiOp_injective
    simp only [Finset.sum_empty, choiOp_tensorMap, choiOp_zero]
    ext p q; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, tensorMap_add_left, ih]

theorem tensorMap_id :
    tensorMap (LinearMap.id : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix A₁ A₁ ℂ)
      (LinearMap.id : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix A₂ A₂ ℂ) = LinearMap.id := by
  apply choiOp_injective
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
  simp only [choiOp_apply, LinearMap.id_apply, single_prod_eq_kronecker, tensorMap_kronecker]

theorem tensorMap_comp {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂] [DecidableEq C₁] [DecidableEq C₂]
    (Φ₂ : Matrix B₁ B₁ ℂ →ₗ[ℂ] Matrix C₁ C₁ ℂ)
    (Φ₁ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ₂ : Matrix B₂ B₂ ℂ →ₗ[ℂ] Matrix C₂ C₂ ℂ)
    (Ψ₁ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    tensorMap (Φ₂ ∘ₗ Φ₁) (Ψ₂ ∘ₗ Ψ₁) = tensorMap Φ₂ Ψ₂ ∘ₗ tensorMap Φ₁ Ψ₁ := by
  apply choiOp_injective
  ext ⟨⟨a₁, a₂⟩, ⟨c₁, c₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨c₁', c₂'⟩⟩
  simp only [choiOp_apply, LinearMap.comp_apply, single_prod_eq_kronecker, tensorMap_kronecker]

theorem IsCP.tensorMap
    {Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ : IsCP Φ) (hΨ : IsCP Ψ) : IsCP (tensorMap Φ Ψ) := by
  rw [isCP_iff_choiOp_posSemidef, choiOp_tensorMap]
  exact ((isCP_iff_choiOp_posSemidef Φ).mp hΦ).kronecker
    ((isCP_iff_choiOp_posSemidef Ψ).mp hΨ) |>.submatrix _

theorem IsHP.tensorMap
    {Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ : IsHP Φ) (hΨ : IsHP Ψ) : IsHP (tensorMap Φ Ψ) := by
  rw [isHP_iff_choiOp_isHermitian, choiOp_tensorMap]
  have hΦH : (choiOp Φ).IsHermitian := (isHP_iff_choiOp_isHermitian Φ).mp hΦ
  have hΨH : (choiOp Ψ).IsHermitian := (isHP_iff_choiOp_isHermitian Ψ).mp hΨ
  refine Matrix.IsHermitian.submatrix ?_ _
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hΦH.eq, hΨH.eq]

theorem IsTP.tensorMap
    {Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ : IsTP Φ) (hΨ : IsTP Ψ) : IsTP (tensorMap Φ Ψ) := by
  rw [isTP_iff_choiOp_partialTraceRight]
  have h1 := (isTP_iff_choiOp_partialTraceRight Φ).mp hΦ
  have h2 := (isTP_iff_choiOp_partialTraceRight Ψ).mp hΨ
  ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
  simp only [Matrix.partialTraceRight_apply, choiOp_tensorMap, Matrix.submatrix_apply,
    prodSwap₂₃_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  calc ∑ b₁ : B₁, ∑ b₂ : B₂, choiOp Φ (a₁, b₁) (a₁', b₁) * choiOp Ψ (a₂, b₂) (a₂', b₂)
      = (∑ b₁ : B₁, choiOp Φ (a₁, b₁) (a₁', b₁)) *
          (∑ b₂ : B₂, choiOp Ψ (a₂, b₂) (a₂', b₂)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = (1 : Matrix A₁ A₁ ℂ) a₁ a₁' * (1 : Matrix A₂ A₂ ℂ) a₂ a₂' := by
          rw [← Matrix.partialTraceRight_apply, ← Matrix.partialTraceRight_apply, h1, h2]
    _ = (1 : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) (a₁, a₂) (a₁', a₂') := by
          simp [Matrix.one_apply, Prod.mk.injEq, ite_and]
          split_ifs <;> simp

theorem IsCPTP.tensorMap
    {Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ : IsCPTP Φ) (hΨ : IsCPTP Ψ) : IsCPTP (tensorMap Φ Ψ) :=
  isCPTP_iff.mpr ⟨hΦ.isCP.tensorMap hΨ.isCP, hΦ.isTP.tensorMap hΨ.isTP⟩

theorem IsHPTP.tensorMap
    {Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ}
    {Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ : IsHPTP Φ) (hΨ : IsHPTP Ψ) : IsHPTP (tensorMap Φ Ψ) :=
  isHPTP_iff.mpr ⟨hΦ.isHP.tensorMap hΨ.isHP, hΦ.isTP.tensorMap hΨ.isTP⟩

end TensorProps

theorem isCPTP_unitaryChannel {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix.unitaryGroup A ℂ) : IsCPTP (unitaryChannel U) := by
  refine isCPTP_iff.mpr ⟨isCP_of_eq_sum_mul_conjTranspose (ι := Unit)
      (fun _ ↦ (U : Matrix A A ℂ)) (fun ρ ↦ by simp), isTP_iff.mpr fun ρ ↦ ?_⟩
  rw [unitaryChannel_apply, Matrix.trace_mul_cycle,
    show (U : Matrix A A ℂ)ᴴ * (U : Matrix A A ℂ) = 1 from
      Matrix.mem_unitaryGroup_iff'.mp U.2, Matrix.one_mul]

theorem isCPTP_constantChannel {A B : Type*} [Fintype A] [Fintype B] {σ : Matrix B B ℂ}
    (hσ : σ.IsDensityMatrix) : IsCPTP (constantChannel (A := A) σ) := by
  classical
  refine isCPTP_iff.mpr ⟨(isCP_iff_choiOp_posSemidef _).mpr ?_, isTP_iff.mpr fun ρ ↦ ?_⟩
  · have hchoi : choiOp (constantChannel (A := A) σ) =
        ((1 : Matrix A A ℂ) ⊗ₖ σ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [choiOp_apply, constantChannel_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha : a₁ = a₂
      · subst ha; simp [Matrix.trace_single_eq_same]
      · simp [Matrix.trace_single_eq_of_ne a₁ a₂ (1 : ℂ) ha, ha]
    rw [hchoi]
    exact Matrix.PosSemidef.one.kronecker hσ.posSemidef
  · simp [Matrix.trace_smul, hσ.trace]

@[simp]
theorem choiOp_completelyDepolarizingChannel {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    choiOp (completelyDepolarizingChannel (A := A) (B := B)) =
      ((Fintype.card B : ℂ)⁻¹) • (1 : Matrix (A × B) (A × B) ℂ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [choiOp_apply, completelyDepolarizingChannel_apply, Matrix.smul_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
  · subst ha; subst hb; simp [Matrix.trace_single_eq_same]
  · simp [hb]
  · subst hb; simp [Matrix.trace_single_eq_of_ne a₁ a₂ (1 : ℂ) ha, ha]
  · simp [ha, hb]

theorem isCPTP_completelyDepolarizingChannel {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [Nonempty B] :
    IsCPTP (completelyDepolarizingChannel (A := A) (B := B)) := by
  classical
  refine isCPTP_iff.mpr ⟨(isCP_iff_choiOp_posSemidef _).mpr ?_, isTP_iff.mpr fun ρ ↦ ?_⟩
  · rw [choiOp_completelyDepolarizingChannel]
    have hscale : ((Fintype.card B : ℂ)⁻¹) • (1 : Matrix (A × B) (A × B) ℂ) =
        ((Fintype.card B : ℝ)⁻¹) • (1 : Matrix (A × B) (A × B) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hscale]
    exact Matrix.PosSemidef.one.smul (by positivity)
  · simp only [completelyDepolarizingChannel_apply, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul]
    have hcard : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp

end TensorAndStandardChannels

/-! ### Invertible CPTP maps and Property 1 -/

section InvertibleMapsBasic

variable {A : Type*}

/-- A linear map `O : M_A(ℂ) →ₗ[ℂ] M_A(ℂ)` is invertible if there exists a linear map `N` with
`N (O X) = X` for all `X` (`equ:inverse`). -/
def IsInvertibleMap (O : Module.End ℂ (Matrix A A ℂ)) : Prop :=
  ∃ N : Module.End ℂ (Matrix A A ℂ), ∀ X : Matrix A A ℂ, N (O X) = X

theorem isInvertibleMap_def (O : Module.End ℂ (Matrix A A ℂ)) :
    IsInvertibleMap O =
      ∃ N : Module.End ℂ (Matrix A A ℂ), ∀ X : Matrix A A ℂ, N (O X) = X := by rfl

theorem isInvertibleMap_iff {O : Module.End ℂ (Matrix A A ℂ)} :
    IsInvertibleMap O ↔
      ∃ N : Module.End ℂ (Matrix A A ℂ), ∀ X : Matrix A A ℂ, N (O X) = X := by rfl

end InvertibleMapsBasic

section InvertibleMapsFinite

variable {A : Type*} [Finite A]

/-- In finite dimensions, any left inverse `N` of `O : End_ℂ(M_A(ℂ))` is automatically a
two-sided inverse: `O (N X) = X` for all `X`. -/
theorem comp_right_eq_id_of_left_inv {O N : Module.End ℂ (Matrix A A ℂ)}
    (hinv : ∀ X : Matrix A A ℂ, N (O X) = X) : ∀ X : Matrix A A ℂ, O (N X) = X := by
  have hO_inj : Function.Injective O := Function.LeftInverse.injective hinv
  have hO_surj : Function.Surjective O := LinearMap.injective_iff_surjective.mp hO_inj
  intro X
  obtain ⟨Y, rfl⟩ := hO_surj X
  rw [hinv Y]

/-- **Property 1(1)** (`pro:hermitian`): The inverse of an invertible Hermitian-preserving map on
a finite-dimensional quantum system is Hermitian-preserving. -/
theorem isHP_inverse_of_isHP {O N : Module.End ℂ (Matrix A A ℂ)}
    (hO : IsHP O) (hinv : ∀ X : Matrix A A ℂ, N (O X) = X) : IsHP N := by
  let H := selfAdjoint.submodule ℝ (Matrix A A ℂ)
  let O_H : H →ₗ[ℝ] H :=
    { toFun := fun X ↦ ⟨O X.1, Matrix.isHermitian_iff_isSelfAdjoint.mp
        (hO.apply (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2))⟩
      map_add' := fun X Y ↦ Subtype.ext (map_add O X.1 Y.1)
      map_smul' := fun c X ↦ Subtype.ext (by
        change O ((c : ℂ) • X.1) = (c : ℂ) • O X.1
        exact map_smul O (c : ℂ) X.1) }
  have hO_H_inj : Function.Injective O_H := by
    intro X Y hXY
    apply Subtype.ext
    have hval : O X.1 = O Y.1 := congrArg Subtype.val hXY
    calc X.1 = N (O X.1) := (hinv X.1).symm
      _ = N (O Y.1) := by rw [hval]
      _ = Y.1 := hinv Y.1
  have hO_H_surj : Function.Surjective O_H := LinearMap.injective_iff_surjective.mp hO_H_inj
  rw [isHP_iff]
  intro X hX
  obtain ⟨Y, hY⟩ := hO_H_surj ⟨X, Matrix.isHermitian_iff_isSelfAdjoint.mp hX⟩
  have hOY : O Y.1 = X := congrArg Subtype.val hY
  rw [← hOY, hinv Y.1]
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr Y.2

end InvertibleMapsFinite

section InvertibleMapsFintype

variable {A : Type*} [Fintype A]

/-- A CPTP map `O` is strictly invertible if its inverse map is also CPTP. -/
def IsStrictlyInvertibleMap (O : Module.End ℂ (Matrix A A ℂ)) : Prop :=
  IsCPTP O ∧ ∃ N : Module.End ℂ (Matrix A A ℂ), IsCPTP N ∧ ∀ X : Matrix A A ℂ, N (O X) = X

theorem isStrictlyInvertibleMap_def (O : Module.End ℂ (Matrix A A ℂ)) :
    IsStrictlyInvertibleMap O =
      (IsCPTP O ∧ ∃ N : Module.End ℂ (Matrix A A ℂ), IsCPTP N ∧
        ∀ X : Matrix A A ℂ, N (O X) = X) := by rfl

theorem isStrictlyInvertibleMap_iff {O : Module.End ℂ (Matrix A A ℂ)} :
    IsStrictlyInvertibleMap O ↔
      IsCPTP O ∧ ∃ N : Module.End ℂ (Matrix A A ℂ), IsCPTP N ∧
        ∀ X : Matrix A A ℂ, N (O X) = X := by rfl

/-- Every unitary channel is strictly invertible, with inverse `unitaryChannel (star U)`. -/
theorem isStrictlyInvertibleMap_unitaryChannel [DecidableEq A] (U : Matrix.unitaryGroup A ℂ) :
    IsStrictlyInvertibleMap (unitaryChannel U) := by
  refine isStrictlyInvertibleMap_iff.mpr ⟨isCPTP_unitaryChannel U, unitaryChannel (star U),
    isCPTP_unitaryChannel (star U), fun X ↦ ?_⟩
  exact congrArg (fun L ↦ L X) (unitaryChannel_star_comp U)

/-- On any quantum system of dimension at least 2, a constant channel is not invertible. -/
theorem not_isInvertibleMap_constantChannel [Nontrivial A] (σ : Matrix A A ℂ) :
    ¬ IsInvertibleMap (constantChannel (A := A) σ) := by
  classical
  rintro ⟨N, hN⟩
  obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
  let E : Matrix A A ℂ := Matrix.single a₁ a₂ (1 : ℂ)
  have hE0 : constantChannel (A := A) σ E = 0 := by
    rw [constantChannel_apply, Matrix.trace_single_eq_of_ne a₁ a₂ (1 : ℂ) hne, zero_smul]
  have hzero : E = 0 := by
    calc E = N (constantChannel (A := A) σ E) := (hN E).symm
      _ = N 0 := by rw [hE0]
      _ = 0 := map_zero N
  have h10 : (1 : ℂ) = 0 := by
    simpa [E, Matrix.single_apply] using congrArg (fun M : Matrix A A ℂ ↦ M a₁ a₂) hzero
  exact one_ne_zero h10

/-- **Property 1(2)** (`pro:hermitian`): The inverse of an invertible trace-preserving map on a
finite-dimensional quantum system is trace-preserving. -/
theorem isTP_inverse_of_isTP {O N : Module.End ℂ (Matrix A A ℂ)}
    (hO : IsTP O) (hinv : ∀ X : Matrix A A ℂ, N (O X) = X) : IsTP N := by
  have hright := comp_right_eq_id_of_left_inv hinv
  rw [isTP_iff]
  intro X
  calc (N X).trace = (O (N X)).trace := (hO.apply (N X)).symm
    _ = X.trace := by rw [hright X]

/-- **Property 1** (`pro:hermitian`): The inverse of an invertible CPTP map on a
finite-dimensional quantum system is both Hermitian-preserving and trace-preserving (HPTP). -/
theorem isHPTP_inverse_of_isCPTP {O N : Module.End ℂ (Matrix A A ℂ)}
    (hO : IsCPTP O) (hinv : ∀ X : Matrix A A ℂ, N (O X) = X) : IsHPTP N :=
  isHPTP_iff.mpr ⟨isHP_inverse_of_isHP hO.isCP.isHP hinv, isTP_inverse_of_isTP hO.isTP hinv⟩

end InvertibleMapsFintype

end Papers.arxiv_2012_10959
