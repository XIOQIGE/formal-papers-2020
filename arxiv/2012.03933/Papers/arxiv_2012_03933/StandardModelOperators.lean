module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.TraceForm
public import Papers.arxiv_2012_03933.AcuteMinusculeCoweights
public import Papers.arxiv_2012_03933.E7NestedSubalgebras
public import Papers.arxiv_2012_03933.LieThreeGradings

import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum

/-!
# Killing-Orthogonal Standard Model Cartan Operators in `e₇`

Formalizes the Killing form computation and seven pairwise Killing-orthogonal Cartan operators
`(W₀, λ₃, λ₈, B, ρ₃, ρ₈, H)` from Section 6 of Benjamin Nasmith's *An Exceptional Combinatorial
Sequence and Standard Model Particles* (`arXiv:2012.03933`):

* Exact Killing form formula `killingForm_cartanElement_eq` on `chevalleyCartanSubalgebra .E7`;
* Definitions of `opW0`, `opLambda3`, `opLambda8`, `opB`, `opRho3`, `opRho8`, `opH`, their
  pairwise Killing orthogonality and norms `(18, 72, 72, 120, 72, 72, 30)`, and linear
  independence (`linearIndependent_smOperatorTuple`);
* Membership in `sl2InSm`, `sl3ColorInSm`, `smDerivedInE7`, `smInE7`, and uniqueness of the
  hypercharge line `B` orthogonal to `(W₀, λ₃, λ₈)` inside `h ∩ sl₅` (`opB_unique_orth_line`);
* Integrality of the coweights `2 * W₀` (a coroot), `3 * B`, and `3 * H` (`ω₅^∨`) and their `5`-,
  `13`-, and `7`-gradings on the `126` roots of `E₇` (`operator_gradings_on_roots`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped TensorProduct Matrix
open LieAlgebra LieAlgebra.SpecialLinear TauCeti.DynkinType

section KillingFormAndOperators

/-- A Cartan element `∑ j, u j • e7H j` in `simpleLieAlgebra .E7 valid_E7`. -/
noncomputable def cartanElement (u : Fin 7 → ℂ) : simpleLieAlgebra .E7 valid_E7 :=
  ∑ j : Fin 7, u j • e7H j

theorem cartanElement_def (u : Fin 7 → ℂ) :
    cartanElement u = ∑ j : Fin 7, u j • e7H j := by unfold cartanElement; rfl

theorem cartanElement_mem_chevalleyCartanSubalgebra (u : Fin 7 → ℂ) :
    cartanElement u ∈ chevalleyCartanSubalgebra .E7 valid_E7 := by
  rw [mem_chevalleyCartanSubalgebra_iff, cartanElement_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (e7H_def j).symm⟩)

@[simp] theorem lie_cartanElement_cartanElement (u v : Fin 7 → ℂ) :
    ⁅cartanElement u, cartanElement v⁆ = 0 := by
  simp only [cartanElement_def, sum_lie, lie_sum, smul_lie, lie_smul, lie_e7H_e7H, smul_zero,
    Finset.sum_const_zero]

@[simp] theorem lie_cartanElement_e7E (u : Fin 7 → ℂ) (γ : Fin 126) :
    ⁅cartanElement u, e7E γ⁆ = (∑ j : Fin 7, u j * (e7Root γ j : ℂ)) • e7E γ := by
  rw [cartanElement_def, sum_lie]
  simp only [smul_lie, lie_e7H_e7E, smul_smul, ← Finset.sum_smul]

/-- Rational pairing `∑ j, w j * e7Root γ j` of a Cartan coordinate vector `w` with root `γ`. -/
@[expose] def rootWeight (w : Fin 7 → ℚ) (γ : Fin 126) : ℚ :=
  ∑ j : Fin 7, w j * (e7RootVec γ j : ℚ)

theorem rootWeight_def (w : Fin 7 → ℚ) (γ : Fin 126) :
    rootWeight w γ = ∑ j : Fin 7, w j * (e7RootVec γ j : ℚ) := by
  unfold rootWeight; rfl

theorem rootWeight_eq_sum_e7Root (w : Fin 7 → ℚ) (γ : Fin 126) :
    rootWeight w γ = ∑ j : Fin 7, w j * (e7Root γ j : ℚ) := by
  simp only [rootWeight, e7RootVec_eq]

@[simp] theorem rootWeight_e7ReflSelf (w : Fin 7 → ℚ) (γ : Fin 126) :
    rootWeight w (e7ReflSelf γ) = -rootWeight w γ := by
  simp only [rootWeight_eq_sum_e7Root, e7Root_e7ReflSelf, Pi.neg_apply, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib]

theorem lie_cartanElement_e7E_rat (w : Fin 7 → ℚ) (γ : Fin 126) :
    ⁅cartanElement (fun j ↦ (w j : ℂ)), e7E γ⁆ = (rootWeight w γ : ℂ) • e7E γ := by
  rw [lie_cartanElement_e7E, rootWeight_eq_sum_e7Root]; push_cast; rfl

/-- Bounded-recursion reduction over `Fin 126` as `14 × 9` for fast decidable checks. -/
theorem forall_fin126 {P : Fin 126 → Prop}
    (h : ∀ a : Fin 14, ∀ b : Fin 9, P ⟨9 * a.1 + b.1, by omega⟩) :
    ∀ γ : Fin 126, P γ := fun γ ↦
  (Fin.ext (Nat.div_add_mod γ.1 9) :
    (⟨9 * (γ.1 / 9) + γ.1 % 9, by omega⟩ : Fin 126) = γ) ▸
    h ⟨γ.1 / 9, by omega⟩ ⟨γ.1 % 9, by omega⟩

private lemma sum_e7PosCoroot_mul (i j : Fin 7) :
    ∑ k : Fin 63, e7PositiveCoroot k i * e7PositiveCoroot k j = 9 * e7TwiceInvTable i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma sum_e7Coroot_mul (i j : Fin 7) :
    ∑ γ : Fin 126, e7Coroot γ i * e7Coroot γ j = 18 * e7TwiceInvTable i j := by
  have hsplit : ∑ γ : Fin 126, e7Coroot γ i * e7Coroot γ j =
      (∑ k : Fin 63, e7Coroot (Fin.castAdd 63 k) i * e7Coroot (Fin.castAdd 63 k) j) +
      (∑ k : Fin 63, e7Coroot (Fin.addNat k 63) i * e7Coroot (Fin.addNat k 63) j) := by
    simpa using Fin.sum_univ_add (fun γ : Fin (63 + 63) ↦ e7Coroot γ i * e7Coroot γ j)
  have hneg : ∑ k : Fin 63, e7Coroot (Fin.addNat k 63) i * e7Coroot (Fin.addNat k 63) j =
      ∑ k : Fin 63, e7Coroot (Fin.castAdd 63 k) i * e7Coroot (Fin.castAdd 63 k) j :=
    Finset.sum_congr rfl fun k _ ↦ by simp [e7Coroot_addNat]
  have hpos : ∑ k : Fin 63, e7Coroot (Fin.castAdd 63 k) i * e7Coroot (Fin.castAdd 63 k) j =
      9 * e7TwiceInvTable i j := by
    rw [← sum_e7PosCoroot_mul i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : e7Coroot (Fin.castAdd 63 k) = e7PositiveCoroot k := by
      simp only [e7Coroot_apply, Fin.val_castAdd, k.isLt, ↓reduceDIte]
    rw [hk]
  rw [hsplit, hneg, hpos]; ring

private lemma sum_e7Cartan_twiceInv (i j : Fin 7) :
    ∑ a : Fin 7, ∑ b : Fin 7,
      e7CartanConcrete i a * e7CartanConcrete j b * e7TwiceInvTable a b =
      2 * e7CartanConcrete i j := by
  revert i j; decide

private lemma sum_e7Root_mul_e7Root (i j : Fin 7) :
    ∑ γ : Fin 126, e7Root γ i * e7Root γ j = 36 * e7CartanConcrete i j := by
  have hr : ∀ γ : Fin 126, ∀ r : Fin 7,
      e7Root γ r = ∑ c : Fin 7, e7CartanConcrete r c * e7Coroot γ c := fun γ r ↦ by
    rw [← e7RootVec_eq, e7RootVec_def]; simp [e7CorootVec_eq]
  calc ∑ γ : Fin 126, e7Root γ i * e7Root γ j
      = ∑ γ : Fin 126, ∑ a : Fin 7, ∑ b : Fin 7,
          e7CartanConcrete i a * e7CartanConcrete j b * (e7Coroot γ a * e7Coroot γ b) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [hr γ i, hr γ j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a : Fin 7, ∑ b : Fin 7,
          e7CartanConcrete i a * e7CartanConcrete j b *
            (∑ γ : Fin 126, e7Coroot γ a * e7Coroot γ b) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
    _ = 18 * ∑ a : Fin 7, ∑ b : Fin 7,
          e7CartanConcrete i a * e7CartanConcrete j b * e7TwiceInvTable a b := by
        simp_rw [sum_e7Coroot_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = 36 * e7CartanConcrete i j := by rw [sum_e7Cartan_twiceInv]; ring

/-- Exact Killing form on `chevalleyCartanSubalgebra .E7`:
`κ(cartanElement u, cartanElement v) = 36 * ∑ i j, u i * (CartanMatrix.E 7 i j) * v j`. -/
theorem killingForm_cartanElement_eq (u v : Fin 7 → ℂ) :
    killingForm ℂ (simpleLieAlgebra .E7 valid_E7) (cartanElement u) (cartanElement v) =
      36 * ∑ i : Fin 7, ∑ j : Fin 7, u i * (CartanMatrix.E 7 i j : ℂ) * v j := by
  classical
  let eig : (Fin 7 → ℂ) → (Fin 7 ⊕ Fin 126) → ℂ := fun w ↦ Sum.elim (fun _ ↦ 0)
    fun γ ↦ ∑ i : Fin 7, w i * (e7Root γ i : ℂ)
  have had (w : Fin 7 → ℂ) (idx : Fin 7 ⊕ Fin 126) :
      LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (cartanElement w) (e7Bas idx) =
        eig w idx • e7Bas idx := by
    rcases idx with i | γ
    · rw [e7Bas_inl, LieAlgebra.ad_apply, cartanElement_def, sum_lie]
      simp [eig]
    · rw [e7Bas_inr, LieAlgebra.ad_apply, lie_cartanElement_e7E]; rfl
  have hcomp (idx : Fin 7 ⊕ Fin 126) :
      (LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (cartanElement u) ∘ₗ
          LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (cartanElement v)) (e7Bas idx) =
        (eig u idx * eig v idx) • e7Bas idx := by
    rw [LinearMap.comp_apply, had v idx, map_smul, had u idx, smul_smul, mul_comm (eig u idx)]
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ e7Bas, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hcomp, map_smul, Finsupp.smul_apply,
    e7Bas.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, Fintype.sum_sum_type]
  have h0 : ∑ i : Fin 7, eig u (.inl i) * eig v (.inl i) = 0 := by simp [eig]
  rw [h0, zero_add]
  calc ∑ γ : Fin 126, eig u (.inr γ) * eig v (.inr γ)
      = ∑ γ : Fin 126, ∑ i : Fin 7, ∑ j : Fin 7,
          u i * v j * ((e7Root γ i : ℂ) * (e7Root γ j : ℂ)) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        simp only [eig, Sum.elim_inr]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin 7, ∑ j : Fin 7, u i * v j *
          ∑ γ : Fin 126, ((e7Root γ i : ℂ) * (e7Root γ j : ℂ)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    _ = ∑ i : Fin 7, ∑ j : Fin 7, u i * v j * (36 * (CartanMatrix.E 7 i j : ℂ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hsum := congrArg (Int.cast (R := ℂ)) (sum_e7Root_mul_e7Root i j)
        simp only [e7CartanConcrete_eq, Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hsum
        rw [hsum]
    _ = 36 * ∑ i : Fin 7, ∑ j : Fin 7, u i * (CartanMatrix.E 7 i j : ℂ) * v j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Six-fold integer coordinate vectors of `(W₀, λ₃, √3 λ₈, B, ρ₃, √3 ρ₈, H)`. -/
@[expose] def smOpVecInt : Fin 7 → Fin 7 → ℤ := ![
  ![0, 3,  0,  0,  0,  0,  0],
  ![6, 0,  0,  0,  0,  0,  0],
  ![6, 0, 12,  0,  0,  0,  0],
  ![4, 6,  8, 12,  0,  0,  0],
  ![0, 0,  0,  0,  0,  6,  0],
  ![0, 0,  0,  0,  0,  6, 12],
  ![6, 9, 12, 18, 15, 10,  5]]

/-- Rational Chevalley coordinate vectors for the seven Standard Model Cartan operators
`(W₀, λ₃, √3 λ₈, B, ρ₃, √3 ρ₈, H)` from Section 6 of `arXiv:2012.03933`. -/
@[expose] def smOpVecRat : Fin 7 → Fin 7 → ℚ := ![
  ![0,     1 / 2, 0,     0, 0,     0,     0    ],
  ![1,     0,     0,     0, 0,     0,     0    ],
  ![1,     0,     2,     0, 0,     0,     0    ],
  ![2 / 3, 1,     4 / 3, 2, 0,     0,     0    ],
  ![0,     0,     0,     0, 0,     1,     0    ],
  ![0,     0,     0,     0, 0,     1,     2    ],
  ![1,     3 / 2, 2,     3, 5 / 2, 5 / 3, 5 / 6]]

theorem smOpVecRat_def : smOpVecRat = ![
  ![0,     1 / 2, 0,     0, 0,     0,     0    ],
  ![1,     0,     0,     0, 0,     0,     0    ],
  ![1,     0,     2,     0, 0,     0,     0    ],
  ![2 / 3, 1,     4 / 3, 2, 0,     0,     0    ],
  ![0,     0,     0,     0, 0,     1,     0    ],
  ![0,     0,     0,     0, 0,     1,     2    ],
  ![1,     3 / 2, 2,     3, 5 / 2, 5 / 3, 5 / 6]] := by unfold smOpVecRat; rfl

/-- Rational Chevalley coordinate vector of `W₀`. -/
@[expose] def w0VecRat : Fin 7 → ℚ := smOpVecRat 0
/-- Rational Chevalley coordinate vector of `λ₃`. -/
@[expose] def lambda3VecRat : Fin 7 → ℚ := smOpVecRat 1
/-- Rational Chevalley coordinate vector of `√3 λ₈`. -/
@[expose] def sqrt3Lambda8VecRat : Fin 7 → ℚ := smOpVecRat 2
/-- Rational Chevalley coordinate vector of `B`. -/
@[expose] def bVecRat : Fin 7 → ℚ := smOpVecRat 3
/-- Rational Chevalley coordinate vector of `ρ₃`. -/
@[expose] def rho3VecRat : Fin 7 → ℚ := smOpVecRat 4
/-- Rational Chevalley coordinate vector of `√3 ρ₈`. -/
@[expose] def sqrt3Rho8VecRat : Fin 7 → ℚ := smOpVecRat 5
/-- Rational Chevalley coordinate vector of `H`. -/
@[expose] def hVecRat : Fin 7 → ℚ := smOpVecRat 6

theorem w0VecRat_def : w0VecRat = smOpVecRat 0 := by unfold w0VecRat; rfl
theorem lambda3VecRat_def : lambda3VecRat = smOpVecRat 1 := by unfold lambda3VecRat; rfl
theorem sqrt3Lambda8VecRat_def : sqrt3Lambda8VecRat = smOpVecRat 2 := by
  unfold sqrt3Lambda8VecRat; rfl
theorem bVecRat_def : bVecRat = smOpVecRat 3 := by unfold bVecRat; rfl
theorem rho3VecRat_def : rho3VecRat = smOpVecRat 4 := by unfold rho3VecRat; rfl
theorem sqrt3Rho8VecRat_def : sqrt3Rho8VecRat = smOpVecRat 5 := by
  unfold sqrt3Rho8VecRat; rfl
theorem hVecRat_def : hVecRat = smOpVecRat 6 := by unfold hVecRat; rfl

/-- Integer pairing `6 * rootWeight (smOpVecRat i) γ` for fast kernel evaluation. -/
@[expose] def rootWeightSix (i : Fin 7) (γ : Fin 126) : ℤ :=
  ∑ j : Fin 7, smOpVecInt i j * e7RootVec γ j

theorem rootWeightSix_def (i : Fin 7) (γ : Fin 126) :
    rootWeightSix i γ = ∑ j : Fin 7, smOpVecInt i j * e7RootVec γ j := by
  unfold rootWeightSix; rfl

theorem smOpVecRat_eq_div_six (a i : Fin 7) :
    smOpVecRat a i = (smOpVecInt a i : ℚ) / 6 := by
  fin_cases a <;> fin_cases i <;> simp [smOpVecRat, smOpVecInt] <;> norm_num

theorem rootWeight_smOpVecRat (i : Fin 7) (γ : Fin 126) :
    rootWeight (smOpVecRat i) γ = (rootWeightSix i γ : ℚ) / 6 := by
  simp only [rootWeight, rootWeightSix, smOpVecRat_eq_div_six, Int.cast_sum, Int.cast_mul,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma smOpVecInt_cartan_table (a b : Fin 7) :
    ∑ i : Fin 7, ∑ j : Fin 7, smOpVecInt a i * e7CartanConcrete i j * smOpVecInt b j =
      if a = b then (![18, 72, 216, 120, 72, 216, 30] : Fin 7 → ℤ) a else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma smOpVecRat_cartan_table (a b : Fin 7) :
    ∑ i : Fin 7, ∑ j : Fin 7, smOpVecRat a i * (e7CartanConcrete i j : ℚ) * smOpVecRat b j =
      if a = b then (![1 / 2, 2, 6, 10 / 3, 2, 6, 5 / 6] : Fin 7 → ℚ) a else 0 := by
  have hdiv : ∑ i : Fin 7, ∑ j : Fin 7,
        smOpVecRat a i * (e7CartanConcrete i j : ℚ) * smOpVecRat b j =
      ((∑ i : Fin 7, ∑ j : Fin 7,
        smOpVecInt a i * e7CartanConcrete i j * smOpVecInt b j : ℤ) : ℚ) / 36 := by
    simp only [smOpVecRat_eq_div_six, Int.cast_sum, Int.cast_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiv, smOpVecInt_cartan_table]; split_ifs with h
  · subst h; fin_cases a <;> norm_num
  · norm_num

/-- Weak isospin operator `W₀ = (0, 1/2, 0, 0, 0, 0, 0)`. -/
noncomputable def opW0 : simpleLieAlgebra .E7 valid_E7 :=
  cartanElement (fun j ↦ (w0VecRat j : ℂ))
theorem opW0_def : opW0 = cartanElement (fun j ↦ (w0VecRat j : ℂ)) := by unfold opW0; rfl

/-- First color generator `λ₃ = (1, 0, 0, 0, 0, 0, 0)`. -/
noncomputable def opLambda3 : simpleLieAlgebra .E7 valid_E7 :=
  cartanElement (fun j ↦ (lambda3VecRat j : ℂ))
theorem opLambda3_def : opLambda3 = cartanElement (fun j ↦ (lambda3VecRat j : ℂ)) := by
  unfold opLambda3; rfl

/-- Rescaled second color generator `√3 λ₈ = (1, 0, 2, 0, 0, 0, 0)`. -/
noncomputable def opSqrt3Lambda8 : simpleLieAlgebra .E7 valid_E7 :=
  cartanElement (fun j ↦ (sqrt3Lambda8VecRat j : ℂ))
theorem opSqrt3Lambda8_def :
    opSqrt3Lambda8 = cartanElement (fun j ↦ (sqrt3Lambda8VecRat j : ℂ)) := by
  unfold opSqrt3Lambda8; rfl

/-- Normalized second color generator `λ₈ = (1 / √3) • √3 λ₈`. -/
noncomputable def opLambda8 : simpleLieAlgebra .E7 valid_E7 :=
  ((Real.sqrt 3 : ℂ)⁻¹) • opSqrt3Lambda8
theorem opLambda8_def : opLambda8 = ((Real.sqrt 3 : ℂ)⁻¹) • opSqrt3Lambda8 := by
  unfold opLambda8; rfl

/-- Weak hypercharge operator `B = (2/3, 1, 4/3, 2, 0, 0, 0)`. -/
noncomputable def opB : simpleLieAlgebra .E7 valid_E7 :=
  cartanElement (fun j ↦ (bVecRat j : ℂ))
theorem opB_def : opB = cartanElement (fun j ↦ (bVecRat j : ℂ)) := by unfold opB; rfl

/-- First generation operator `ρ₃ = (0, 0, 0, 0, 0, 1, 0)`. -/
noncomputable def opRho3 : simpleLieAlgebra .E7 valid_E7 :=
  cartanElement (fun j ↦ (rho3VecRat j : ℂ))
theorem opRho3_def : opRho3 = cartanElement (fun j ↦ (rho3VecRat j : ℂ)) := by
  unfold opRho3; rfl

/-- Rescaled second generation generator `√3 ρ₈ = (0, 0, 0, 0, 0, 1, 2)`. -/
noncomputable def opSqrt3Rho8 : simpleLieAlgebra .E7 valid_E7 :=
  cartanElement (fun j ↦ (sqrt3Rho8VecRat j : ℂ))
theorem opSqrt3Rho8_def :
    opSqrt3Rho8 = cartanElement (fun j ↦ (sqrt3Rho8VecRat j : ℂ)) := by
  unfold opSqrt3Rho8; rfl

/-- Normalized second generation generator `ρ₈ = (1 / √3) • √3 ρ₈`. -/
noncomputable def opRho8 : simpleLieAlgebra .E7 valid_E7 :=
  ((Real.sqrt 3 : ℂ)⁻¹) • opSqrt3Rho8
theorem opRho8_def : opRho8 = ((Real.sqrt 3 : ℂ)⁻¹) • opSqrt3Rho8 := by unfold opRho8; rfl

/-- Seventh orthogonal Cartan operator `H = (1, 3/2, 2, 3, 5/2, 5/3, 5/6)`. -/
noncomputable def opH : simpleLieAlgebra .E7 valid_E7 :=
  cartanElement (fun j ↦ (hVecRat j : ℂ))
theorem opH_def : opH = cartanElement (fun j ↦ (hVecRat j : ℂ)) := by unfold opH; rfl

/-- Ordered tuple `![W₀, λ₃, λ₈, B, ρ₃, ρ₈, H]` of the seven Cartan operators. -/
noncomputable def smOperatorTuple : Fin 7 → simpleLieAlgebra .E7 valid_E7 :=
  ![opW0, opLambda3, opLambda8, opB, opRho3, opRho8, opH]

/-- Rescaled rational tuple `![W₀, λ₃, √3 λ₈, B, ρ₃, √3 ρ₈, H]`. -/
noncomputable def smScaledOperatorTuple : Fin 7 → simpleLieAlgebra .E7 valid_E7 :=
  fun i ↦ cartanElement (fun j ↦ (smOpVecRat i j : ℂ))

/-- Exact Killing inner-product table for `![W₀, λ₃, √3 λ₈, B, ρ₃, √3 ρ₈, H]`. -/
theorem killingForm_smScaledOperatorTuple (a b : Fin 7) :
    killingForm ℂ (simpleLieAlgebra .E7 valid_E7)
        (smScaledOperatorTuple a) (smScaledOperatorTuple b) =
      if a = b then (![18, 72, 216, 120, 72, 216, 30] : Fin 7 → ℂ) a else 0 := by
  rw [smScaledOperatorTuple, smScaledOperatorTuple, killingForm_cartanElement_eq]
  have hrat := congrArg (Rat.cast (K := ℂ)) (smOpVecRat_cartan_table a b)
  rw [← e7CartanConcrete_eq]; simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hrat
  rw [hrat]; split_ifs with h
  · subst h; fin_cases a <;> norm_num
  · ring

/-- The seven Cartan operators `W₀, λ₃, λ₈, B, ρ₃, ρ₈, H` are pairwise Killing-orthogonal and
satisfy `κ(X, X) = (18, 72, 72, 120, 72, 72, 30)`. -/
theorem killingForm_smOperatorTuple (a b : Fin 7) :
    killingForm ℂ (simpleLieAlgebra .E7 valid_E7) (smOperatorTuple a) (smOperatorTuple b) =
      if a = b then (![18, 72, 72, 120, 72, 72, 30] : Fin 7 → ℂ) a else 0 := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  let c : Fin 7 → ℂ := ![1, 1, (Real.sqrt 3 : ℂ)⁻¹, 1, 1, (Real.sqrt 3 : ℂ)⁻¹, 1]
  have hsm : ∀ k : Fin 7, smOperatorTuple k = c k • smScaledOperatorTuple k := fun k ↦ by
    fin_cases k <;> simp [smOperatorTuple, smScaledOperatorTuple, c, opW0, opLambda3, opLambda8,
      opB, opRho3, opRho8, opH, opSqrt3Lambda8, opSqrt3Rho8, w0VecRat, lambda3VecRat,
      sqrt3Lambda8VecRat, bVecRat, rho3VecRat, sqrt3Rho8VecRat, hVecRat]
  rw [hsm a, hsm b, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    killingForm_smScaledOperatorTuple]
  split_ifs with h
  · subst h
    fin_cases a <;>
      simp only [c, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      first | (norm_num; done) | (rw [← mul_assoc, ← mul_inv, ← sq, hs3]; norm_num)
  · simp

/-- `smOperatorTuple` (`W₀, λ₃, λ₈, B, ρ₃, ρ₈, H`) is linearly independent in `e₇`. -/
theorem linearIndependent_smOperatorTuple : LinearIndependent ℂ smOperatorTuple := by
  rw [Fintype.linearIndependent_iff]; intro f hf k
  have hk := congrArg (killingForm ℂ (simpleLieAlgebra .E7 valid_E7) (smOperatorTuple k)) hf
  rw [map_sum, map_zero, Finset.sum_eq_single k] at hk
  · rw [map_smul, smul_eq_mul, killingForm_smOperatorTuple] at hk
    simp only [↓reduceIte] at hk
    have hdiag : (![18, 72, 72, 120, 72, 72, 30] : Fin 7 → ℂ) k ≠ 0 := by
      fin_cases k <;> norm_num
    exact (mul_eq_zero.mp hk).resolve_right hdiag
  · intro j _ hjk
    rw [map_smul, smul_eq_mul, killingForm_smOperatorTuple]
    simp only [hjk.symm, ↓reduceIte, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

end KillingFormAndOperators

section SubalgebraHelpersAndGradings

lemma e7Bas_repr_e7SpanSubalgebra_inl {Hidx Rsupp : Finset (Fin 7)}
    {hRH : Rsupp ⊆ Hidx} {x : simpleLieAlgebra .E7 valid_E7}
    (hx : x ∈ e7SpanSubalgebra Hidx Rsupp hRH) {k : Fin 7} (hk : k ∉ Hidx) :
    e7Bas.repr x (.inl k) = 0 := by
  rw [mem_e7SpanSubalgebra_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, hj, rfl⟩ | ⟨γ, _, rfl⟩
    · rw [← e7Bas_inl, e7Bas.repr_self, Finsupp.single_apply, ite_eq_right]
      intro h; exact False.elim (hk (Sum.inl.inj h ▸ hj))
    · rw [← e7Bas_inr, e7Bas.repr_self, Finsupp.single_apply, ite_eq_right]
      intro h; exact False.elim (Sum.inr_ne_inl h)
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul c _ _ ha => simp [ha]

lemma e7Bas_repr_e7SpanSubalgebra_inr {Hidx Rsupp : Finset (Fin 7)}
    {hRH : Rsupp ⊆ Hidx} {x : simpleLieAlgebra .E7 valid_E7}
    (hx : x ∈ e7SpanSubalgebra Hidx Rsupp hRH) {γ : Fin 126} (hγ : γ ∉ e7SubRoots Rsupp) :
    e7Bas.repr x (.inr γ) = 0 := by
  rw [mem_e7SpanSubalgebra_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨j, _, rfl⟩ | ⟨α, hα, rfl⟩
    · rw [← e7Bas_inl, e7Bas.repr_self, Finsupp.single_apply, ite_eq_right]
      intro h; exact False.elim (Sum.inl_ne_inr h)
    · rw [← e7Bas_inr, e7Bas.repr_self, Finsupp.single_apply, ite_eq_right]
      intro h; exact False.elim (hγ (Sum.inr.inj h ▸ hα))
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul c _ _ ha => simp [ha]

lemma e7Bas_repr_cartanElement_inl (w : Fin 7 → ℚ) (k : Fin 7) :
    e7Bas.repr (cartanElement fun j ↦ (w j : ℂ)) (.inl k) = (w k : ℂ) := by
  rw [cartanElement_def, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k]
  · rw [map_smul, Finsupp.smul_apply, ← e7Bas_inl, e7Bas.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [map_smul, Finsupp.smul_apply, ← e7Bas_inl, e7Bas.repr_self,
      Finsupp.single_eq_of_ne (fun h ↦ hjk (Sum.inl.inj h.symm)), smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

lemma cartanElement_mem_e7Span {Hidx Rsupp : Finset (Fin 7)} {hRH : Rsupp ⊆ Hidx}
    (w : Fin 7 → ℚ) (hw : ∀ j : Fin 7, w j ≠ 0 → j ∈ Hidx) :
    cartanElement (fun j ↦ (w j : ℂ)) ∈ e7SpanSubalgebra Hidx Rsupp hRH := by
  rw [cartanElement_def]
  refine Submodule.sum_mem (e7SpanSubalgebra Hidx Rsupp hRH).toSubmodule fun j _ ↦ ?_
  by_cases hj : w j = 0
  · simp [hj]
  · exact Submodule.smul_mem (e7SpanSubalgebra Hidx Rsupp hRH).toSubmodule _
      (e7H_mem_e7SpanSubalgebra hRH (hw j hj))

lemma e7_eq_sum_repr (x : simpleLieAlgebra .E7 valid_E7) :
    x = ∑ j : Fin 7, e7Bas.repr x (.inl j) • e7H j +
      ∑ γ : Fin 126, e7Bas.repr x (.inr γ) • e7E γ := by
  have h := (e7Bas.sum_repr x).symm
  rw [Fintype.sum_sum_type] at h
  simpa only [e7Bas_inl, e7Bas_inr] using h

lemma lie_cartanElement_mem_span_eq_zero {Hidx Rsupp : Finset (Fin 7)}
    {hRH : Rsupp ⊆ Hidx} (w : Fin 7 → ℚ) (hw : ∀ r ∈ e7SubRoots Rsupp, rootWeight w r = 0)
    {y : simpleLieAlgebra .E7 valid_E7} (hy : y ∈ e7SpanSubalgebra Hidx Rsupp hRH) :
    ⁅cartanElement (fun j ↦ (w j : ℂ)), y⁆ = 0 := by
  rw [mem_e7SpanSubalgebra_iff] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨j, _, rfl⟩ | ⟨γ, hγ, rfl⟩
    · rw [cartanElement_def, sum_lie]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_lie, lie_e7H_e7H, smul_zero]
    · rw [lie_cartanElement_e7E_rat, hw γ hγ, Rat.cast_zero, zero_smul]
  | zero => exact lie_zero _
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul c _ _ ha => rw [lie_smul, ha, smul_zero]

/-- Containment of the Standard Model Cartan operators inside `sl₂`, `sl₃`, `[g_SM, g_SM]`, and
`g_SM`. -/
theorem operators_mem_smSubalgebras :
    opW0 ∈ sl2InSm ∧ opLambda3 ∈ sl3ColorInSm ∧ opLambda8 ∈ sl3ColorInSm ∧
      opW0 ∈ smDerivedInE7 ∧ opLambda3 ∈ smDerivedInE7 ∧ opLambda8 ∈ smDerivedInE7 ∧
      opB ∈ smInE7 ∧ opB ∉ smDerivedInE7 := by
  have hnz : ∀ (a : Fin 7) (S : Finset (Fin 7)),
      (∀ j : Fin 7, smOpVecInt a j ≠ 0 → j ∈ S) →
      ∀ j : Fin 7, smOpVecRat a j ≠ 0 → j ∈ S := fun a S hS j hj ↦ hS j fun h0 ↦ by
    apply hj; rw [smOpVecRat_eq_div_six a j, h0]; norm_num
  have hw0_2 := hnz 0 sl2RootSet (by decide)
  have hl3_3 := hnz 1 sl3ColorRootSet (by decide)
  have hl8_3 := hnz 2 sl3ColorRootSet (by decide)
  have hw0_sm := hnz 0 smRootSet (by decide)
  have hl3_sm := hnz 1 smRootSet (by decide)
  have hl8_sm := hnz 2 smRootSet (by decide)
  have hb_5 := hnz 3 sl5NodeSet (by decide)
  rw [sl2InSm_def, sl3ColorInSm_def, smDerivedInE7_def, smInE7_def (by decide), opW0_def,
    opLambda3_def, opLambda8_def, opSqrt3Lambda8_def, opB_def]
  refine ⟨cartanElement_mem_e7Span w0VecRat hw0_2,
    cartanElement_mem_e7Span lambda3VecRat hl3_3,
    Submodule.smul_mem _ _ (cartanElement_mem_e7Span sqrt3Lambda8VecRat hl8_3),
    cartanElement_mem_e7Span w0VecRat hw0_sm,
    cartanElement_mem_e7Span lambda3VecRat hl3_sm,
    Submodule.smul_mem _ _ (cartanElement_mem_e7Span sqrt3Lambda8VecRat hl8_sm),
    cartanElement_mem_e7Span bVecRat hb_5, fun hB ↦ ?_⟩
  have h0 := e7Bas_repr_e7SpanSubalgebra_inl hB (show (3 : Fin 7) ∉ smRootSet by decide)
  rw [e7Bas_repr_cartanElement_inl] at h0
  norm_num [bVecRat, smOpVecRat] at h0

/-- Hypercharge `B` spans the unique Killing-orthogonal complement line to `(W₀, λ₃, λ₈)`
inside `h ∩ sl₅`. -/
theorem opB_unique_orth_line {x : simpleLieAlgebra .E7 valid_E7}
    (hxH : x ∈ chevalleyCartanSubalgebra .E7 valid_E7) (hx5 : x ∈ sl5InE7)
    (hW : killingForm ℂ (simpleLieAlgebra .E7 valid_E7) opW0 x = 0)
    (h3 : killingForm ℂ (simpleLieAlgebra .E7 valid_E7) opLambda3 x = 0)
    (h8 : killingForm ℂ (simpleLieAlgebra .E7 valid_E7) opLambda8 x = 0) :
    ∃ c : ℂ, x = c • opB := by
  let u : Fin 7 → ℂ := fun j ↦ e7Bas.repr x (.inl j)
  have hcartan_inr : ∀ y ∈ chevalleyCartanSubalgebra .E7 valid_E7,
      ∀ γ : Fin 126, e7Bas.repr y (.inr γ) = 0 := fun y hy γ ↦ by
    rw [mem_chevalleyCartanSubalgebra_iff] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [show chevalleyH .E7 valid_E7 j = e7H (finCongr TauCeti.DynkinType.rank_E7 j) from
            (e7H_def _).symm,
          ← e7Bas_inl, e7Bas.repr_self, Finsupp.single_eq_of_ne Sum.inr_ne_inl]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul c _ _ ha => simp [ha]
  have hx_eq : x = cartanElement u := by
    rw [e7_eq_sum_repr x, cartanElement_def]
    simp only [hcartan_inr x hxH, zero_smul, Finset.sum_const_zero, add_zero]; rfl
  rw [sl5InE7_def] at hx5
  have hu4 : u 4 = 0 := e7Bas_repr_e7SpanSubalgebra_inl hx5 (by decide)
  have hu5 : u 5 = 0 := e7Bas_repr_e7SpanSubalgebra_inl hx5 (by decide)
  have hu6 : u 6 = 0 := e7Bas_repr_e7SpanSubalgebra_inl hx5 (by decide)
  have h8' : killingForm ℂ (simpleLieAlgebra .E7 valid_E7) opSqrt3Lambda8 x = 0 := by
    rw [opLambda8_def, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at h8
    exact h8.resolve_left (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'))
  rw [hx_eq, opW0_def, killingForm_cartanElement_eq] at hW
  rw [hx_eq, opLambda3_def, killingForm_cartanElement_eq] at h3
  rw [hx_eq, opSqrt3Lambda8_def, killingForm_cartanElement_eq] at h8'
  rw [← e7CartanConcrete_eq, Fin.sum_univ_seven] at hW h3 h8'
  simp only [Fin.sum_univ_seven, w0VecRat, lambda3VecRat, sqrt3Lambda8VecRat, smOpVecRat,
    e7CartanConcrete_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hu4, hu5, hu6] at hW h3 h8'
  norm_num at hW h3 h8'
  have hc0 : u 0 = (1 / 3 : ℂ) * u 3 := by linear_combination (1 / 6 : ℂ) * h8' + (1 / 2) * h3
  have hc1 : u 1 = (1 / 2 : ℂ) * u 3 := by linear_combination hW
  have hc2 : u 2 = (2 / 3 : ℂ) * u 3 := by linear_combination (1 / 3 : ℂ) * h8'
  refine ⟨(1 / 2 : ℂ) * u 3, ?_⟩
  rw [hx_eq, opB_def, cartanElement_def, cartanElement_def, Finset.smul_sum, Fin.sum_univ_seven,
    Fin.sum_univ_seven]
  simp only [bVecRat, smOpVecRat, smul_smul, hu4, hu5, hu6, hc0, hc1, hc2]
  norm_num; module

/-- `2 * W₀` equals the Bourbaki node-2 simple coroot of `E₇`. -/
theorem two_mul_w0VecRat_eq_coroot :
    (fun j : Fin 7 ↦ 2 * w0VecRat j) = (fun j ↦ (e7Coroot (e7Simple 1) j : ℚ)) := by
  ext j; rw [e7Simple_eq, coroot_e7SimpleIndex]
  fin_cases j <;> simp [w0VecRat, smOpVecRat]

/-- Coordinate conversion into `E₇.rationalRootSystem`. -/
@[expose] def e7Coweight (v : Fin 7 → ℚ) : Fin (TauCeti.DynkinType.E7).rank → ℚ :=
  fun j ↦ v (finCongr TauCeti.DynkinType.rank_E7 j)

/-- `2 * W₀`, `3 * B`, and `3 * H` are coweights of `E₇` (`IsCoweight`) realizing the `5`-, `13`-,
and `7`-gradings on `E₇`, and `2 * W₀` is a coroot while `3 * H` is a fundamental coweight. -/
theorem operator_gradings_on_roots :
    let PR := (TauCeti.DynkinType.E7).rationalRootSystem valid_E7
    (∃ γ : Fin 126, (fun j ↦ 2 * w0VecRat j) = (fun j ↦ (e7Coroot γ j : ℚ))) ∧
      IsCoweight PR (e7Coweight (fun j ↦ 2 * w0VecRat j)) ∧
      IsCoweight PR (e7Coweight (fun j ↦ 3 * bVecRat j)) ∧
      IsCoweight PR (e7Coweight (fun j ↦ 3 * hVecRat j)) ∧
      (∀ γ : Fin 126,
        rootWeight w0VecRat γ ∈ ({-1, -(1 / 2), 0, 1 / 2, 1} : Finset ℚ) ∧
        rootWeight bVecRat γ ∈ ({-2, -(5 / 3), -(4 / 3), -1, -(2 / 3), -(1 / 3), 0,
          1 / 3, 2 / 3, 1, 4 / 3, 5 / 3, 2} : Finset ℚ) ∧
        rootWeight hVecRat γ ∈ ({-1, -(2 / 3), -(1 / 3), 0, 1 / 3, 2 / 3, 1} : Finset ℚ)) := by
  have h6 : ∀ γ : Fin 126,
      rootWeightSix 0 γ ∈ ({-6, -3, 0, 3, 6} : Finset ℤ) ∧
      rootWeightSix 3 γ ∈ ({-12, -10, -8, -6, -4, -2, 0, 2, 4, 6, 8, 10, 12} : Finset ℤ) ∧
      rootWeightSix 6 γ ∈ ({-6, -4, -2, 0, 2, 4, 6} : Finset ℤ) :=
    forall_fin126 fun a b ↦ by revert b; fin_cases a <;> decide
  have hpair : ∀ (v : Fin 7 → ℚ) (γ : Fin TauCeti.DynkinType.E7.numRoots),
      ((TauCeti.DynkinType.E7).rationalRootSystem valid_E7).toLinearMap
        (((TauCeti.DynkinType.E7).rationalRootSystem valid_E7).root γ) (e7Coweight v) =
        rootWeight v (finCongr TauCeti.DynkinType.numRoots_E7 γ) := fun v γ ↦ by
    rw [TauCeti.DynkinType.toLinearMap_rationalRootSystem, dotProduct,
      Fintype.sum_equiv (finCongr TauCeti.DynkinType.rank_E7) _
        (fun j : Fin 7 ↦ (e7Root (finCongr TauCeti.DynkinType.numRoots_E7 γ) j : ℚ) * v j)
        fun m ↦ by
          simp only [TauCeti.DynkinType.root_rationalRootSystem,
            simplyConnectedRootDatum_E7_root, e7Coweight]; rfl]
    rw [rootWeight_eq_sum_e7Root]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcow : ∀ (v : Fin 7 → ℚ) (k : ℤ), (∀ γ : Fin 126, ∃ z : ℤ, k * rootWeight v γ = z) →
      IsCoweight ((TauCeti.DynkinType.E7).rationalRootSystem valid_E7)
        (e7Coweight (fun j ↦ (k : ℚ) * v j)) := fun v k hk ↦ by
    rw [isCoweight_iff]; intro γ
    obtain ⟨z, hz⟩ := hk (finCongr TauCeti.DynkinType.numRoots_E7 γ)
    refine ⟨z, ?_⟩
    have hr : rootWeight (fun j ↦ (k : ℚ) * v j) (finCongr TauCeti.DynkinType.numRoots_E7 γ) =
        (k : ℚ) * rootWeight v (finCongr TauCeti.DynkinType.numRoots_E7 γ) := by
      simp only [rootWeight, mul_assoc, ← Finset.mul_sum]
    rw [hpair, hr, hz]
  refine ⟨⟨e7Simple 1, two_mul_w0VecRat_eq_coroot⟩, hcow w0VecRat 2 fun γ ↦ ?_,
    hcow bVecRat 3 fun γ ↦ ?_, hcow hVecRat 3 fun γ ↦ ?_, fun γ ↦ ?_⟩
  · have hmem := (h6 γ).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [show w0VecRat = smOpVecRat 0 from rfl, rootWeight_smOpVecRat]
    exact ⟨rootWeightSix 0 γ / 3, by rcases hmem with h | h | h | h | h <;> rw [h] <;> norm_num⟩
  · have hmem := (h6 γ).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [show bVecRat = smOpVecRat 3 from rfl, rootWeight_smOpVecRat]
    exact ⟨rootWeightSix 3 γ / 2, by
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num⟩
  · have hmem := (h6 γ).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [show hVecRat = smOpVecRat 6 from rfl, rootWeight_smOpVecRat]
    exact ⟨rootWeightSix 6 γ / 2, by
      rcases hmem with h | h | h | h | h | h | h <;> rw [h] <;> norm_num⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hmem := (h6 γ).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [show w0VecRat = smOpVecRat 0 from rfl, rootWeight_smOpVecRat]
      rcases hmem with h | h | h | h | h <;> rw [h] <;> norm_num
    · have hmem := (h6 γ).2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [show bVecRat = smOpVecRat 3 from rfl, rootWeight_smOpVecRat]
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
    · have hmem := (h6 γ).2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [show hVecRat = smOpVecRat 6 from rfl, rootWeight_smOpVecRat]
      rcases hmem with h | h | h | h | h | h | h <;> rw [h] <;> norm_num

end SubalgebraHelpersAndGradings

end Papers.arxiv_2012_03933
