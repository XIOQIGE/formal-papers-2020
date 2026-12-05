module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Miguel de Oliveira Vilaca, Bryan
   Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma, "Stability analysis for a new
   model of multispecies convection-diffusion-reaction in poroelastic tissue", arXiv:2001.00370,
   https://arxiv.org/abs/2001.00370, DOI: https://doi.org/10.1016/j.apm.2020.04.014. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2001_00370.DiscreteMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Errata Counterexamples, Newton Tangent System, and Concrete Witnesses

Formalizes the remaining Section 3 results of De Oliveira Vilaca, Gomez-Vargas, Kumar,
Ruiz-Baier, and Verma (`arXiv:2001.00370`): explicit counterexample theorems refuting each
literal typographical discrepancy in the printed Section 3 matrix equations against the
variational formulation, the four-block exact-Jacobian Newton tangent linear system, and
concrete finite-dimensional Euclidean coercivity and invertibility witnesses (including at the
paper's baseline physical parameters from `Model.lean`).

## Main declarations

* Errata counterexamples against the printed Section 3 matrix equations:
  `erratum_missing_factor_two_contradicts_momentum`,
  `erratum_negative_diffusion_sign_contradicts_species`,
  `erratum_alpha_storage_entry_contradicts_fluid_mass`,
  `erratum_J2_copied_from_Jf_contradicts_species2`,
  `erratum_F_in_matrix_A_and_swapped_cols_contradicts_momentum`,
  `erratum_W1_in_W2_row_and_collapsed_species_contradicts_species`.
* `newtonTangentMatrix`, `newtonTangentMatrix_def`, `newtonTangentMatrix_mulVec_iff`.
* Concrete Euclidean witnesses: `euclideanMassBilin`, `euclideanDivBilin`,
  `witness_poroelasticBlockForm_coercive`, `witness_repairedBlockMatrix_invertible`,
  `baseline_witness_invertible`.

## Source correspondence

- `z-for-arxiv.tex`, Section 3 (`sec:FE`, lines 803–874):
  printed basis-expanded equations and block matrix assembly (lines 803–855) and Newton tangent
  algebraic system (lines 857–873).

## Formalization Notes

Each of the six literal typographical discrepancies in `z-for-arxiv.tex` lines 805–852 (missing
factor `2` on `U^n`, `-Δt` sign on `a_4` and `a_5`, `c_0 + α / λ` instead of `c_0 + α^2 / λ`,
`J_2 = Δt J_f` instead of `Δt J_g`, `F` placed inside `A` and swapped `(P, Φ)` columns in the
momentum row, and `W_1^n` in the `W_2` row with collapsed species block) is refuted below under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open ContinuousLinearMap Elasticity Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Counterexamples to Printed Section 3 Typographical Discrepancies -/

section ErrataRefutations

/-- Omitting the factor `2` in the momentum mass-acceleration right-hand side contradicts the
implicit centred-difference variational momentum equation. -/
theorem erratum_missing_factor_two_contradicts_momentum :
    let m₁ := ContinuousLinearMap.mul ℝ ℝ
    let a₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let b₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let F : ℝ →L[ℝ] ℝ := 0
    let Δt : ℝ := 1
    let uPrev : ℝ := 0
    let uCurr : ℝ := 1
    let uNext : ℝ := 2
    (∀ v : ℝ, m₁ (backwardDiff2 Δt uNext uCurr uPrev) v + a₁ uNext v + b₁ v 0 = F v) ∧
      m₁ uNext 1 ≠ m₁ uCurr 1 - m₁ uPrev 1 := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · simp [backwardDiff2_def]
  · norm_num

/-- Printing `-Δt` instead of `+Δt` on the diffusion terms `a₄` and `a₅` contradicts the
backward-Euler species variational equations and can make the discrete operator singular. -/
theorem erratum_negative_diffusion_sign_contradicts_species :
    let m₄ := ContinuousLinearMap.mul ℝ ℝ
    let a₄ := ContinuousLinearMap.mul ℝ ℝ
    let a₅ := ContinuousLinearMap.mul ℝ ℝ
    let J₁ : ℝ →L[ℝ] ℝ := 0
    let J₂ : ℝ →L[ℝ] ℝ := 0
    let Δt : ℝ := 1
    let wCurr : ℝ := 1
    let wNext : ℝ := 1 / 2
    DiscreteSpeciesStep (⊤ : Submodule ℝ ℝ) m₄ a₄ a₅ J₁ J₂ Δt wCurr wNext wCurr wNext ∧
      (∀ w : ℝ, m₄ w 1 - Δt * a₄ w 1 ≠ Δt * J₁ 1 + m₄ wCurr 1) ∧
      (∀ w : ℝ, m₄ w 1 - Δt * a₅ w 1 ≠ Δt * J₂ 1 + m₄ wCurr 1) := by
  refine ⟨?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [discreteSpeciesStep_def]
    refine ⟨fun s _ ↦ ?_, fun s _ ↦ ?_⟩ <;> (simp [backwardDiff1_def]; ring)
  · simp
  · simp

/-- Printing `c₀ + α / λ` instead of `c₀ + α² / λ` in the fluid mass matrix entry disagrees with
the fluid-mass variational equation whenever `α ≠ 0` and `α ≠ 1`. -/
theorem erratum_alpha_storage_entry_contradicts_fluid_mass :
    let m₂ := ContinuousLinearMap.mul ℝ ℝ
    let a₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let b₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let G : ℝ →L[ℝ] ℝ := (5 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let Δt : ℝ := 1
    let c₀ : ℝ := 1
    let α : ℝ := 1 / 2
    let lam : ℝ := 1
    let pCurr : ℝ := 0
    let pNext : ℝ := 1
    (∀ q : ℝ,
      (c₀ + α ^ 2 / lam) * m₂ (backwardDiff1 Δt pNext pCurr) q + a₂ pNext q -
        b₂ q (backwardDiff1 Δt 0 0) = G q) ∧
      (c₀ + α / lam) * m₂ pNext 1 ≠ Δt * G 1 + (c₀ + α / lam) * m₂ pCurr 1 := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · simp only [backwardDiff1_def, ContinuousLinearMap.mul_apply', zero_apply, add_zero,
      sub_zero, smul_apply, id_apply, smul_eq_mul]
    ring
  · norm_num

/-- Defining `J₂ = Δt J_f` instead of `Δt J_g` contradicts the second chemical species
variational equation when `J_f ≠ J_g`. -/
theorem erratum_J2_copied_from_Jf_contradicts_species2 :
    let m₄ := ContinuousLinearMap.mul ℝ ℝ
    let a₅ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let J₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let J₂ : ℝ →L[ℝ] ℝ := 0
    let Δt : ℝ := 1
    let w₂Curr : ℝ := 0
    let w₂Next : ℝ := 0
    (∀ s₂ : ℝ, m₄ (backwardDiff1 Δt w₂Next w₂Curr) s₂ + a₅ w₂Next s₂ = J₂ s₂) ∧
      m₄ w₂Next 1 + Δt * a₅ w₂Next 1 ≠ Δt * J₁ 1 + m₄ w₂Curr 1 := by
  refine ⟨fun s₂ ↦ ?_, ?_⟩
  · simp
  · norm_num

/-- Placing the body/active load vector `F` inside the system matrix `A` multiplying the species
unknown, or swapping the pressure and total-pressure columns in the momentum row, contradicts
the variational momentum equation. -/
theorem erratum_F_in_matrix_A_and_swapped_cols_contradicts_momentum :
    let m₁ := ContinuousLinearMap.mul ℝ ℝ
    let a₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let b₁ := ContinuousLinearMap.mul ℝ ℝ
    let F : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let Δt : ℝ := 1
    ((∀ v : ℝ, m₁ (backwardDiff2 Δt 1 0 0) v + a₁ 1 v = F v) ∧
      m₁ 1 1 + (Δt ^ 2 * F 1) * (0 : ℝ) ≠ 2 * m₁ 0 1 - m₁ 0 1) ∧
    ((∀ v : ℝ, m₁ (backwardDiff2 Δt (-1) 0 0) v + a₁ (-1) v + b₁ v 1 = 0) ∧
      m₁ (-1) 1 + Δt ^ 2 * b₁ 1 0 ≠ 0) := by
  refine ⟨⟨fun v ↦ ?_, ?_⟩, ⟨fun v ↦ ?_, ?_⟩⟩
  · simp [backwardDiff2_def]
  · norm_num
  · simp [backwardDiff2_def]
  · norm_num

/-- Replacing `W₂^n` by `W₁^n` in the species right-hand side and collapsing the two species
equations into a single summed block contradict the decoupled backward-Euler species system. -/
theorem erratum_W1_in_W2_row_and_collapsed_species_contradicts_species :
    let m₄ := ContinuousLinearMap.mul ℝ ℝ
    let a₄ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let a₅ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := 0
    let J₁ : ℝ →L[ℝ] ℝ := 0
    let J₂ : ℝ →L[ℝ] ℝ := 0
    let Δt : ℝ := 1
    let w₁Curr : ℝ := 1
    let w₁Next : ℝ := 1
    let w₂Curr : ℝ := 0
    let w₂Next : ℝ := 0
    DiscreteSpeciesStep (⊤ : Submodule ℝ ℝ) m₄ a₄ a₅ J₁ J₂ Δt w₁Curr w₁Next w₂Curr w₂Next ∧
      (m₄ w₂Next 1 + Δt * a₅ w₂Next 1 ≠ Δt * J₂ 1 + m₄ w₁Curr 1) ∧
      ((m₄ w₂Next 1 + Δt * a₄ w₂Next 1) + (m₄ w₂Next 1 + Δt * a₅ w₂Next 1) ≠
        Δt * J₁ 1 + m₄ w₁Curr 1 + Δt * J₂ 1 + m₄ w₁Curr 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteSpeciesStep_def]
    refine ⟨fun s _ ↦ ?_, fun s _ ↦ ?_⟩ <;> simp
  · norm_num
  · norm_num

end ErrataRefutations

/-! ### 2. Exact-Jacobian Newton Tangent Block System -/

section NewtonTangent

variable {N₁ N₂ N₃ NW : ℕ}
  (A11 : Matrix (Fin N₁) (Fin N₁) ℝ) (B13 : Matrix (Fin N₁) (Fin N₂) ℝ)
  (F1 : Matrix (Fin N₁) (Fin NW) ℝ)
  (A22 : Matrix (Fin N₃) (Fin N₃) ℝ) (B23 : Matrix (Fin N₃) (Fin N₂) ℝ)
  (B32 : Matrix (Fin N₂) (Fin N₃) ℝ) (A33 : Matrix (Fin N₂) (Fin N₂) ℝ)
  (C42 : Matrix (Fin NW) (Fin N₁) ℝ) (J4 C41 A41 : Matrix (Fin NW) (Fin NW) ℝ)

/-- Four-block Newton tangent matrix over `Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ Fin NW` for the incremental
unknowns `(δU, δP, δΨ, δW)` with exact linearization blocks `F₁`, `C₄₂`, `J₄`, `C₄₁`. -/
def newtonTangentMatrix :
    Matrix (Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ Fin NW) (Fin N₁ ⊕ Fin N₃ ⊕ Fin N₂ ⊕ Fin NW) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl r, Sum.inl c => A11 r c
    | Sum.inl r, Sum.inr (Sum.inr (Sum.inl c)) => B13 r c
    | Sum.inl r, Sum.inr (Sum.inr (Sum.inr c)) => F1 r c
    | Sum.inr (Sum.inl r), Sum.inr (Sum.inl c) => A22 r c
    | Sum.inr (Sum.inl r), Sum.inr (Sum.inr (Sum.inl c)) => -B23 r c
    | Sum.inr (Sum.inr (Sum.inl r)), Sum.inl c => B13 c r
    | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inl c) => B32 r c
    | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inr (Sum.inl c)) => -A33 r c
    | Sum.inr (Sum.inr (Sum.inr r)), Sum.inl c => C42 r c
    | Sum.inr (Sum.inr (Sum.inr r)), Sum.inr (Sum.inr (Sum.inr c)) => J4 r c + C41 r c + A41 r c
    | _, _ => 0

/-- Definitional unfolding of `newtonTangentMatrix`. -/
theorem newtonTangentMatrix_def :
    newtonTangentMatrix A11 B13 F1 A22 B23 B32 A33 C42 J4 C41 A41 =
    Matrix.of fun i j ↦ match i, j with
      | Sum.inl r, Sum.inl c => A11 r c
      | Sum.inl r, Sum.inr (Sum.inr (Sum.inl c)) => B13 r c
      | Sum.inl r, Sum.inr (Sum.inr (Sum.inr c)) => F1 r c
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inl c) => A22 r c
      | Sum.inr (Sum.inl r), Sum.inr (Sum.inr (Sum.inl c)) => -B23 r c
      | Sum.inr (Sum.inr (Sum.inl r)), Sum.inl c => B13 c r
      | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inl c) => B32 r c
      | Sum.inr (Sum.inr (Sum.inl r)), Sum.inr (Sum.inr (Sum.inl c)) => -A33 r c
      | Sum.inr (Sum.inr (Sum.inr r)), Sum.inl c => C42 r c
      | Sum.inr (Sum.inr (Sum.inr r)), Sum.inr (Sum.inr (Sum.inr c)) =>
          J4 r c + C41 r c + A41 r c
      | _, _ => 0 := by rfl

/-- Block-row characterization of the Newton tangent linear system. -/
theorem newtonTangentMatrix_mulVec_iff
    (dU : Fin N₁ → ℝ) (dP : Fin N₃ → ℝ) (dΨ : Fin N₂ → ℝ) (dW : Fin NW → ℝ)
    (R1 : Fin N₁ → ℝ) (R2 : Fin N₃ → ℝ) (R3 : Fin N₂ → ℝ) (R4 : Fin NW → ℝ) :
    newtonTangentMatrix A11 B13 F1 A22 B23 B32 A33 C42 J4 C41 A41 *ᵥ
        Sum.elim dU (Sum.elim dP (Sum.elim dΨ dW)) =
      Sum.elim R1 (Sum.elim R2 (Sum.elim R3 R4)) ↔
    (A11 *ᵥ dU + B13 *ᵥ dΨ + F1 *ᵥ dW = R1) ∧
    (A22 *ᵥ dP - B23 *ᵥ dΨ = R2) ∧
    (B13ᵀ *ᵥ dU + B32 *ᵥ dP - A33 *ᵥ dΨ = R3) ∧
    (C42 *ᵥ dU + (J4 + C41 + A41) *ᵥ dW = R4) := by
  have hr1 : ∀ i, (newtonTangentMatrix A11 B13 F1 A22 B23 B32 A33 C42 J4 C41 A41 *ᵥ
      Sum.elim dU (Sum.elim dP (Sum.elim dΨ dW))) (Sum.inl i) =
      (A11 *ᵥ dU + B13 *ᵥ dΨ + F1 *ᵥ dW) i := fun i ↦ by
    simp [newtonTangentMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  have hr2 : ∀ i, (newtonTangentMatrix A11 B13 F1 A22 B23 B32 A33 C42 J4 C41 A41 *ᵥ
      Sum.elim dU (Sum.elim dP (Sum.elim dΨ dW))) (Sum.inr (Sum.inl i)) =
      (A22 *ᵥ dP - B23 *ᵥ dΨ) i := fun i ↦ by
    simp [newtonTangentMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hr3 : ∀ i, (newtonTangentMatrix A11 B13 F1 A22 B23 B32 A33 C42 J4 C41 A41 *ᵥ
      Sum.elim dU (Sum.elim dP (Sum.elim dΨ dW))) (Sum.inr (Sum.inr (Sum.inl i))) =
      (B13ᵀ *ᵥ dU + B32 *ᵥ dP - A33 *ᵥ dΨ) i := fun i ↦ by
    simp [newtonTangentMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc]
  have hr4 : ∀ i, (newtonTangentMatrix A11 B13 F1 A22 B23 B32 A33 C42 J4 C41 A41 *ᵥ
      Sum.elim dU (Sum.elim dP (Sum.elim dΨ dW))) (Sum.inr (Sum.inr (Sum.inr i))) =
      (C42 *ᵥ dU + (J4 + C41 + A41) *ᵥ dW) i := fun i ↦ by
    simp [newtonTangentMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.add_apply]
  constructor
  · intro heq
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa [hr1] using congrFun heq (Sum.inl i)
    · simpa [hr2] using congrFun heq (Sum.inr (Sum.inl i))
    · simpa [hr3] using congrFun heq (Sum.inr (Sum.inr (Sum.inl i)))
    · simpa [hr4] using congrFun heq (Sum.inr (Sum.inr (Sum.inr i)))
  · rintro ⟨h1, h2, h3, h4⟩
    ext idx
    rcases idx with i | (i | (i | i))
    · simpa [hr1] using congrFun h1 i
    · simpa [hr2] using congrFun h2 i
    · simpa [hr3] using congrFun h3 i
    · simpa [hr4] using congrFun h4 i

end NewtonTangent

/-! ### 3. Concrete Finite-Dimensional Euclidean Witness and Non-Vacuity -/

section ConcreteWitness

/-- Euclidean inner product as a continuous bilinear form on `EuclideanSpace ℝ (Fin d)`. -/
def euclideanMassBilin (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  innerSL ℝ

/-- Pointwise evaluation of `euclideanMassBilin`. -/
@[simp, grind =]
theorem euclideanMassBilin_apply (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    euclideanMassBilin d u v = ⟪u, v⟫_ℝ := by rfl

/-- Discrete divergence-pressure coupling bilinear form `-φ₀ (v₀ + v₁)` between
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`. -/
def euclideanDivBilin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (-(EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)))
    (EuclideanSpace.proj (0 : Fin 1))

/-- Pointwise evaluation of `euclideanDivBilin`. -/
@[simp, grind =]
theorem euclideanDivBilin_apply (v : EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 1)) :
    euclideanDivBilin v φ = -(v 0 + v 1) * φ 0 := by rfl

/-- Concrete finite-dimensional coercivity witness on `V = ℝ²`, `Q = Z = W = ℝ¹` for any
strictly positive physical parameters `Δt, c₀, μ, λ, κ, η`. -/
theorem witness_poroelasticBlockForm_coercive {Δt c₀ μ lam α κ η : ℝ}
    (hΔt : 0 < Δt) (hc₀ : 0 < c₀) (hμ : 0 < μ) (hlam : 0 < lam)
    (hκ : 0 < κ) (hη : 0 < η) :
    IsCoercive (poroelasticBlockForm
      (euclideanMassBilin 2) ((2 * μ) • euclideanMassBilin 2) euclideanDivBilin
      (euclideanMassBilin 1) (hydraulicMobility κ η • euclideanMassBilin 1)
      ((α / lam) • euclideanMassBilin 1) ((1 / lam) • euclideanMassBilin 1)
      Δt c₀ α lam) := by
  refine isCoercive_poroelasticBlockForm _ _ _ _ _ _ _ hΔt hc₀ hlam
    zero_lt_one zero_lt_one (one_div_pos.mpr hlam) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u; simp
  · intro u
    simp only [smul_apply, smul_eq_mul, euclideanMassBilin_apply, real_inner_self_eq_norm_sq]
    positivity
  · intro p; simp
  · intro p
    simp only [smul_apply, smul_eq_mul, euclideanMassBilin_apply, real_inner_self_eq_norm_sq]
    have hmob : 0 ≤ hydraulicMobility κ η := (hydraulicMobility_pos hκ hη).le
    positivity
  · intro ψ; simp
  · intro p ψ
    simp only [smul_apply, smul_eq_mul, euclideanMassBilin_apply, real_inner_self_eq_norm_sq]
    have hcs : ⟪p, ψ⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖ψ‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p ψ) 2
      simpa [sq_abs, mul_pow] using hsq
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (α / lam))
    have hEq : (α ^ 2 / lam) * ‖p‖ ^ 2 * (1 / lam * ‖ψ‖ ^ 2) =
        (α / lam) ^ 2 * (‖p‖ ^ 2 * ‖ψ‖ ^ 2) := by field_simp [hlam.ne']
    rw [mul_pow, hEq]
    exact hmul

/-- Concrete finite-dimensional invertibility and unique solvability of `repairedBlockMatrix`
on the standard orthonormal bases of `ℝ²` (`N₁ = 2`) and `ℝ¹` (`N₂ = N₃ = N₄ = 1`) for any
strictly positive physical parameters `Δt, c₀, μ, λ, κ, η, D₁, D₂`. -/
theorem witness_repairedBlockMatrix_invertible {Δt c₀ μ lam α κ η D₁ D₂ : ℝ}
    (hΔt : 0 < Δt) (hc₀ : 0 < c₀) (hμ : 0 < μ) (hlam : 0 < lam)
    (hκ : 0 < κ) (hη : 0 < η) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    let e2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    let e1 : Fin 1 → EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ
    let M := repairedBlockMatrix
      (gramMatrix (euclideanMassBilin 2) e2 e2)
      (Δt ^ 2 • gramMatrix ((2 * μ) • euclideanMassBilin 2) e2 e2)
      (gramMatrix euclideanDivBilin e2 e1)
      ((c₀ + α ^ 2 / lam) • gramMatrix (euclideanMassBilin 1) e1 e1)
      (Δt • gramMatrix (hydraulicMobility κ η • euclideanMassBilin 1) e1 e1)
      (gramMatrix ((α / lam) • euclideanMassBilin 1) e1 e1)
      (gramMatrix ((1 / lam) • euclideanMassBilin 1) e1 e1)
      (gramMatrix (euclideanMassBilin 1) e1 e1)
      (Δt • gramMatrix (D₁ • euclideanMassBilin 1) e1 e1)
      (Δt • gramMatrix (D₂ • euclideanMassBilin 1) e1 e1) Δt
    IsUnit M.det ∧ ∀ H, ∃! X, M *ᵥ X = H := by
  intro e2 e1 M
  have hgram_id : ∀ (d : ℕ) (x : Fin d → ℝ),
      dotProduct x (gramMatrix (euclideanMassBilin d)
        (EuclideanSpace.basisFun (Fin d) ℝ) (EuclideanSpace.basisFun (Fin d) ℝ) *ᵥ x) =
      ∑ i : Fin d, x i ^ 2 := by
    intro d x
    simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, euclideanMassBilin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ j : Fin d,
        ⟪(EuclideanSpace.basisFun (Fin d) ℝ) j, (EuclideanSpace.basisFun (Fin d) ℝ) i⟫_ℝ =
          if j = i then 1 else 0 :=
      fun j ↦ orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal j i
    simp only [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sq]
  have hdet : IsUnit M.det := by
    refine isUnit_det_repairedBlockMatrix _ _ _ _ _ _ _ _ _ _ Δt hΔt.ne' ?_ ?_ ?_ ?_
    · intro U hU
      have hsum_pos : 0 < ∑ i : Fin 2, U i ^ 2 := by
        obtain ⟨i₀, hi₀⟩ : ∃ i, U i ≠ 0 := Function.ne_iff.mp hU
        exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (U i))
          ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
      have hsmul : gramMatrix ((2 * μ) • euclideanMassBilin 2) e2 e2 =
          (2 * μ) • gramMatrix (euclideanMassBilin 2) e2 e2 := by ext i j; simp [gramMatrix_apply]
      rw [hsmul, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hgram_id 2 U]
      have hpos2 : 0 ≤ Δt ^ 2 * (2 * μ * ∑ i : Fin 2, U i ^ 2) := by positivity
      linarith
    · intro P Φ hPΦ
      have hsmul_a₂ : gramMatrix (hydraulicMobility κ η • euclideanMassBilin 1) e1 e1 =
          hydraulicMobility κ η • gramMatrix (euclideanMassBilin 1) e1 e1 := by
        ext i j; simp [gramMatrix_apply]
      have hsmul_b₂ : gramMatrix ((α / lam) • euclideanMassBilin 1) e1 e1 =
          (α / lam) • gramMatrix (euclideanMassBilin 1) e1 e1 := by
        ext i j; simp [gramMatrix_apply]
      have hsmul_a₃ : gramMatrix ((1 / lam) • euclideanMassBilin 1) e1 e1 =
          (1 / lam) • gramMatrix (euclideanMassBilin 1) e1 e1 := by
        ext i j; simp [gramMatrix_apply]
      rw [hsmul_a₂, hsmul_b₂, hsmul_a₃, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hgram_id 1 P, hgram_id 1 Φ]
      have hB2_eval : dotProduct Φ (gramMatrix (euclideanMassBilin 1) e1 e1 *ᵥ P) =
          Φ 0 * P 0 := by
        have hnorm1 : ‖e1 0‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0
        simp [dotProduct, Matrix.mulVec, gramMatrix_apply, hnorm1]
      rw [hB2_eval]
      simp only [Fin.sum_univ_one]
      have hmob : 0 < hydraulicMobility κ η := hydraulicMobility_pos hκ hη
      have hsq_nonneg : 0 ≤ (α * P 0 - Φ 0) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
      have hid : (c₀ + α ^ 2 / lam) * P 0 ^ 2 + Δt * (hydraulicMobility κ η * P 0 ^ 2) -
          2 * (α / lam * (Φ 0 * P 0)) + 1 / lam * Φ 0 ^ 2 =
          (c₀ + Δt * hydraulicMobility κ η) * P 0 ^ 2 + (α * P 0 - Φ 0) ^ 2 / lam := by
        field_simp [hlam.ne']; ring
      rw [hid]
      rcases hPΦ with hP | hΦ
      · have hP0 : P 0 ≠ 0 := fun hz ↦ hP (by ext i; fin_cases i; exact hz)
        have : 0 < P 0 ^ 2 := sq_pos_of_ne_zero hP0
        nlinarith [mul_pos hΔt hmob]
      · have hΦ0 : Φ 0 ≠ 0 := fun hz ↦ hΦ (by ext i; fin_cases i; exact hz)
        by_cases hP0 : P 0 = 0
        · rw [hP0]
          have : 0 < (α * 0 - Φ 0) ^ 2 / lam := by
            have : (α * 0 - Φ 0) ^ 2 = Φ 0 ^ 2 := by ring
            rw [this]; exact div_pos (sq_pos_of_ne_zero hΦ0) hlam
          linarith
        · have : 0 < P 0 ^ 2 := sq_pos_of_ne_zero hP0
          nlinarith [mul_pos hΔt hmob]
    · intro W₁ hW₁
      have hsmul : gramMatrix (D₁ • euclideanMassBilin 1) e1 e1 =
          D₁ • gramMatrix (euclideanMassBilin 1) e1 e1 := by ext i j; simp [gramMatrix_apply]
      rw [hsmul, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hgram_id 1 W₁]
      simp only [Fin.sum_univ_one]
      have hW0 : W₁ 0 ≠ 0 := fun hz ↦ hW₁ (by ext i; fin_cases i; exact hz)
      nlinarith [sq_pos_of_ne_zero hW0, mul_pos hΔt hD₁]
    · intro W₂ hW₂
      have hsmul : gramMatrix (D₂ • euclideanMassBilin 1) e1 e1 =
          D₂ • gramMatrix (euclideanMassBilin 1) e1 e1 := by ext i j; simp [gramMatrix_apply]
      rw [hsmul, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hgram_id 1 W₂]
      simp only [Fin.sum_univ_one]
      have hW0 : W₂ 0 ≠ 0 := fun hz ↦ hW₂ (by ext i; fin_cases i; exact hz)
      nlinarith [sq_pos_of_ne_zero hW0, mul_pos hΔt hD₂]
  exact ⟨hdet, existsUnique_repairedBlockMatrix_mulVec _ _ _ _ _ _ _ _ _ _ Δt hdet⟩

/-- Non-vacuous instantiation of `witness_repairedBlockMatrix_invertible` at the paper's baseline
physical parameters from `Model.lean` with time step `Δt = 1 / 10`. -/
theorem baseline_witness_invertible :
    let e2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    let e1 : Fin 1 → EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ
    let μ := shearModulus baselineE baselineNu
    let lam := lameFirstParam baselineE baselineNu
    let Δt : ℝ := 1 / 10
    let M := repairedBlockMatrix
      (gramMatrix (euclideanMassBilin 2) e2 e2)
      (Δt ^ 2 • gramMatrix ((2 * μ) • euclideanMassBilin 2) e2 e2)
      (gramMatrix euclideanDivBilin e2 e1)
      ((baselineC0 + baselineAlpha ^ 2 / lam) • gramMatrix (euclideanMassBilin 1) e1 e1)
      (Δt • gramMatrix (hydraulicMobility baselineKappa baselineEta • euclideanMassBilin 1) e1 e1)
      (gramMatrix ((baselineAlpha / lam) • euclideanMassBilin 1) e1 e1)
      (gramMatrix ((1 / lam) • euclideanMassBilin 1) e1 e1)
      (gramMatrix (euclideanMassBilin 1) e1 e1)
      (Δt • gramMatrix (baselineD1 • euclideanMassBilin 1) e1 e1)
      (Δt • gramMatrix (baselineD2 • euclideanMassBilin 1) e1 e1) Δt
    IsUnit M.det ∧ ∀ H, ∃! X, M *ᵥ X = H := by
  obtain ⟨hD1, hD2, _, _, _, hμ, hlam, _, hc0, hκ, _, hη, _⟩ := baseline_parameters_pos
  exact witness_repairedBlockMatrix_invertible (by norm_num : (0 : ℝ) < 1 / 10)
    hc0 hμ hlam hκ hη hD1 hD2

end ConcreteWitness

end Papers.arxiv_2001_00370
