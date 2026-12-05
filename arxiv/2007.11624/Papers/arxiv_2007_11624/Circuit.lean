module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Meister, Simon C. Benjamin, Earl T.
   Campbell, "Tailoring Term Truncations for Electronic Structure Calculations Using a Linear
   Combination of Unitaries", arXiv:2007.11624, https://arxiv.org/abs/2007.11624, DOI:
   https://doi.org/10.22331/q-2022-02-02-637. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2007_11624.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# LCU Circuit, Oblivious Amplitude Amplification, and Lemmas 1–2 (`arXiv:2007.11624`)

This module formalizes the LCU quantum circuit framework, oblivious amplitude amplification,
and Lemmas 1–2 of Appendix B (`sec:derivations`, `main.tex:1012–1057`) of
Meister, Benjamin, and Campbell (`arXiv:2007.11624`):

- Bipartite ancilla-system Hilbert space `AncSys Anc ℋ = PiLp 2 (fun _ : Anc ↦ ℋ)` with canonical
  product states `ancProd`, `ancKet` (built on `Cslib.Quantum.ket`, with an isometric equivalence
  to `Cslib.Quantum.prodState` on finite-dimensional `EuclideanSpace ℂ Sys`), `liftAnc`,
  `liftSys`, `selectOp`, projector `ancProj` (`Π`), reflection `ancRefl` (`R = 2 Π - 1`),
  LCU walk `lcuWalk` (`W`), and amplification operators `ampQ` (`Q = -W R W† R`) and `ampA`
  (`A = Q W`).
- Explicit Householder unitary preparation (`exists_unitary_prepare`) and Eq. (8) (`eq:W`).
- **Lemma 2** (`lemma:action_A`, `main.tex:1040–1057`): `Π A |0⟩|ψ⟩ = |0⟩ Ã |ψ⟩` (`lemma_action_A`),
  together with the exact contraction bound `‖amplifiedOp U s‖ ≤ 1` (`norm_amplifiedOp_le_one`).
- **Lemma 1** (`lemma:amp`, `main.tex:1016–1038`): exact oblivious amplitude amplification
  rotation for `Q^ν W |0⟩|ψ⟩` (`obliviousAmplitudeAmplification_pow`), Eq. (10) (`eq:amp`),
  the tuning formula `s(ν) = sin(π / (4 ν + 2))⁻¹` (`ampNormConst_one`,
  `ampNormConst_isEquivalent`), and the time-per-gate / truncation-convergence optimality of
  `ν = 1` (`ampEfficiency_lt_one_of_ge_three`, `ampEfficiency_one_lt_two`,
  `ampEfficiency_two_lt_bound`, `ampNormConst_one_lt_of_ge_two`,
  `fullTaylorTail_ampNormConst_one_lt`).
-/

public section

namespace Papers.arxiv_2007_11624

open scoped BigOperators InnerProductSpace
open Cslib.Quantum Filter Asymptotics

/-- Helper: elementary `ℓ² ≤ ℓ¹` norm bound on `PiLp 2`. -/
private theorem piLp_norm_le_sum {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, SeminormedAddCommGroup (β i)] (x : PiLp 2 β) :
    ‖x‖ ≤ ∑ i : ι, ‖x.ofLp i‖ := by
  have hS : 0 ≤ ∑ i : ι, ‖x.ofLp i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : ι, ‖x.ofLp i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x.ofLp j)) (Finset.mem_univ i))
      (norm_nonneg (x.ofLp i))
  nlinarith [norm_nonneg x]

section BipartiteStates

variable {Anc ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- The bipartite ancilla-system Hilbert space `ℂ^{Anc} ⊗ ℋ`, modeled canonically as the `L²`
direct sum `PiLp 2 (fun _ : Anc ↦ ℋ)` over the ancilla basis `Anc`. -/
abbrev AncSys (Anc ℋ : Type*) := PiLp 2 (fun _ : Anc ↦ ℋ)

/-- Product state `|χ⟩ ⊗ |ψ⟩` in `AncSys Anc ℋ`. -/
def ancProd (χ : EuclideanSpace ℂ Anc) (ψ : ℋ) : AncSys Anc ℋ :=
  WithLp.toLp 2 (fun a ↦ χ.ofLp a • ψ)

/-- Product basis state `|a⟩|ψ⟩` in `AncSys Anc ℋ`, reusing `Cslib.Quantum.ket`. -/
noncomputable def ancKet [DecidableEq Anc] (a : Anc) (ψ : ℋ) : AncSys Anc ℋ :=
  ancProd (ket a) ψ

/-- Coordinate formula for `ancProd`. -/
@[simp]
theorem ancProd_apply (χ : EuclideanSpace ℂ Anc) (ψ : ℋ) (a : Anc) :
    (ancProd χ ψ).ofLp a = χ.ofLp a • ψ := by
  rfl

/-- Coordinate formula for `ancKet`. -/
@[simp]
theorem ancKet_apply [DecidableEq Anc] (a b : Anc) (ψ : ℋ) :
    (ancKet a ψ).ofLp b = if b = a then ψ else 0 := by
  simp [ancKet, ancProd, ket_apply]

/-- `ancProd` is linear in its first argument. -/
theorem ancProd_add_left (χ₁ χ₂ : EuclideanSpace ℂ Anc) (ψ : ℋ) :
    ancProd (χ₁ + χ₂) ψ = ancProd χ₁ ψ + ancProd χ₂ ψ := by
  ext a; simp [add_smul]

/-- `ancProd` is scalar-homogeneous in its first argument. -/
theorem ancProd_smul_left (c : ℂ) (χ : EuclideanSpace ℂ Anc) (ψ : ℋ) :
    ancProd (c • χ) ψ = c • ancProd χ ψ := by
  ext a; simp [mul_smul]

/-- `ancProd` distributes over finite sums in its first argument. -/
theorem ancProd_sum_left {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℂ Anc) (ψ : ℋ) :
    ancProd (∑ i ∈ s, f i) ψ = ∑ i ∈ s, ancProd (f i) ψ := by
  ext a
  simp only [ancProd_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_smul]

/-- `ancKet` is linear in the system state. -/
theorem ancKet_add [DecidableEq Anc] (a : Anc) (ψ₁ ψ₂ : ℋ) :
    ancKet a (ψ₁ + ψ₂) = ancKet a ψ₁ + ancKet a ψ₂ := by
  ext b; simp only [ancKet_apply, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp

/-- `ancKet` is scalar-homogeneous in the system state. -/
theorem ancKet_smul [DecidableEq Anc] (a : Anc) (c : ℂ) (ψ : ℋ) :
    ancKet a (c • ψ) = c • ancKet a ψ := by
  ext b; simp only [ancKet_apply, WithLp.ofLp_smul, Pi.smul_apply]; split_ifs <;> simp

/-- `ancKet` distributes over finite sums in the system state. -/
theorem ancKet_sum [DecidableEq Anc] {ι : Type*} (a : Anc) (s : Finset ι) (f : ι → ℋ) :
    ancKet a (∑ i ∈ s, f i) = ∑ i ∈ s, ancKet a (f i) := by
  ext b
  simp only [ancKet_apply, WithLp.ofLp_sum, Finset.sum_apply]
  split_ifs <;> simp

end BipartiteStates

section BipartiteFinite

variable {Anc ℋ : Type*} [Fintype Anc]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Inner product of two product states factorizes: `⟪χ₁ ⊗ ψ₁, χ₂ ⊗ ψ₂⟫ = ⟪χ₁, χ₂⟫ ⟪ψ₁, ψ₂⟫`. -/
theorem inner_ancProd (χ₁ χ₂ : EuclideanSpace ℂ Anc) (ψ₁ ψ₂ : ℋ) :
    ⟪ancProd χ₁ ψ₁, ancProd χ₂ ψ₂⟫_ℂ = ⟪χ₁, χ₂⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, ancProd_apply, inner_smul_left, inner_smul_right,
    Finset.sum_mul, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Norm of a product state factorizes: `‖χ ⊗ ψ‖ = ‖χ‖ * ‖ψ‖`. -/
theorem norm_ancProd (χ : EuclideanSpace ℂ Anc) (ψ : ℋ) :
    ‖ancProd χ ψ‖ = ‖χ‖ * ‖ψ‖ := by
  have hsq : ‖ancProd χ ψ‖ ^ 2 = (‖χ‖ * ‖ψ‖) ^ 2 := by
    have h1 : ((‖ancProd χ ψ‖ : ℂ) ^ 2) = ⟪ancProd χ ψ, ancProd χ ψ⟫_ℂ :=
      (@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (ancProd χ ψ)).symm
    have h2 : ((‖χ‖ : ℂ) ^ 2) = ⟪χ, χ⟫_ℂ := (@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ χ).symm
    have h3 : ((‖ψ‖ : ℂ) ^ 2) = ⟪ψ, ψ⟫_ℂ := (@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ ψ).symm
    have hc : ((‖ancProd χ ψ‖ ^ 2 : ℝ) : ℂ) = (((‖χ‖ * ‖ψ‖) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, h1, inner_ancProd, ← h2, ← h3]
      push_cast
      ring
    exact Complex.ofReal_injective hc
  have hmul : 0 ≤ ‖χ‖ * ‖ψ‖ := mul_nonneg (norm_nonneg χ) (norm_nonneg ψ)
  nlinarith [norm_nonneg (ancProd χ ψ)]

/-- Norm of `|a⟩|ψ⟩` equals `‖ψ‖`. -/
@[simp]
theorem norm_ancKet [DecidableEq Anc] (a : Anc) (ψ : ℋ) : ‖ancKet a ψ‖ = ‖ψ‖ := by
  rw [ancKet, norm_ancProd, norm_ket, one_mul]

/-- Inner product of `|a⟩` with any vector `χ : EuclideanSpace ℂ Anc` extracts `χ.ofLp a`. -/
@[simp]
theorem inner_ket_left [DecidableEq Anc] (a : Anc) (χ : EuclideanSpace ℂ Anc) :
    ⟪ket a, χ⟫_ℂ = χ.ofLp a := by
  simp [PiLp.inner_apply, ket_apply]

/-- Inner product of `χ` with `|a⟩` extracts `star (χ.ofLp a)`. -/
@[simp]
theorem inner_ket_right [DecidableEq Anc] (a : Anc) (χ : EuclideanSpace ℂ Anc) :
    ⟪χ, ket a⟫_ℂ = star (χ.ofLp a) := by
  rw [← inner_conj_symm, inner_ket_left]
  rfl

/-- Canonical linear isometry equivalence between `AncSys Anc (EuclideanSpace ℂ Sys)` and the
`Cslib.Quantum` bipartite space `EuclideanSpace ℂ (Anc × Sys)`, identifying `ancProd` with
`Cslib.Quantum.prodState`. -/
noncomputable def ancSysEquivProdState {Sys : Type*} [Fintype Sys] :
    AncSys Anc (EuclideanSpace ℂ Sys) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Anc × Sys) :=
  { toLinearEquiv :=
      { toFun := fun v ↦ WithLp.toLp 2 (fun p : Anc × Sys ↦ (v.ofLp p.1).ofLp p.2)
        invFun := fun w ↦ WithLp.toLp 2 (fun a ↦ WithLp.toLp 2 (fun s ↦ w.ofLp (a, s)))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    norm_map' := fun v ↦ by
      change ‖WithLp.toLp 2 (fun p : Anc × Sys ↦ (v.ofLp p.1).ofLp p.2)‖ = ‖v‖
      have hsq : ‖WithLp.toLp 2 (fun p : Anc × Sys ↦ (v.ofLp p.1).ofLp p.2)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [PiLp.norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Anc × Sys ↦ (v.ofLp p.1).ofLp p.2)),
        norm_nonneg v] }

/-- `ancSysEquivProdState` maps `ancProd χ ψ` to `Cslib.Quantum.prodState χ ψ`. -/
theorem ancSysEquivProdState_ancProd {Sys : Type*} [Fintype Sys]
    (χ : EuclideanSpace ℂ Anc) (ψ : EuclideanSpace ℂ Sys) :
    ancSysEquivProdState (ancProd χ ψ) = prodState χ ψ := by
  ext ⟨a, s⟩
  change ((ancProd χ ψ).ofLp a).ofLp s = (prodState χ ψ).ofLp (a, s)
  simp [prodState_apply]

/-- Helper constructing a continuous linear map on `AncSys Anc ℋ` from its finite matrix of
operator blocks `M a b : ℋ →L[ℂ] ℋ`. -/
noncomputable def blockOp (M : Anc → Anc → (ℋ →L[ℂ] ℋ)) :
    AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun a ↦ ∑ b : Anc, M a b (v.ofLp b))
      map_add' := fun v w ↦ by
        ext a; simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext a; simp [Finset.smul_sum] }
    (∑ a : Anc, ∑ b : Anc, ‖M a b‖)
    (fun v ↦ by
      have hcoord : ∀ a : Anc, ‖∑ b : Anc, M a b (v.ofLp b)‖ ≤ (∑ b : Anc, ‖M a b‖) * ‖v‖ := by
        intro a
        calc
          ‖∑ b : Anc, M a b (v.ofLp b)‖
              ≤ ∑ b : Anc, ‖M a b (v.ofLp b)‖ := norm_sum_le _ _
          _ ≤ ∑ b : Anc, ‖M a b‖ * ‖v.ofLp b‖ :=
            Finset.sum_le_sum fun b _ ↦ ContinuousLinearMap.le_opNorm _ _
          _ ≤ ∑ b : Anc, ‖M a b‖ * ‖v‖ :=
            Finset.sum_le_sum fun b _ ↦
              mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v b) (norm_nonneg _)
          _ = (∑ b : Anc, ‖M a b‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      calc
        ‖WithLp.toLp 2 (fun a ↦ ∑ b : Anc, M a b (v.ofLp b))‖
            ≤ ∑ a : Anc, ‖∑ b : Anc, M a b (v.ofLp b)‖ := piLp_norm_le_sum _
        _ ≤ ∑ a : Anc, (∑ b : Anc, ‖M a b‖) * ‖v‖ := Finset.sum_le_sum fun a _ ↦ hcoord a
        _ = (∑ a : Anc, ∑ b : Anc, ‖M a b‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm)

/-- Coordinate action of `blockOp`. -/
@[simp]
theorem blockOp_apply (M : Anc → Anc → (ℋ →L[ℂ] ℋ)) (v : AncSys Anc ℋ) (a : Anc) :
    (blockOp M v).ofLp a = ∑ b : Anc, M a b (v.ofLp b) := by
  rfl

/-- Composition of two `blockOp` operators corresponds to block matrix multiplication. -/
theorem blockOp_comp (M N : Anc → Anc → (ℋ →L[ℂ] ℋ)) :
    blockOp M ∘L blockOp N = blockOp (fun a c ↦ ∑ b : Anc, M a b ∘L N b c) := by
  ext v a
  simp only [ContinuousLinearMap.comp_apply, blockOp_apply, FunLike.coe_sum,
    Finset.sum_apply, map_sum]
  rw [Finset.sum_comm]

/-- Lifting an ancilla operator `P` to `P ⊗ 1` on `AncSys Anc ℋ`. -/
noncomputable def liftAnc [DecidableEq Anc]
    (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc) :
    AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  blockOp (fun a b ↦ ⟪ket a, P (ket b)⟫_ℂ • ContinuousLinearMap.id ℂ ℋ)

/-- Coordinate formula for `liftAnc P`. -/
theorem liftAnc_apply [DecidableEq Anc] (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)
    (v : AncSys Anc ℋ) (a : Anc) :
    (liftAnc P v).ofLp a = ∑ b : Anc, ⟪ket a, P (ket b)⟫_ℂ • v.ofLp b := by
  simp only [liftAnc, blockOp_apply, smul_apply, ContinuousLinearMap.id_apply]

/-- `(P ⊗ 1)(|χ⟩|ψ⟩) = |P χ⟩|ψ⟩`. -/
theorem liftAnc_ancProd [DecidableEq Anc] (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)
    (χ : EuclideanSpace ℂ Anc) (ψ : ℋ) :
    liftAnc P (ancProd χ ψ) = ancProd (P χ) ψ := by
  ext a
  rw [liftAnc_apply, ancProd_apply]
  have hlin : (P χ).ofLp a = ∑ b : Anc, χ.ofLp b * ⟪ket a, P (ket b)⟫_ℂ := by
    conv_lhs => rw [← sum_smul_ket χ, map_sum, ← inner_ket_left a]
    simp only [map_smul, inner_sum, inner_smul_right]
  rw [hlin, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ancProd_apply, smul_smul, mul_comm]

/-- `liftAnc` maps the identity to the identity. -/
@[simp]
theorem liftAnc_one [DecidableEq Anc] :
    liftAnc (1 : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc) =
      (1 : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) := by
  ext v a
  rw [liftAnc_apply]
  simp only [one_apply_eq_self, inner_ket_left, ket_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `liftAnc` preserves operator composition: `(P ∘L Q) ⊗ 1 = (P ⊗ 1) ∘L (Q ⊗ 1)`. -/
theorem liftAnc_comp [DecidableEq Anc] (P Q : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc) :
    liftAnc (P ∘L Q) = (liftAnc P : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L liftAnc Q := by
  ext v a
  simp only [ContinuousLinearMap.comp_apply, liftAnc_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hQ : Q (ket b) = ∑ c : Anc, ⟪ket c, Q (ket b)⟫_ℂ • ket c := by
    conv_lhs => rw [← sum_smul_ket (Q (ket b))]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [inner_ket_left]
  conv_lhs => rw [hQ, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm]

/-- The `SELECT` operator `S |j⟩|ψ⟩ = |j⟩ V_j |ψ⟩` (`main.tex:125`). -/
noncomputable def selectOp (V : Anc → (ℋ →L[ℂ] ℋ)) :
    AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ := by
  classical
  exact blockOp (fun a b ↦ if a = b then V a else 0)

/-- Coordinate formula for `selectOp V`. -/
@[simp]
theorem selectOp_apply (V : Anc → (ℋ →L[ℂ] ℋ)) (v : AncSys Anc ℋ) (a : Anc) :
    (selectOp V v).ofLp a = V a (v.ofLp a) := by
  classical
  simp only [selectOp, blockOp_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Action of `SELECT` on a product basis state: `S |j⟩|ψ⟩ = |j⟩ (V_j |ψ⟩)` (`main.tex:125`). -/
theorem selectOp_ancKet [DecidableEq Anc] (V : Anc → (ℋ →L[ℂ] ℋ)) (j : Anc) (ψ : ℋ) :
    selectOp V (ancKet j ψ) = ancKet j (V j ψ) := by
  ext a
  simp only [selectOp_apply, ancKet_apply]
  split_ifs with h
  · subst h; rfl
  · simp

/-- Composition of `selectOp` acts pointwise on each ancilla branch. -/
theorem selectOp_comp (V W : Anc → (ℋ →L[ℂ] ℋ)) :
    selectOp V ∘L selectOp W = selectOp (fun a ↦ V a ∘L W a) := by
  ext v a; simp

/-- Lifting a system operator `U` to `1 ⊗ U` on `AncSys Anc ℋ`. -/
noncomputable def liftSys (U : ℋ →L[ℂ] ℋ) : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  selectOp (fun _ ↦ U)

/-- Coordinate formula for `liftSys U`. -/
@[simp]
theorem liftSys_apply (U : ℋ →L[ℂ] ℋ) (v : AncSys Anc ℋ) (a : Anc) :
    (liftSys U v).ofLp a = U (v.ofLp a) := by
  simp [liftSys]

/-- `(1 ⊗ U)(|a⟩|ψ⟩) = |a⟩(U |ψ⟩)`. -/
@[simp]
theorem liftSys_ancKet [DecidableEq Anc] (U : ℋ →L[ℂ] ℋ) (a : Anc) (ψ : ℋ) :
    liftSys U (ancKet a ψ) = ancKet a (U ψ) :=
  selectOp_ancKet (fun _ ↦ U) a ψ

/-- `liftSys` preserves composition. -/
theorem liftSys_comp (U V : ℋ →L[ℂ] ℋ) :
    (liftSys (U ∘L V) : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = liftSys U ∘L liftSys V := by
  ext v a; simp

/-- `liftSys` preserves scalar multiplication. -/
theorem liftSys_smul (c : ℂ) (U : ℋ →L[ℂ] ℋ) :
    (liftSys (c • U) : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = c • liftSys U := by
  ext v a; simp

/-- `liftSys` preserves addition. -/
theorem liftSys_add (U V : ℋ →L[ℂ] ℋ) :
    (liftSys (U + V) : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = liftSys U + liftSys V := by
  ext v a; simp

/-- `liftSys` preserves subtraction. -/
theorem liftSys_sub (U V : ℋ →L[ℂ] ℋ) :
    (liftSys (U - V) : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = liftSys U - liftSys V := by
  ext v a; simp

/-- The projector `Π = |a₀⟩⟨a₀| ⊗ 1` onto ancilla state `|a₀⟩` (`main.tex:144`). -/
noncomputable def ancProj [DecidableEq Anc] (a₀ : Anc) :
    AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  selectOp (fun a ↦ if a = a₀ then 1 else 0)

/-- Coordinate formula for `ancProj a₀`. -/
@[simp]
theorem ancProj_apply [DecidableEq Anc] (a₀ : Anc) (v : AncSys Anc ℋ) (a : Anc) :
    (ancProj a₀ v).ofLp a = if a = a₀ then v.ofLp a₀ else 0 := by
  simp only [ancProj, selectOp_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- `Π` fixes `|a₀⟩|ψ⟩` and annihilates `|a⟩|ψ⟩` for `a ≠ a₀`. -/
@[simp]
theorem ancProj_ancKet [DecidableEq Anc] (a₀ a : Anc) (ψ : ℋ) :
    ancProj a₀ (ancKet a ψ) = if a = a₀ then ancKet a₀ ψ else 0 := by
  ext b
  by_cases ha : a = a₀
  · subst ha
    simp only [ite_true, ancProj_apply, ancKet_apply]
  · simp only [ha, ite_false, ancProj_apply, ancKet_apply, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hb : b = a₀
    · subst hb; simp [Ne.symm ha]
    · simp [hb]

/-- `Π` is idempotent: `Π² = Π`. -/
@[simp]
theorem ancProj_comp_ancProj [DecidableEq Anc] (a₀ : Anc) :
    (ancProj a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L ancProj a₀ = ancProj a₀ := by
  ext v a
  simp only [ContinuousLinearMap.comp_apply, ancProj_apply]
  split_ifs <;> simp

/-- `Π` commutes with `1 ⊗ U`. -/
theorem ancProj_comp_liftSys [DecidableEq Anc] (a₀ : Anc) (U : ℋ →L[ℂ] ℋ) :
    (ancProj a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L liftSys U = liftSys U ∘L ancProj a₀ := by
  ext v a
  simp only [ContinuousLinearMap.comp_apply, ancProj_apply, liftSys_apply]
  split_ifs <;> simp

/-- The reflection operator `R = 2 Π - 1` about `|a₀⟩` (`main.tex:144`). -/
noncomputable def ancRefl [DecidableEq Anc] (a₀ : Anc) :
    AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  (2 : ℂ) • ancProj a₀ - 1

/-- Semantic formula for `ancRefl`. -/
theorem ancRefl_eq [DecidableEq Anc] (a₀ : Anc) :
    (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = (2 : ℂ) • ancProj a₀ - 1 := by
  rfl

/-- `R` is an involution: `R² = 1`. -/
@[simp]
theorem ancRefl_comp_ancRefl [DecidableEq Anc] (a₀ : Anc) :
    (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L ancRefl a₀ = 1 := by
  unfold ancRefl
  ext v a
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, ancProj_apply]
  split_ifs <;> simp [two_smul]

/-- The LCU operator `W = (P† ⊗ 1) S (P ⊗ 1)` (`main.tex:129`). -/
noncomputable def lcuWalk [DecidableEq Anc]
    (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)
    (V : Anc → (ℋ →L[ℂ] ℋ)) : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  liftAnc (ContinuousLinearMap.adjoint P) ∘L selectOp V ∘L liftAnc P

/-- Semantic formula for `lcuWalk`. -/
theorem lcuWalk_eq [DecidableEq Anc]
    (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)
    (V : Anc → (ℋ →L[ℂ] ℋ)) :
    lcuWalk P V = liftAnc (ContinuousLinearMap.adjoint P) ∘L selectOp V ∘L liftAnc P := by
  rfl

/-- Block-encoding action of `W = (P† ⊗ 1) S (P ⊗ 1)` (`eq:W`, `main.tex:133`): when
`P |a₀⟩ = (1 / √s) ∑_j √β_j |j⟩`, projecting `W |a₀⟩|ψ⟩` onto `|a₀⟩` yields
`(1 / s) |a₀⟩ (∑_j β_j V_j |ψ⟩)`. -/
theorem lcuWalk_proj_ancKet [DecidableEq Anc]
    (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)
    (V : Anc → (ℋ →L[ℂ] ℋ)) (a₀ : Anc) (β : Anc → ℝ) (s : ℝ)
    (hβ : ∀ j, 0 ≤ β j) (hs : 0 < s)
    (hP : P (ket a₀) = ((Real.sqrt s)⁻¹ : ℂ) • ∑ j : Anc, (Real.sqrt (β j) : ℂ) • ket j)
    (ψ : ℋ) :
    ancProj a₀ (lcuWalk P V (ancKet a₀ ψ)) =
      ((1 / s : ℝ) : ℂ) • ancKet a₀ ((∑ j : Anc, (β j : ℂ) • V j) ψ) := by
  have hcoord : ∀ j : Anc, (P (ket a₀)).ofLp j = ((Real.sqrt (β j) / Real.sqrt s : ℝ) : ℂ) := by
    intro j
    rw [hP]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    ring
  ext a
  simp only [ancProj_apply, WithLp.ofLp_smul, Pi.smul_apply, ancKet_apply]
  split_ifs with ha
  · subst ha
    simp only [lcuWalk, ContinuousLinearMap.comp_apply]
    rw [ancKet, liftAnc_ancProd, liftAnc_apply]
    simp only [selectOp_apply, ancProd_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_ket_right, hcoord j]
    simp only [map_smul, smul_smul]
    congr 1
    have hsq : Real.sqrt (β j) / Real.sqrt s * (Real.sqrt (β j) / Real.sqrt s) = β j / s := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (hβ j), Real.mul_self_sqrt (le_of_lt hs)]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hsq]
    push_cast
    ring
  · simp

/-- Operator-level block-encoding identity `Π W Π = Π (1 ⊗ (1 / s) ∑_j β_j V_j)` (`eq:W`). -/
theorem lcuWalk_block_encoding [DecidableEq Anc]
    (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)
    (V : Anc → (ℋ →L[ℂ] ℋ)) (a₀ : Anc) (β : Anc → ℝ) (s : ℝ)
    (hβ : ∀ j, 0 ≤ β j) (hs : 0 < s)
    (hP : P (ket a₀) = ((Real.sqrt s)⁻¹ : ℂ) • ∑ j : Anc, (Real.sqrt (β j) : ℂ) • ket j) :
    ancProj a₀ ∘L lcuWalk P V ∘L ancProj a₀ =
      ancProj a₀ ∘L liftSys (((1 / s : ℝ) : ℂ) • ∑ j : Anc, (β j : ℂ) • V j) := by
  ext v a
  simp only [ContinuousLinearMap.comp_apply, ancProj_apply]
  split_ifs with ha
  · have hv : ancProj a₀ v = ancKet a₀ (v.ofLp a₀) := by
      ext b
      simp [ancProj_apply, ancKet_apply]
    rw [hv]
    have h1 := congrArg (fun w : AncSys Anc ℋ ↦ w.ofLp a₀)
      (lcuWalk_proj_ancKet P V a₀ β s hβ hs hP (v.ofLp a₀))
    simpa [ancProj_apply, ancKet_apply] using h1
  · rfl

/-- Decomposition of `W |a₀⟩|ψ⟩` into signal `(1 / s) |a₀⟩ U |ψ⟩` plus an orthogonal garbage state
annihilated by `Π` (`eq:W`, `main.tex:133–135`). -/
theorem lcuWalk_apply_ancKet [DecidableEq Anc]
    (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)
    (V : Anc → (ℋ →L[ℂ] ℋ)) (a₀ : Anc) (β : Anc → ℝ) (s : ℝ)
    (hβ : ∀ j, 0 ≤ β j) (hs : 0 < s)
    (hP : P (ket a₀) = ((Real.sqrt s)⁻¹ : ℂ) • ∑ j : Anc, (Real.sqrt (β j) : ℂ) • ket j)
    (ψ : ℋ) :
    ∃ garbage : AncSys Anc ℋ,
      ancProj a₀ garbage = 0 ∧
      lcuWalk P V (ancKet a₀ ψ) =
        ((1 / s : ℝ) : ℂ) • ancKet a₀ ((∑ j : Anc, (β j : ℂ) • V j) ψ) + garbage := by
  let Q : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ := ContinuousLinearMap.id ℂ (AncSys Anc ℋ) - ancProj a₀
  refine ⟨Q (lcuWalk P V (ancKet a₀ ψ)), ?_, ?_⟩
  · have hcomp : (ancProj a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L Q = 0 := by
      simp only [Q, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
        ancProj_comp_ancProj, sub_self]
    exact congrArg (fun f : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ ↦ f (lcuWalk P V (ancKet a₀ ψ))) hcomp
  · rw [← lcuWalk_proj_ancKet P V a₀ β s hβ hs hP ψ]
    simp [Q]

end BipartiteFinite

section BipartiteAdjoint

variable {Anc ℋ : Type*} [Fintype Anc]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Adjoint of `blockOp M` is `blockOp` of the conjugate-transpose block matrix. -/
theorem adjoint_blockOp (M : Anc → Anc → (ℋ →L[ℂ] ℋ)) :
    ContinuousLinearMap.adjoint (blockOp M) =
      blockOp (fun a b ↦ ContinuousLinearMap.adjoint (M b a)) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (blockOp (fun a b ↦ ContinuousLinearMap.adjoint (M b a))) (blockOp M)).mpr fun v w ↦ ?_
  simp only [PiLp.inner_apply, blockOp_apply, inner_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact ContinuousLinearMap.adjoint_inner_left (M a b) (w.ofLp b) (v.ofLp a)

/-- Adjoint commutes with `liftAnc`: `(P ⊗ 1)† = P† ⊗ 1`. -/
theorem adjoint_liftAnc [DecidableEq Anc] (P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc) :
    ContinuousLinearMap.adjoint (liftAnc P : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) =
      liftAnc (ContinuousLinearMap.adjoint P) := by
  unfold liftAnc
  rw [adjoint_blockOp]
  congr 1
  ext a b x
  simp only [map_smulₛₗ, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply]
  congr 1
  rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_right, starRingEnd_self_apply]

/-- Lifting a unitary ancilla operator gives a unitary operator on `AncSys Anc ℋ`. -/
theorem liftAnc_mem_unitary [DecidableEq Anc]
    {P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc}
    (hP : P ∈ unitary (EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc)) :
    (liftAnc P : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) := by
  rw [Unitary.mem_iff] at hP ⊢
  have hP1 : ContinuousLinearMap.adjoint P ∘L P = 1 := hP.1
  have hP2 : P ∘L ContinuousLinearMap.adjoint P = 1 := hP.2
  change ContinuousLinearMap.adjoint (liftAnc P : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L
      liftAnc P = 1 ∧
    (liftAnc P : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L
      ContinuousLinearMap.adjoint (liftAnc P : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = 1
  rw [adjoint_liftAnc, ← liftAnc_comp, ← liftAnc_comp, hP1, hP2, liftAnc_one]
  exact ⟨rfl, rfl⟩

/-- Adjoint of `selectOp V` acts by `(V a)†` on each branch. -/
theorem adjoint_selectOp (V : Anc → (ℋ →L[ℂ] ℋ)) :
    ContinuousLinearMap.adjoint (selectOp V) =
      selectOp (fun a ↦ ContinuousLinearMap.adjoint (V a)) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (selectOp (fun a ↦ ContinuousLinearMap.adjoint (V a))) (selectOp V)).mpr fun v w ↦ ?_
  simp only [PiLp.inner_apply, selectOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact ContinuousLinearMap.adjoint_inner_left (V a) (w.ofLp a) (v.ofLp a)

/-- `SELECT` is unitary whenever every branch operator `V j` is unitary. -/
theorem selectOp_mem_unitary {V : Anc → (ℋ →L[ℂ] ℋ)}
    (hV : ∀ j, V j ∈ unitary (ℋ →L[ℂ] ℋ)) :
    selectOp V ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) := by
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint (selectOp V) ∘L selectOp V = 1 ∧
    selectOp V ∘L ContinuousLinearMap.adjoint (selectOp V) = 1
  rw [adjoint_selectOp, selectOp_comp, selectOp_comp]
  constructor <;> (ext v a; simp only [selectOp_apply, one_apply_eq_self])
  · have h := (Unitary.mem_iff.mp (hV a)).1
    exact congrArg (fun f : ℋ →L[ℂ] ℋ ↦ f (v.ofLp a)) h
  · have h := (Unitary.mem_iff.mp (hV a)).2
    exact congrArg (fun f : ℋ →L[ℂ] ℋ ↦ f (v.ofLp a)) h

/-- Adjoint commutes with `liftSys`. -/
theorem adjoint_liftSys (U : ℋ →L[ℂ] ℋ) :
    ContinuousLinearMap.adjoint (liftSys U : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) =
      liftSys (ContinuousLinearMap.adjoint U) :=
  adjoint_selectOp (fun _ ↦ U)

/-- `Π` is self-adjoint: `Π† = Π`. -/
@[simp]
theorem adjoint_ancProj [DecidableEq Anc] (a₀ : Anc) :
    ContinuousLinearMap.adjoint (ancProj a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = ancProj a₀ := by
  unfold ancProj
  rw [adjoint_selectOp]
  congr 1
  ext a
  split_ifs <;> simp [ContinuousLinearMap.adjoint_one]

/-- `R` is self-adjoint. -/
@[simp]
theorem adjoint_ancRefl [DecidableEq Anc] (a₀ : Anc) :
    ContinuousLinearMap.adjoint (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = ancRefl a₀ := by
  simp [ancRefl, map_smulₛₗ, ContinuousLinearMap.adjoint_one, map_ofNat]

/-- `R` is unitary. -/
theorem ancRefl_mem_unitary [DecidableEq Anc] (a₀ : Anc) :
    (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) := by
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L
      ancRefl a₀ = 1 ∧
    (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∘L
      ContinuousLinearMap.adjoint (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) = 1
  simp

/-- `W` is unitary whenever `P` and all `V j` are unitary. -/
theorem lcuWalk_mem_unitary [DecidableEq Anc]
    {P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc}
    {V : Anc → (ℋ →L[ℂ] ℋ)}
    (hP : P ∈ unitary (EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc))
    (hV : ∀ j, V j ∈ unitary (ℋ →L[ℂ] ℋ)) :
    lcuWalk P V ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) := by
  unfold lcuWalk
  have h1 : (liftAnc (ContinuousLinearMap.adjoint P) : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) ∈
      unitary _ := by
    rw [← adjoint_liftAnc]
    exact Unitary.star_mem (liftAnc_mem_unitary hP)
  exact Submonoid.mul_mem _ h1 (Submonoid.mul_mem _ (selectOp_mem_unitary hV)
    (liftAnc_mem_unitary hP))

/-- The oblivious amplitude amplification iterate `Q = -W R W† R` (`eq:q`, `main.tex:142`). -/
noncomputable def ampQ [DecidableEq Anc] (W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) (a₀ : Anc) :
    AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  -(W ∘L ancRefl a₀ ∘L ContinuousLinearMap.adjoint W ∘L ancRefl a₀)

/-- The single-step amplified operator `A = Q W = -W R W† R W` (`main.tex:150`). -/
noncomputable def ampA [DecidableEq Anc] (W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) (a₀ : Anc) :
    AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ :=
  ampQ W a₀ ∘L W

/-- `Q` is unitary whenever `W` is unitary. -/
theorem ampQ_mem_unitary [DecidableEq Anc] {W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ}
    (hW : W ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ)) (a₀ : Anc) :
    ampQ W a₀ ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) := by
  unfold ampQ
  have hR := ancRefl_mem_unitary (ℋ := ℋ) a₀
  have hprod : W ∘L ancRefl a₀ ∘L ContinuousLinearMap.adjoint W ∘L ancRefl a₀ ∈ unitary _ :=
    Submonoid.mul_mem _ hW (Submonoid.mul_mem _ hR (Submonoid.mul_mem _ (Unitary.star_mem hW) hR))
  rw [Unitary.mem_iff] at hprod ⊢
  simpa [star_neg] using hprod

/-- `A = Q W` is unitary whenever `W` is unitary. -/
theorem ampA_mem_unitary [DecidableEq Anc] {W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ}
    (hW : W ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ)) (a₀ : Anc) :
    ampA W a₀ ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ) :=
  Submonoid.mul_mem _ (ampQ_mem_unitary hW a₀) hW

end BipartiteAdjoint

section HouseholderPrepare

variable {Anc : Type*} [Fintype Anc] [DecidableEq Anc]

/-- Explicit Householder unitary preparation: for any finite ancilla basis `Anc`, basis element
`a₀`, and unit vector `v : EuclideanSpace ℂ Anc`, there exists a unitary operator `P` mapping
`|a₀⟩` to `v`. -/
theorem exists_unitary_prepare (a₀ : Anc) (v : EuclideanSpace ℂ Anc)
    (hv : ‖v‖ = 1) :
    ∃ P ∈ unitary (EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc), P (ket a₀) = v := by
  set e : EuclideanSpace ℂ Anc := ket a₀
  have he : ‖e‖ = 1 := norm_ket a₀
  set c : ℂ := ⟪e, v⟫_ℂ
  set ω : ℂ := if c = 0 then 1 else -((‖c‖ : ℂ) / c)
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hc : c = 0
    · simp [ω, hc]
    · simp only [ω, hc, ite_false, norm_neg, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg c)]
      exact div_self (norm_ne_zero_iff.mpr hc)
  have hω_mul : star ω * ω = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]
    norm_num
  have hω_mul' : ω * star ω = 1 := by rw [mul_comm]; exact hω_mul
  have hinner_real : ⟪e, ω • v⟫_ℂ = -(‖c‖ : ℂ) := by
    rw [inner_smul_right]
    by_cases hc : c = 0
    · simp [ω, hc, c]
    · simp only [ω, hc, ite_false]
      field_simp [hc]
      simp [c]
  by_cases hEq : ω • v = e
  · refine ⟨(star ω) • 1, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      change ContinuousLinearMap.adjoint ((star ω) • (1 : EuclideanSpace ℂ Anc →L[ℂ] _)) ∘L
          ((star ω) • 1) = 1 ∧
        ((star ω) • (1 : EuclideanSpace ℂ Anc →L[ℂ] _)) ∘L
          ContinuousLinearMap.adjoint ((star ω) • 1) = 1
      simp only [map_smulₛₗ, ContinuousLinearMap.adjoint_one, Complex.star_def,
        starRingEnd_self_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul]
      have hone : (1 : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc) ∘L 1 = 1 := one_mul 1
      rw [hone]
      exact ⟨by rw [show (starRingEnd ℂ) ω * ω = 1 from hω_mul, one_smul],
        by rw [show ω * (starRingEnd ℂ) ω = 1 from hω_mul', one_smul]⟩
    · change (star ω) • (1 : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc) e = v
      rw [one_apply_eq_self, ← hEq, smul_smul, hω_mul, one_smul]
  · set u : EuclideanSpace ℂ Anc := e - ω • v
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
    have hu_c : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_ne)
    set H : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc :=
      1 - ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) •
        (ContinuousLinearMap.toSpanSingleton ℂ u ∘L innerSL ℂ u)
    have hH_adj : ContinuousLinearMap.adjoint H = H := by
      simp only [H, map_sub, ContinuousLinearMap.adjoint_one, map_smulₛₗ,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_innerSL_apply,
        ContinuousLinearMap.adjoint_toSpanSingleton, Complex.conj_ofReal]
    have hnorm_sq : ∀ z : EuclideanSpace ℂ Anc, ⟪z, z⟫_ℂ = (‖z‖ : ℂ) ^ 2 := fun z ↦ by
      simp
    have hH_sq : H ∘L H = 1 := by
      ext x i
      have hH_apply : ∀ y, H y = y - ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) • (⟪u, y⟫_ℂ • u) := fun y ↦ by
        simp [H]
      have hHH : H (H x) = x := by
        rw [hH_apply, hH_apply, inner_sub_right, inner_smul_right, inner_smul_right, hnorm_sq u]
        have hcoeff : ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * ((‖u‖ : ℂ) ^ 2) = 2 := by
          push_cast
          field_simp [hu_c]
        have hterm :
            ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) •
              ((⟪u, x⟫_ℂ - ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * (⟪u, x⟫_ℂ * ((‖u‖ : ℂ) ^ 2))) • u) =
            -(((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) • (⟪u, x⟫_ℂ • u)) := by
          rw [smul_smul, smul_smul, ← neg_smul]
          congr 1
          have hmul :
              ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * (⟪u, x⟫_ℂ * ((‖u‖ : ℂ) ^ 2)) = 2 * ⟪u, x⟫_ℂ := by
            calc
              ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * (⟪u, x⟫_ℂ * ((‖u‖ : ℂ) ^ 2))
                  = (((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * ((‖u‖ : ℂ) ^ 2)) * ⟪u, x⟫_ℂ := by ring
              _ = 2 * ⟪u, x⟫_ℂ := by rw [hcoeff]
          rw [hmul]
          ring
        rw [hterm]
        abel
      simp [hHH]
    have hH_e : H e = ω • v := by
      have hconj : ⟪ω • v, e⟫_ℂ = -(‖c‖ : ℂ) := by
        rw [← inner_conj_symm, hinner_real]
        simp
      have hue : ⟪u, e⟫_ℂ = (1 + ‖c‖ : ℝ) := by
        simp only [u, inner_sub_left, hnorm_sq e, he, hconj]
        push_cast
        ring
      have hunorm : ((‖u‖ : ℂ) ^ 2) = 2 * ((1 + ‖c‖ : ℝ) : ℂ) := by
        rw [← hnorm_sq u]
        simp only [u, inner_sub_left, inner_sub_right, hnorm_sq e, hnorm_sq (ω • v), he, norm_smul,
          hω_norm, hv, mul_one, hinner_real, hconj]
        push_cast
        ring
      have hfactor : ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) * ⟪u, e⟫_ℂ = 1 := by
        rw [hue, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, hunorm]
        have hne : ((1 + ‖c‖ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (show (0 : ℝ) < 1 + ‖c‖ by positivity).ne'
        field_simp [hne]
      change e - ((2 / (‖u‖ ^ 2 : ℝ) : ℝ) : ℂ) • (⟪u, e⟫_ℂ • u) = ω • v
      rw [smul_smul, hfactor, one_smul]
      simp [u]
    refine ⟨(star ω) • H, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      change ContinuousLinearMap.adjoint ((star ω) • H) ∘L ((star ω) • H) = 1 ∧
        ((star ω) • H) ∘L ContinuousLinearMap.adjoint ((star ω) • H) = 1
      simp only [map_smulₛₗ, hH_adj, Complex.star_def, starRingEnd_self_apply,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hH_sq, smul_smul]
      exact ⟨by rw [show (starRingEnd ℂ) ω * ω = 1 from hω_mul, one_smul],
        by rw [show ω * (starRingEnd ℂ) ω = 1 from hω_mul', one_smul]⟩
    · change (star ω) • H e = v
      rw [hH_e, smul_smul, hω_mul, one_smul]

end HouseholderPrepare

section LemmaActionA

variable {Anc ℋ : Type*} [Fintype Anc] [DecidableEq Anc]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- **Lemma 2 (operator form, `lemma:action_A`, `main.tex:1040–1057`)**:
If `W` is unitary and block-encodes `U / s` via `Π W Π = Π (1 ⊗ (1 / s) U)`, then
`Π A Π = Π (1 ⊗ ((3 / s) U - (4 / s³) U U† U))`. -/
theorem lemma_action_A_op {W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ}
    (hW : W ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ))
    (a₀ : Anc) (U : ℋ →L[ℂ] ℋ) (s : ℝ)
    (hblock : ancProj a₀ ∘L W ∘L ancProj a₀ = ancProj a₀ ∘L liftSys (((1 / s : ℝ) : ℂ) • U)) :
    ancProj a₀ ∘L ampA W a₀ ∘L ancProj a₀ =
      ancProj a₀ ∘L liftSys (LCUHamiltonian.amplifiedOp U s) := by
  set P := (ancProj a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ)
  have hWW : W ∘L ContinuousLinearMap.adjoint W = 1 := (Unitary.mem_iff.mp hW).2
  have hW'W : ContinuousLinearMap.adjoint W ∘L W = 1 := (Unitary.mem_iff.mp hW).1
  have hblock_adj : P ∘L ContinuousLinearMap.adjoint W ∘L P =
      P ∘L liftSys (((1 / s : ℝ) : ℂ) • ContinuousLinearMap.adjoint U) := by
    have hadj := congrArg ContinuousLinearMap.adjoint hblock
    simp only [P, ContinuousLinearMap.adjoint_comp, adjoint_ancProj, adjoint_liftSys,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.comp_assoc] at hadj
    rw [hadj, ancProj_comp_liftSys]
  have honeL : ∀ X : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ, 1 ∘L X = X := fun X ↦ one_mul X
  have hexpand : P ∘L ampA W a₀ ∘L P =
      (-4 : ℂ) • (P ∘L W ∘L P ∘L ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) +
        (3 : ℂ) • (P ∘L W ∘L P) := by
    unfold ampA ampQ ancRefl
    have h1 : ∀ X Y : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ,
        X ∘L ((2 : ℂ) • P - 1) ∘L Y = (2 : ℂ) • (X ∘L P ∘L Y) - X ∘L Y := fun X Y ↦ by
      simp [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.smul_comp, honeL]
    calc
      P ∘L (-(W ∘L ((2 : ℂ) • P - 1) ∘L ContinuousLinearMap.adjoint W ∘L
          ((2 : ℂ) • P - 1)) ∘L W) ∘L P
          = -(P ∘L W ∘L ((2 : ℂ) • P - 1) ∘L ContinuousLinearMap.adjoint W ∘L
              ((2 : ℂ) • P - 1) ∘L W ∘L P) := by
            simp [ContinuousLinearMap.comp_assoc]
      _ = -(P ∘L W ∘L ((2 : ℂ) • P - 1) ∘L
            ((2 : ℂ) • (ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) -
              ContinuousLinearMap.adjoint W ∘L W ∘L P)) := by
            rw [h1 (ContinuousLinearMap.adjoint W) (W ∘L P)]
      _ = -(P ∘L W ∘L ((2 : ℂ) • P - 1) ∘L
            ((2 : ℂ) • (ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) - P)) := by
            rw [← ContinuousLinearMap.comp_assoc (ContinuousLinearMap.adjoint W) W P, hW'W,
              honeL]
      _ = -((2 : ℂ) • (P ∘L W ∘L P ∘L ((2 : ℂ) • (ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) -
              P)) -
            P ∘L W ∘L ((2 : ℂ) • (ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) - P)) := by
            rw [← ContinuousLinearMap.comp_assoc P W, h1 (P ∘L W)]
            simp [ContinuousLinearMap.comp_assoc]
      _ = -((4 : ℂ) • (P ∘L W ∘L P ∘L ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) -
            (2 : ℂ) • (P ∘L W ∘L P) -
            ((2 : ℂ) • (P ∘L (W ∘L ContinuousLinearMap.adjoint W) ∘L P ∘L W ∘L P) -
              P ∘L W ∘L P)) := by
            simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul, smul_sub,
              smul_smul, ContinuousLinearMap.comp_assoc, P, ancProj_comp_ancProj]
            norm_num
      _ = -((4 : ℂ) • (P ∘L W ∘L P ∘L ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) -
            (2 : ℂ) • (P ∘L W ∘L P) -
            ((2 : ℂ) • (P ∘L W ∘L P) - P ∘L W ∘L P)) := by
            rw [hWW, honeL, ← ContinuousLinearMap.comp_assoc P P, ancProj_comp_ancProj]
      _ = (-4 : ℂ) • (P ∘L W ∘L P ∘L ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P) +
            (3 : ℂ) • (P ∘L W ∘L P) := by
            module
  have hPP : ∀ X : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ, P ∘L P ∘L X = P ∘L X := fun X ↦ by
    rw [← ContinuousLinearMap.comp_assoc, ancProj_comp_ancProj]
  have hPL : ∀ (A : ℋ →L[ℂ] ℋ) (Y : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ),
      liftSys A ∘L P ∘L Y = P ∘L liftSys A ∘L Y := fun A Y ↦ by
    rw [← ContinuousLinearMap.comp_assoc, ← ancProj_comp_liftSys, ContinuousLinearMap.comp_assoc]
  have htriple : P ∘L W ∘L P ∘L ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P =
      P ∘L liftSys (((1 / s ^ 3 : ℝ) : ℂ) • (U ∘L ContinuousLinearMap.adjoint U ∘L U)) := by
    have hmid :
        P ∘L W ∘L P ∘L ContinuousLinearMap.adjoint W ∘L P ∘L W ∘L P =
          (P ∘L W ∘L P) ∘L (P ∘L ContinuousLinearMap.adjoint W ∘L P) ∘L (P ∘L W ∘L P) := by
      simp only [ContinuousLinearMap.comp_assoc, hPP]
    rw [hmid, hblock, hblock_adj]
    simp only [ContinuousLinearMap.comp_assoc, hPL, hPP]
    simp only [liftSys_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_smul, ← liftSys_comp]
    congr 1
    push_cast
    ring
  rw [hexpand, htriple, hblock, LCUHamiltonian.amplifiedOp_eq]
  simp only [liftSys_sub, liftSys_smul, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.comp_smul, smul_smul]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · congr 1
    push_cast
    ring
  · rw [← neg_smul]
    congr 1
    push_cast
    ring

/-- **Lemma 2 (`lemma:action_A`, `main.tex:1040–1057`)**:
The action of `Π A` on a product state `|a₀⟩|ψ⟩` is
`Π A |a₀⟩|ψ⟩ = |a₀⟩ ((-4 / s³) U U† U + (3 / s) U) |ψ⟩`. -/
theorem lemma_action_A {W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ}
    (hW : W ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ))
    (a₀ : Anc) (U : ℋ →L[ℂ] ℋ) (s : ℝ)
    (hblock : ancProj a₀ ∘L W ∘L ancProj a₀ = ancProj a₀ ∘L liftSys (((1 / s : ℝ) : ℂ) • U))
    (ψ : ℋ) :
    ancProj a₀ (ampA W a₀ (ancKet a₀ ψ)) =
      ancKet a₀ (LCUHamiltonian.amplifiedOp U s ψ) := by
  have h := congrArg (fun f : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ ↦ f (ancKet a₀ ψ))
    (lemma_action_A_op hW a₀ U s hblock)
  simpa only [ContinuousLinearMap.comp_apply, ancProj_ancKet, ite_true, liftSys_ancKet] using h

/-- **Lemma 2 specialized to an LCU walk `W = (P† ⊗ 1) S (P ⊗ 1)`**. -/
theorem lemma_action_A_lcu
    {P : EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc}
    {V : Anc → (ℋ →L[ℂ] ℋ)} (a₀ : Anc) (β : Anc → ℝ) (s : ℝ)
    (hP_unit : P ∈ unitary (EuclideanSpace ℂ Anc →L[ℂ] EuclideanSpace ℂ Anc))
    (hV_unit : ∀ j, V j ∈ unitary (ℋ →L[ℂ] ℋ))
    (hβ : ∀ j, 0 ≤ β j) (hs : 0 < s)
    (hP : P (ket a₀) = ((Real.sqrt s)⁻¹ : ℂ) • ∑ j : Anc, (Real.sqrt (β j) : ℂ) • ket j)
    (ψ : ℋ) :
    ancProj a₀ (ampA (lcuWalk P V) a₀ (ancKet a₀ ψ)) =
      ancKet a₀ (LCUHamiltonian.amplifiedOp (∑ j : Anc, (β j : ℂ) • V j) s ψ) :=
  lemma_action_A (lcuWalk_mem_unitary hP_unit hV_unit) a₀ _ s
    (lcuWalk_block_encoding P V a₀ β s hβ hs hP) ψ

end LemmaActionA

section AmplifiedOpContraction

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Exact Hilbert-space contraction bound for `Ã = (3 / s) U - (4 / s³) U U† U`: whenever `s > 0`
and `‖U‖ ≤ s`, `‖Ã‖ ≤ 1` (via `1 - (9 A - 24 A² + 16 A³) = (1 - 4 A)² (1 - A) ≥ 0` for `A = X† X`
and `X = s⁻¹ U`). -/
theorem norm_amplifiedOp_le_one (U : ℋ →L[ℂ] ℋ) {s : ℝ} (hs : 0 < s) (hU : ‖U‖ ≤ s) :
    ‖LCUHamiltonian.amplifiedOp U s‖ ≤ 1 := by
  set X : ℋ →L[ℂ] ℋ := ((s⁻¹ : ℝ) : ℂ) • U
  have hX_norm : ‖X‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hs))]
    exact (inv_mul_le_iff₀ hs).mpr (by simpa using hU)
  have hamp : LCUHamiltonian.amplifiedOp U s =
      (3 : ℂ) • X - (4 : ℂ) • (X ∘L ContinuousLinearMap.adjoint X ∘L X) := by
    rw [LCUHamiltonian.amplifiedOp_eq]
    simp only [X, map_smulₛₗ, Complex.conj_ofReal,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, hamp]
  set A : ℋ →L[ℂ] ℋ := ContinuousLinearMap.adjoint X ∘L X
  have hA_adj : ContinuousLinearMap.adjoint A = A := by
    simp [A]
  set w : ℋ := v - (4 : ℂ) • (A v)
  have hXw_le : ‖X w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 : ‖X w‖ ≤ ‖w‖ := le_trans (ContinuousLinearMap.le_opNorm X w)
      (mul_le_of_le_one_left (norm_nonneg w) hX_norm)
    nlinarith [norm_nonneg (X w), norm_nonneg w]
  have hy : ((3 : ℂ) • X - (4 : ℂ) • (X ∘L A)) v = (3 : ℂ) • X v - (4 : ℂ) • X (A v) := by
    simp
  have hid : ((‖w‖ ^ 2 - ‖X w‖ ^ 2 : ℝ) : ℂ) =
      ((‖v‖ ^ 2 - ‖(3 : ℂ) • X v - (4 : ℂ) • X (A v)‖ ^ 2 : ℝ) : ℂ) := by
    have hinnerA : ∀ y z : ℋ, ⟪X y, X z⟫_ℂ = ⟪y, A z⟫_ℂ := fun y z ↦ by
      simp [A, ContinuousLinearMap.adjoint_inner_right]
    have hA_symm : ∀ y z : ℋ, ⟪A y, z⟫_ℂ = ⟪y, A z⟫_ℂ := fun y z ↦ by
      rw [← hA_adj, ContinuousLinearMap.adjoint_inner_left, hA_adj]
    have hnorm_sq : ∀ z : ℋ, ((‖z‖ : ℂ) ^ 2) = ⟪z, z⟫_ℂ := fun z ↦ by simp
    simp only [Complex.ofReal_sub, Complex.ofReal_pow]
    rw [hnorm_sq w, hnorm_sq (X w), hnorm_sq v, hnorm_sq ((3 : ℂ) • X v - (4 : ℂ) • X (A v))]
    simp only [w, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hinnerA, hA_symm, map_ofNat]
    ring
  have hre : ‖w‖ ^ 2 - ‖X w‖ ^ 2 = ‖v‖ ^ 2 - ‖(3 : ℂ) • X v - (4 : ℂ) • X (A v)‖ ^ 2 :=
    Complex.ofReal_injective hid
  have hsq : ‖(3 : ℂ) • X v - (4 : ℂ) • X (A v)‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  have hgoal : ‖((3 : ℂ) • X - (4 : ℂ) • (X ∘L A)) v‖ ≤ ‖v‖ := by
    rw [hy]
    nlinarith [norm_nonneg ((3 : ℂ) • X v - (4 : ℂ) • X (A v)), norm_nonneg v]
  simpa [A, ContinuousLinearMap.comp_assoc] using hgoal

end AmplifiedOpContraction

section LemmaAmp

variable {Anc ℋ : Type*} [Fintype Anc] [DecidableEq Anc]
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- **Oblivious amplitude amplification (`lemma:amp`, `main.tex:1020–1024`)**:
When `W` is unitary, `U` is unitary, `s > 1`, and `Π W Π = Π (1 ⊗ (1 / s) U)`, letting
`θ = arcsin(s⁻¹)` and `g_perp = (cos θ)⁻¹ (1 - Π) W |a₀⟩|ψ⟩`, we have `Π g_perp = 0`,
`‖g_perp‖ = ‖ψ‖`, and for every `ν : ℕ`,
`(Q^ν W) |a₀⟩|ψ⟩ = sin((2ν + 1) θ) |a₀⟩(U |ψ⟩) + cos((2ν + 1) θ) g_perp`. -/
theorem obliviousAmplitudeAmplification_pow {W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ}
    (hW : W ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ))
    (a₀ : Anc) {U : ℋ →L[ℂ] ℋ} (hU : U ∈ unitary (ℋ →L[ℂ] ℋ)) {s : ℝ} (hs : 1 < s)
    (hblock : ancProj a₀ ∘L W ∘L ancProj a₀ = ancProj a₀ ∘L liftSys (((1 / s : ℝ) : ℂ) • U))
    (ψ : ℋ) :
    let θ := Real.arcsin s⁻¹
    let g_perp := ((Real.cos θ)⁻¹ : ℂ) •
      (W (ancKet a₀ ψ) - ancProj a₀ (W (ancKet a₀ ψ)))
    ancProj a₀ g_perp = 0 ∧ ‖g_perp‖ = ‖ψ‖ ∧
    ∀ ν : ℕ, ((ampQ W a₀ ^ ν) ∘L W) (ancKet a₀ ψ) =
      (Real.sin ((2 * ν + 1) * θ) : ℂ) • ancKet a₀ (U ψ) +
        (Real.cos ((2 * ν + 1) * θ) : ℂ) • g_perp := by
  intro θ g_perp
  have hs_pos : 0 < s := by linarith
  have hsin : Real.sin θ = s⁻¹ := Real.sin_arcsin (by linarith [inv_pos.mpr hs_pos])
    (inv_le_one_of_one_le₀ (le_of_lt hs))
  have hθ_lt : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (inv_lt_one_of_one_lt₀ hs)
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr (inv_pos.mpr hs_pos)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos)
  set P := (ancProj a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ)
  set R := (ancRefl a₀ : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ)
  set χ₀ : AncSys Anc ℋ := ancKet a₀ ψ
  set ψ₀ : AncSys Anc ℋ := ancKet a₀ (U ψ)
  have hPχ₀ : P χ₀ = χ₀ := by simp [P, χ₀]
  have hPψ₀ : P ψ₀ = ψ₀ := by simp [P, ψ₀]
  have hP_sub : ∀ x : AncSys Anc ℋ, P (x - P x) = 0 := fun x ↦ by
    rw [map_sub, show P (P x) = (P ∘L P) x from rfl,
      show P ∘L P = P from ancProj_comp_ancProj a₀, sub_self]
  have hPgp : P g_perp = 0 := by
    simp only [g_perp, map_smul]
    exact smul_eq_zero_of_right _ (hP_sub (W χ₀))
  have hPWχ₀ : P (W χ₀) = (Real.sin θ : ℂ) • ψ₀ := by
    have h := congrArg (fun f : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ ↦ f χ₀) hblock
    simp only [ContinuousLinearMap.comp_apply, liftSys_smul, smul_apply, map_smul] at h
    rw [show ancProj a₀ χ₀ = χ₀ from hPχ₀, show ancProj a₀ (W χ₀) = P (W χ₀) from rfl] at h
    rw [h, show liftSys U χ₀ = ψ₀ from liftSys_ancKet U a₀ ψ,
      show ancProj a₀ ψ₀ = ψ₀ from hPψ₀, hsin, one_div]
  have hWχ₀ : W χ₀ = (Real.sin θ : ℂ) • ψ₀ + (Real.cos θ : ℂ) • g_perp := by
    have h1 : (Real.cos θ : ℂ) • g_perp = W χ₀ - P (W χ₀) := by
      simp only [g_perp, smul_smul]
      rw [mul_inv_cancel₀ hcos_ne, one_smul]
    rw [h1, ← hPWχ₀]
    abel
  have hgp_norm : ‖g_perp‖ = ‖ψ‖ := by
    have horth : ⟪ψ₀, g_perp⟫_ℂ = 0 := by
      rw [← hPψ₀]
      dsimp only [P]
      rw [← adjoint_ancProj a₀, ContinuousLinearMap.adjoint_inner_left,
        show ancProj a₀ g_perp = 0 from hPgp, inner_zero_right]
    have hW_norm : ‖W χ₀‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary hW, norm_ancKet]
    have hψ₀_norm : ‖ψ₀‖ = ‖ψ‖ := by
      rw [norm_ancKet, ContinuousLinearMap.norm_map_of_mem_unitary hU]
    have hpyth : ‖W χ₀‖ ^ 2 = Real.sin θ ^ 2 * ‖ψ₀‖ ^ 2 + Real.cos θ ^ 2 * ‖g_perp‖ ^ 2 := by
      have hnorm_sq : ∀ z : AncSys Anc ℋ, ((‖z‖ : ℂ) ^ 2) = ⟪z, z⟫_ℂ := fun z ↦ by
        simp
      have hcross1 : ⟪(Real.sin θ : ℂ) • ψ₀, (Real.cos θ : ℂ) • g_perp⟫_ℂ = 0 := by
        rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      have hcross2 : ⟪(Real.cos θ : ℂ) • g_perp, (Real.sin θ : ℂ) • ψ₀⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hcross1, map_zero]
      have hdiag1 : ⟪(Real.sin θ : ℂ) • ψ₀, (Real.sin θ : ℂ) • ψ₀⟫_ℂ =
          (Real.sin θ : ℂ) ^ 2 * ((‖ψ₀‖ : ℂ) ^ 2) := by
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← hnorm_sq ψ₀]
        ring
      have hdiag2 : ⟪(Real.cos θ : ℂ) • g_perp, (Real.cos θ : ℂ) • g_perp⟫_ℂ =
          (Real.cos θ : ℂ) ^ 2 * ((‖g_perp‖ : ℂ) ^ 2) := by
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← hnorm_sq g_perp]
        ring
      have hc : ((‖W χ₀‖ ^ 2 : ℝ) : ℂ) =
          ((Real.sin θ ^ 2 * ‖ψ₀‖ ^ 2 + Real.cos θ ^ 2 * ‖g_perp‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [hnorm_sq (W χ₀), hWχ₀, inner_add_left, inner_add_right, inner_add_right,
          hdiag1, hcross1, hcross2, hdiag2, add_zero, zero_add]
      exact Complex.ofReal_injective hc
    rw [hW_norm, hψ₀_norm] at hpyth
    have hsin2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hsq : Real.cos θ ^ 2 * ‖g_perp‖ ^ 2 = Real.cos θ ^ 2 * ‖ψ‖ ^ 2 := by nlinarith
    have hsq' : ‖g_perp‖ ^ 2 = ‖ψ‖ ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hcos_pos)) hsq
    nlinarith [norm_nonneg g_perp, norm_nonneg ψ]
  have hblock_adj : P ∘L ContinuousLinearMap.adjoint W ∘L P =
      P ∘L liftSys (((1 / s : ℝ) : ℂ) • ContinuousLinearMap.adjoint U) := by
    have hadj := congrArg ContinuousLinearMap.adjoint hblock
    simp only [P, ContinuousLinearMap.adjoint_comp, adjoint_ancProj, adjoint_liftSys,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.comp_assoc] at hadj
    rw [hadj, ancProj_comp_liftSys]
  have hPW'ψ₀ : P (ContinuousLinearMap.adjoint W ψ₀) = (Real.sin θ : ℂ) • χ₀ := by
    have h := congrArg (fun f : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ ↦ f ψ₀) hblock_adj
    simp only [ContinuousLinearMap.comp_apply, liftSys_smul, smul_apply, map_smul] at h
    rw [show ancProj a₀ ψ₀ = ψ₀ from hPψ₀] at h
    have hUU : ContinuousLinearMap.adjoint U (U ψ) = ψ :=
      congrArg (fun f : ℋ →L[ℂ] ℋ ↦ f ψ) (Unitary.mem_iff.mp hU).1
    rw [show P (ContinuousLinearMap.adjoint W ψ₀) =
      ancProj a₀ (ContinuousLinearMap.adjoint W ψ₀) from rfl, h,
      show liftSys (ContinuousLinearMap.adjoint U) ψ₀ = χ₀ from by simp [ψ₀, χ₀, hUU],
      show ancProj a₀ χ₀ = χ₀ from hPχ₀, hsin, one_div]
  let χ₁ : AncSys Anc ℋ := ((Real.cos θ)⁻¹ : ℂ) •
    (ContinuousLinearMap.adjoint W ψ₀ - P (ContinuousLinearMap.adjoint W ψ₀))
  have hPχ₁ : P χ₁ = 0 := by
    simp only [χ₁, map_smul, hP_sub, smul_zero]
  have hW'ψ₀ : ContinuousLinearMap.adjoint W ψ₀ =
      (Real.sin θ : ℂ) • χ₀ + (Real.cos θ : ℂ) • χ₁ := by
    have h1 : (Real.cos θ : ℂ) • χ₁ =
        ContinuousLinearMap.adjoint W ψ₀ - P (ContinuousLinearMap.adjoint W ψ₀) := by
      simp only [χ₁, smul_smul]; rw [mul_inv_cancel₀ hcos_ne, one_smul]
    rw [h1, ← hPW'ψ₀]; abel
  have hWW' : ∀ x, W (ContinuousLinearMap.adjoint W x) = x := fun x ↦
    congrArg (fun f : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ ↦ f x) (Unitary.mem_iff.mp hW).2
  have hW'W : ∀ x, ContinuousLinearMap.adjoint W (W x) = x := fun x ↦
    congrArg (fun f : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ ↦ f x) (Unitary.mem_iff.mp hW).1
  have hsin_sq_c : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hWχ₁ : W χ₁ = (Real.cos θ : ℂ) • ψ₀ - (Real.sin θ : ℂ) • g_perp := by
    have h1 : ψ₀ = (Real.sin θ : ℂ) • W χ₀ + (Real.cos θ : ℂ) • W χ₁ := by
      simpa [hWW'] using congrArg W hW'ψ₀
    rw [hWχ₀, smul_add, smul_smul, smul_smul] at h1
    have h1' : (Real.cos θ : ℂ) • W χ₁ =
        ψ₀ - ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • ψ₀ -
          ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • g_perp := by
      refine eq_sub_of_add_eq (eq_sub_of_add_eq ?_)
      conv_rhs => rw [h1]
      abel
    have h3 : (1 - (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) =
        (Real.cos θ : ℂ) * (Real.cos θ : ℂ) := by linear_combination -hsin_sq_c
    have h2 : (Real.cos θ : ℂ) • W χ₁ =
        (Real.cos θ : ℂ) • ((Real.cos θ : ℂ) • ψ₀ - (Real.sin θ : ℂ) • g_perp) := by
      rw [h1', smul_sub, ← mul_smul (Real.cos θ : ℂ) (Real.cos θ : ℂ) ψ₀,
        ← mul_smul (Real.cos θ : ℂ) (Real.sin θ : ℂ) g_perp, ← h3, sub_smul, one_smul,
        mul_comm (Real.cos θ : ℂ) (Real.sin θ : ℂ)]
    exact smul_right_injective (AncSys Anc ℋ) hcos_ne h2
  have hW'gp : ContinuousLinearMap.adjoint W g_perp =
      (Real.cos θ : ℂ) • χ₀ - (Real.sin θ : ℂ) • χ₁ := by
    have h1 : χ₀ = (Real.sin θ : ℂ) • ContinuousLinearMap.adjoint W ψ₀ +
        (Real.cos θ : ℂ) • ContinuousLinearMap.adjoint W g_perp := by
      simpa [hW'W] using congrArg (ContinuousLinearMap.adjoint W) hWχ₀
    rw [hW'ψ₀, smul_add, smul_smul, smul_smul] at h1
    have h1' : (Real.cos θ : ℂ) • ContinuousLinearMap.adjoint W g_perp =
        χ₀ - ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • χ₀ -
          ((Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • χ₁ := by
      refine eq_sub_of_add_eq (eq_sub_of_add_eq ?_)
      conv_rhs => rw [h1]
      abel
    have h3 : (1 - (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) =
        (Real.cos θ : ℂ) * (Real.cos θ : ℂ) := by linear_combination -hsin_sq_c
    have h2 : (Real.cos θ : ℂ) • ContinuousLinearMap.adjoint W g_perp =
        (Real.cos θ : ℂ) • ((Real.cos θ : ℂ) • χ₀ - (Real.sin θ : ℂ) • χ₁) := by
      rw [h1', smul_sub, ← mul_smul (Real.cos θ : ℂ) (Real.cos θ : ℂ) χ₀,
        ← mul_smul (Real.cos θ : ℂ) (Real.sin θ : ℂ) χ₁, ← h3, sub_smul, one_smul,
        mul_comm (Real.cos θ : ℂ) (Real.sin θ : ℂ)]
    exact smul_right_injective (AncSys Anc ℋ) hcos_ne h2
  have hRχ₀ : R χ₀ = χ₀ := by
    change ((2 : ℂ) • P - 1) χ₀ = χ₀
    simp [hPχ₀, two_smul]
  have hRψ₀ : R ψ₀ = ψ₀ := by
    change ((2 : ℂ) • P - 1) ψ₀ = ψ₀
    simp [hPψ₀, two_smul]
  have hRgp : R g_perp = -g_perp := by
    change ((2 : ℂ) • P - 1) g_perp = -g_perp
    simp [hPgp]
  have hRχ₁ : R χ₁ = -χ₁ := by
    change ((2 : ℂ) • P - 1) χ₁ = -χ₁
    simp [hPχ₁]
  have hcos2 : (Real.cos (2 * θ) : ℂ) =
      (Real.cos θ : ℂ) * (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * (Real.sin θ : ℂ) := by
    exact_mod_cast (by rw [Real.cos_two_mul']; ring : Real.cos (2 * θ) =
      Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast Real.sin_two_mul θ
  have hQψ₀ : ampQ W a₀ ψ₀ =
      (Real.cos (2 * θ) : ℂ) • ψ₀ - (Real.sin (2 * θ) : ℂ) • g_perp := by
    have hR_step : R (ContinuousLinearMap.adjoint W (R ψ₀)) =
        (Real.sin θ : ℂ) • χ₀ - (Real.cos θ : ℂ) • χ₁ := by
      rw [hRψ₀, hW'ψ₀, map_add, map_smul, map_smul, hRχ₀, hRχ₁, smul_neg, sub_eq_add_neg]
    change -(W (R (ContinuousLinearMap.adjoint W (R ψ₀)))) = _
    rw [hR_step, map_sub, map_smul, map_smul, hWχ₀, hWχ₁, hcos2, hsin2]
    module
  have hQgp : ampQ W a₀ g_perp =
      (Real.sin (2 * θ) : ℂ) • ψ₀ + (Real.cos (2 * θ) : ℂ) • g_perp := by
    have hR_step : R (ContinuousLinearMap.adjoint W (R g_perp)) =
        -((Real.cos θ : ℂ) • χ₀) - (Real.sin θ : ℂ) • χ₁ := by
      rw [hRgp, map_neg, hW'gp, map_neg, map_sub, map_smul, map_smul, hRχ₀, hRχ₁]
      module
    change -(W (R (ContinuousLinearMap.adjoint W (R g_perp)))) = _
    rw [hR_step, map_sub, map_neg, map_smul, map_smul, hWχ₀, hWχ₁, hcos2, hsin2]
    module
  refine ⟨hPgp, hgp_norm, fun ν ↦ ?_⟩
  induction ν with
  | zero =>
    simp [hWχ₀]
  | succ ν ih =>
    have hpow : ((ampQ W a₀ ^ (ν + 1)) ∘L W) χ₀ = ampQ W a₀ (((ampQ W a₀ ^ ν) ∘L W) χ₀) := by
      rw [pow_succ']
      rfl
    rw [hpow, ih, map_add, map_smul, map_smul, hQψ₀, hQgp]
    have hsin_add : Real.sin ((2 * ((ν + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.sin ((2 * (ν : ℝ) + 1) * θ) * Real.cos (2 * θ) +
          Real.cos ((2 * (ν : ℝ) + 1) * θ) * Real.sin (2 * θ) := by
      rw [← Real.sin_add]
      congr 1
      push_cast
      ring
    have hcos_add : Real.cos ((2 * ((ν + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.cos ((2 * (ν : ℝ) + 1) * θ) * Real.cos (2 * θ) -
          Real.sin ((2 * (ν : ℝ) + 1) * θ) * Real.sin (2 * θ) := by
      rw [← Real.cos_add]
      congr 1
      push_cast
      ring
    rw [hsin_add, hcos_add]
    push_cast
    module

/-- **Eq. (10) (`eq:amp`, `main.tex:146`)**: when `U` is unitary and `s = 2`, a single step of
oblivious amplitude amplification (`ν = 1`) recovers `Q W |a₀⟩|ψ⟩ = |a₀⟩ (U |ψ⟩)`
deterministically. -/
theorem obliviousAmplitudeAmplification_eq_exact {W : AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ}
    (hW : W ∈ unitary (AncSys Anc ℋ →L[ℂ] AncSys Anc ℋ))
    (a₀ : Anc) {U : ℋ →L[ℂ] ℋ} (hU : U ∈ unitary (ℋ →L[ℂ] ℋ))
    (hblock : ancProj a₀ ∘L W ∘L ancProj a₀ = ancProj a₀ ∘L liftSys (((1 / 2 : ℝ) : ℂ) • U))
    (ψ : ℋ) :
    ampA W a₀ (ancKet a₀ ψ) = ancKet a₀ (U ψ) := by
  have h := (obliviousAmplitudeAmplification_pow hW a₀ hU (by norm_num : (1 : ℝ) < 2)
    hblock ψ).2.2 1
  have harcsin : Real.arcsin (2 : ℝ)⁻¹ = Real.pi / 6 := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [pow_one, Nat.cast_one, harcsin] at h
  have h3 : (2 * (1 : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by ring
  rw [h3, Real.sin_pi_div_two, Real.cos_pi_div_two] at h
  simpa [ampA] using h

end LemmaAmp

section LemmaAmpOptimality

/-- Required normalization constant `s(ν) = sin(π / (4 ν + 2))⁻¹` to tune the amplitude of
`Q^ν W |0⟩|ψ⟩` to `1` (`eq:s_n_nu`, `main.tex:1027`). -/
noncomputable def ampNormConst (ν : ℕ) : ℝ :=
  (Real.sin (Real.pi / (4 * (ν : ℝ) + 2)))⁻¹

/-- Time-per-`W`-call efficiency `f(ν) = log(s(ν)) / (2 ν + 1)` in the large-`n` limit
`s_n ≈ exp(Λ t)` (`main.tex:1030–1034`). -/
noncomputable def ampEfficiency (ν : ℕ) : ℝ :=
  Real.log (ampNormConst ν) / (2 * (ν : ℝ) + 1)

/-- At `ν = 0`, `s(0) = 1`. -/
@[simp]
theorem ampNormConst_zero : ampNormConst 0 = 1 := by
  simp [ampNormConst]

/-- At `ν = 1`, `s(1) = sin(π / 6)⁻¹ = 2` (`main.tex:1036`). -/
@[simp]
theorem ampNormConst_one : ampNormConst 1 = 2 := by
  unfold ampNormConst
  have h : (4 * (1 : ℝ) + 2) = 6 := by norm_num
  rw [show ((1 : ℕ) : ℝ) = 1 by simp, h, Real.sin_pi_div_six]
  norm_num

/-- At `ν = 2`, `s(2) = sin(π / 10)⁻¹ = √5 + 1`. -/
theorem ampNormConst_two : ampNormConst 2 = Real.sqrt 5 + 1 := by
  unfold ampNormConst
  have h10 : (4 * ((2 : ℕ) : ℝ) + 2) = 10 := by norm_num
  rw [h10]
  have hsin_pos : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : Real.cos (Real.pi / 5) = 1 - 2 * Real.sin (Real.pi / 10) ^ 2 := by
    have h2 : Real.pi / 5 = 2 * (Real.pi / 10) := by ring
    rw [h2, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 10)]
  rw [Real.cos_pi_div_five] at hcos
  have hsq : Real.sin (Real.pi / 10) ^ 2 = ((Real.sqrt 5 - 1) / 4) ^ 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpos_rhs : 0 ≤ (Real.sqrt 5 - 1) / 4 := by
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hsin_eq : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi / 10) - (Real.sqrt 5 - 1) / 4)]
  rw [hsin_eq]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 5 - 1) / 4 ≠ 0 := by linarith
  rw [inv_eq_iff_eq_inv]
  field_simp [hne]
  nlinarith

/-- `s(ν)` is strictly increasing in `ν` (and in particular `2 = s(1) < s(ν)` for all `ν ≥ 2`). -/
theorem ampNormConst_strictMono : StrictMono ampNormConst := by
  intro a b hab
  unfold ampNormConst
  have ha_pos : 0 < Real.pi / (4 * (a : ℝ) + 2) := by positivity
  have hb_pos : 0 < Real.pi / (4 * (b : ℝ) + 2) := by positivity
  have ha_le : Real.pi / (4 * (a : ℝ) + 2) ≤ Real.pi / 2 := by
    apply div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hlt : Real.pi / (4 * (b : ℝ) + 2) < Real.pi / (4 * (a : ℝ) + 2) := by
    apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
    have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  have hsin_lt : Real.sin (Real.pi / (4 * (b : ℝ) + 2)) <
      Real.sin (Real.pi / (4 * (a : ℝ) + 2)) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, ha_le⟩ hlt
  have hsin_b_pos : 0 < Real.sin (Real.pi / (4 * (b : ℝ) + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi hb_pos (by linarith [Real.pi_pos])
  exact inv_strictAnti₀ hsin_b_pos hsin_lt

/-- For every `ν ≥ 2`, `s(1) = 2 < s(ν)` (`main.tex:1034`). -/
theorem ampNormConst_one_lt_of_ge_two {ν : ℕ} (hν : 2 ≤ ν) :
    ampNormConst 1 < ampNormConst ν :=
  ampNormConst_strictMono (by omega)

/-- Asymptotic scaling `s(ν) ~ (4 ν + 2) / π` as `ν → ∞` (`eq:s_n_nu`, `main.tex:1027`). -/
theorem ampNormConst_isEquivalent :
    ampNormConst ~[atTop] fun ν : ℕ ↦ (4 * (ν : ℝ) + 2) / Real.pi := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h_arg : Tendsto (fun ν : ℕ ↦ Real.pi / (4 * (ν : ℝ) + 2)) atTop (nhds 0) := by
      have hdenom : Tendsto (fun ν : ℕ ↦ 4 * (ν : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hdenom
    have hsin : Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have hderiv := Real.hasDerivAt_sin 0
      rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
      simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hderiv
    have hcomp : Tendsto (fun ν : ℕ ↦
        Real.sin (Real.pi / (4 * (ν : ℝ) + 2)) / (Real.pi / (4 * (ν : ℝ) + 2))) atTop
          (nhds 1) := by
      refine hsin.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_arg ?_)
      exact Eventually.of_forall fun ν ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ne_of_gt (by positivity)
    have hinv := hcomp.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' (Eventually.of_forall fun ν ↦ ?_)
    simp only [Pi.div_apply, ampNormConst]
    field_simp
  · exact Eventually.of_forall fun ν ↦ ne_of_gt (by positivity)

/-- Efficiency at `ν = 0` is `0` (zero time advancement without amplification). -/
@[simp]
theorem ampEfficiency_zero : ampEfficiency 0 = 0 := by
  simp [ampEfficiency]

/-- **Lemma 1 efficiency bound (`lemma:amp`, `main.tex:1030–1035`)**:
For every `ν ≥ 3`, the time-per-`W`-call efficiency `f(ν)` is strictly worse than
`f(1) = log 2 / 3`. -/
theorem ampEfficiency_lt_one_of_ge_three {ν : ℕ} (hν : 3 ≤ ν) :
    ampEfficiency ν < ampEfficiency 1 := by
  unfold ampEfficiency
  rw [ampNormConst_one]
  set m : ℕ := 2 * ν + 1
  have hm7 : 7 ≤ m := by omega
  have hm_real : (2 * (ν : ℝ) + 1) = (m : ℝ) := by push_cast [m]; ring
  have h1_real : (2 * ((1 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rw [hm_real, h1_real]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hx_pos : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have hx_eq : Real.pi / (4 * (ν : ℝ) + 2) = Real.pi / (2 * (m : ℝ)) := by
    congr 1; push_cast [m]; ring
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by
      have hm14 : (14 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show 14 ≤ 2 * m by omega)
      exact div_lt_self Real.pi_pos (by linarith))
  have hsin_gt : (3 : ℝ) / (2 * (m : ℝ)) < Real.sin (Real.pi / (2 * (m : ℝ))) := by
    have hcube := Real.sin_gt_sub_cube hx_pos
    have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hm_ge : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
    have hx_le : Real.pi / (2 * (m : ℝ)) ≤ 3.15 / 14 := by
      calc Real.pi / (2 * (m : ℝ)) ≤ 3.15 / (2 * (m : ℝ)) := by gcongr
        _ ≤ 3.15 / 14 := by gcongr; linarith
    have hx_ge : 3.14 / (2 * (m : ℝ)) < Real.pi / (2 * (m : ℝ)) := by gcongr
    have hsq : (Real.pi / (2 * (m : ℝ))) ^ 2 / 6 < 0.01 := by
      have : (Real.pi / (2 * (m : ℝ))) ^ 2 ≤ (3.15 / 14) ^ 2 := by nlinarith
      nlinarith
    have hfac : (3 : ℝ) / (2 * (m : ℝ)) <
        (Real.pi / (2 * (m : ℝ))) * (1 - (Real.pi / (2 * (m : ℝ))) ^ 2 / 6) := by
      have h1 : (3 : ℝ) / (2 * (m : ℝ)) < (3.14 / (2 * (m : ℝ))) * 0.99 := by
        rw [div_mul_eq_mul_div]
        gcongr
        norm_num
      have h2 : (3.14 / (2 * (m : ℝ))) * 0.99 <
          (Real.pi / (2 * (m : ℝ))) * (1 - (Real.pi / (2 * (m : ℝ))) ^ 2 / 6) := by
        nlinarith
      linarith
    linarith [show (Real.pi / (2 * (m : ℝ))) - (Real.pi / (2 * (m : ℝ))) ^ 3 / 6 =
      (Real.pi / (2 * (m : ℝ))) * (1 - (Real.pi / (2 * (m : ℝ))) ^ 2 / 6) by ring]
  have hpow_nat : m ^ 3 < 27 * 2 ^ (m - 3) := by
    have key : ∀ k : ℕ, 7 ≤ k → k ^ 3 < 27 * 2 ^ (k - 3) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
          have hk7 : (7 : ℤ) ≤ k := by exact_mod_cast hk
          have hsq : (49 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
          have h3 : 3 * (k : ℤ) ^ 2 + 3 * k + 1 ≤ (k : ℤ) ^ 3 := by nlinarith
          have hz : ((k + 1 : ℤ) ^ 3) ≤ 2 * (k : ℤ) ^ 3 := by
            have : (k + 1 : ℤ) ^ 3 = (k : ℤ) ^ 3 + (3 * (k : ℤ) ^ 2 + 3 * k + 1) := by ring
            linarith
          exact_mod_cast hz
        have hpow_eq : k + 1 - 3 = (k - 3) + 1 := by omega
        rw [hpow_eq, pow_succ]
        calc
          (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
          _ < 2 * (27 * 2 ^ (k - 3)) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
          _ = 27 * (2 ^ (k - 3) * 2) := by ring
    exact key m hm7
  have hpow_real : ((m : ℝ) ^ 3) < 27 * (2 : ℝ) ^ (m - 3) := by exact_mod_cast hpow_nat
  have hmain : (1 : ℝ) < (Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 3 * (2 : ℝ) ^ m := by
    have h1 : (3 / (2 * (m : ℝ))) ^ 3 < (Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 3 :=
      pow_lt_pow_left₀ hsin_gt (by positivity) (by norm_num)
    have h2 : (3 / (2 * (m : ℝ))) ^ 3 * (2 : ℝ) ^ m = 27 * (2 : ℝ) ^ (m - 3) / (m : ℝ) ^ 3 := by
      have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 3) * (2 : ℝ) ^ 3 := by
        rw [← pow_add, show m - 3 + 3 = m by omega]
      rw [h2m]
      field_simp [ne_of_gt hm_pos]
      ring
    have h3 : (1 : ℝ) < 27 * (2 : ℝ) ^ (m - 3) / (m : ℝ) ^ 3 :=
      (one_lt_div (pow_pos hm_pos 3)).mpr hpow_real
    have h4 : (3 / (2 * (m : ℝ))) ^ 3 * (2 : ℝ) ^ m <
        (Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 3 * (2 : ℝ) ^ m :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    linarith
  have hs_pos : 0 < ampNormConst ν := by
    unfold ampNormConst; rw [hx_eq]; exact inv_pos.mpr hsin_pos
  have hpow_s : ampNormConst ν ^ 3 < (2 : ℝ) ^ m := by
    unfold ampNormConst
    rw [hx_eq, inv_pow]
    exact (inv_lt_iff_one_lt_mul₀' (pow_pos hsin_pos 3)).mpr hmain
  have hlog : Real.log (ampNormConst ν ^ 3) < Real.log ((2 : ℝ) ^ m) :=
    Real.log_lt_log (pow_pos hs_pos 3) hpow_s
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- **Lemma 1 near-equivalence of `ν = 1` and `ν = 2` (`main.tex:1034`)**:
`f(1) < f(2) < 1.02 * f(1)`, confirming that `ν = 1` and `ν = 2` achieve nearly identical
time-per-gate while `ν = 1` has strictly smaller time step `t` (`ampNormConst_one_lt_of_ge_two`),
yielding faster Taylor convergence in `n`. -/
theorem ampEfficiency_one_lt_two : ampEfficiency 1 < ampEfficiency 2 := by
  unfold ampEfficiency
  rw [ampNormConst_one, ampNormConst_two]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5 : (2.23 : ℝ) < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hcube : (2 : ℝ) ^ 5 < (Real.sqrt 5 + 1) ^ 3 := by
    have : (Real.sqrt 5 + 1) ^ 3 = 16 + 8 * Real.sqrt 5 := by nlinarith
    linarith
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 5) hcube
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; norm_num; linarith

/-- Upper ratio bound `f(2) < (51 / 50) * f(1)` (`1.02 * f(1)`). -/
theorem ampEfficiency_two_lt_bound : ampEfficiency 2 < (51 / 50 : ℝ) * ampEfficiency 1 := by
  unfold ampEfficiency
  rw [ampNormConst_one, ampNormConst_two]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5 : Real.sqrt 5 < (9 / 4 : ℝ) := by nlinarith [Real.sqrt_nonneg 5]
  have hcube : (Real.sqrt 5 + 1) ^ 3 < (34 : ℝ) := by
    have : (Real.sqrt 5 + 1) ^ 3 = 16 + 8 * Real.sqrt 5 := by nlinarith
    linarith
  have h30 : (Real.sqrt 5 + 1) ^ 30 < (2 : ℝ) ^ 51 := by
    have h1 : ((Real.sqrt 5 + 1) ^ 3) ^ 10 < (34 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hcube (by positivity) (by norm_num)
    have h2 : (34 : ℝ) ^ 10 < (2 : ℝ) ^ 51 := by norm_num
    rw [← pow_mul] at h1; norm_num at h1; linarith
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (Real.sqrt 5 + 1) ^ 30) h30
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; norm_num; linarith

/-- Because `s(1) < s(ν)` for all `ν ≥ 2`, the full-order truncation remainder
`∑_{k=n+1}^∞ (log s(ν))^k / k! = s(ν) - ∑_{k=0}^n (log s(ν))^k / k!` is strictly smaller at
`ν = 1` than at any `ν ≥ 2`, for every truncation order `n` (`main.tex:1034`). -/
theorem fullTaylorTail_ampNormConst_one_lt {ν : ℕ} (hν : 2 ≤ ν) (n : ℕ) :
    ampNormConst 1 -
        ∑ k ∈ Finset.range (n + 1), (Real.log (ampNormConst 1)) ^ k / (k.factorial : ℝ) <
      ampNormConst ν -
        ∑ k ∈ Finset.range (n + 1), (Real.log (ampNormConst ν)) ^ k / (k.factorial : ℝ) := by
  have hs1 : (1 : ℝ) < ampNormConst 1 := by rw [ampNormConst_one]; norm_num
  have hs1_lt : ampNormConst 1 < ampNormConst ν := ampNormConst_one_lt_of_ge_two hν
  have hsν : 0 < ampNormConst ν := by linarith
  set x₁ := Real.log (ampNormConst 1)
  set x₂ := Real.log (ampNormConst ν)
  have hx₁_pos : 0 < x₁ := Real.log_pos hs1
  have hx_lt : x₁ < x₂ := Real.log_lt_log (by linarith) hs1_lt
  have hhas1 : HasSum (fun k : ℕ ↦ x₁ ^ k / (k.factorial : ℝ)) (ampNormConst 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x₁
    rwa [← Real.exp_eq_exp_ℝ, Real.exp_log (by linarith)] at h
  have hhas2 : HasSum (fun k : ℕ ↦ x₂ ^ k / (k.factorial : ℝ)) (ampNormConst ν) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x₂
    rwa [← Real.exp_eq_exp_ℝ, Real.exp_log hsν] at h
  have htail1 : HasSum (fun k : ℕ ↦ x₁ ^ (k + (n + 1)) / ((k + (n + 1)).factorial : ℝ))
      (ampNormConst 1 - ∑ k ∈ Finset.range (n + 1), x₁ ^ k / (k.factorial : ℝ)) := by
    simpa [add_comm] using (hasSum_nat_add_iff' (n + 1)).mpr hhas1
  have htail2 : HasSum (fun k : ℕ ↦ x₂ ^ (k + (n + 1)) / ((k + (n + 1)).factorial : ℝ))
      (ampNormConst ν - ∑ k ∈ Finset.range (n + 1), x₂ ^ k / (k.factorial : ℝ)) := by
    simpa [add_comm] using (hasSum_nat_add_iff' (n + 1)).mpr hhas2
  rw [← htail1.tsum_eq, ← htail2.tsum_eq]
  exact htail1.summable.tsum_lt_tsum (i := 0)
    (fun k ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hx₁_pos) (le_of_lt hx_lt) _)
      (by positivity))
    (div_lt_div_of_pos_right (pow_lt_pow_left₀ hx_lt (le_of_lt hx₁_pos) (by omega))
      (by positivity))
    htail2.summable

end LemmaAmpOptimality

end Papers.arxiv_2007_11624

end
