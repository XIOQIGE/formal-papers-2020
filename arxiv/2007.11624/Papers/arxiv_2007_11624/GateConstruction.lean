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

public import Papers.arxiv_2007_11624.Circuit
public import Papers.arxiv_2007_11624.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Multi-Register Gate Construction and Lemma 3 (`arXiv:2007.11624`)

This module formalizes Section 2.3 ("Gate construction", `main.tex:174–215`) and **Lemma 3**
(`lemma:p_star`, `main.tex:1060–1083`) of Meister, Benjamin, and Campbell (`arXiv:2007.11624`):

- Multi-register ancilla space `RegAnc τ κ = Fin (κ + 1) × (∀ j : Fin κ, Fin (τ.entry j))`
  representing the unary-coded order register `q` and binary-coded term-selection registers
  `c_1, …, c_κ`.
- Factorized uncontrolled `prepare` operator `tensorPrepare` (`P⋆ = P_q ⊗ ⨂_j P_{c_j}`) and
  `q`-controlled `prepare` operator `controlledPrepare` (`P = C ∘ (P_q ⊗ I)`).
- Multi-register `select` branch `regSelectBranch H τ κ (k, ℓ) = (-i h_{ℓ_1}) ⋯ (-i h_{ℓ_k})`.
- **Lemma 3** (`lemma_p_star_operator`, `lemma_p_star`, `lemma_p_star_proj`,
  `exists_unitary_p_star`): proves both the exact operator equality
  `(P⋆† ⊗ 1) S (P⋆ ⊗ 1) = (P† ⊗ 1) S (P ⊗ 1)` and the projected action
  `Π (P⋆† ⊗ 1) S (P⋆ ⊗ 1) |0⟩|ψ⟩ = (1 / s_{L_vec}(t)) |0⟩ U_{L_vec}(t) |ψ⟩`, together with
  existence of the unitary register-preparation operators `P_q` and `P_{c_j}`.
-/

public section

namespace Papers.arxiv_2007_11624

open scoped BigOperators InnerProductSpace
open Cslib.Quantum

section LemmaPStar

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

/-- Multi-register ancilla basis `|k⟩_q |ℓ_1⟩_{c_1} ⋯ |ℓ_κ⟩_{c_κ}` for a truncation `τ` with
active order `κ` (`main.tex:175–180`). -/
abbrev RegAnc (τ : Truncation L) (κ : ℕ) :=
  Fin (κ + 1) × (∀ j : Fin κ, Fin (τ.entry j))

/-- The zero state `|0⟩_q |0⟩_{c_1} ⋯ |0⟩_{c_κ}` of the multi-register ancilla. -/
def regZero (τ : Truncation L) (κ : ℕ) (hpos : ∀ j : Fin κ, 0 < τ.entry j) : RegAnc τ κ :=
  (0, fun j ↦ ⟨0, hpos j⟩)

/-- Ordered prefix product `(-i h_{ℓ_1}) ⋯ (-i h_{ℓ_m})` for `m ≤ κ` (`main.tex:207–209`). -/
def regPrefixProd (H : LCUHamiltonian ℋ L) (τ : Truncation L) {κ : ℕ}
    (ℓ : ∀ j : Fin κ, Fin (τ.entry j)) : (m : ℕ) → m ≤ κ → (ℋ →L[ℂ] ℋ)
  | 0, _ => 1
  | m + 1, hm =>
      regPrefixProd H τ ℓ m (Nat.le_of_succ_le hm) ∘L
        ((-Complex.I) • H.term ⟨(ℓ ⟨m, hm⟩).val, lt_of_lt_of_le (ℓ ⟨m, hm⟩).isLt (τ.le_bound m)⟩)

/-- Branch unitary `(-i h_{ℓ_1}) ⋯ (-i h_{ℓ_k})` applied by the multi-register `SELECT` operator
on basis state `(k, ℓ)` (`main.tex:207`). -/
def regSelectBranch (H : LCUHamiltonian ℋ L) (τ : Truncation L) (κ : ℕ)
    (a : RegAnc τ κ) : ℋ →L[ℂ] ℋ :=
  regPrefixProd H τ a.2 a.1.val (Nat.lt_succ_iff.mp a.1.isLt)

/-- Every branch operator `regSelectBranch H τ κ a` is unitary. -/
theorem regSelectBranch_mem_unitary (H : LCUHamiltonian ℋ L) (τ : Truncation L) (κ : ℕ)
    (a : RegAnc τ κ) : regSelectBranch H τ κ a ∈ unitary (ℋ →L[ℂ] ℋ) := by
  unfold regSelectBranch
  suffices ∀ (m : ℕ) (hm : m ≤ κ), regPrefixProd H τ a.2 m hm ∈ unitary (ℋ →L[ℂ] ℋ) by
    exact this _ _
  intro m hm
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    refine Submonoid.mul_mem _ (ih (Nat.le_of_succ_le hm)) ?_
    have hU := H.term_mem_unitary ⟨(a.2 ⟨m, hm⟩).val,
      lt_of_lt_of_le (a.2 ⟨m, hm⟩).isLt (τ.le_bound m)⟩
    rw [Unitary.mem_iff] at hU ⊢
    change ContinuousLinearMap.adjoint ((-Complex.I) • H.term _) ∘L ((-Complex.I) • H.term _) = 1 ∧
      ((-Complex.I) • H.term _) ∘L ContinuousLinearMap.adjoint ((-Complex.I) • H.term _) = 1
    simp only [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      mul_neg, neg_mul, Complex.I_mul_I, one_smul]
    exact hU

/-- Helper: matrix entry of an ancilla operator `A` in the computational basis. -/
private noncomputable def matEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (i j : ι) : ℂ :=
  ⟪ket i, A (ket j)⟫_ℂ

/-- `q`-register tensor operator `Pq ⊗ I_{c_1⋯c_κ}` on `EuclideanSpace ℂ (RegAnc τ κ)`. -/
noncomputable def regQOp (τ : Truncation L) (κ : ℕ)
    (Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1))) :
    EuclideanSpace ℂ (RegAnc τ κ) →L[ℂ] EuclideanSpace ℂ (RegAnc τ κ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun p : RegAnc τ κ ↦
        ∑ k' : Fin (κ + 1), matEntry Pq p.1 k' * v.ofLp (k', p.2))
      map_add' := fun v w ↦ by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext p
        change (∑ k' : Fin (κ + 1), matEntry Pq p.1 k' * (c * v.ofLp (k', p.2))) =
          c * ∑ k' : Fin (κ + 1), matEntry Pq p.1 k' * v.ofLp (k', p.2)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- General `q`-block-diagonal tensor product of `c_j`-register operators on
`EuclideanSpace ℂ (RegAnc τ κ)`. -/
noncomputable def regCOp (τ : Truncation L) (κ : ℕ)
    (Pc : Fin (κ + 1) → ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))) :
    EuclideanSpace ℂ (RegAnc τ κ) →L[ℂ] EuclideanSpace ℂ (RegAnc τ κ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun p : RegAnc τ κ ↦
        ∑ ℓ' : (∀ j : Fin κ, Fin (τ.entry j)),
          (∏ j : Fin κ, matEntry (Pc p.1 j) (p.2 j) (ℓ' j)) * v.ofLp (p.1, ℓ'))
      map_add' := fun v w ↦ by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext p
        change (∑ ℓ' : (∀ j : Fin κ, Fin (τ.entry j)),
            (∏ j : Fin κ, matEntry (Pc p.1 j) (p.2 j) (ℓ' j)) * (c * v.ofLp (p.1, ℓ'))) =
          c * ∑ ℓ' : (∀ j : Fin κ, Fin (τ.entry j)),
            (∏ j : Fin κ, matEntry (Pc p.1 j) (p.2 j) (ℓ' j)) * v.ofLp (p.1, ℓ')
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- The factorized `prepare` operator `P⋆ = P_q ⊗ (⨂_{j=1}^κ P_{c_j})`, acting independently on the
`q` and `c_j` registers without controls (`main.tex:187–202`). -/
noncomputable def tensorPrepare (τ : Truncation L) (κ : ℕ)
    (Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1)))
    (Pc : ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))) :
    EuclideanSpace ℂ (RegAnc τ κ) →L[ℂ] EuclideanSpace ℂ (RegAnc τ κ) :=
  regCOp τ κ (fun _ ↦ Pc) ∘L regQOp τ κ Pq

/-- The `q`-controlled `prepare` operator `P = C ∘ (P_q ⊗ I)`, which applies `P_{c_j}` only on
registers `j < k` when the `q` register is in state `|k⟩_q` (`main.tex:187`). -/
noncomputable def controlledPrepare (τ : Truncation L) (κ : ℕ)
    (Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1)))
    (Pc : ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))) :
    EuclideanSpace ℂ (RegAnc τ κ) →L[ℂ] EuclideanSpace ℂ (RegAnc τ κ) :=
  regCOp τ κ (fun k j ↦ if j.val < k.val then Pc j else 1) ∘L regQOp τ κ Pq

/-- Helper: `matEntry` of a product `A ∘L B`. -/
private theorem matEntry_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (i k : ι) :
    matEntry (A ∘L B) i k = ∑ j : ι, matEntry A i j * matEntry B j k := by
  unfold matEntry
  have hB : B (ket k) = ∑ j : ι, matEntry B j k • ket j := by
    conv_lhs => rw [← sum_smul_ket (B (ket k))]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [matEntry]
  conv_lhs => rw [ContinuousLinearMap.comp_apply, hB, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm]
  rfl

/-- Helper: `matEntry` of `A†` is the conjugate transpose. -/
private theorem matEntry_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (i j : ι) :
    matEntry (ContinuousLinearMap.adjoint A) i j = star (matEntry A j i) := by
  unfold matEntry
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

/-- Helper: `matEntry` of `1` is the Kronecker delta. -/
private theorem matEntry_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    matEntry (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) i j = if i = j then 1 else 0 := by
  simp [matEntry, ket_apply, eq_comm]

/-- Helper: `regCOp` preserves adjoints. -/
private theorem adjoint_regCOp (τ : Truncation L) (κ : ℕ)
    (Pc : Fin (κ + 1) → ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))) :
    ContinuousLinearMap.adjoint (regCOp τ κ Pc) =
      regCOp τ κ (fun k j ↦ ContinuousLinearMap.adjoint (Pc k j)) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (regCOp τ κ (fun k j ↦ ContinuousLinearMap.adjoint (Pc k j))) (regCOp τ κ Pc)).mpr fun v w ↦ ?_
  simp only [PiLp.inner_apply, regCOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  have hprod : star (∏ j : Fin κ, matEntry (ContinuousLinearMap.adjoint (Pc k j)) (ℓ' j) (ℓ j)) =
      ∏ j : Fin κ, matEntry (Pc k j) (ℓ j) (ℓ' j) := by
    rw [star_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [matEntry_adjoint, star_star]
  rw [map_mul, show (starRingEnd ℂ) (∏ j : Fin κ,
      matEntry (ContinuousLinearMap.adjoint (Pc k j)) (ℓ' j) (ℓ j)) =
    ∏ j : Fin κ, matEntry (Pc k j) (ℓ j) (ℓ' j) from hprod]
  ring

/-- Helper: `regCOp` preserves composition. -/
private theorem regCOp_comp (τ : Truncation L) (κ : ℕ)
    (Pc Qc : Fin (κ + 1) → ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))) :
    regCOp τ κ Pc ∘L regCOp τ κ Qc = regCOp τ κ (fun k j ↦ Pc k j ∘L Qc k j) := by
  ext v ⟨k, ℓ⟩
  simp only [ContinuousLinearMap.comp_apply, regCOp, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ'' _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin κ) (a : Fin (τ.entry j)) ↦
    matEntry (Pc k j) (ℓ j) a * matEntry (Qc k j) a (ℓ'' j))]
  refine Finset.prod_congr rfl fun j _ ↦ (matEntry_comp (Pc k j) (Qc k j) (ℓ j) (ℓ'' j)).symm

/-- Helper: `regCOp` of all-identity operators is the identity. -/
private theorem regCOp_one (τ : Truncation L) (κ : ℕ) :
    regCOp τ κ (fun _ _ ↦ 1) = 1 := by
  ext v ⟨k, ℓ⟩
  simp only [regCOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    one_apply_eq_self]
  rw [Finset.sum_eq_single ℓ]
  · simp [matEntry_one]
  · intro ℓ' _ hne
    have ⟨j, hj⟩ : ∃ j : Fin κ, ℓ j ≠ ℓ' j := by
      by_contra h
      push Not at h
      exact hne (funext fun j ↦ (h j).symm)
    have hzero : ∏ j : Fin κ, matEntry (1 : EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] _)
        (ℓ j) (ℓ' j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [matEntry_one, hj])
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- `regCOp` is unitary whenever every component operator `Pc k j` is unitary. -/
theorem regCOp_mem_unitary (τ : Truncation L) (κ : ℕ)
    {Pc : Fin (κ + 1) → ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))}
    (hPc : ∀ k j, Pc k j ∈ unitary _) :
    regCOp τ κ Pc ∈ unitary _ := by
  rw [Unitary.mem_iff]
  change ContinuousLinearMap.adjoint (regCOp τ κ Pc) ∘L regCOp τ κ Pc = 1 ∧
    regCOp τ κ Pc ∘L ContinuousLinearMap.adjoint (regCOp τ κ Pc) = 1
  rw [adjoint_regCOp, regCOp_comp, regCOp_comp]
  constructor
  · have h : (fun k j ↦ ContinuousLinearMap.adjoint (Pc k j) ∘L Pc k j) = fun _ _ ↦ 1 := by
      funext k j; exact (Unitary.mem_iff.mp (hPc k j)).1
    exact (by simpa [h] using regCOp_one τ κ)
  · have h : (fun k j ↦ Pc k j ∘L ContinuousLinearMap.adjoint (Pc k j)) = fun _ _ ↦ 1 := by
      funext k j; exact (Unitary.mem_iff.mp (hPc k j)).2
    exact (by simpa [h] using regCOp_one τ κ)

/-- `regQOp` is unitary whenever `Pq` is unitary. -/
theorem regQOp_mem_unitary (τ : Truncation L) (κ : ℕ)
    {Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1))}
    (hPq : Pq ∈ unitary _) :
    regQOp τ κ Pq ∈ unitary _ := by
  have hadj : ContinuousLinearMap.adjoint (regQOp τ κ Pq) =
      regQOp τ κ (ContinuousLinearMap.adjoint Pq) := by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff
      (regQOp τ κ (ContinuousLinearMap.adjoint Pq)) (regQOp τ κ Pq)).mpr fun v w ↦ ?_
    simp only [PiLp.inner_apply, regQOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [RCLike.inner_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [map_mul, show (starRingEnd ℂ) (matEntry (ContinuousLinearMap.adjoint Pq) k' k) =
      matEntry Pq k k' from by rw [matEntry_adjoint, ← Complex.star_def, star_star]]
    ring
  have hcomp : ∀ A B, regQOp τ κ A ∘L regQOp τ κ B = regQOp τ κ (A ∘L B) := fun A B ↦ by
    ext v ⟨k, ℓ⟩
    simp only [ContinuousLinearMap.comp_apply, regQOp, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k'' _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← matEntry_comp]
  have hone : regQOp τ κ 1 = 1 := by
    ext v ⟨k, ℓ⟩
    simp [regQOp, matEntry_one]
  rw [Unitary.mem_iff] at hPq ⊢
  have hPq1 : ContinuousLinearMap.adjoint Pq ∘L Pq = 1 := hPq.1
  have hPq2 : Pq ∘L ContinuousLinearMap.adjoint Pq = 1 := hPq.2
  change ContinuousLinearMap.adjoint (regQOp τ κ Pq) ∘L regQOp τ κ Pq = 1 ∧
    regQOp τ κ Pq ∘L ContinuousLinearMap.adjoint (regQOp τ κ Pq) = 1
  rw [hadj, hcomp, hcomp, hPq1, hPq2, hone]
  exact ⟨rfl, rfl⟩

/-- `tensorPrepare` is unitary whenever `Pq` and all `Pc j` are unitary. -/
theorem tensorPrepare_mem_unitary (τ : Truncation L) (κ : ℕ)
    {Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1))}
    {Pc : ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))}
    (hPq : Pq ∈ unitary _) (hPc : ∀ j, Pc j ∈ unitary _) :
    tensorPrepare τ κ Pq Pc ∈ unitary _ :=
  Submonoid.mul_mem _ (regCOp_mem_unitary τ κ fun _ j ↦ hPc j) (regQOp_mem_unitary τ κ hPq)

/-- `controlledPrepare` is unitary whenever `Pq` and all `Pc j` are unitary. -/
theorem controlledPrepare_mem_unitary (τ : Truncation L) (κ : ℕ)
    {Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1))}
    {Pc : ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))}
    (hPq : Pq ∈ unitary _) (hPc : ∀ j, Pc j ∈ unitary _) :
    controlledPrepare τ κ Pq Pc ∈ unitary _ :=
  Submonoid.mul_mem _
    (regCOp_mem_unitary τ κ fun k j ↦ by
      split_ifs
      · exact hPc j
      · exact Submonoid.one_mem _)
    (regQOp_mem_unitary τ κ hPq)

/-- Helper: inductive core for Lemma 3, evaluating a multi-register weighted sum of prefix operator
products by factoring out registers `j ≥ k`. -/
private theorem sum_prod_regPrefixProd_ind (H : LCUHamiltonian ℋ L) (τ : Truncation L)
    (k : ℕ) :
    ∀ (m : ℕ) (w : ∀ j : Fin m, Fin (τ.entry j) → ℂ),
      ∑ r : (∀ j : Fin m, Fin (τ.entry j)),
        (∏ j : Fin m, w j (r j)) • regPrefixProd H τ r (min m k) (Nat.min_le_left m k) =
      (∏ j : Fin m, if j.val < k then (1 : ℂ) else ∑ a : Fin (τ.entry j), w j a) •
        (∑ r : (∀ j : Fin (min m k), Fin (τ.entry j)),
          (∏ j : Fin (min m k), w ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_left m k)⟩ (r j)) •
            regPrefixProd H τ r (min m k) le_rfl) := by
  intro m
  induction m with
  | zero =>
    intro w
    simp [regPrefixProd]
  | succ m ih =>
    intro w
    let e := (Fin.snocEquiv (fun j : Fin (m + 1) ↦ Fin (τ.entry j)))
    by_cases hmk : m < k
    · have hmin : min (m + 1) k = m + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hmk)
      have hmin_eq : ∀ j : Fin (m + 1), j.val < k := fun j ↦ lt_of_lt_of_le j.isLt (by omega)
      have hprod1 : (∏ j : Fin (m + 1), if j.val < k then (1 : ℂ) else
          ∑ a : Fin (τ.entry j), w j a) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp [hmin_eq j]
      rw [hprod1, one_smul]
      have hgen : ∀ (n : ℕ) (heq : n = m + 1) (hn : n ≤ m + 1),
          (∑ r : (∀ j : Fin (m + 1), Fin (τ.entry j)),
            (∏ j : Fin (m + 1), w j (r j)) • regPrefixProd H τ r n hn) =
          (∑ r : (∀ j : Fin n, Fin (τ.entry j)),
            (∏ j : Fin n, w ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ (r j)) •
              regPrefixProd H τ r n le_rfl) := by
        intro n heq hn
        subst heq
        rfl
      exact hgen (min (m + 1) k) hmin (Nat.min_le_left (m + 1) k)
    · rw [← Equiv.sum_comp e]
      simp only [Fintype.sum_prod_type]
      have hmin : min (m + 1) k = min m k := by omega
      have hle : k ≤ m := not_lt.mp hmk
      have hsnoc_prod : ∀ (x : Fin (τ.entry m)) (f : ∀ j : Fin m, Fin (τ.entry j)),
          (∏ j : Fin (m + 1), w j (e (x, f) j)) =
            (∏ j : Fin m, w j.castSucc (f j)) * w (Fin.last m) x := by
        intro x f
        rw [Fin.prod_univ_castSucc]
        simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      have hsnoc_pref : ∀ (x : Fin (τ.entry m)) (f : ∀ j : Fin m, Fin (τ.entry j))
          (h1 : min (m + 1) k ≤ m + 1) (h2 : min m k ≤ m),
          regPrefixProd H τ (e (x, f)) (min (m + 1) k) h1 =
            regPrefixProd H τ f (min m k) h2 := by
        intro x f h1 h2
        have key : ∀ (n : ℕ) (hn1 : n ≤ m + 1) (hn2 : n ≤ m),
            regPrefixProd H τ (e (x, f)) n hn1 = regPrefixProd H τ f n hn2 := by
          intro n hn1 hn2
          induction n with
          | zero => rfl
          | succ n ihn =>
            simp only [regPrefixProd]
            rw [ihn (Nat.le_of_succ_le hn1) (Nat.le_of_succ_le hn2)]
            have hidx : (e (x, f) ⟨n, hn1⟩) = f ⟨n, hn2⟩ := by
              simpa [e] using
                Fin.snoc_castSucc (α := fun j : Fin (m + 1) ↦ Fin (τ.entry j)) x f ⟨n, hn2⟩
            congr 3
            exact Fin.ext (congrArg (fun a : Fin (τ.entry n) ↦ a.val) hidx)
        have hgen : ∀ (n₁ n₂ : ℕ) (heq : n₁ = n₂) (hn1 : n₁ ≤ m + 1) (hn2 : n₂ ≤ m),
            regPrefixProd H τ (e (x, f)) n₁ hn1 = regPrefixProd H τ f n₂ hn2 := by
          intro n₁ n₂ heq hn1 hn2
          subst heq
          exact key n₁ hn1 hn2
        exact hgen (min (m + 1) k) (min m k) hmin h1 h2
      have hstep : ∑ x : Fin (τ.entry (Fin.last m).val), ∑ f : (∀ j : Fin m, Fin (τ.entry j)),
          (∏ j : Fin (m + 1), w j (e (x, f) j)) •
            regPrefixProd H τ (e (x, f)) (min (m + 1) k) (Nat.min_le_left _ _) =
          (∑ x : Fin (τ.entry (Fin.last m).val), w (Fin.last m) x) •
            ∑ f : (∀ j : Fin m, Fin (τ.entry j)),
              (∏ j : Fin m, w j.castSucc (f j)) •
                regPrefixProd H τ f (min m k) (Nat.min_le_left m k) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [hsnoc_prod x f, hsnoc_pref x f _ (Nat.min_le_left m k), mul_comm, mul_smul]
      trans (∑ x : Fin (τ.entry (Fin.last m).val), w (Fin.last m) x) •
        ∑ f : (∀ j : Fin m, Fin (τ.entry j)),
          (∏ j : Fin m, w j.castSucc (f j)) •
            regPrefixProd H τ f (min m k) (Nat.min_le_left m k)
      · exact hstep
      rw [ih (fun j ↦ w j.castSucc), smul_smul, Fin.prod_univ_castSucc]
      have hnotlt : ¬ (Fin.last m).val < k := by simp [hle]
      simp only [hnotlt, ite_false, Fin.val_castSucc]
      rw [mul_comm]
      congr 1
      have hgen : ∀ (n₁ n₂ : ℕ) (heq : n₁ = n₂) (hn₁ : n₁ ≤ m) (hn₂ : n₂ ≤ m + 1),
          (∑ r : (∀ j : Fin n₁, Fin (τ.entry j)),
            (∏ j : Fin n₁, w ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ_of_le hn₁)⟩ (r j)) •
              regPrefixProd H τ r n₁ le_rfl) =
          (∑ r : (∀ j : Fin n₂, Fin (τ.entry j)),
            (∏ j : Fin n₂, w ⟨j.val, lt_of_lt_of_le j.isLt hn₂⟩ (r j)) •
              regPrefixProd H τ r n₂ le_rfl) := by
        intro n₁ n₂ heq hn₁ hn₂
        subst heq
        rfl
      exact hgen (min m k) (min (m + 1) k) hmin.symm (Nat.min_le_left m k)
        (Nat.min_le_left (m + 1) k)

/-- Helper: exact evaluation of the `k`-fold weighted product sum over
`r : ∀ j : Fin k, Fin (τ.entry j)` to `(-i)^k • orderedPartialProd H τ k`. -/
private theorem sum_prod_regPrefixProd_eq_orderedPartialProd (H : LCUHamiltonian ℋ L)
    (τ : Truncation L) :
    ∀ k : ℕ,
      ∑ r : (∀ j : Fin k, Fin (τ.entry j)),
        (∏ j : Fin k, (H.coeff ⟨(r j).val, lt_of_lt_of_le (r j).isLt (τ.le_bound j)⟩ : ℂ)) •
          regPrefixProd H τ r k le_rfl =
      ((-Complex.I) ^ k) • H.orderedPartialProd τ k := by
  intro k
  induction k with
  | zero =>
    simp [regPrefixProd, LCUHamiltonian.orderedPartialProd_zero]
  | succ k ih =>
    let e := (Fin.snocEquiv (fun j : Fin (k + 1) ↦ Fin (τ.entry j)))
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    have hsnoc : ∀ (x : Fin (τ.entry k)) (f : ∀ j : Fin k, Fin (τ.entry j)),
        (∏ j : Fin (k + 1), (H.coeff ⟨(e (x, f) j).val,
            lt_of_lt_of_le (e (x, f) j).isLt (τ.le_bound j)⟩ : ℂ)) •
          regPrefixProd H τ (e (x, f)) (k + 1) le_rfl =
        ((∏ j : Fin k, (H.coeff ⟨(f j).val, lt_of_lt_of_le (f j).isLt (τ.le_bound j)⟩ : ℂ)) •
          regPrefixProd H τ f k le_rfl) ∘L
          ((-Complex.I) • ((H.coeff ⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩ : ℂ) •
            H.term ⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩)) := by
      intro x f
      have hprod : (∏ j : Fin (k + 1), (H.coeff ⟨(e (x, f) j).val,
            lt_of_lt_of_le (e (x, f) j).isLt (τ.le_bound j)⟩ : ℂ)) =
          (∏ j : Fin k, (H.coeff ⟨(f j).val, lt_of_lt_of_le (f j).isLt (τ.le_bound j)⟩ : ℂ)) *
            (H.coeff ⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩ : ℂ) := by
        rw [Fin.prod_univ_castSucc]
        simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      have hpref : regPrefixProd H τ (e (x, f)) k (Nat.le_succ k) =
          regPrefixProd H τ f k le_rfl := by
        have key : ∀ (n : ℕ) (hn1 : n ≤ k + 1) (hn2 : n ≤ k),
            regPrefixProd H τ (e (x, f)) n hn1 = regPrefixProd H τ f n hn2 := by
          intro n hn1 hn2
          induction n with
          | zero => rfl
          | succ n ihn =>
            simp only [regPrefixProd]
            rw [ihn (Nat.le_of_succ_le hn1) (Nat.le_of_succ_le hn2)]
            have hidx : e (x, f) ⟨n, hn1⟩ = f ⟨n, hn2⟩ := by
              simpa [e] using
                Fin.snoc_castSucc (α := fun j : Fin (k + 1) ↦ Fin (τ.entry j)) x f ⟨n, hn2⟩
            congr 3
            exact Fin.ext (congrArg (fun a : Fin (τ.entry n) ↦ a.val) hidx)
        exact key k (Nat.le_succ k) le_rfl
      have hlast : e (x, f) ⟨k, Nat.lt_succ_self k⟩ = x := by
        change e (x, f) (Fin.last k) = x
        simp [e, Fin.snoc_last]
      simp only [regPrefixProd, hpref, hlast, hprod, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, smul_smul]
      congr 1
      ring
    have hsum_x : ∑ x : Fin (τ.entry k),
        ((H.coeff ⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩ : ℂ) •
          H.term ⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩) =
        H.partialSumOp (τ.entry k) := by
      rw [H.partialSumOp_eq]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.val, (Finset.mem_filter.mp hℓ).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun x _ ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    calc
      ∑ x : Fin (τ.entry k), ∑ f : (∀ j : Fin k, Fin (τ.entry j)),
          (∏ j : Fin (k + 1), (H.coeff ⟨(e (x, f) j).val,
            lt_of_lt_of_le (e (x, f) j).isLt (τ.le_bound j)⟩ : ℂ)) •
            regPrefixProd H τ (e (x, f)) (k + 1) le_rfl
          = ∑ x : Fin (τ.entry k),
              (∑ f : (∀ j : Fin k, Fin (τ.entry j)),
                (∏ j : Fin k, (H.coeff ⟨(f j).val,
                  lt_of_lt_of_le (f j).isLt (τ.le_bound j)⟩ : ℂ)) •
                  regPrefixProd H τ f k le_rfl) *
              ((-Complex.I) • ((H.coeff ⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩ : ℂ) •
                H.term ⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound k)⟩)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun f _ ↦ hsnoc x f
      _ = (((-Complex.I) ^ k) • H.orderedPartialProd τ k) ∘L
            ((-Complex.I) • H.partialSumOp (τ.entry k)) := by
            simp_rw [ih, ← Finset.mul_sum, ← Finset.smul_sum, hsum_x]
            rfl
      _ = ((-Complex.I) ^ (k + 1)) • H.orderedPartialProd τ (k + 1) := by
            rw [H.orderedPartialProd_succ, ContinuousLinearMap.smul_comp,
              ContinuousLinearMap.comp_smul, smul_smul, pow_succ]

/-- **Lemma 3 (exact operator equality, `lemma:p_star`, `main.tex:1060–1062`)**:
In `W = (P† ⊗ 1) S (P ⊗ 1)`, replacing the `q`-controlled `prepare` operator `P` with the
uncontrolled factorized `prepare` operator `P⋆` yields the exact same operator on the entire
ancilla-system Hilbert space:
`(P⋆† ⊗ 1) S (P⋆ ⊗ 1) = (P† ⊗ 1) S (P ⊗ 1)`. -/
theorem lemma_p_star_operator (H : LCUHamiltonian ℋ L) (τ : Truncation L) (κ : ℕ)
    (Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1)))
    {Pc : ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))}
    (hPc : ∀ j, Pc j ∈ unitary _) :
    lcuWalk (tensorPrepare τ κ Pq Pc) (regSelectBranch H τ κ) =
      lcuWalk (controlledPrepare τ κ Pq Pc) (regSelectBranch H τ κ) := by
  have hmid :
      liftAnc (ContinuousLinearMap.adjoint (regCOp τ κ (fun _ ↦ Pc))) ∘L
        selectOp (regSelectBranch H τ κ) ∘L liftAnc (regCOp τ κ (fun _ ↦ Pc)) =
      liftAnc (ContinuousLinearMap.adjoint
          (regCOp τ κ (fun k j ↦ if j.val < k.val then Pc j else 1))) ∘L
        selectOp (regSelectBranch H τ κ) ∘L
        liftAnc (regCOp τ κ (fun k j ↦ if j.val < k.val then Pc j else 1)) := by
    ext v ⟨k, ℓ⟩
    simp only [ContinuousLinearMap.comp_apply, liftAnc_apply, selectOp_apply,
      Finset.smul_sum, smul_smul, map_sum, map_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨k', ℓ'⟩ _ ↦ ?_
    have hmat : ∀ (Qc : Fin (κ + 1) → ∀ j : Fin κ,
        EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j)))
        (a b : RegAnc τ κ),
        ⟪ket a, regCOp τ κ Qc (ket b)⟫_ℂ =
          if a.1 = b.1 then ∏ j : Fin κ, matEntry (Qc a.1 j) (a.2 j) (b.2 j) else 0 := by
      intro Qc ⟨ka, ℓa⟩ ⟨kb, ℓb⟩
      rw [inner_ket_left]
      simp only [regCOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ket_apply, Prod.mk.injEq]
      split_ifs with hk
      · subst hk
        rw [Finset.sum_eq_single ℓb]
        · simp
        · intro r _ hr
          simp [hr]
        · intro h; exact absurd (Finset.mem_univ ℓb) h
      · refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [hk]
    have hside : ∀ (Qc : Fin (κ + 1) → ∀ j : Fin κ,
        EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))),
        (∑ p : RegAnc τ κ,
          (⟪ket (k, ℓ), ContinuousLinearMap.adjoint (regCOp τ κ Qc) (ket p)⟫_ℂ *
            ⟪ket p, regCOp τ κ Qc (ket (k', ℓ'))⟫_ℂ) •
            regSelectBranch H τ κ p (v.ofLp (k', ℓ'))) =
        if k = k' then
          (∑ r : (∀ j : Fin κ, Fin (τ.entry j)),
            (∏ j : Fin κ,
              star (matEntry (Qc k j) (r j) (ℓ j)) * matEntry (Qc k j) (r j) (ℓ' j)) •
              regPrefixProd H τ r (min κ k.val) (Nat.min_le_left κ k.val)) (v.ofLp (k', ℓ'))
        else 0 := by
      intro Qc
      have h1 : ∀ p : RegAnc τ κ,
          ⟪ket (k, ℓ), ContinuousLinearMap.adjoint (regCOp τ κ Qc) (ket p)⟫_ℂ =
            star ⟪ket p, regCOp τ κ Qc (ket (k, ℓ))⟫_ℂ := fun p ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
        rfl
      simp_rw [h1, hmat]
      rw [Fintype.sum_prod_type]
      split_ifs with hkk'
      · subst hkk'
        rw [Finset.sum_eq_single k]
        · simp only [ite_true, FunLike.coe_sum, Finset.sum_apply, smul_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hmin : min κ k.val = k.val := Nat.min_eq_right (Nat.lt_succ_iff.mp k.isLt)
          have hprod : star (∏ j : Fin κ, matEntry (Qc k j) (r j) (ℓ j)) *
              (∏ j : Fin κ, matEntry (Qc k j) (r j) (ℓ' j)) =
              ∏ j : Fin κ, star (matEntry (Qc k j) (r j) (ℓ j)) *
                matEntry (Qc k j) (r j) (ℓ' j) := by
            rw [star_prod, ← Finset.prod_mul_distrib]
          rw [hprod]
          congr 1
          refine congrArg (fun f : ℋ →L[ℂ] ℋ ↦ f _) ?_
          unfold regSelectBranch
          generalize_proofs hp1 hp2
          have hgen : ∀ (n₁ n₂ : ℕ) (heq : n₁ = n₂) (hn₁ : n₁ ≤ κ) (hn₂ : n₂ ≤ κ),
              regPrefixProd H τ r n₁ hn₁ = regPrefixProd H τ r n₂ hn₂ := by
            intro n₁ n₂ heq hn₁ hn₂; subst heq; rfl
          exact hgen k.val (min κ k.val) hmin.symm hp1 hp2
        · intro k'' _ hk''
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hk'']
        · intro h; exact absurd (Finset.mem_univ k) h
      · refine Finset.sum_eq_zero fun k'' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases h1 : k'' = k
        · subst h1; simp [hkk']
        · simp [h1]
    rw [hside, hside]
    split_ifs with hkk'
    · congr 1
      rw [sum_prod_regPrefixProd_ind H τ k.val κ (fun j a ↦
            star (matEntry (Pc j) a (ℓ j)) * matEntry (Pc j) a (ℓ' j)),
          sum_prod_regPrefixProd_ind H τ k.val κ (fun j a ↦
            star (matEntry (if j.val < k.val then Pc j else 1) a (ℓ j)) *
              matEntry (if j.val < k.val then Pc j else 1) a (ℓ' j))]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs with hjk
        · rfl
        · have hL : ∑ a : Fin (τ.entry j),
              star (matEntry (Pc j) a (ℓ j)) * matEntry (Pc j) a (ℓ' j) =
              if ℓ j = ℓ' j then 1 else 0 := by
            have hcomp := matEntry_comp (ContinuousLinearMap.adjoint (Pc j)) (Pc j) (ℓ j) (ℓ' j)
            have hunit : ContinuousLinearMap.adjoint (Pc j) ∘L Pc j = 1 :=
              (Unitary.mem_iff.mp (hPc j)).1
            rw [hunit, matEntry_one] at hcomp
            rw [hcomp]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [matEntry_adjoint]
          have hR : ∑ a : Fin (τ.entry j),
              star (matEntry (1 : EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] _) a (ℓ j)) *
                matEntry (1 : EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] _) a (ℓ' j) =
              if ℓ j = ℓ' j then 1 else 0 := by
            let Ij : EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ]
                EuclideanSpace ℂ (Fin (τ.entry j)) := 1
            have hcomp := matEntry_comp (ContinuousLinearMap.adjoint Ij) Ij (ℓ j) (ℓ' j)
            have h11 : ContinuousLinearMap.adjoint Ij ∘L Ij = Ij := by
              change ContinuousLinearMap.adjoint (1 : _ →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))) ∘L
                1 = 1
              rw [ContinuousLinearMap.adjoint_one]
              exact one_mul 1
            rw [h11, matEntry_one] at hcomp
            rw [hcomp]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [matEntry_adjoint]
          rw [hL, hR]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hjk : j.val < k.val := lt_of_lt_of_le j.isLt (Nat.min_le_right κ k.val)
        simp [hjk]
    · rfl
  rw [lcuWalk_eq, lcuWalk_eq]
  unfold tensorPrepare controlledPrepare
  simp only [ContinuousLinearMap.adjoint_comp, liftAnc_comp]
  calc
    (liftAnc (ContinuousLinearMap.adjoint (regQOp τ κ Pq)) ∘L
        liftAnc (ContinuousLinearMap.adjoint (regCOp τ κ fun _ ↦ Pc))) ∘L
      selectOp (regSelectBranch H τ κ) ∘L
      (liftAnc (regCOp τ κ fun _ ↦ Pc) ∘L liftAnc (regQOp τ κ Pq))
        = liftAnc (ContinuousLinearMap.adjoint (regQOp τ κ Pq)) ∘L
            (liftAnc (ContinuousLinearMap.adjoint (regCOp τ κ fun _ ↦ Pc)) ∘L
              selectOp (regSelectBranch H τ κ) ∘L liftAnc (regCOp τ κ fun _ ↦ Pc)) ∘L
            liftAnc (regQOp τ κ Pq) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = liftAnc (ContinuousLinearMap.adjoint (regQOp τ κ Pq)) ∘L
          (liftAnc (ContinuousLinearMap.adjoint
              (regCOp τ κ fun k j ↦ if j.val < k.val then Pc j else 1)) ∘L
            selectOp (regSelectBranch H τ κ) ∘L
            liftAnc (regCOp τ κ fun k j ↦ if j.val < k.val then Pc j else 1)) ∘L
          liftAnc (regQOp τ κ Pq) := by rw [hmid]
    _ = (liftAnc (ContinuousLinearMap.adjoint (regQOp τ κ Pq)) ∘L
          liftAnc (ContinuousLinearMap.adjoint
            (regCOp τ κ fun k j ↦ if j.val < k.val then Pc j else 1))) ∘L
        selectOp (regSelectBranch H τ κ) ∘L
        (liftAnc (regCOp τ κ fun k j ↦ if j.val < k.val then Pc j else 1) ∘L
          liftAnc (regQOp τ κ Pq)) := by
          simp only [ContinuousLinearMap.comp_assoc]

/-- **Lemma 3 (state form, `lemma:p_star`, `main.tex:1061`)**:
`W⋆ |0⟩|ψ⟩ = W |0⟩|ψ⟩` for the factorized `P⋆` and `q`-controlled `P`. -/
theorem lemma_p_star (H : LCUHamiltonian ℋ L) (τ : Truncation L) (κ : ℕ)
    (hpos : ∀ j : Fin κ, 0 < τ.entry j)
    (Pq : EuclideanSpace ℂ (Fin (κ + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (κ + 1)))
    {Pc : ∀ j : Fin κ,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))}
    (hPc : ∀ j, Pc j ∈ unitary _) (ψ : ℋ) :
    lcuWalk (tensorPrepare τ κ Pq Pc) (regSelectBranch H τ κ) (ancKet (regZero τ κ hpos) ψ) =
      lcuWalk (controlledPrepare τ κ Pq Pc) (regSelectBranch H τ κ)
        (ancKet (regZero τ κ hpos) ψ) :=
  congrArg (fun f : AncSys (RegAnc τ κ) ℋ →L[ℂ] AncSys (RegAnc τ κ) ℋ ↦
    f (ancKet (regZero τ κ hpos) ψ)) (lemma_p_star_operator H τ κ Pq hPc)

/-- **Lemma 3 (`Π`-projected block-encoding evaluation, `main.tex:1077–1082`)**:
For a truncation `τ` with active order `κ = τ.activeOrder` and `t ≥ 0`, if `Pq` prepares
`(1 / √s_{L_vec}(t)) ∑_{k=0}^κ √((t^k / k!) ∏_{j<k} Λ_j) |k⟩_q` and each `Pc j` prepares
`(1 / √Λ_j) ∑_{ℓ < L_j} √α_ℓ |ℓ⟩_{c_j}`, then
`Π (P⋆† ⊗ 1) S (P⋆ ⊗ 1) |0⟩|ψ⟩ = (1 / s_{L_vec}(t)) |0⟩ U_{L_vec}(t) |ψ⟩`. -/
theorem lemma_p_star_proj (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L)
    {t : ℝ} (ht : 0 ≤ t)
    (Pq : EuclideanSpace ℂ (Fin (τ.activeOrder + 1)) →L[ℂ]
      EuclideanSpace ℂ (Fin (τ.activeOrder + 1)))
    (Pc : ∀ j : Fin τ.activeOrder,
      EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j)))
    (hPq : Pq (ket 0) = ((Real.sqrt (H.normConst τ t))⁻¹ : ℂ) •
      ∑ k : Fin (τ.activeOrder + 1),
        (Real.sqrt ((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val) : ℂ) • ket k)
    (hPc : ∀ j : Fin τ.activeOrder,
      Pc j (ket ⟨0, τ.pos_of_lt_activeOrder j.isLt⟩) =
        ((Real.sqrt (H.partialWeight (τ.entry j)))⁻¹ : ℂ) •
          ∑ ℓ : Fin (τ.entry j),
            (Real.sqrt (H.coeff ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (τ.le_bound j)⟩) : ℂ) • ket ℓ)
    (ψ : ℋ) :
    let hpos : ∀ j : Fin τ.activeOrder, 0 < τ.entry j := fun j ↦ τ.pos_of_lt_activeOrder j.isLt
    ancProj (regZero τ τ.activeOrder hpos)
      (lcuWalk (tensorPrepare τ τ.activeOrder Pq Pc) (regSelectBranch H τ τ.activeOrder)
        (ancKet (regZero τ τ.activeOrder hpos) ψ)) =
      ((1 / H.normConst τ t : ℝ) : ℂ) •
        ancKet (regZero τ τ.activeOrder hpos) (H.truncatedEvolution τ t ψ) := by
  intro hpos
  let a₀ : RegAnc τ τ.activeOrder := regZero τ τ.activeOrder hpos
  have hs_pos : 0 < H.normConst τ t := lt_of_lt_of_le zero_lt_one (H.one_le_normConst τ ht)
  have hΛ_pos : ∀ j : Fin τ.activeOrder, 0 < H.partialWeight (τ.entry j) :=
    fun j ↦ H.partialWeight_pos hL (hpos j)
  let β : RegAnc τ τ.activeOrder → ℝ := fun p ↦
    ((t ^ p.1.val / (p.1.val.factorial : ℝ)) * H.weightProd τ p.1.val) *
      ∏ j : Fin τ.activeOrder,
        (H.coeff ⟨(p.2 j).val, lt_of_lt_of_le (p.2 j).isLt (τ.le_bound j)⟩ /
          H.partialWeight (τ.entry j))
  have hβ_nonneg : ∀ p : RegAnc τ τ.activeOrder, 0 ≤ β p := fun p ↦
    mul_nonneg
      (mul_nonneg (div_nonneg (pow_nonneg ht _) (by positivity)) (H.weightProd_nonneg τ _))
      (Finset.prod_nonneg fun j _ ↦ div_nonneg (le_of_lt (H.coeff_pos _)) (le_of_lt (hΛ_pos j)))
  have hPstar_zero : tensorPrepare τ τ.activeOrder Pq Pc (ket a₀) =
      ((Real.sqrt (H.normConst τ t))⁻¹ : ℂ) •
        ∑ p : RegAnc τ τ.activeOrder, (Real.sqrt (β p) : ℂ) • ket p := by
    ext ⟨k, ℓ⟩
    have hPq_entry : (Pq (ket 0)).ofLp k =
        ((Real.sqrt ((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val) /
          Real.sqrt (H.normConst τ t) : ℝ) : ℂ) := by
      rw [hPq]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, ket_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      push_cast; ring
    have hPc_entry : ∀ j : Fin τ.activeOrder,
        (Pc j (ket ⟨0, hpos j⟩)).ofLp (ℓ j) =
          ((Real.sqrt (H.coeff ⟨(ℓ j).val, lt_of_lt_of_le (ℓ j).isLt (τ.le_bound j)⟩) /
            Real.sqrt (H.partialWeight (τ.entry j)) : ℝ) : ℂ) := by
      intro j
      rw [hPc j]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, ket_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      push_cast; ring
    have hlhs : (tensorPrepare τ τ.activeOrder Pq Pc (ket a₀)).ofLp (k, ℓ) =
        (∏ j : Fin τ.activeOrder, matEntry (Pc j) (ℓ j) ⟨0, hpos j⟩) * matEntry Pq k 0 := by
      simp only [tensorPrepare, ContinuousLinearMap.comp_apply, regCOp, regQOp,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ket_apply, a₀,
        regZero, Prod.mk.injEq]
      rw [Finset.sum_eq_single (fun j : Fin τ.activeOrder ↦ ⟨0, hpos j⟩)]
      · rw [Finset.sum_eq_single (0 : Fin (τ.activeOrder + 1))]
        · simp
        · intro k' _ hk'; simp [hk']
        · intro h; exact absurd (Finset.mem_univ 0) h
      · intro ℓ' _ hℓ'
        simp [hℓ']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hprod_sqrt :
        ∏ j : Fin τ.activeOrder, matEntry (Pc j) (ℓ j) ⟨0, hpos j⟩ =
          ((Real.sqrt (∏ j : Fin τ.activeOrder,
            (H.coeff ⟨(ℓ j).val, lt_of_lt_of_le (ℓ j).isLt (τ.le_bound j)⟩ /
              H.partialWeight (τ.entry j))) : ℝ) : ℂ) := by
      have h1 : ∀ j : Fin τ.activeOrder, matEntry (Pc j) (ℓ j) ⟨0, hpos j⟩ =
          ((Real.sqrt (H.coeff ⟨(ℓ j).val, lt_of_lt_of_le (ℓ j).isLt (τ.le_bound j)⟩ /
            H.partialWeight (τ.entry j)) : ℝ) : ℂ) := by
        intro j
        rw [matEntry, inner_ket_left, hPc_entry j, Real.sqrt_div (le_of_lt (H.coeff_pos _))]
      simp_rw [h1, ← Complex.ofReal_prod]
      congr 1
      rw [Real.sqrt_prod _ fun j _ ↦ div_nonneg (le_of_lt (H.coeff_pos _)) (le_of_lt (hΛ_pos j))]
    rw [hprod_sqrt, matEntry, inner_ket_left, hPq_entry]
    have hsqrt_mul : Real.sqrt (β (k, ℓ)) =
        Real.sqrt ((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val) *
          Real.sqrt (∏ j : Fin τ.activeOrder,
            (H.coeff ⟨(ℓ j).val, lt_of_lt_of_le (ℓ j).isLt (τ.le_bound j)⟩ /
              H.partialWeight (τ.entry j))) :=
      Real.sqrt_mul (mul_nonneg (div_nonneg (pow_nonneg ht _) (by positivity))
        (H.weightProd_nonneg τ _)) _
    rw [hsqrt_mul]
    push_cast
    ring
  rw [lcuWalk_proj_ancKet _ _ a₀ β (H.normConst τ t) hβ_nonneg hs_pos hPstar_zero ψ]
  congr 2
  have hop : ∑ p : RegAnc τ τ.activeOrder, (β p : ℂ) • regSelectBranch H τ τ.activeOrder p =
      H.truncatedEvolution τ t := by
    rw [Fintype.sum_prod_type]
    have hsum_k : ∀ k : Fin (τ.activeOrder + 1),
        ∑ ℓ : (∀ j : Fin τ.activeOrder, Fin (τ.entry j)),
          (β (k, ℓ) : ℂ) • regSelectBranch H τ τ.activeOrder (k, ℓ) =
        (((-Complex.I * (t : ℂ)) ^ k.val) / (k.val.factorial : ℂ)) •
          H.orderedPartialProd τ k.val := by
      intro k
      have hmin : min τ.activeOrder k.val = k.val := Nat.min_eq_right (Nat.lt_succ_iff.mp k.isLt)
      have hbranch : ∀ ℓ, regSelectBranch H τ τ.activeOrder (k, ℓ) =
          regPrefixProd H τ ℓ (min τ.activeOrder k.val) (Nat.min_le_left τ.activeOrder k.val) := by
        intro ℓ
        unfold regSelectBranch
        generalize_proofs hp1 hp2
        have hgen : ∀ (n₁ n₂ : ℕ) (heq : n₁ = n₂) (hn₁ : n₁ ≤ τ.activeOrder)
            (hn₂ : n₂ ≤ τ.activeOrder),
            regPrefixProd H τ ℓ n₁ hn₁ = regPrefixProd H τ ℓ n₂ hn₂ := by
          intro n₁ n₂ heq hn₁ hn₂; subst heq; rfl
        exact hgen k.val (min τ.activeOrder k.val) hmin.symm hp1 hp2
      have hpull : ∑ ℓ : (∀ j : Fin τ.activeOrder, Fin (τ.entry j)),
          (β (k, ℓ) : ℂ) • regSelectBranch H τ τ.activeOrder (k, ℓ) =
          (((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val : ℝ) : ℂ) •
            ∑ ℓ : (∀ j : Fin τ.activeOrder, Fin (τ.entry j)),
              (∏ j : Fin τ.activeOrder,
                ((H.coeff ⟨(ℓ j).val, lt_of_lt_of_le (ℓ j).isLt (τ.le_bound j)⟩ /
                  H.partialWeight (τ.entry j) : ℝ) : ℂ)) •
                regPrefixProd H τ ℓ (min τ.activeOrder k.val)
                  (Nat.min_le_left τ.activeOrder k.val) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [hbranch ℓ, smul_smul]
        congr 1
        simp only [β, Complex.ofReal_mul, Complex.ofReal_prod]
      rw [hpull, sum_prod_regPrefixProd_ind H τ k.val τ.activeOrder
        (fun j a ↦ ((H.coeff ⟨a.val, lt_of_lt_of_le a.isLt (τ.le_bound j)⟩ /
          H.partialWeight (τ.entry j) : ℝ) : ℂ))]
      have hsum_div_one : ∀ j : Fin τ.activeOrder,
          ∑ a : Fin (τ.entry j),
            ((H.coeff ⟨a.val, lt_of_lt_of_le a.isLt (τ.le_bound j)⟩ /
              H.partialWeight (τ.entry j) : ℝ) : ℂ) = 1 := by
        intro j
        rw [← Complex.ofReal_sum, ← Finset.sum_div]
        have hnum : ∑ a : Fin (τ.entry j),
            H.coeff ⟨a.val, lt_of_lt_of_le a.isLt (τ.le_bound j)⟩ =
            H.partialWeight (τ.entry j) := by
          rw [H.partialWeight_eq]
          symm
          rw [← Finset.sum_filter]
          exact Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.val, (Finset.mem_filter.mp hℓ).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun x _ ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound j)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hnum, div_self (ne_of_gt (hΛ_pos j)), Complex.ofReal_one]
      have htail_one : (∏ j : Fin τ.activeOrder, if j.val < k.val then (1 : ℂ) else
          ∑ a : Fin (τ.entry j),
            ((H.coeff ⟨a.val, lt_of_lt_of_le a.isLt (τ.le_bound j)⟩ /
              H.partialWeight (τ.entry j) : ℝ) : ℂ)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          split_ifs
          · rfl
          · exact hsum_div_one j
      rw [htail_one, one_smul]
      have hinner :
          (∑ r : (∀ j : Fin (min τ.activeOrder k.val), Fin (τ.entry j)),
            (∏ j : Fin (min τ.activeOrder k.val),
              ((H.coeff ⟨(r j).val, lt_of_lt_of_le (r j).isLt (τ.le_bound j)⟩ /
                H.partialWeight (τ.entry j) : ℝ) : ℂ)) •
              regPrefixProd H τ r (min τ.activeOrder k.val) le_rfl) =
          ((H.weightProd τ k.val : ℂ)⁻¹) •
            (((-Complex.I) ^ k.val) • H.orderedPartialProd τ k.val) := by
        have hgen : ∀ (n : ℕ) (heq : n = k.val),
            (∑ r : (∀ j : Fin n, Fin (τ.entry j)),
              (∏ j : Fin n,
                ((H.coeff ⟨(r j).val, lt_of_lt_of_le (r j).isLt (τ.le_bound j)⟩ /
                  H.partialWeight (τ.entry j) : ℝ) : ℂ)) •
                regPrefixProd H τ r n le_rfl) =
            ((H.weightProd τ k.val : ℂ)⁻¹) •
              (((-Complex.I) ^ k.val) • H.orderedPartialProd τ k.val) := by
          intro n heq
          subst heq
          have hpull2 :
              (∑ r : (∀ j : Fin k.val, Fin (τ.entry j)),
                (∏ j : Fin k.val,
                  ((H.coeff ⟨(r j).val, lt_of_lt_of_le (r j).isLt (τ.le_bound j)⟩ /
                    H.partialWeight (τ.entry j) : ℝ) : ℂ)) •
                  regPrefixProd H τ r k.val le_rfl) =
              ((∏ j : Fin k.val, (H.partialWeight (τ.entry j) : ℂ))⁻¹) •
                ∑ r : (∀ j : Fin k.val, Fin (τ.entry j)),
                  (∏ j : Fin k.val, (H.coeff ⟨(r j).val,
                    lt_of_lt_of_le (r j).isLt (τ.le_bound j)⟩ : ℂ)) •
                    regPrefixProd H τ r k.val le_rfl := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [smul_smul]
            congr 1
            simp only [Complex.ofReal_div]
            rw [Finset.prod_div_distrib, div_eq_inv_mul]
          rw [hpull2, sum_prod_regPrefixProd_eq_orderedPartialProd H τ k.val]
          congr 2
          rw [H.weightProd_eq,
            Fin.prod_univ_eq_prod_range (fun j ↦ (H.partialWeight (τ.entry j) : ℂ)),
            Complex.ofReal_prod]
        exact hgen (min τ.activeOrder k.val) hmin
      rw [hinner, smul_smul, smul_smul]
      congr 1
      have hwp_pos : 0 < H.weightProd τ k.val := by
        rw [H.weightProd_eq]
        exact Finset.prod_pos fun j hj ↦
          hΛ_pos ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.lt_succ_iff.mp k.isLt)⟩
      have hwp_ne : (H.weightProd τ k.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwp_pos)
      push_cast
      rw [mul_pow]
      field_simp [hwp_ne]
    simp_rw [hsum_k]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) •
      H.orderedPartialProd τ k) (τ.activeOrder + 1),
      H.truncatedEvolution_eq_sum_range τ t (le_refl τ.activeOrder)]
  exact congrArg (fun f : ℋ →L[ℂ] ℋ ↦ f ψ) hop

/-- Existence of the factorized unitary preparation operators `Pq` and `Pc j` required by
Lemma 3 (`lemma:p_star`, `main.tex:1064–1072`). -/
theorem exists_unitary_p_star (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ (Pq : EuclideanSpace ℂ (Fin (τ.activeOrder + 1)) →L[ℂ]
        EuclideanSpace ℂ (Fin (τ.activeOrder + 1)))
      (Pc : ∀ j : Fin τ.activeOrder,
        EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j))),
      Pq ∈ unitary _ ∧ (∀ j, Pc j ∈ unitary _) ∧
      Pq (ket 0) = ((Real.sqrt (H.normConst τ t))⁻¹ : ℂ) •
        ∑ k : Fin (τ.activeOrder + 1),
          (Real.sqrt ((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val) : ℂ) • ket k ∧
      (∀ j : Fin τ.activeOrder,
        Pc j (ket ⟨0, τ.pos_of_lt_activeOrder j.isLt⟩) =
          ((Real.sqrt (H.partialWeight (τ.entry j)))⁻¹ : ℂ) •
            ∑ ℓ : Fin (τ.entry j),
              (Real.sqrt (H.coeff ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (τ.le_bound j)⟩) : ℂ) • ket ℓ) := by
  have hs_pos : 0 < H.normConst τ t := lt_of_lt_of_le zero_lt_one (H.one_le_normConst τ ht)
  let vq : EuclideanSpace ℂ (Fin (τ.activeOrder + 1)) :=
    ((Real.sqrt (H.normConst τ t))⁻¹ : ℂ) •
      ∑ k : Fin (τ.activeOrder + 1),
        (Real.sqrt ((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val) : ℂ) • ket k
  have hvq_norm : ‖vq‖ = 1 := by
    have hsq : ‖vq‖ ^ 2 = 1 := by
      have hcoord : ∀ k : Fin (τ.activeOrder + 1),
          ‖vq.ofLp k‖ ^ 2 = ((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val) /
            H.normConst τ t := by
        intro k
        have heq : vq.ofLp k =
            ((Real.sqrt ((t ^ k.val / (k.val.factorial : ℝ)) * H.weightProd τ k.val) /
              Real.sqrt (H.normConst τ t) : ℝ) : ℂ) := by
          simp only [vq, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
            ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
          push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
          Real.sq_sqrt (mul_nonneg (div_nonneg (pow_nonneg ht _) (by positivity))
            (H.weightProd_nonneg τ _)),
          Real.sq_sqrt (le_of_lt hs_pos)]
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hcoord, ← Finset.sum_div]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (t ^ k / (k.factorial : ℝ)) * H.weightProd τ k)
        (τ.activeOrder + 1), ← H.normConst_eq_sum_range τ t le_rfl]
      exact div_self (ne_of_gt hs_pos)
    nlinarith [norm_nonneg vq]
  obtain ⟨Pq, hPq_unit, hPq_eq⟩ := exists_unitary_prepare 0 vq hvq_norm
  have hPc_ex : ∀ j : Fin τ.activeOrder,
      ∃ P : EuclideanSpace ℂ (Fin (τ.entry j)) →L[ℂ] EuclideanSpace ℂ (Fin (τ.entry j)),
        P ∈ unitary _ ∧
        P (ket ⟨0, τ.pos_of_lt_activeOrder j.isLt⟩) =
          ((Real.sqrt (H.partialWeight (τ.entry j)))⁻¹ : ℂ) •
            ∑ ℓ : Fin (τ.entry j),
              (Real.sqrt (H.coeff ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (τ.le_bound j)⟩) : ℂ) • ket ℓ := by
    intro j
    have hΛ_pos : 0 < H.partialWeight (τ.entry j) :=
      H.partialWeight_pos hL (τ.pos_of_lt_activeOrder j.isLt)
    let vc : EuclideanSpace ℂ (Fin (τ.entry j)) :=
      ((Real.sqrt (H.partialWeight (τ.entry j)))⁻¹ : ℂ) •
        ∑ ℓ : Fin (τ.entry j),
          (Real.sqrt (H.coeff ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (τ.le_bound j)⟩) : ℂ) • ket ℓ
    have hvc_norm : ‖vc‖ = 1 := by
      have hsq : ‖vc‖ ^ 2 = 1 := by
        have hcoord : ∀ ℓ : Fin (τ.entry j),
            ‖vc.ofLp ℓ‖ ^ 2 = H.coeff ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (τ.le_bound j)⟩ /
              H.partialWeight (τ.entry j) := by
          intro ℓ
          have heq : vc.ofLp ℓ =
              ((Real.sqrt (H.coeff ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (τ.le_bound j)⟩) /
                Real.sqrt (H.partialWeight (τ.entry j)) : ℝ) : ℂ) := by
            simp only [vc, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
              ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true]
            push_cast; ring
          rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
            Real.sq_sqrt (le_of_lt (H.coeff_pos _)), Real.sq_sqrt (le_of_lt hΛ_pos)]
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [hcoord, ← Finset.sum_div]
        have hnum : ∑ ℓ : Fin (τ.entry j),
            H.coeff ⟨ℓ.val, lt_of_lt_of_le ℓ.isLt (τ.le_bound j)⟩ =
            H.partialWeight (τ.entry j) := by
          rw [H.partialWeight_eq]
          symm
          rw [← Finset.sum_filter]
          exact Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.val, (Finset.mem_filter.mp hℓ).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun x _ ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt (τ.le_bound j)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hnum]
        exact div_self (ne_of_gt hΛ_pos)
      nlinarith [norm_nonneg vc]
    exact exists_unitary_prepare ⟨0, τ.pos_of_lt_activeOrder j.isLt⟩ vc hvc_norm
  choose Pc hPc_unit hPc_eq using hPc_ex
  exact ⟨Pq, Pc, hPq_unit, hPc_unit, hPq_eq, hPc_eq⟩

end LemmaPStar

end Papers.arxiv_2007_11624

end
