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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Definitions for Tailored LCU Truncated Taylor Series (`arXiv:2007.11624`)

This module defines the mathematical objects of Section 2 ("Truncated Taylor series") of
Richard Meister, Simon C. Benjamin, and Earl T. Campbell, *Tailoring Term Truncations for
Electronic Structure Calculations Using a Linear Combination of Unitaries* (`arXiv:2007.11624`,
`main.tex` lines 84–258):

- `LCUHamiltonian`: a self-adjoint Hamiltonian `H = ∑_{ℓ=0}^{L-1} α_ℓ h_ℓ` on a complex Hilbert
  space `ℋ`, expressed as a positive real linear combination of unitary operators `h_ℓ`
  (`eq:H`, `main.tex:88–91`).
- `Truncation`: a finitely supported truncation vector `L_vec` specifying `0 ≤ L_{k+1} ≤ L` terms
  retained at each Taylor order `k + 1`, together with its `ℓ¹` gate-cost proxy `C_{L_vec}`
  (`eq:c`, `main.tex:226–228`) and full-order specialization `fullTruncation L n` (`eq:U_n`).
- `LCUHamiltonian.timeEvolution`, `LCUHamiltonian.truncatedEvolution`, `LCUHamiltonian.normConst`,
  `LCUHamiltonian.errorBound`, `amplifiedOp`, and `LCUHamiltonian.stepError` (`eq:U_L`, `eq:s_L`,
  `eq:a_tilde`, `main.tex:92–172, 232–239`).
- Existence and uniqueness of the exact positive root `t_{L_vec} > 0` solving `s_{L_vec}(t) = 2`
  (`main.tex:157–161`).
-/

public section

namespace Papers.arxiv_2007_11624

open scoped BigOperators Nat

/-- A Hamiltonian `H = ∑_{ℓ=0}^{L-1} α_ℓ h_ℓ` on a complex Hilbert space `ℋ`, represented as a
positive real linear combination of unitary operators (`eq:H`, `main.tex:88–91`). -/
@[ext]
structure LCUHamiltonian (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (L : ℕ) where
  /-- Positive real weights `α_ℓ > 0` in the LCU decomposition of `H`. -/
  coeff : Fin L → ℝ
  /-- Positivity of every coefficient `α_ℓ`. -/
  coeff_pos : ∀ ℓ, 0 < coeff ℓ
  /-- Unitary operators `h_ℓ` acting on `ℋ`. -/
  term : Fin L → (ℋ →L[ℂ] ℋ)
  /-- Each constituent operator `h_ℓ` is unitary. -/
  term_mem_unitary : ∀ ℓ, term ℓ ∈ unitary (ℋ →L[ℂ] ℋ)
  /-- The combined Hamiltonian `H = ∑ ℓ, α_ℓ h_ℓ` is self-adjoint (Hermitian). -/
  hamiltonian_selfAdjoint : IsSelfAdjoint (∑ ℓ : Fin L, (coeff ℓ : ℂ) • term ℓ)

/-- A finitely supported truncation schedule `L_vec = (L_1, L_2, …)` for a Hamiltonian with `L`
terms (`main.tex:96–99`), indexed zero-based so `entry k` is the count `L_{k+1}` of terms included
at Taylor order `k + 1`. -/
@[ext]
structure Truncation (L : ℕ) where
  /-- Number of terms `L_{k+1}` included at Taylor order `k + 1`. -/
  entry : ℕ →₀ ℕ
  /-- At most `L` terms are included in any order. -/
  le_bound : ∀ k, entry k ≤ L

namespace Truncation

variable {L : ℕ}

/-- The empty truncation vector `0`, retaining only the zeroth-order identity term. -/
def zero (L : ℕ) : Truncation L where
  entry := 0
  le_bound _ := Nat.zero_le L

/-- The `ℓ¹` gate-cost proxy `C_{L_vec} = ∑_{k ≥ 1} L_k` (`eq:c`, `main.tex:226–228`). -/
def cost (τ : Truncation L) : ℕ :=
  τ.entry.sum fun _ m ↦ m

/-- The full-order truncation to order `n`: `L_k = L` for `1 ≤ k ≤ n` and `L_k = 0` for `k > n`
(`eq:U_n`, `main.tex:100–103`). -/
noncomputable def full (L n : ℕ) : Truncation L where
  entry := Finsupp.onFinset (Finset.range n) (fun k ↦ if k < n then L else 0) (by
    intro k hk
    by_contra h
    simp only [Finset.mem_range, not_lt] at h
    exact hk (ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim))
  le_bound k := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> omega

/-- The active order `κ` of a truncation: the first index `k` with `entry k = 0`, so every order
`j < activeOrder` is nonempty and every Taylor order `k > activeOrder` vanishes identically. -/
noncomputable def activeOrder (τ : Truncation L) : ℕ := by
  classical
  exact Nat.find (show ∃ k, τ.entry k = 0 from by
    refine ⟨τ.entry.support.sup id + 1, ?_⟩
    by_contra h
    have hmem : τ.entry.support.sup id + 1 ∈ τ.entry.support := Finsupp.mem_support_iff.mpr h
    have hle : τ.entry.support.sup id + 1 ≤ τ.entry.support.sup id :=
      Finset.le_sup (f := id) hmem
    omega)

/-- The entry of `Truncation.zero` is identically zero. -/
@[simp]
theorem zero_entry (k : ℕ) : (Truncation.zero L).entry k = 0 := by
  rfl

/-- Semantic formula for the `ℓ¹` gate-cost proxy `C_{L_vec}`. -/
theorem cost_eq (τ : Truncation L) : τ.cost = τ.entry.sum fun _ m ↦ m := by
  rfl

/-- The cost of the empty truncation is zero. -/
@[simp]
theorem cost_zero : (Truncation.zero L).cost = 0 := by
  simp [cost, zero]

/-- Entry evaluation for the full-order truncation `Truncation.full L n`. -/
@[simp]
theorem full_entry (L n k : ℕ) :
    (Truncation.full L n).entry k = if k < n then L else 0 := by
  simp [full]

/-- The cost of a full-order truncation to order `n` is `n * L` (`main.tex:229`). -/
@[simp]
theorem cost_full (L n : ℕ) : (Truncation.full L n).cost = n * L := by
  classical
  unfold cost
  rw [Finsupp.sum_of_support_subset _ (s := Finset.range n)]
  · trans ∑ _k ∈ Finset.range n, L
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [full_entry]
      simp [Finset.mem_range.mp hk]
    · simp [Finset.sum_const, smul_eq_mul]
  · intro k hk
    rw [Finsupp.mem_support_iff, full_entry] at hk
    by_contra h
    have hge : ¬ k < n := by simpa [Finset.mem_range] using h
    simp [hge] at hk
  · intro _ _; rfl

/-- At `activeOrder τ`, the entry is zero. -/
@[simp]
theorem entry_activeOrder (τ : Truncation L) : τ.entry τ.activeOrder = 0 := by
  classical
  exact Nat.find_spec (p := fun k ↦ τ.entry k = 0) _

/-- Every index strictly below `activeOrder τ` has a positive entry. -/
theorem pos_of_lt_activeOrder (τ : Truncation L) {k : ℕ} (hk : k < τ.activeOrder) :
    0 < τ.entry k := by
  classical
  exact Nat.pos_of_ne_zero (Nat.find_min (p := fun k ↦ τ.entry k = 0) _ hk)

/-- The active order of any truncation is bounded above by its `ℓ¹` cost `C_{L_vec}`. -/
theorem activeOrder_le_cost (τ : Truncation L) : τ.activeOrder ≤ τ.cost := by
  classical
  have hsub : Finset.range τ.activeOrder ⊆ τ.entry.support := by
    intro k hk
    exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (τ.pos_of_lt_activeOrder
      (Finset.mem_range.mp hk)))
  calc
    τ.activeOrder = ∑ _k ∈ Finset.range τ.activeOrder, 1 := by simp
    _ ≤ ∑ k ∈ Finset.range τ.activeOrder, τ.entry k :=
      Finset.sum_le_sum fun k hk ↦ τ.pos_of_lt_activeOrder (Finset.mem_range.mp hk)
    _ ≤ ∑ k ∈ τ.entry.support, τ.entry k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    _ = τ.cost := rfl

/-- For `L > 0`, the active order of `Truncation.full L n` is `n`. -/
theorem activeOrder_full {L : ℕ} (hL : 0 < L) (n : ℕ) :
    (Truncation.full L n).activeOrder = n := by
  classical
  apply le_antisymm
  · exact Nat.find_min' _ (by simp [full_entry])
  · by_contra hlt
    push Not at hlt
    have h0 := entry_activeOrder (Truncation.full L n)
    rw [full_entry] at h0
    simp [hlt] at h0
    omega

/-- Incrementing the `k`-th order count of a truncation `τ` by `1`, assuming `τ.entry k < L`. -/
noncomputable def inc (τ : Truncation L) (k : ℕ) (hk : τ.entry k < L) : Truncation L where
  entry := τ.entry + Finsupp.single k 1
  le_bound j := by
    classical
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using τ.le_bound j

/-- Entry formula after incrementing order `k`. -/
theorem inc_entry (τ : Truncation L) (k : ℕ) (hk : τ.entry k < L) (j : ℕ) :
    (τ.inc k hk).entry j = τ.entry j + if k = j then 1 else 0 := by
  classical
  simp [inc, Finsupp.add_apply, Finsupp.single_apply]

/-- Incrementing one order increases the `ℓ¹` cost by `1`. -/
@[simp]
theorem cost_inc (τ : Truncation L) (k : ℕ) (hk : τ.entry k < L) :
    (τ.inc k hk).cost = τ.cost + 1 := by
  classical
  unfold cost inc
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simp

end Truncation

namespace LCUHamiltonian

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

/-- The Hamiltonian operator `H = ∑_{ℓ=0}^{L-1} α_ℓ h_ℓ` (`eq:H`, `main.tex:88–90`). -/
def hamiltonian (H : LCUHamiltonian ℋ L) : ℋ →L[ℂ] ℋ :=
  ∑ ℓ : Fin L, (H.coeff ℓ : ℂ) • H.term ℓ

/-- The `1`-norm total weight `Λ = ∑_{ℓ=0}^{L-1} α_ℓ` (`main.tex:161, 1032`). -/
def totalWeight (H : LCUHamiltonian ℋ L) : ℝ :=
  ∑ ℓ : Fin L, H.coeff ℓ

/-- The asymptotic full-order time step `t_∞ = log(2) / Λ` (`main.tex:161, 236`). -/
noncomputable def timeStepInfty (H : LCUHamiltonian ℋ L) : ℝ :=
  Real.log 2 / H.totalWeight

/-- The exact time-evolution operator `U(t) = exp(-i H t)` (`main.tex:93`). -/
noncomputable def timeEvolution (H : LCUHamiltonian ℋ L) (t : ℝ) : ℋ →L[ℂ] ℋ :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H.hamiltonian)

/-- The partial weight sum `Λ(m) = ∑_{ℓ < m} α_ℓ` for the first `m` terms (`eq:s_L`). -/
def partialWeight (H : LCUHamiltonian ℋ L) (m : ℕ) : ℝ :=
  ∑ ℓ : Fin L, if (ℓ : ℕ) < m then H.coeff ℓ else 0

/-- The partial Hamiltonian sum `∑_{ℓ < m} α_ℓ h_ℓ` for the first `m` terms (`eq:U_L`). -/
def partialSumOp (H : LCUHamiltonian ℋ L) (m : ℕ) : ℋ →L[ℂ] ℋ :=
  ∑ ℓ : Fin L, if (ℓ : ℕ) < m then (H.coeff ℓ : ℂ) • H.term ℓ else 0

/-- The ordered product `∏_{j=0}^{k-1} (∑_{ℓ < L_{j+1}} α_ℓ h_ℓ)` at Taylor order `k`
(`eq:U_L`, `main.tex:97`). -/
def orderedPartialProd (H : LCUHamiltonian ℋ L) (τ : Truncation L) : ℕ → (ℋ →L[ℂ] ℋ)
  | 0 => 1
  | k + 1 => H.orderedPartialProd τ k ∘L H.partialSumOp (τ.entry k)

/-- The product of partial weights `∏_{j=0}^{k-1} Λ(L_{j+1})` at Taylor order `k`. -/
def weightProd (H : LCUHamiltonian ℋ L) (τ : Truncation L) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, H.partialWeight (τ.entry j)

/-- The normalization constant `s_{L_vec}(t) = ∑_{k=0}^κ (t^k / k!) ∏_{j=1}^k Λ_j`
(`eq:s_L`, `main.tex:155`). Since `τ.entry (τ.activeOrder) = 0`, all higher terms vanish. -/
noncomputable def normConst (H : LCUHamiltonian ℋ L) (τ : Truncation L) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (τ.activeOrder + 1), (t ^ k / (k ! : ℝ)) * H.weightProd τ k

/-- The generalized truncated Taylor series `U_{L_vec}(t)` (`eq:U_L`, `main.tex:97`). -/
noncomputable def truncatedEvolution (H : LCUHamiltonian ℋ L) (τ : Truncation L) (t : ℝ) :
    ℋ →L[ℂ] ℋ :=
  ∑ k ∈ Finset.range (τ.activeOrder + 1),
    (((-Complex.I * (t : ℂ)) ^ k) / (k ! : ℂ)) • H.orderedPartialProd τ k

/-- The full-order error bound `ε_n = 2 - ∑_{k=0}^n (log 2)^k / k!` (`main.tex:1095`). -/
noncomputable def fullErrorBound (n : ℕ) : ℝ :=
  2 - ∑ k ∈ Finset.range (n + 1), (Real.log 2) ^ k / (k ! : ℝ)

/-- The single-step error bound `ε_{L_vec} = 2 - s_{L_vec}(t_∞)` (`main.tex:238, 1088`). -/
noncomputable def errorBound (H : LCUHamiltonian ℋ L) (τ : Truncation L) : ℝ :=
  2 - H.normConst τ H.timeStepInfty

/-- The effective amplified operator `Ã = (3 / s) U - (4 / s^3) U U† U` on the system subspace
(`eq:a_tilde`, `main.tex:171`). -/
noncomputable def amplifiedOp (U : ℋ →L[ℂ] ℋ) (s : ℝ) : ℋ →L[ℂ] ℋ :=
  ((3 / s : ℝ) : ℂ) • U - ((4 / s ^ 3 : ℝ) : ℂ) • (U ∘L ContinuousLinearMap.adjoint U ∘L U)

/-- The single-step simulation error `δ_{L_vec}(t_∞) = ‖U(t_∞) - Ã_{L_vec}(t_∞)‖`
(`main.tex:234–238`). -/
noncomputable def stepError (H : LCUHamiltonian ℋ L) (τ : Truncation L) : ℝ :=
  ‖H.timeEvolution H.timeStepInfty -
    amplifiedOp (H.truncatedEvolution τ H.timeStepInfty) (H.normConst τ H.timeStepInfty)‖

/-- Semantic formula for `hamiltonian`. -/
theorem hamiltonian_eq (H : LCUHamiltonian ℋ L) :
    H.hamiltonian = ∑ ℓ : Fin L, (H.coeff ℓ : ℂ) • H.term ℓ := by
  rfl

/-- The Hamiltonian `H` is self-adjoint. -/
theorem isSelfAdjoint_hamiltonian (H : LCUHamiltonian ℋ L) : IsSelfAdjoint H.hamiltonian :=
  H.hamiltonian_selfAdjoint

/-- Semantic formula for `totalWeight`. -/
theorem totalWeight_eq (H : LCUHamiltonian ℋ L) :
    H.totalWeight = ∑ ℓ : Fin L, H.coeff ℓ := by
  rfl

/-- When `L > 0`, the total weight `Λ` is strictly positive. -/
theorem totalWeight_pos (H : LCUHamiltonian ℋ L) (hL : 0 < L) : 0 < H.totalWeight := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact Finset.sum_pos (fun ℓ _ ↦ H.coeff_pos ℓ) Finset.univ_nonempty

/-- The total weight `Λ` is always nonnegative. -/
theorem totalWeight_nonneg (H : LCUHamiltonian ℋ L) : 0 ≤ H.totalWeight :=
  Finset.sum_nonneg fun ℓ _ ↦ le_of_lt (H.coeff_pos ℓ)

/-- When `L > 0`, the time step `t_∞ = log 2 / Λ` is strictly positive. -/
theorem timeStepInfty_pos (H : LCUHamiltonian ℋ L) (hL : 0 < L) : 0 < H.timeStepInfty :=
  div_pos (Real.log_pos (by norm_num)) (H.totalWeight_pos hL)

/-- The product `t_∞ * Λ` equals `log 2` whenever `L > 0`. -/
theorem timeStepInfty_mul_totalWeight (H : LCUHamiltonian ℋ L) (hL : 0 < L) :
    H.timeStepInfty * H.totalWeight = Real.log 2 :=
  div_mul_cancel₀ _ (ne_of_gt (H.totalWeight_pos hL))

/-- Every unitary constituent `h_ℓ` has operator norm at most `1`. -/
theorem norm_term_le_one (H : LCUHamiltonian ℋ L) (ℓ : Fin L) : ‖H.term ℓ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ContinuousLinearMap.norm_map_of_mem_unitary (H.term_mem_unitary ℓ)]

/-- For any real time `t`, the exact time-evolution operator `U(t) = exp(-i H t)` is unitary. -/
theorem timeEvolution_mem_unitary (H : LCUHamiltonian ℋ L) (t : ℝ) :
    H.timeEvolution t ∈ unitary (ℋ →L[ℂ] ℋ) := by
  let _ : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, H.isSelfAdjoint_hamiltonian.star_eq]
  simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [neg_smul, neg_mul, neg_smul, neg_neg, mul_comm]

/-- The exact time-evolution operator has operator norm at most `1`. -/
theorem norm_timeEvolution_le_one (H : LCUHamiltonian ℋ L) (t : ℝ) :
    ‖H.timeEvolution t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ContinuousLinearMap.norm_map_of_mem_unitary (H.timeEvolution_mem_unitary t)]

/-- On a nontrivial Hilbert space, `‖U(t)‖ = 1`. -/
theorem norm_timeEvolution [Nontrivial ℋ] (H : LCUHamiltonian ℋ L) (t : ℝ) :
    ‖H.timeEvolution t‖ = 1 := by
  apply le_antisymm (H.norm_timeEvolution_le_one t)
  obtain ⟨x, hx⟩ := exists_ne (0 : ℋ)
  have h1 : ‖x‖ ≤ ‖H.timeEvolution t‖ * ‖x‖ := by
    calc ‖x‖ = ‖H.timeEvolution t x‖ :=
          (ContinuousLinearMap.norm_map_of_mem_unitary (H.timeEvolution_mem_unitary t) x).symm
      _ ≤ ‖H.timeEvolution t‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
  exact le_of_mul_le_mul_right (by simpa using h1) (norm_pos_iff.mpr hx)

/-- Partial weight at `m = 0` is zero. -/
@[simp]
theorem partialWeight_zero (H : LCUHamiltonian ℋ L) : H.partialWeight 0 = 0 := by
  simp [partialWeight]

/-- Partial weight at `m ≥ L` equals the total weight `Λ`. -/
theorem partialWeight_eq_totalWeight (H : LCUHamiltonian ℋ L) {m : ℕ} (hm : L ≤ m) :
    H.partialWeight m = H.totalWeight := by
  unfold partialWeight totalWeight
  refine Finset.sum_congr rfl fun ℓ _ ↦ by simp [lt_of_lt_of_le ℓ.isLt hm]

/-- Every partial weight is nonnegative. -/
theorem partialWeight_nonneg (H : LCUHamiltonian ℋ L) (m : ℕ) : 0 ≤ H.partialWeight m := by
  unfold partialWeight
  refine Finset.sum_nonneg fun ℓ _ ↦ ?_
  split_ifs
  · exact le_of_lt (H.coeff_pos ℓ)
  · exact le_rfl

/-- Every partial weight is bounded above by the total weight `Λ`. -/
theorem partialWeight_le_totalWeight (H : LCUHamiltonian ℋ L) (m : ℕ) :
    H.partialWeight m ≤ H.totalWeight := by
  unfold partialWeight totalWeight
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact le_of_lt (H.coeff_pos ℓ)

/-- Partial weight is monotone in the cutoff `m`. -/
@[gcongr]
theorem partialWeight_mono (H : LCUHamiltonian ℋ L) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    H.partialWeight m₁ ≤ H.partialWeight m₂ := by
  unfold partialWeight
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact le_of_lt (H.coeff_pos ℓ)
  · exact le_rfl

/-- Strictly positive partial weight whenever `0 < m` and `0 < L`. -/
theorem partialWeight_pos (H : LCUHamiltonian ℋ L) (hL : 0 < L) {m : ℕ} (hm : 0 < m) :
    0 < H.partialWeight m := by
  unfold partialWeight
  refine Finset.sum_pos' (fun ℓ _ ↦ ?_) ⟨⟨0, hL⟩, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact le_of_lt (H.coeff_pos ℓ)
    · exact le_rfl
  · simp [hm, H.coeff_pos]

/-- Strict inequality `Λ(m) < Λ` whenever `m < L`. -/
theorem partialWeight_lt_totalWeight (H : LCUHamiltonian ℋ L) {m : ℕ} (hm : m < L) :
    H.partialWeight m < H.totalWeight := by
  unfold partialWeight totalWeight
  refine Finset.sum_lt_sum (fun ℓ _ ↦ ?_) ⟨⟨m, hm⟩, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact le_of_lt (H.coeff_pos ℓ)
  · simp [H.coeff_pos]

/-- Stepping the partial weight from `m` to `m + 1` adds `α_m`. -/
theorem partialWeight_succ (H : LCUHamiltonian ℋ L) {m : ℕ} (hm : m < L) :
    H.partialWeight (m + 1) = H.partialWeight m + H.coeff ⟨m, hm⟩ := by
  unfold partialWeight
  have hsplit : ∀ ℓ : Fin L,
      (if (ℓ : ℕ) < m + 1 then H.coeff ℓ else 0) =
        (if (ℓ : ℕ) < m then H.coeff ℓ else 0) +
          (if ℓ = ⟨m, hm⟩ then H.coeff ℓ else 0) := by
    intro ℓ
    by_cases hlt : (ℓ : ℕ) < m
    · have hne : ℓ ≠ ⟨m, hm⟩ := fun h ↦ by simp [h] at hlt
      have hlt1 : (ℓ : ℕ) < m + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : ℓ = ⟨m, hm⟩
      · subst heq
        simp
      · have hne : (ℓ : ℕ) ≠ m := fun h ↦ heq (Fin.ext h)
        have hnot1 : ¬ (ℓ : ℕ) < m + 1 := by omega
        simp [hlt, heq, hnot1]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Partial sum operator at `m = 0` is zero. -/
@[simp]
theorem partialSumOp_zero (H : LCUHamiltonian ℋ L) : H.partialSumOp 0 = 0 := by
  simp [partialSumOp]

/-- Partial sum operator at `m ≥ L` equals the full Hamiltonian `H`. -/
theorem partialSumOp_eq_hamiltonian (H : LCUHamiltonian ℋ L) {m : ℕ} (hm : L ≤ m) :
    H.partialSumOp m = H.hamiltonian := by
  unfold partialSumOp hamiltonian
  refine Finset.sum_congr rfl fun ℓ _ ↦ by simp [lt_of_lt_of_le ℓ.isLt hm]

/-- Operator norm of a partial sum operator is bounded by the corresponding partial weight. -/
theorem norm_partialSumOp_le (H : LCUHamiltonian ℋ L) (m : ℕ) :
    ‖H.partialSumOp m‖ ≤ H.partialWeight m := by
  unfold partialSumOp partialWeight
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  split_ifs
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (H.coeff_pos ℓ))]
    exact mul_le_of_le_one_right (le_of_lt (H.coeff_pos ℓ)) (H.norm_term_le_one ℓ)
  · simp

/-- Operator norm of the full Hamiltonian is bounded by `Λ`. -/
theorem norm_hamiltonian_le_totalWeight (H : LCUHamiltonian ℋ L) :
    ‖H.hamiltonian‖ ≤ H.totalWeight := by
  rw [← H.partialSumOp_eq_hamiltonian le_rfl, ← H.partialWeight_eq_totalWeight le_rfl]
  exact H.norm_partialSumOp_le L

/-- Weight product at order `0` is `1`. -/
@[simp]
theorem weightProd_zero (H : LCUHamiltonian ℋ L) (τ : Truncation L) : H.weightProd τ 0 = 1 := by
  simp [weightProd]

/-- Weight product recurrence. -/
theorem weightProd_succ (H : LCUHamiltonian ℋ L) (τ : Truncation L) (k : ℕ) :
    H.weightProd τ (k + 1) = H.weightProd τ k * H.partialWeight (τ.entry k) := by
  simp [weightProd, Finset.prod_range_succ]

/-- Weight product is always nonnegative. -/
theorem weightProd_nonneg (H : LCUHamiltonian ℋ L) (τ : Truncation L) (k : ℕ) :
    0 ≤ H.weightProd τ k :=
  Finset.prod_nonneg fun j _ ↦ H.partialWeight_nonneg (τ.entry j)

/-- Weight product is bounded by `Λ^k`. -/
theorem weightProd_le_pow (H : LCUHamiltonian ℋ L) (τ : Truncation L) (k : ℕ) :
    H.weightProd τ k ≤ H.totalWeight ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [weightProd_succ, pow_succ]
    exact mul_le_mul ih (H.partialWeight_le_totalWeight _) (H.partialWeight_nonneg _)
      (pow_nonneg H.totalWeight_nonneg k)

/-- Weight product vanishes for any order strictly exceeding `τ.activeOrder`. -/
theorem weightProd_eq_zero_of_gt_activeOrder (H : LCUHamiltonian ℋ L) (τ : Truncation L)
    {k : ℕ} (hk : τ.activeOrder < k) : H.weightProd τ k = 0 := by
  unfold weightProd
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hk) ?_
  simp [Truncation.entry_activeOrder]

/-- Weight product for a full truncation to order `n` equals `Λ^k` for `k ≤ n` and `0` for
`k > n`. -/
theorem weightProd_full (H : LCUHamiltonian ℋ L) (n k : ℕ) :
    H.weightProd (Truncation.full L n) k = if k ≤ n then H.totalWeight ^ k else 0 := by
  split_ifs with hle
  · unfold weightProd
    trans ∏ _j ∈ Finset.range k, H.totalWeight
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Truncation.full_entry]
      simp [lt_of_lt_of_le (Finset.mem_range.mp hj) hle, H.partialWeight_eq_totalWeight le_rfl]
    · simp [Finset.prod_const]
  · unfold weightProd
    have hn : n ∈ Finset.range k := Finset.mem_range.mpr (not_le.mp hle)
    refine Finset.prod_eq_zero hn ?_
    simp [Truncation.full_entry]

/-- `normConst` can be summed up to any upper bound `N ≥ τ.activeOrder`. -/
theorem normConst_eq_sum_range (H : LCUHamiltonian ℋ L) (τ : Truncation L) (t : ℝ)
    {N : ℕ} (hN : τ.activeOrder ≤ N) :
    H.normConst τ t =
      ∑ k ∈ Finset.range (N + 1), (t ^ k / (k ! : ℝ)) * H.weightProd τ k := by
  unfold normConst
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hk ↦ ?_
  have hgt : τ.activeOrder < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [H.weightProd_eq_zero_of_gt_activeOrder τ hgt]

/-- `normConst` equals the infinite series `∑' k, (t^k / k!) ∏_{j<k} Λ_j` (`eq:s_L`). -/
theorem normConst_eq_tsum (H : LCUHamiltonian ℋ L) (τ : Truncation L) (t : ℝ) :
    H.normConst τ t = ∑' k : ℕ, (t ^ k / (k ! : ℝ)) * H.weightProd τ k := by
  unfold normConst
  rw [tsum_eq_sum]
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  have hgt : τ.activeOrder < k := by omega
  simp [H.weightProd_eq_zero_of_gt_activeOrder τ hgt]

/-- For full truncation to order `n`, `s_n(t) = ∑_{k=0}^n (t Λ)^k / k!` (`eq:s_n_t`). -/
theorem normConst_full (H : LCUHamiltonian ℋ L) (n : ℕ) (t : ℝ) :
    H.normConst (Truncation.full L n) t =
      ∑ k ∈ Finset.range (n + 1), (t * H.totalWeight) ^ k / (k ! : ℝ) := by
  by_cases hL : L = 0
  · subst hL
    have hact : (Truncation.full 0 n).activeOrder = 0 := by
      classical
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (by simp [Truncation.full_entry]))
    rw [H.normConst_eq_sum_range _ t (N := n) (by omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero => simp [weightProd]
    | succ k =>
      have hw : H.totalWeight = 0 := by simp [totalWeight]
      rw [H.weightProd_full, hw]
      split_ifs <;> simp
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL
    rw [normConst, Truncation.activeOrder_full hLpos]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [H.weightProd_full]
    simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), ite_true]
    ring

/-- At `t = 0`, `s_{L_vec}(0) = 1`. -/
@[simp]
theorem normConst_zero_time (H : LCUHamiltonian ℋ L) (τ : Truncation L) :
    H.normConst τ 0 = 1 := by
  unfold normConst
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- For `t ≥ 0`, `1 ≤ s_{L_vec}(t)`. -/
theorem one_le_normConst (H : LCUHamiltonian ℋ L) (τ : Truncation L) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ H.normConst τ t := by
  unfold normConst
  have h0 : (0 : ℕ) ∈ Finset.range (τ.activeOrder + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hle : (t ^ 0 / ((0 : ℕ)! : ℝ)) * H.weightProd τ 0 ≤
      ∑ k ∈ Finset.range (τ.activeOrder + 1), (t ^ k / (k ! : ℝ)) * H.weightProd τ k :=
    Finset.single_le_sum
      (f := fun k ↦ (t ^ k / (k ! : ℝ)) * H.weightProd τ k)
      (fun k _ ↦ mul_nonneg (div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _))
        (H.weightProd_nonneg τ k)) h0
  simpa using hle

/-- For `t ≥ 0`, `s_{L_vec}(t) ≤ exp(t Λ)`. -/
theorem normConst_le_exp (H : LCUHamiltonian ℋ L) (τ : Truncation L) {t : ℝ} (ht : 0 ≤ t) :
    H.normConst τ t ≤ Real.exp (t * H.totalWeight) := by
  unfold normConst
  have hterm : ∀ k ∈ Finset.range (τ.activeOrder + 1),
      (t ^ k / (k ! : ℝ)) * H.weightProd τ k ≤ (t * H.totalWeight) ^ k / (k ! : ℝ) := by
    intro k _
    rw [mul_pow, mul_div_right_comm]
    gcongr
    exact H.weightProd_le_pow τ k
  exact le_trans (Finset.sum_le_sum hterm)
    (Real.sum_le_exp_of_nonneg (mul_nonneg ht H.totalWeight_nonneg) _)

/-- At `t_∞ = log 2 / Λ`, `s_{L_vec}(t_∞) ≤ 2` whenever `L > 0`. -/
theorem normConst_timeStepInfty_le_two (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (τ : Truncation L) : H.normConst τ H.timeStepInfty ≤ 2 := by
  calc
    H.normConst τ H.timeStepInfty
        ≤ Real.exp (H.timeStepInfty * H.totalWeight) :=
      H.normConst_le_exp τ (le_of_lt (H.timeStepInfty_pos hL))
    _ = Real.exp (Real.log 2) := by rw [H.timeStepInfty_mul_totalWeight hL]
    _ = 2 := Real.exp_log (by norm_num)

/-- At `t_∞`, `1 ≤ s_{L_vec}(t_∞)` whenever `L > 0`. -/
theorem one_le_normConst_timeStepInfty (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (τ : Truncation L) : 1 ≤ H.normConst τ H.timeStepInfty :=
  H.one_le_normConst τ (le_of_lt (H.timeStepInfty_pos hL))

/-- The error bound `ε_{L_vec} = 2 - s_{L_vec}(t_∞)` is nonnegative when `L > 0`. -/
theorem errorBound_nonneg (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L) :
    0 ≤ H.errorBound τ :=
  sub_nonneg.mpr (H.normConst_timeStepInfty_le_two hL τ)

/-- The error bound `ε_{L_vec}` is at most `1` when `L > 0`. -/
theorem errorBound_le_one (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L) :
    H.errorBound τ ≤ 1 := by
  unfold errorBound
  linarith [H.one_le_normConst_timeStepInfty hL τ]

/-- For a full-order truncation `Truncation.full L n`, `ε_{L_vec}` equals `fullErrorBound n`. -/
theorem errorBound_full (H : LCUHamiltonian ℋ L) (hL : 0 < L) (n : ℕ) :
    H.errorBound (Truncation.full L n) = fullErrorBound n := by
  unfold errorBound fullErrorBound
  rw [H.normConst_full, H.timeStepInfty_mul_totalWeight hL]

/-- `orderedPartialProd` vanishes for any order strictly exceeding `τ.activeOrder`. -/
theorem orderedPartialProd_eq_zero_of_gt_activeOrder (H : LCUHamiltonian ℋ L) (τ : Truncation L)
    {k : ℕ} (hk : τ.activeOrder < k) : H.orderedPartialProd τ k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hlt : τ.activeOrder < k
    · simp [orderedPartialProd, ih hlt]
    · have heq : k = τ.activeOrder := by omega
      subst heq
      simp [orderedPartialProd, Truncation.entry_activeOrder]

/-- Operator norm of `orderedPartialProd H τ k` is bounded by `weightProd H τ k`. -/
theorem norm_orderedPartialProd_le (H : LCUHamiltonian ℋ L) (τ : Truncation L) (k : ℕ) :
    ‖H.orderedPartialProd τ k‖ ≤ H.weightProd τ k := by
  induction k with
  | zero =>
    simp only [orderedPartialProd, weightProd_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [orderedPartialProd, weightProd_succ]
    exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
      (mul_le_mul ih (H.norm_partialSumOp_le _) (norm_nonneg _) (H.weightProd_nonneg τ k))

/-- `truncatedEvolution` can be summed up to any upper bound `N ≥ τ.activeOrder`. -/
theorem truncatedEvolution_eq_sum_range (H : LCUHamiltonian ℋ L) (τ : Truncation L) (t : ℝ)
    {N : ℕ} (hN : τ.activeOrder ≤ N) :
    H.truncatedEvolution τ t =
      ∑ k ∈ Finset.range (N + 1),
        (((-Complex.I * (t : ℂ)) ^ k) / (k ! : ℂ)) • H.orderedPartialProd τ k := by
  unfold truncatedEvolution
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hk ↦ ?_
  have hgt : τ.activeOrder < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [H.orderedPartialProd_eq_zero_of_gt_activeOrder τ hgt]

/-- For a full-order truncation to order `n`, `orderedPartialProd` equals `H^k` for `k ≤ n`. -/
theorem orderedPartialProd_full_of_le (H : LCUHamiltonian ℋ L) {n k : ℕ} (hk : k ≤ n) :
    H.orderedPartialProd (Truncation.full L n) k = H.hamiltonian ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orderedPartialProd, ih (Nat.le_of_succ_le hk), Truncation.full_entry]
    simp only [Nat.lt_of_succ_le hk, ite_true, H.partialSumOp_eq_hamiltonian le_rfl]
    rw [pow_succ]
    rfl

/-- For a full-order truncation to order `n`, `U_n(t) = ∑_{k=0}^n ((-i t)^k / k!) H^k`
(`eq:U_n`). -/
theorem truncatedEvolution_full (H : LCUHamiltonian ℋ L) (hL : 0 < L) (n : ℕ) (t : ℝ) :
    H.truncatedEvolution (Truncation.full L n) t =
      ∑ k ∈ Finset.range (n + 1),
        (((-Complex.I * (t : ℂ)) ^ k) / (k ! : ℂ)) • H.hamiltonian ^ k := by
  rw [truncatedEvolution, Truncation.activeOrder_full hL]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [H.orderedPartialProd_full_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- For `t ≥ 0`, the operator norm of `U_{L_vec}(t)` is bounded by `s_{L_vec}(t)`. -/
theorem norm_truncatedEvolution_le_normConst (H : LCUHamiltonian ℋ L) (τ : Truncation L)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖H.truncatedEvolution τ t‖ ≤ H.normConst τ t := by
  unfold truncatedEvolution normConst
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (H.norm_orderedPartialProd_le τ k)
    (div_nonneg (pow_nonneg ht k) (by positivity))

/-- `s_{L_vec}` is continuous in the simulation time `t`. -/
@[fun_prop]
theorem continuous_normConst (H : LCUHamiltonian ℋ L) (τ : Truncation L) :
    Continuous (H.normConst τ) := by
  unfold normConst
  fun_prop

/-- If `τ.entry 0 > 0` (at least one first-order term is included) and `L > 0`, then `s_{L_vec}`
is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_normConst (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L)
    (h0 : 0 < τ.entry 0) : StrictMonoOn (H.normConst τ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1mem : (1 : ℕ) ∈ Finset.range (τ.activeOrder + 1) := by
    rw [Finset.mem_range]
    have hact : 0 < τ.activeOrder := by
      by_contra h
      have hz : τ.activeOrder = 0 := by omega
      have := Truncation.entry_activeOrder τ
      rw [hz] at this
      omega
    omega
  unfold normConst
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨1, h1mem, ?_⟩
  · cases k with
    | zero => simp
    | succ k =>
      have hwp := H.weightProd_nonneg τ (k + 1)
      have hle := le_of_lt hlt
      gcongr
  · simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, weightProd, Finset.range_one,
      Finset.prod_singleton]
    exact mul_lt_mul_of_pos_right hlt (H.partialWeight_pos hL h0)

/-- Existence and uniqueness of the positive time step `t_{L_vec} > 0` solving `s_{L_vec}(t) = 2`
(`main.tex:157–161`) whenever `L > 0` and at least one first-order term is retained (`L_1 ≥ 1`). -/
theorem existsUnique_timeStep (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L)
    (h0 : 0 < τ.entry 0) :
    ∃! t : ℝ, 0 < t ∧ H.normConst τ t = 2 := by
  have hΛ₁ : 0 < H.partialWeight (τ.entry 0) := H.partialWeight_pos hL h0
  have hact : 0 < τ.activeOrder := by
    by_contra h
    have hz : τ.activeOrder = 0 := by omega
    have := Truncation.entry_activeOrder τ
    rw [hz] at this
    omega
  set b : ℝ := 1 / H.partialWeight (τ.entry 0) with hb_def
  have hb_pos : 0 < b := div_pos one_pos hΛ₁
  have h_ge_two : 2 ≤ H.normConst τ b := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (τ.activeOrder + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_range]
      omega
    have hsum_le : ∑ k ∈ ({0, 1} : Finset ℕ), (b ^ k / (k ! : ℝ)) * H.weightProd τ k ≤
        H.normConst τ b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        mul_nonneg (div_nonneg (pow_nonneg (le_of_lt hb_pos) k) (by positivity))
          (H.weightProd_nonneg τ k)
    have hpair : ∑ k ∈ ({0, 1} : Finset ℕ), (b ^ k / (k ! : ℝ)) * H.weightProd τ k = 2 := by
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, weightProd, Finset.range_one, Finset.prod_singleton, hb_def]
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      field_simp [ne_of_gt hΛ₁]
      norm_num
    linarith
  have hmem : (2 : ℝ) ∈ Set.Icc (H.normConst τ 0) (H.normConst τ b) := by
    rw [H.normConst_zero_time]
    exact ⟨by norm_num, h_ge_two⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (le_of_lt hb_pos)
    (H.continuous_normConst τ).continuousOn hmem
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht_mem.1 with hzero | hpos
    · rw [← hzero, H.normConst_zero_time] at ht_eq
      norm_num at ht_eq
    · exact hpos
  refine ⟨t, ⟨ht_pos, ht_eq⟩, fun t' ⟨ht'_pos, ht'_eq⟩ ↦ ?_⟩
  exact (H.strictMonoOn_normConst hL τ h0).injOn (le_of_lt ht'_pos) (le_of_lt ht_pos)
    (ht'_eq.trans ht_eq.symm)

/-- Semantic formula for `timeStepInfty`. -/
theorem timeStepInfty_eq (H : LCUHamiltonian ℋ L) :
    H.timeStepInfty = Real.log 2 / H.totalWeight := by
  rfl

/-- Semantic formula for `timeEvolution`. -/
theorem timeEvolution_eq_exp (H : LCUHamiltonian ℋ L) (t : ℝ) :
    H.timeEvolution t = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H.hamiltonian) := by
  rfl

/-- Semantic formula for `partialWeight`. -/
theorem partialWeight_eq (H : LCUHamiltonian ℋ L) (m : ℕ) :
    H.partialWeight m = ∑ ℓ : Fin L, if (ℓ : ℕ) < m then H.coeff ℓ else 0 := by
  rfl

/-- Semantic formula for `partialSumOp`. -/
theorem partialSumOp_eq (H : LCUHamiltonian ℋ L) (m : ℕ) :
    H.partialSumOp m = ∑ ℓ : Fin L, if (ℓ : ℕ) < m then (H.coeff ℓ : ℂ) • H.term ℓ else 0 := by
  rfl

/-- Base case of `orderedPartialProd` at order `0`. -/
@[simp]
theorem orderedPartialProd_zero (H : LCUHamiltonian ℋ L) (τ : Truncation L) :
    H.orderedPartialProd τ 0 = 1 := by
  rfl

/-- Recursive step of `orderedPartialProd`. -/
theorem orderedPartialProd_succ (H : LCUHamiltonian ℋ L) (τ : Truncation L) (k : ℕ) :
    H.orderedPartialProd τ (k + 1) = H.orderedPartialProd τ k ∘L H.partialSumOp (τ.entry k) := by
  rfl

/-- Semantic formula for `weightProd`. -/
theorem weightProd_eq (H : LCUHamiltonian ℋ L) (τ : Truncation L) (k : ℕ) :
    H.weightProd τ k = ∏ j ∈ Finset.range k, H.partialWeight (τ.entry j) := by
  rfl

/-- Semantic formula for `fullErrorBound`. -/
theorem fullErrorBound_eq (n : ℕ) :
    fullErrorBound n = 2 - ∑ k ∈ Finset.range (n + 1), (Real.log 2) ^ k / (k ! : ℝ) := by
  rfl

/-- Semantic formula for `errorBound`. -/
theorem errorBound_eq (H : LCUHamiltonian ℋ L) (τ : Truncation L) :
    H.errorBound τ = 2 - H.normConst τ H.timeStepInfty := by
  rfl

/-- Semantic formula for `amplifiedOp`. -/
theorem amplifiedOp_eq (U : ℋ →L[ℂ] ℋ) (s : ℝ) :
    amplifiedOp U s =
      ((3 / s : ℝ) : ℂ) • U -
        ((4 / s ^ 3 : ℝ) : ℂ) • (U ∘L ContinuousLinearMap.adjoint U ∘L U) := by
  rfl

/-- Semantic formula for `stepError`. -/
theorem stepError_eq (H : LCUHamiltonian ℋ L) (τ : Truncation L) :
    H.stepError τ =
      ‖H.timeEvolution H.timeStepInfty -
        amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
          (H.normConst τ H.timeStepInfty)‖ := by
  rfl

/-- The exact root `t_{L_vec} > 0` of `s_{L_vec}(t) = 2` is at least `t_∞ = log 2 / Λ`
(`main.tex:161`). -/
theorem timeStepInfty_le_of_normConst_eq_two (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (τ : Truncation L) (h0 : 0 < τ.entry 0) {t : ℝ} (ht : 0 < t) (hs : H.normConst τ t = 2) :
    H.timeStepInfty ≤ t := by
  by_contra hlt
  push Not at hlt
  have hstrict := H.strictMonoOn_normConst hL τ h0 (le_of_lt ht)
    (le_of_lt (H.timeStepInfty_pos hL)) hlt
  have hle := H.normConst_timeStepInfty_le_two hL τ
  linarith

end LCUHamiltonian

end Papers.arxiv_2007_11624

end
