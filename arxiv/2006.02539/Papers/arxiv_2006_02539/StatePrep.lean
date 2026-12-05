module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2006_02539.OffDiagonalExpansion

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# LCU Ancilla Encoding and Two-Step State-Preparation Unitary `B`

This module formalizes Section 3.3.1 (Eqs. (17)–(18), lines 204–229) of Kalev & Hen
(`arXiv:2006.02539`):

* Ancilla index encoding `AncIdx Q M = (Fin Q → Fin (M + 1)) × Bool` and padded sequence encoding
  `encodeSeq` representing `|i_1⟩ ⋯ |i_q⟩ |0⟩^{⊗(Q - q)}`.
* Normalization constant `s = ∑_{q=0}^Q (Γ Δt)^q / q!` (`lcuNormFactor`, Eq. (18)) and target
  ancilla superposition `|ψ₀⟩` (`lcuPrepState`, Eq. (17)).
* Explicit two-step unitary construction of `B` (`statePrepB`): Step 1 prepares the unary
  superposition via `Q` controlled rotations (`unaryPrepPrefix`), Step 2 maps
  `|1⟩ ↦ (1 / √Γ) ∑_{i=1}^M √Γ_i |i⟩` on each register via an explicit Householder unitary
  (`registerPrepAll`), and a Hadamard gate prepares `|+⟩` on the final qubit.

## Main definitions

* `Papers.arxiv_2006_02539.AncIdx`, `encodeSeq`, `seqOrder`, `IsValidSeq`, `decodeSeq`
* `Papers.arxiv_2006_02539.lcuNormFactor`, `lcuPrepState`, `unaryBasis`, `statePrepB`

## Main results

* `lcuNormFactor_eq_sum_gammaProd`, `lcuPrepState_eq_sum`
* `statePrepB_mem_unitaryGroup`, `statePrepB_mulVec_zero`
-/

public section

namespace Papers.arxiv_2006_02539

open Matrix Finset BigOperators PMRHamiltonian
open scoped Kronecker

/-! ### Ancilla register encoding and two-step state-preparation unitary `B` (Section 3.3.1) -/

/-- LCU ancilla index type `(Fin Q → Fin (M + 1)) × Bool` representing the `Q` registers of
dimension `M + 1` together with the single phase-splitting qubit `|k⟩` (Section 3.3.1, Eq. (17)). -/
abbrev AncIdx (Q M : ℕ) := (Fin Q → Fin (M + 1)) × Bool

/-- Encode a permutation index sequence `seq : Fin q → Fin M` (`q ≤ Q`) as the padded ancilla
register basis state `|i_1⟩ ⋯ |i_q⟩ |0⟩^{⊗(Q - q)}` (Section 3.3.1, line 209). -/
def encodeSeq {Q M q : ℕ} (_hq : q ≤ Q) (seq : Fin q → Fin M) : Fin Q → Fin (M + 1) :=
  fun j ↦ if hj : j.1 < q then (seq ⟨j.1, hj⟩).succ else 0

/-- Entry `j < q` of `encodeSeq hq seq` equals `(seq j).succ`. -/
theorem encodeSeq_apply_lt {Q M q : ℕ} (hq : q ≤ Q) (seq : Fin q → Fin M)
    (j : Fin Q) (hj : j.1 < q) :
    encodeSeq hq seq j = (seq ⟨j.1, hj⟩).succ := by
  simp [encodeSeq, hj]

/-- Entry `j ≥ q` of `encodeSeq hq seq` equals `0`. -/
theorem encodeSeq_apply_ge {Q M q : ℕ} (hq : q ≤ Q) (seq : Fin q → Fin M)
    (j : Fin Q) (hj : ¬ j.1 < q) :
    encodeSeq hq seq j = 0 := by
  simp [encodeSeq, hj]

/-- Order `q` (number of nonzero leading entries) of an ancilla tuple `x : Fin Q → Fin (M + 1)`. -/
def seqOrder {Q M : ℕ} (x : Fin Q → Fin (M + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin Q ↦ x j ≠ 0).card

/-- `seqOrder x` is always `≤ Q`. -/
theorem seqOrder_le {Q M : ℕ} (x : Fin Q → Fin (M + 1)) : seqOrder x ≤ Q := by
  simpa [seqOrder] using Finset.card_filter_le (Finset.univ : Finset (Fin Q)) (fun j ↦ x j ≠ 0)

/-- Predicate asserting that `x` is a valid padded sequence `|i_1⟩ ⋯ |i_q⟩ |0⟩^{⊗(Q - q)}`. -/
def IsValidSeq {Q M : ℕ} (x : Fin Q → Fin (M + 1)) : Prop :=
  ∀ j : Fin Q, x j ≠ 0 ↔ j.1 < seqOrder x

/-- Equivalence characterizing `IsValidSeq`. -/
theorem isValidSeq_iff {Q M : ℕ} (x : Fin Q → Fin (M + 1)) :
    IsValidSeq x ↔ ∀ j : Fin Q, x j ≠ 0 ↔ j.1 < seqOrder x := by
  rfl

instance {Q M : ℕ} (x : Fin Q → Fin (M + 1)) : Decidable (IsValidSeq x) :=
  decidable_of_iff (∀ j : Fin Q, x j ≠ 0 ↔ j.1 < seqOrder x) (isValidSeq_iff x).symm

/-- `seqOrder (encodeSeq hq seq) = q`. -/
@[simp]
theorem seqOrder_encodeSeq {Q M q : ℕ} (hq : q ≤ Q) (seq : Fin q → Fin M) :
    seqOrder (encodeSeq hq seq) = q := by
  unfold seqOrder encodeSeq
  have hfilt : (Finset.univ.filter fun j : Fin Q ↦
      (if hj : j.1 < q then (seq ⟨j.1, hj⟩).succ else (0 : Fin (M + 1))) ≠ 0) =
      Finset.univ.filter fun j : Fin Q ↦ j.1 < q := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j.1 < q
    · simp [hj]
    · simp [hj]
  rw [hfilt]
  trans (Finset.univ : Finset (Fin q)).card
  · refine Finset.card_bij (fun (j : Fin Q) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin q))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ heq; exact Fin.ext (congrArg (Fin.val (n := q)) heq)
    · intro k _
      exact ⟨⟨k.1, lt_of_lt_of_le k.2 hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
  · simp

/-- Every encoded sequence satisfies `IsValidSeq`. -/
theorem isValidSeq_encodeSeq {Q M q : ℕ} (hq : q ≤ Q) (seq : Fin q → Fin M) :
    IsValidSeq (encodeSeq hq seq) := by
  intro j
  rw [seqOrder_encodeSeq]
  unfold encodeSeq
  by_cases hj : j.1 < q
  · simp [hj]
  · simp [hj]

/-- Decode the length-`seqOrder x` index tuple from any `x : Fin Q → Fin (M + 1)` satisfying
`IsValidSeq x`. -/
def decodeSeq {Q M : ℕ} (x : Fin Q → Fin (M + 1)) (hx : IsValidSeq x) :
    Fin (seqOrder x) → Fin M :=
  fun j ↦ (x ⟨j.1, lt_of_lt_of_le j.2 (seqOrder_le x)⟩).pred ((hx _).mpr j.2)

/-- Encoding followed by decoding recovers the original sequence. -/
theorem encodeSeq_decodeSeq {Q M : ℕ} {x : Fin Q → Fin (M + 1)} (hx : IsValidSeq x) :
    encodeSeq (seqOrder_le x) (decodeSeq x hx) = x := by
  funext j
  unfold encodeSeq decodeSeq
  by_cases hj : j.1 < seqOrder x
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    have h0 : ¬ (x j ≠ 0) := mt (hx j).mp hj
    exact (not_not.mp h0).symm

/-- `encodeSeq` is jointly injective in `(q, seq)`. -/
theorem encodeSeq_injective {Q M q₁ q₂ : ℕ} (hq₁ : q₁ ≤ Q) (hq₂ : q₂ ≤ Q)
    (seq₁ : Fin q₁ → Fin M) (seq₂ : Fin q₂ → Fin M)
    (h : encodeSeq hq₁ seq₁ = encodeSeq hq₂ seq₂) :
    q₁ = q₂ ∧ ∀ (j : Fin q₁), seq₁ j = seq₂ ⟨j.1, by
      have hq := (seqOrder_encodeSeq hq₁ seq₁).symm.trans
        ((congrArg seqOrder h).trans (seqOrder_encodeSeq hq₂ seq₂))
      omega⟩ := by
  have hq : q₁ = q₂ := (seqOrder_encodeSeq hq₁ seq₁).symm.trans
    ((congrArg seqOrder h).trans (seqOrder_encodeSeq hq₂ seq₂))
  refine ⟨hq, fun j ↦ ?_⟩
  have heval := congrFun h ⟨j.1, lt_of_lt_of_le j.2 hq₁⟩
  have hj2 : j.1 < q₂ := by omega
  simp only [encodeSeq, j.2, hj2, ↓reduceDIte] at heval
  exact Fin.succ_injective _ heval

/-- LCU normalization factor `s = ∑_{q=0}^Q (Γ Δt)^q / q!` (Section 3.3.1, Eq. (18)). -/
noncomputable def lcuNormFactor {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (Q + 1), (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)

/-- Sum formula for `lcuNormFactor`. -/
theorem lcuNormFactor_eq_sum {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    lcuNormFactor Γ Q Δt = ∑ q ∈ Finset.range (Q + 1), (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ) :=
  by rfl

/-- Exact identity `s = ∑_{q=0}^Q (Δt^q / q!) ∑_{seq} Γ_{seq}` (Eq. (18)). -/
theorem lcuNormFactor_eq_sum_gammaProd {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    lcuNormFactor Γ Q Δt =
      ∑ q ∈ Finset.range (Q + 1),
        (Δt ^ q / (q.factorial : ℝ)) * ∑ seq : Fin q → Fin M, gammaProd Γ seq := by
  unfold lcuNormFactor
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [sum_gammaProd, mul_pow]
  ring

/-- `1 ≤ lcuNormFactor Γ Q Δt` whenever `Γ_i ≥ 0` and `Δt ≥ 0`. -/
theorem one_le_lcuNormFactor {M : ℕ} {Γ : Fin M → ℝ} (hΓ : ∀ i, 0 ≤ Γ i)
    (Q : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    1 ≤ lcuNormFactor Γ Q Δt := by
  unfold lcuNormFactor
  have h0 : 0 ∈ Finset.range (Q + 1) := Finset.mem_range.mpr (Nat.succ_pos Q)
  have hnn : ∀ q ∈ Finset.range (Q + 1), 0 ≤ (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ) := by
    intro q _
    have hgs : 0 ≤ gammaSum Γ := by
      rw [gammaSum_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ hΓ i
    positivity
  simpa using Finset.single_le_sum hnn h0

/-- Target LCU ancilla state `|ψ₀⟩` (Section 3.3.1, Eq. (17)):
amplitude `(Γ_{seq} Δt^q / (2 s q!))^{1/2}` on `(encodeSeq hq seq, k)` and `0` on invalid states. -/
noncomputable def lcuPrepState {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    EuclideanSpace ℂ (AncIdx Q M) :=
  WithLp.toLp 2 fun p : AncIdx Q M ↦
    if hx : IsValidSeq p.1 then
      (((Real.sqrt (gammaProd Γ (decodeSeq p.1 hx) * Δt ^ seqOrder p.1 /
          ((seqOrder p.1).factorial : ℝ))) /
        Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ)
    else 0

/-- Evaluation of `lcuPrepState` on an encoded sequence `(encodeSeq hq seq, k)` (Eq. (17)). -/
theorem lcuPrepState_apply_encodeSeq {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ)
    {q : ℕ} (hq : q ≤ Q) (seq : Fin q → Fin M) (k : Bool) :
    (lcuPrepState Γ Q Δt).ofLp (encodeSeq hq seq, k) =
      (((Real.sqrt (gammaProd Γ seq * Δt ^ q / (q.factorial : ℝ))) /
        Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ) := by
  unfold lcuPrepState
  have hval := isValidSeq_encodeSeq hq seq
  simp only [hval, ↓reduceDIte]
  have hord : seqOrder (encodeSeq hq seq) = q := seqOrder_encodeSeq hq seq
  have hgp : gammaProd Γ (decodeSeq (encodeSeq hq seq) hval) = gammaProd Γ seq := by
    have hrec := encodeSeq_decodeSeq hval
    have ⟨_, hseq⟩ := encodeSeq_injective (seqOrder_le _) hq _ _ hrec
    rw [gammaProd_eq_prod, gammaProd_eq_prod]
    refine Finset.prod_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin q)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := q)) heq)
    · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro j _; exact congrArg Γ (hseq j)
  rw [hgp, hord]

/-- `lcuPrepState` vanishes on every invalid ancilla basis state. -/
theorem lcuPrepState_apply_of_not_isValidSeq {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ)
    {x : Fin Q → Fin (M + 1)} (hx : ¬ IsValidSeq x) (k : Bool) :
    (lcuPrepState Γ Q Δt).ofLp (x, k) = 0 := by
  unfold lcuPrepState
  simp [hx]

/-- Exact sum decomposition of `lcuPrepState` over `(k, q, seq)` (Eq. (17)). -/
theorem lcuPrepState_eq_sum {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    lcuPrepState Γ Q Δt =
      ∑ k : Bool, ∑ q : Fin (Q + 1), ∑ seq : Fin q.1 → Fin M,
        (((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ))) /
          Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ) •
          Cslib.Quantum.ket (encodeSeq (Nat.le_of_lt_succ q.2) seq, k) := by
  ext ⟨x, b⟩
  have hrhs :
      (∑ k : Bool, ∑ q : Fin (Q + 1), ∑ seq : Fin q.1 → Fin M,
        (((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ))) /
          Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ) •
          Cslib.Quantum.ket (encodeSeq (Nat.le_of_lt_succ q.2) seq, k)).ofLp (x, b) =
      ∑ k : Bool, ∑ q : Fin (Q + 1), ∑ seq : Fin q.1 → Fin M,
        if (x, b) = (encodeSeq (Nat.le_of_lt_succ q.2) seq, k) then
          (((Real.sqrt (gammaProd Γ seq * Δt ^ q.1 / (q.1.factorial : ℝ))) /
            Real.sqrt (2 * lcuNormFactor Γ Q Δt) : ℝ) : ℂ)
        else 0 := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero]
  rw [hrhs]
  by_cases hx : IsValidSeq x
  · let q₀ : Fin (Q + 1) := ⟨seqOrder x, Nat.lt_succ_of_le (seqOrder_le x)⟩
    let seq₀ : Fin q₀.1 → Fin M := decodeSeq x hx
    have hrec : encodeSeq (Nat.le_of_lt_succ q₀.2) seq₀ = x := encodeSeq_decodeSeq hx
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single q₀]
      · rw [Finset.sum_eq_single seq₀]
        · simp only [hrec, ↓reduceIte]
          simpa [hrec, q₀, seq₀] using lcuPrepState_apply_encodeSeq Γ Q Δt (seqOrder_le x) seq₀ b
        · intro seq _ hseq
          refine ite_eq_right fun heq ↦ hseq ?_
          have h1 : x = encodeSeq (Nat.le_of_lt_succ q₀.2) seq := (Prod.mk.inj heq).1
          have ⟨_, hs⟩ := encodeSeq_injective (Nat.le_of_lt_succ q₀.2) (Nat.le_of_lt_succ q₀.2)
            seq seq₀ (h1.symm.trans hrec.symm)
          exact funext hs
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro q _ hq
        refine Finset.sum_eq_zero fun seq _ ↦ ite_eq_right fun heq ↦ hq ?_
        have h1 : x = encodeSeq (Nat.le_of_lt_succ q.2) seq := (Prod.mk.inj heq).1
        have hord := congrArg seqOrder h1
        rw [seqOrder_encodeSeq] at hord
        exact Fin.ext hord.symm
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro k _ hk
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun seq _ ↦
        ite_eq_right fun heq ↦ hk (Prod.mk.inj heq).2.symm
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · have hzero : (lcuPrepState Γ Q Δt).ofLp (x, b) = 0 := by simp [lcuPrepState, hx]
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun q _ ↦
      Finset.sum_eq_zero fun seq _ ↦ ite_eq_right fun heq ↦ hx ?_
    rw [(Prod.mk.inj heq).1]
    exact isValidSeq_encodeSeq _ seq

/-! ### Explicit two-step unitary construction of `B` (Section 3.3.1, lines 215–228) -/

/-- Real `2 × 2` Givens rotation on coordinates `0` and `1` of `Fin (M + 1)` (leaving `a ≥ 2`
fixed), used in Step 1 of `statePrepB` (lines 216–226). -/
private noncomputable def rot01 {M : ℕ} (hM : 0 < M) (c s : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let idx1 : Fin (M + 1) := ⟨1, by omega⟩
  fun a b ↦
    if a = 0 ∧ b = 0 then (c : ℂ)
    else if a = idx1 ∧ b = 0 then (s : ℂ)
    else if a = 0 ∧ b = idx1 then (-s : ℂ)
    else if a = idx1 ∧ b = idx1 then (c : ℂ)
    else if a = b then 1
    else 0

private theorem fin_one_ne_zero {M : ℕ} (hM : 0 < M) : (⟨1, by omega⟩ : Fin (M + 1)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

private theorem rot01_mem_unitaryGroup {M : ℕ} (hM : 0 < M) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot01 hM c s ∈ Matrix.unitaryGroup (Fin (M + 1)) ℂ := by
  let idx1 : Fin (M + 1) := ⟨1, by omega⟩
  have h10 : idx1 ≠ 0 := fin_one_ne_zero hM
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.star_apply]
  have hsum : ∑ k : Fin (M + 1), star (rot01 hM c s k a) * rot01 hM c s k b =
      star (rot01 hM c s 0 a) * rot01 hM c s 0 b +
        star (rot01 hM c s idx1 a) * rot01 hM c s idx1 b +
        ∑ k ∈ (Finset.univ.erase 0).erase idx1,
          star (rot01 hM c s k a) * rot01 hM c s k b := by
    have hm0 : (0 : Fin (M + 1)) ∈ Finset.univ := Finset.mem_univ _
    have hm1 : idx1 ∈ (Finset.univ : Finset (Fin (M + 1))).erase 0 :=
      Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1, add_assoc]
  rw [hsum]
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  by_cases ha0 : a = 0 <;> by_cases ha1 : a = idx1 <;>
    by_cases hb0 : b = 0 <;> by_cases hb1 : b = idx1
  · exact (h10 (ha1.symm.trans ha0)).elim
  · exact (h10 (ha1.symm.trans ha0)).elim
  · exact (h10 (ha1.symm.trans ha0)).elim
  · exact (h10 (ha1.symm.trans ha0)).elim
  · exact (h10 (hb1.symm.trans hb0)).elim
  · subst ha0; subst hb0
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k 0) * rot01 hM c s k 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp only [rot01, idx1, h10, and_self, false_and, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    linear_combination hcsC
  · subst ha0; subst hb1
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k 0) * rot01 hM c s k idx1 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp only [rot01, idx1, h10, h10.symm, and_self, false_and, and_false, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal]
    ring
  · subst ha0
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k 0) * rot01 hM c s k b = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp [rot01, h10, hb0, hb1, Ne.symm hb0, Ne.symm hb1, idx1]
  · exact (h10 (hb1.symm.trans hb0)).elim
  · subst ha1; subst hb0
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k idx1) * rot01 hM c s k 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp only [rot01, idx1, h10, h10.symm, and_self, false_and, and_false, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal, map_neg]
    ring
  · subst ha1; subst hb1
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k idx1) * rot01 hM c s k idx1 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp only [rot01, idx1, h10, h10.symm, and_self, false_and, and_false, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal, map_neg]
    linear_combination hcsC
  · subst ha1
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k idx1) * rot01 hM c s k b = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp [rot01, h10, hb0, hb1, Ne.symm hb0, Ne.symm hb1, idx1]
  · exact (h10 (hb1.symm.trans hb0)).elim
  · subst hb0
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k a) * rot01 hM c s k 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp [rot01, h10, ha0, ha1, Ne.symm ha0, Ne.symm ha1, idx1]
  · subst hb1
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase idx1,
        star (rot01 hM c s k a) * rot01 hM c s k idx1 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [rot01, hk0, hk1, idx1]
    rw [hrest, add_zero]
    simp [rot01, h10, ha0, ha1, Ne.symm ha0, Ne.symm ha1, idx1]
  · have hfirst : star (rot01 hM c s 0 a) * rot01 hM c s 0 b = 0 := by
      simp [rot01, ha0, ha1, hb0, hb1, Ne.symm ha0, Ne.symm hb0, idx1]
    have hsec : star (rot01 hM c s idx1 a) * rot01 hM c s idx1 b = 0 := by
      simp [rot01, ha0, ha1, hb0, hb1, Ne.symm ha1, Ne.symm hb1, idx1]
    rw [hfirst, hsec, zero_add, zero_add]
    have ha_mem : a ∈ (Finset.univ.erase 0).erase idx1 :=
      Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩⟩
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp [rot01, ha0, ha1, idx1]
      · simp [rot01, ha0, ha1, hb0, hb1, hab, idx1]
    · intro k hk hka
      have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).1
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [rot01, hk0, hk1, ha0, ha1, hka, idx1]
    · intro hnot; exact (hnot ha_mem).elim

/-- Unary basis state `|1⟩^{⊗q} |0⟩^{⊗(Q - q)}` in `Fin Q → Fin (M + 1)`. -/
def unaryBasis {Q M : ℕ} (hM : 0 < M) (q : ℕ) : Fin Q → Fin (M + 1) :=
  fun j ↦ if j.1 < q then ⟨1, by omega⟩ else 0

/-- Single-register controlled rotation step `j` of Step 1 of `statePrepB` (lines 215–226). -/
private noncomputable def unaryStepMatrix {M Q : ℕ} (hM : 0 < M) (Γ : Fin M → ℝ) (Δt : ℝ)
    (j : Fin Q) : Matrix (Fin Q → Fin (M + 1)) (Fin Q → Fin (M + 1)) ℂ :=
  let x : ℝ := gammaSum Γ * Δt
  let w : ℕ → ℝ := fun q ↦ x ^ q / (q.factorial : ℝ)
  let tail : ℕ → ℝ := fun k ↦ ∑ q ∈ Finset.Ico k (Q + 1), w q
  let c : ℝ := if tail j.1 = 0 then 1 else Real.sqrt (w j.1 / tail j.1)
  let s : ℝ := if tail j.1 = 0 then 0 else Real.sqrt (tail (j.1 + 1) / tail j.1)
  let idx1 : Fin (M + 1) := ⟨1, by omega⟩
  fun y z ↦
    if ∀ k : Fin Q, k ≠ j → y k = z k then
      if hj : j.1 = 0 then rot01 hM c s (y j) (z j)
      else if z ⟨j.1 - 1, by omega⟩ = idx1 then rot01 hM c s (y j) (z j)
      else if y j = z j then 1 else 0
    else 0

private theorem unaryStepMatrix_mem_unitaryGroup {M Q : ℕ} (hM : 0 < M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, 0 ≤ Γ i) {Δt : ℝ} (hΔt : 0 ≤ Δt) (j : Fin Q) :
    unaryStepMatrix hM Γ Δt j ∈ Matrix.unitaryGroup (Fin Q → Fin (M + 1)) ℂ := by
  let x : ℝ := gammaSum Γ * Δt
  have hx0 : 0 ≤ x :=
    mul_nonneg (by rw [gammaSum_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ hΓ i) hΔt
  let w : ℕ → ℝ := fun q ↦ x ^ q / (q.factorial : ℝ)
  let tail : ℕ → ℝ := fun k ↦ ∑ q ∈ Finset.Ico k (Q + 1), w q
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦ by dsimp only [w]; positivity
  have ht_nn : ∀ k, 0 ≤ tail k := fun k ↦ Finset.sum_nonneg fun q _ ↦ hw_nn q
  have ht_split : tail j.1 = w j.1 + tail (j.1 + 1) := by
    dsimp only [tail]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  let c : ℝ := if tail j.1 = 0 then 1 else Real.sqrt (w j.1 / tail j.1)
  let s : ℝ := if tail j.1 = 0 then 0 else Real.sqrt (tail (j.1 + 1) / tail j.1)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    by_cases h0 : tail j.1 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [Real.sq_sqrt (div_nonneg (hw_nn _) (ht_nn _)),
        Real.sq_sqrt (div_nonneg (ht_nn _) (ht_nn _)), ← add_div, ← ht_split, div_self h0]
  have hrot := rot01_mem_unitaryGroup hM hcs
  rw [Matrix.mem_unitaryGroup_iff'] at hrot ⊢
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.star_apply]
  by_cases hother : ∀ k : Fin Q, k ≠ j → y k = z k
  · have hsum_single :
        ∑ u : Fin Q → Fin (M + 1),
            star (unaryStepMatrix hM Γ Δt j u y) * unaryStepMatrix hM Γ Δt j u z =
          ∑ b : Fin (M + 1),
            star (unaryStepMatrix hM Γ Δt j (Function.update y j b) y) *
              unaryStepMatrix hM Γ Δt j (Function.update y j b) z := by
      refine Finset.sum_bij_ne_zero (fun u _ _ ↦ u j) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro u₁ _ h1 u₂ _ h2 heq
        have hu1 : ∀ k : Fin Q, k ≠ j → u₁ k = y k := by
          by_contra hnot; apply h1; simp [unaryStepMatrix, hnot]
        have hu2 : ∀ k : Fin Q, k ≠ j → u₂ k = y k := by
          by_contra hnot; apply h2; simp [unaryStepMatrix, hnot]
        funext k
        by_cases hkj : k = j
        · subst hkj; exact heq
        · exact (hu1 k hkj).trans (hu2 k hkj).symm
      · intro b _ hb
        exact ⟨Function.update y j b, Finset.mem_univ _, hb, by simp⟩
      · intro u _ hne
        have hu : ∀ k : Fin Q, k ≠ j → u k = y k := by
          by_contra hnot; apply hne; simp [unaryStepMatrix, hnot]
        have hu_eq : u = Function.update y j (u j) := by
          funext k
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, hu k hkj]
        nth_rw 1 [hu_eq]; nth_rw 2 [hu_eq]
    rw [hsum_single]
    have hupd_y : ∀ b, ∀ k : Fin Q, k ≠ j → Function.update y j b k = y k :=
      fun b k hkj ↦ Function.update_of_ne hkj b y
    have hupd_z : ∀ b, ∀ k : Fin Q, k ≠ j → Function.update y j b k = z k :=
      fun b k hkj ↦ (Function.update_of_ne hkj b y).trans (hother k hkj)
    have hiff : y = z ↔ y j = z j :=
      ⟨fun h ↦ congrFun h j, fun h ↦ funext fun k ↦ if hkj : k = j then hkj ▸ h else hother k hkj⟩
    rw [if_congr hiff rfl rfl]
    by_cases hj0 : j.1 = 0
    · have hmatch :
          (∑ b : Fin (M + 1),
            star (unaryStepMatrix hM Γ Δt j (Function.update y j b) y) *
              unaryStepMatrix hM Γ Δt j (Function.update y j b) z) =
          (star (rot01 hM c s) * rot01 hM c s) (y j) (z j) := by
        rw [Matrix.mul_apply]
        simp_rw [Matrix.star_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        unfold unaryStepMatrix
        dsimp only
        rw [ite_eq_left (hupd_y b), ite_eq_left (hupd_z b), dite_eq_left hj0, dite_eq_left hj0,
          Function.update_self]
      rw [hmatch, hrot, Matrix.one_apply]
    · have hprev_ne : (⟨j.1 - 1, by omega⟩ : Fin Q) ≠ j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hprev_eq : y ⟨j.1 - 1, by omega⟩ = z ⟨j.1 - 1, by omega⟩ := hother _ hprev_ne
      by_cases hctrl : z ⟨j.1 - 1, by omega⟩ = ⟨1, by omega⟩
      · have hmatch :
            (∑ b : Fin (M + 1),
              star (unaryStepMatrix hM Γ Δt j (Function.update y j b) y) *
                unaryStepMatrix hM Γ Δt j (Function.update y j b) z) =
            (star (rot01 hM c s) * rot01 hM c s) (y j) (z j) := by
          rw [Matrix.mul_apply]
          simp_rw [Matrix.star_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          unfold unaryStepMatrix
          dsimp only
          rw [ite_eq_left (hupd_y b), ite_eq_left (hupd_z b), dite_eq_right hj0, dite_eq_right hj0,
            hprev_eq, ite_eq_left hctrl, ite_eq_left hctrl, Function.update_self]
        rw [hmatch, hrot, Matrix.one_apply]
      · have hmatch :
            (∑ b : Fin (M + 1),
              star (unaryStepMatrix hM Γ Δt j (Function.update y j b) y) *
                unaryStepMatrix hM Γ Δt j (Function.update y j b) z) =
            ∑ b : Fin (M + 1), (if b = y j then (1 : ℂ) else 0) *
              (if b = z j then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          unfold unaryStepMatrix
          dsimp only
          rw [ite_eq_left (hupd_y b), ite_eq_left (hupd_z b), dite_eq_right hj0, dite_eq_right hj0,
            hprev_eq, ite_eq_right hctrl, ite_eq_right hctrl, Function.update_self]
          by_cases hby : b = y j <;> simp [hby]
        rw [hmatch, Finset.sum_eq_single (y j)]
        · simp
        · intro b _ hby; simp [hby]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · have hne : y ≠ z := fun h ↦ hother fun k _ ↦ congrFun h k
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : ∀ k : Fin Q, k ≠ j → u k = y k
    · have huz : ¬ (∀ k : Fin Q, k ≠ j → u k = z k) := fun h ↦
        hother fun k hkj ↦ (hu k hkj).symm.trans (h k hkj)
      simp [unaryStepMatrix, huz]
    · simp [unaryStepMatrix, hu]

/-- Prefix product `U_{k-1} ⋯ U_0` of Step-1 unary state-preparation rotations (`0 ≤ k ≤ Q`). -/
private noncomputable def unaryPrepPrefix {M Q : ℕ} (hM : 0 < M) (Γ : Fin M → ℝ) (Δt : ℝ) :
    ∀ k : ℕ, k ≤ Q → Matrix (Fin Q → Fin (M + 1)) (Fin Q → Fin (M + 1)) ℂ
  | 0, _ => 1
  | k + 1, hk => unaryStepMatrix hM Γ Δt ⟨k, hk⟩ * unaryPrepPrefix hM Γ Δt k (Nat.le_of_succ_le hk)

private theorem unaryPrepPrefix_mem_unitaryGroup {M Q : ℕ} (hM : 0 < M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, 0 ≤ Γ i) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ∀ (k : ℕ) (hk : k ≤ Q),
      unaryPrepPrefix hM Γ Δt k hk ∈ Matrix.unitaryGroup (Fin Q → Fin (M + 1)) ℂ
  | 0, _ => (Matrix.unitaryGroup _ ℂ).one_mem
  | k + 1, hk =>
    (Matrix.unitaryGroup _ ℂ).mul_mem (unaryStepMatrix_mem_unitaryGroup hM hΓ hΔt ⟨k, hk⟩)
      (unaryPrepPrefix_mem_unitaryGroup hM hΓ hΔt k (Nat.le_of_succ_le hk))

/-- Inductive action of Step-1 prefix `unaryPrepPrefix` on `|0⟩^{⊗Q}` (lines 215–226). -/
private theorem unaryPrepPrefix_apply_zero {M Q : ℕ} (hM : 0 < M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, 0 ≤ Γ i) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ∀ (k : ℕ) (hk : k ≤ Q) (y : Fin Q → Fin (M + 1)),
      unaryPrepPrefix hM Γ Δt k hk y 0 =
        ((1 / Real.sqrt (lcuNormFactor Γ Q Δt) : ℝ) : ℂ) *
          ((∑ q ∈ Finset.range k,
              if y = unaryBasis hM q then
                (Real.sqrt ((gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)) : ℂ)
              else 0) +
            if y = unaryBasis hM k then
              (Real.sqrt (∑ q ∈ Finset.Ico k (Q + 1),
                (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)) : ℂ)
            else 0) := by
  let x : ℝ := gammaSum Γ * Δt
  have hx0 : 0 ≤ x :=
    mul_nonneg (by rw [gammaSum_eq_sum]; exact Finset.sum_nonneg fun i _ ↦ hΓ i) hΔt
  let w : ℕ → ℝ := fun q ↦ x ^ q / (q.factorial : ℝ)
  let tail : ℕ → ℝ := fun k ↦ ∑ q ∈ Finset.Ico k (Q + 1), w q
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦ by dsimp only [w]; positivity
  have ht_nn : ∀ k, 0 ≤ tail k := fun k ↦ Finset.sum_nonneg fun q _ ↦ hw_nn q
  have ht0 : tail 0 = lcuNormFactor Γ Q Δt := by
    dsimp only [tail, w, x]; rw [Nat.Ico_zero_eq_range]; rfl
  have hs_pos : 0 < lcuNormFactor Γ Q Δt :=
    lt_of_lt_of_le zero_lt_one (one_le_lcuNormFactor hΓ Q hΔt)
  intro k
  induction k with
  | zero =>
    intro _ y
    have hbasis0 : unaryBasis hM 0 = (0 : Fin Q → Fin (M + 1)) := by
      funext j; simp [unaryBasis]
    rw [unaryPrepPrefix, Matrix.one_apply, Finset.range_zero, Finset.sum_empty, zero_add,
      hbasis0, show (∑ q ∈ Finset.Ico 0 (Q + 1), (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)) =
        lcuNormFactor Γ Q Δt from ht0]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [↓reduceIte]
      have hsq : (Real.sqrt (lcuNormFactor Γ Q Δt) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hs_pos))
      push_cast
      field_simp [hsq]
    · simp [hy0]
  | succ k ih =>
    intro hk y
    rw [unaryPrepPrefix, Matrix.mul_apply]
    simp_rw [ih (Nat.le_of_succ_le hk), mul_left_comm (unaryStepMatrix hM Γ Δt ⟨k, hk⟩ y _),
      ← Finset.mul_sum]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Part 1: every `q < k` is fixed by `unaryStepMatrix ⟨k, hk⟩`.
    have hpart1 :
        ∑ q ∈ Finset.range k, ∑ z : Fin Q → Fin (M + 1),
            unaryStepMatrix hM Γ Δt ⟨k, hk⟩ y z *
              (if z = unaryBasis hM q then (Real.sqrt (w q) : ℂ) else 0) =
          ∑ q ∈ Finset.range k,
            if y = unaryBasis hM q then (Real.sqrt (w q) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqk : q < k := Finset.mem_range.mp hq
      rw [Finset.sum_eq_single (unaryBasis hM q)]
      · simp only [↓reduceIte]
        have hk0 : ¬ (k = 0) := by omega
        have hctrl0 : unaryBasis hM q (⟨k - 1, by omega⟩ : Fin Q) ≠
            (⟨1, by omega⟩ : Fin (M + 1)) := by
          simp only [unaryBasis, show ¬ (k - 1 < q) by omega, ↓reduceIte]
          exact (fin_one_ne_zero hM).symm
        by_cases hy : y = unaryBasis hM q
        · subst hy
          unfold unaryStepMatrix; dsimp only
          rw [ite_eq_left (fun _ _ ↦ rfl), dite_eq_right hk0, ite_eq_right hctrl0,
            ite_eq_left rfl, one_mul, ite_eq_left rfl]
        · rw [ite_eq_right hy]
          by_cases hother : ∀ r : Fin Q, r ≠ ⟨k, hk⟩ → y r = unaryBasis hM q r
          · have hne_k : y ⟨k, hk⟩ ≠ unaryBasis hM q ⟨k, hk⟩ := fun h ↦
              hy (funext fun r ↦ if hr : r = ⟨k, hk⟩ then hr ▸ h else hother r hr)
            unfold unaryStepMatrix; dsimp only
            rw [ite_eq_left hother, dite_eq_right hk0, ite_eq_right hctrl0,
              ite_eq_right hne_k, zero_mul]
          · unfold unaryStepMatrix; dsimp only; rw [ite_eq_right hother, zero_mul]
      · intro z _ hz; simp [hz]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    -- Part 2: `unaryBasis hM k` splits into `k` and `k + 1`.
    have hpart2 :
        ∑ z : Fin Q → Fin (M + 1),
            unaryStepMatrix hM Γ Δt ⟨k, hk⟩ y z *
              (if z = unaryBasis hM k then (Real.sqrt (tail k) : ℂ) else 0) =
          (if y = unaryBasis hM k then (Real.sqrt (w k) : ℂ) else 0) +
            if y = unaryBasis hM (k + 1) then (Real.sqrt (tail (k + 1)) : ℂ) else 0 := by
      rw [Finset.sum_eq_single (unaryBasis hM k)]
      · simp only [↓reduceIte]
        let c : ℝ := if tail k = 0 then 1 else Real.sqrt (w k / tail k)
        let s : ℝ := if tail k = 0 then 0 else Real.sqrt (tail (k + 1) / tail k)
        have ht_split : tail k = w k + tail (k + 1) := by
          dsimp only [tail]; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        have hc_mul : c * Real.sqrt (tail k) = Real.sqrt (w k) := by
          dsimp only [c]
          by_cases h0 : tail k = 0
          · have hwk0 : w k = 0 := by linarith [hw_nn k, ht_nn (k + 1)]
            simp [h0, hwk0]
          · simp only [h0, ↓reduceIte]
            rw [← Real.sqrt_mul (div_nonneg (hw_nn k) (ht_nn k)),
              div_mul_cancel₀ _ h0]
        have hs_mul : s * Real.sqrt (tail k) = Real.sqrt (tail (k + 1)) := by
          dsimp only [s]
          by_cases h0 : tail k = 0
          · have ht10 : tail (k + 1) = 0 := by linarith [hw_nn k, ht_nn (k + 1)]
            simp [h0, ht10]
          · simp only [h0, ↓reduceIte]
            rw [← Real.sqrt_mul (div_nonneg (ht_nn (k + 1)) (ht_nn k)),
              div_mul_cancel₀ _ h0]
        have hstep_val :
            unaryStepMatrix hM Γ Δt ⟨k, hk⟩ y (unaryBasis hM k) =
              if ∀ r : Fin Q, r ≠ ⟨k, hk⟩ → y r = unaryBasis hM k r then
                rot01 hM c s (y ⟨k, hk⟩) 0
              else 0 := by
          unfold unaryStepMatrix
          dsimp only
          have hz_k : unaryBasis hM k ⟨k, hk⟩ = 0 := by simp [unaryBasis]
          by_cases hother : ∀ r : Fin Q, r ≠ ⟨k, hk⟩ → y r = unaryBasis hM k r
          · rw [ite_eq_left hother, ite_eq_left hother, hz_k]
            by_cases hk0 : k = 0
            · simp [hk0, c, s, x, w, tail]
            · have hctrl1 : unaryBasis hM k (⟨k - 1, by omega⟩ : Fin Q) = ⟨1, by omega⟩ := by
                simp [unaryBasis, show k - 1 < k by omega]
              rw [dite_eq_right hk0, ite_eq_left hctrl1]
          · simp [hother]
        rw [hstep_val]
        have hne_bk : unaryBasis (Q := Q) hM k ≠ unaryBasis (Q := Q) hM (k + 1) := by
          intro h
          have hk_eq := congrFun h ⟨k, hk⟩
          simp only [unaryBasis, lt_irrefl, Nat.lt_succ_self, ↓reduceIte] at hk_eq
          exact (fin_one_ne_zero hM).symm hk_eq
        by_cases hyk : y = unaryBasis hM k
        · subst hyk
          have hother : ∀ r : Fin Q, r ≠ ⟨k, hk⟩ → unaryBasis hM k r = unaryBasis hM k r :=
            fun _ _ ↦ rfl
          have hzk : unaryBasis hM k ⟨k, hk⟩ = 0 := by simp [unaryBasis]
          rw [ite_eq_left hother, hzk, ite_eq_left rfl, ite_eq_right hne_bk, add_zero]
          simp only [rot01, and_self, ↓reduceIte]
          exact_mod_cast hc_mul
        · by_cases hyk1 : y = unaryBasis hM (k + 1)
          · subst hyk1
            have hother : ∀ r : Fin Q, r ≠ ⟨k, hk⟩ →
                unaryBasis hM (k + 1) r = unaryBasis hM k r := by
              intro r hr
              have hrv : r.1 ≠ k := fun h ↦ hr (Fin.ext h)
              simp only [unaryBasis]
              by_cases hrk : r.1 < k
              · simp [hrk, show r.1 < k + 1 by omega]
              · simp [hrk, show ¬ (r.1 < k + 1) by omega]
            have hzk1 : unaryBasis hM (k + 1) ⟨k, hk⟩ = ⟨1, by omega⟩ := by simp [unaryBasis]
            have h10 : (⟨1, by omega⟩ : Fin (M + 1)) ≠ 0 := fin_one_ne_zero hM
            rw [ite_eq_left hother, hzk1, ite_eq_right hyk, ite_eq_left rfl, zero_add]
            simp only [rot01, h10, false_and, and_self, ↓reduceIte]
            exact_mod_cast hs_mul
          · rw [ite_eq_right hyk, ite_eq_right hyk1, add_zero]
            by_cases hother : ∀ r : Fin Q, r ≠ ⟨k, hk⟩ → y r = unaryBasis hM k r
            · have hy_ne0 : y ⟨k, hk⟩ ≠ 0 := fun h ↦ hyk (funext fun r ↦ by
                by_cases hr : r = ⟨k, hk⟩
                · subst hr; simp [unaryBasis, h]
                · exact hother r hr)
              have hy_ne1 : y ⟨k, hk⟩ ≠ ⟨1, by omega⟩ := fun h ↦ hyk1 (funext fun r ↦ by
                by_cases hr : r = ⟨k, hk⟩
                · subst hr; simp [unaryBasis, h]
                · have hrv : r.1 ≠ k := fun h' ↦ hr (Fin.ext h')
                  rw [hother r hr]
                  simp only [unaryBasis]
                  by_cases hrk : r.1 < k
                  · simp [hrk, show r.1 < k + 1 by omega]
                  · simp [hrk, show ¬ (r.1 < k + 1) by omega])
              rw [ite_eq_left hother]
              simp [rot01, hy_ne0, hy_ne1]
            · simp [hother]
      · intro z _ hz; simp [hz]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hpart1, hpart2, Finset.sum_range_succ, add_assoc]

/-- Single-register Householder unitary `V_Γ` on `Fin (M + 1)` leaving `|0⟩` fixed and mapping
`|1⟩ ↦ (1 / √Γ) ∑_{i : Fin M} √Γ_i |i.succ⟩` (Step 2 of `statePrepB`, lines 227–228). -/
private noncomputable def registerPrepMatrix {M : ℕ} (hM : 0 < M) (Γ : Fin M → ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let idx1 : Fin (M + 1) := ⟨1, by omega⟩
  let v : Fin (M + 1) → ℝ := fun a ↦
    if h : a = 0 then 0 else Real.sqrt (Γ (a.pred h) / gammaSum Γ)
  let e1 : Fin (M + 1) → ℝ := fun a ↦ if a = idx1 then 1 else 0
  let u : Fin (M + 1) → ℝ := fun a ↦ e1 a - v a
  let α : ℝ := ∑ a : Fin (M + 1), u a ^ 2
  if α = 0 then 1
  else Matrix.of fun a b ↦ (((if a = b then (1 : ℝ) else 0) - (2 / α) * u a * u b : ℝ) : ℂ)

private theorem registerPrepMatrix_mem_unitaryGroup {M : ℕ} (hM : 0 < M) (Γ : Fin M → ℝ) :
    registerPrepMatrix hM Γ ∈ Matrix.unitaryGroup (Fin (M + 1)) ℂ := by
  let idx1 : Fin (M + 1) := ⟨1, by omega⟩
  let v : Fin (M + 1) → ℝ := fun a ↦
    if h : a = 0 then 0 else Real.sqrt (Γ (a.pred h) / gammaSum Γ)
  let e1 : Fin (M + 1) → ℝ := fun a ↦ if a = idx1 then 1 else 0
  let u : Fin (M + 1) → ℝ := fun a ↦ e1 a - v a
  let α : ℝ := ∑ a : Fin (M + 1), u a ^ 2
  by_cases hα : α = 0
  · have heq : registerPrepMatrix hM Γ = 1 := by
      unfold registerPrepMatrix; dsimp only; exact ite_eq_left hα
    rw [heq]; exact (Matrix.unitaryGroup _ ℂ).one_mem
  · let R : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
      Matrix.of fun a b ↦ (((if a = b then (1 : ℝ) else 0) - (2 / α) * u a * u b : ℝ) : ℂ)
    have heq : registerPrepMatrix hM Γ = R := by
      unfold registerPrepMatrix; dsimp only; exact ite_eq_right hα
    rw [heq, Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.star_apply]
    have hsum :
        ∑ k : Fin (M + 1), star (R k a) * R k b =
          ((∑ k : Fin (M + 1),
              ((if k = a then (1 : ℝ) else 0) - (2 / α) * u k * u a) *
                ((if k = b then (1 : ℝ) else 0) - (2 / α) * u k * u b) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [R]
    rw [hsum]
    have hreal :
        ∑ k : Fin (M + 1),
            ((if k = a then (1 : ℝ) else 0) - (2 / α) * u k * u a) *
              ((if k = b then (1 : ℝ) else 0) - (2 / α) * u k * u b) =
          if a = b then (1 : ℝ) else 0 := by
      have hexp : ∀ k : Fin (M + 1),
          ((if k = a then (1 : ℝ) else 0) - (2 / α) * u k * u a) *
            ((if k = b then (1 : ℝ) else 0) - (2 / α) * u k * u b) =
          (if k = a then (if k = b then (1 : ℝ) else 0) else 0) -
            (if k = a then (2 / α) * u k * u b else 0) -
            (if k = b then (2 / α) * u k * u a else 0) +
            ((2 / α) ^ 2 * u a * u b) * u k ^ 2 := by
        intro k; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ k : Fin (M + 1), (if k = a then (if k = b then (1 : ℝ) else 0) else 0) =
          if a = b then 1 else 0 := by simp
      have h2 : ∑ k : Fin (M + 1), (if k = a then (2 / α) * u k * u b else 0) =
          (2 / α) * u a * u b := by simp
      have h3 : ∑ k : Fin (M + 1), (if k = b then (2 / α) * u k * u a else 0) =
          (2 / α) * u b * u a := by simp
      rw [h1, h2, h3, show ∑ k : Fin (M + 1), u k ^ 2 = α from rfl]
      field_simp [hα]
      ring
    rw [hreal]
    split_ifs <;> simp

private theorem registerPrepMatrix_apply_zero {M : ℕ} (hM : 0 < M) (Γ : Fin M → ℝ)
    (a : Fin (M + 1)) :
    registerPrepMatrix hM Γ a 0 = if a = 0 then 1 else 0 := by
  unfold registerPrepMatrix
  dsimp only
  have h10 : (0 : Fin (M + 1)) ≠ ⟨1, by omega⟩ := (fin_one_ne_zero hM).symm
  by_cases hα : (∑ x : Fin (M + 1),
      ((if x = ⟨1, by omega⟩ then (1 : ℝ) else 0) -
        if h : x = 0 then 0 else Real.sqrt (Γ (x.pred h) / gammaSum Γ)) ^ 2) = 0
  · simp [hα, Matrix.one_apply]
  · simp only [hα, ↓reduceIte, Matrix.of_apply, h10, ↓reduceDIte, sub_zero, mul_zero]
    split_ifs <;> simp

private theorem registerPrepMatrix_apply_one {M : ℕ} (hM : 0 < M) {Γ : Fin M → ℝ}
    (hΓ : ∀ i, 0 ≤ Γ i) (hΓpos : 0 < gammaSum Γ) (a : Fin (M + 1)) :
    registerPrepMatrix hM Γ a ⟨1, by omega⟩ =
      if h : a = 0 then 0 else ((Real.sqrt (Γ (a.pred h) / gammaSum Γ) : ℝ) : ℂ) := by
  unfold registerPrepMatrix
  dsimp only
  set idx1 : Fin (M + 1) := ⟨1, by omega⟩
  set v : Fin (M + 1) → ℝ := fun a ↦
    if h : a = 0 then 0 else Real.sqrt (Γ (a.pred h) / gammaSum Γ)
  set e1 : Fin (M + 1) → ℝ := fun a ↦ if a = idx1 then 1 else 0
  set u : Fin (M + 1) → ℝ := fun a ↦ e1 a - v a
  set α : ℝ := ∑ x : Fin (M + 1), u x ^ 2
  have hv_sq : ∑ x : Fin (M + 1), v x ^ 2 = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [v, ↓reduceDIte, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      Fin.succ_ne_zero, Fin.pred_succ]
    have hsq : ∀ i : Fin M, Real.sqrt (Γ i / gammaSum Γ) ^ 2 = Γ i / gammaSum Γ := fun i ↦
      Real.sq_sqrt (div_nonneg (hΓ i) (le_of_lt hΓpos))
    simp_rw [hsq, ← Finset.sum_div, ← gammaSum_eq_sum]
    exact div_self (ne_of_gt hΓpos)
  have hα_eq : α = 2 * u idx1 := by
    have hexp : ∀ x : Fin (M + 1), u x ^ 2 = e1 x ^ 2 - 2 * (e1 x * v x) + v x ^ 2 := fun x ↦ by
      dsimp only [u]; ring
    dsimp only [α]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have he1_sq : ∑ x : Fin (M + 1), e1 x ^ 2 = 1 := by simp [e1]
    have he1_v : ∑ x : Fin (M + 1), e1 x * v x = v idx1 := by simp [e1]
    rw [he1_sq, he1_v, hv_sq]
    simp [u, e1]
    ring
  by_cases hα : α = 0
  · have hu0 : ∀ x : Fin (M + 1), u x = 0 := fun x ↦ by
      have hle : u x ^ 2 ≤ α :=
        Finset.single_le_sum (f := fun y ↦ u y ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp (le_antisymm (hα ▸ hle) (sq_nonneg _))
    have hav : e1 a = v a := sub_eq_zero.mp (hu0 a)
    simp only [hα, ↓reduceIte, Matrix.one_apply]
    by_cases ha0 : a = 0
    · subst ha0
      simp [idx1, (fin_one_ne_zero hM).symm]
    · simp only [ha0, ↓reduceDIte]
      have h1 : (if a = idx1 then (1 : ℂ) else 0) = ((e1 a : ℝ) : ℂ) := by
        dsimp only [e1]; split_ifs <;> simp
      rw [h1, hav]
      simp [v, ha0]
  · simp only [hα, ↓reduceIte, Matrix.of_apply]
    have hreal : (if a = idx1 then (1 : ℝ) else 0) - (2 / α) * u a * u idx1 = v a := by
      have hcancel : (2 / α) * u idx1 = 1 := by
        rw [hα_eq]
        have hu1 : u idx1 ≠ 0 := fun h ↦ hα (by rw [hα_eq, h, mul_zero])
        field_simp [hu1]
      calc
        (if a = idx1 then (1 : ℝ) else 0) - (2 / α) * u a * u idx1
          = e1 a - ((2 / α) * u idx1) * u a := by dsimp only [e1]; ring
        _ = e1 a - 1 * u a := by rw [hcancel]
        _ = v a := by dsimp only [u]; ring
    have hrealC :
        ((((if a = idx1 then (1 : ℝ) else 0) - (2 / α) * u a * u idx1 : ℝ) : ℂ)) = (v a : ℂ) := by
      exact_mod_cast hreal
    dsimp only [u, e1] at hrealC
    simp only [↓reduceIte] at hrealC
    rw [hrealC]
    dsimp only [v]
    split_ifs <;> simp

/-- Tensor power `V_Γ^{⊗Q}` acting independently on all `Q` ancilla registers (Step 2 of `B`). -/
private noncomputable def registerPrepAll {M Q : ℕ} (hM : 0 < M) (Γ : Fin M → ℝ) :
    Matrix (Fin Q → Fin (M + 1)) (Fin Q → Fin (M + 1)) ℂ :=
  fun x y ↦ ∏ j : Fin Q, registerPrepMatrix hM Γ (x j) (y j)

private theorem registerPrepAll_mem_unitaryGroup {M Q : ℕ} (hM : 0 < M) (Γ : Fin M → ℝ) :
    registerPrepAll hM Γ ∈ Matrix.unitaryGroup (Fin Q → Fin (M + 1)) ℂ := by
  have hV := Matrix.mem_unitaryGroup_iff'.mp (registerPrepMatrix_mem_unitaryGroup hM Γ)
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.star_apply]
  have hprod :
      ∑ z : Fin Q → Fin (M + 1),
          star (registerPrepAll hM Γ z x) * registerPrepAll hM Γ z y =
        ∏ j : Fin Q, ∑ b : Fin (M + 1),
          star (registerPrepMatrix hM Γ b (x j)) * registerPrepMatrix hM Γ b (y j) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    unfold registerPrepAll
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  have hinner : ∀ j : Fin Q,
      ∑ b : Fin (M + 1),
          star (registerPrepMatrix hM Γ b (x j)) * registerPrepMatrix hM Γ b (y j) =
        if x j = y j then 1 else 0 := fun j ↦ by
    have h := congrFun (congrFun hV (x j)) (y j)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h
  simp_rw [hinner]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin Q, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- Explicit two-step LCU state-preparation unitary `B ∈ U((Fin Q → Fin (M+1)) × Bool)`
(Section 3.3.1, lines 215–228): Step 1 prepares the unary superposition via `Q` controlled
rotations, Step 2 maps `|1⟩ ↦ (1/√Γ) ∑ √Γ_i |i⟩` on each register, and a Hadamard prepares `|+⟩`
on the final qubit. -/
noncomputable def statePrepB {M : ℕ} (Γ : Fin M → ℝ) (Q : ℕ) (Δt : ℝ) :
    Matrix (AncIdx Q M) (AncIdx Q M) ℂ :=
  if h : 0 < M ∧ 0 < gammaSum Γ then
    (registerPrepAll h.1 Γ * unaryPrepPrefix h.1 Γ Δt Q le_rfl) ⊗ₖ
      Cslib.Quantum.Gate.hadamardMatrix
  else
    (1 : Matrix (Fin Q → Fin (M + 1)) (Fin Q → Fin (M + 1)) ℂ) ⊗ₖ
      Cslib.Quantum.Gate.hadamardMatrix

/-- The state-preparation operator `B` is unitary (Section 3.3.1, line 228). -/
theorem statePrepB_mem_unitaryGroup {M : ℕ} {Γ : Fin M → ℝ} (hΓ : ∀ i, 0 ≤ Γ i)
    (Q : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    statePrepB Γ Q Δt ∈ Matrix.unitaryGroup (AncIdx Q M) ℂ := by
  have hkron_mem :
      ∀ {U : Matrix (Fin Q → Fin (M + 1)) (Fin Q → Fin (M + 1)) ℂ} {V : Matrix Bool Bool ℂ},
      U ∈ Matrix.unitaryGroup (Fin Q → Fin (M + 1)) ℂ → V ∈ Matrix.unitaryGroup Bool ℂ →
        U ⊗ₖ V ∈ Matrix.unitaryGroup (AncIdx Q M) ℂ := by
    intro U V hU hV
    rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
    have hstar : star (U ⊗ₖ V) = star U ⊗ₖ star V := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.star_apply, Matrix.kroneckerMap_apply, star_mul']
    rw [hstar, ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]
  unfold statePrepB
  by_cases h : 0 < M ∧ 0 < gammaSum Γ
  · rw [dite_eq_left h]
    exact hkron_mem
      ((Matrix.unitaryGroup _ ℂ).mul_mem (registerPrepAll_mem_unitaryGroup h.1 Γ)
        (unaryPrepPrefix_mem_unitaryGroup h.1 hΓ hΔt Q le_rfl))
      Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  · rw [dite_eq_right h]
    exact hkron_mem (Matrix.unitaryGroup _ ℂ).one_mem
      Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup

/-- Exact action of `statePrepB`: `B |0⟩^{⊗Q} |0⟩ = |ψ₀⟩` (Section 3.3.1, Eq. (17)). -/
theorem statePrepB_mulVec_zero {M : ℕ} {Γ : Fin M → ℝ} (hΓ : ∀ i, 0 ≤ Γ i)
    (Q : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Matrix.toEuclideanCLM (n := AncIdx Q M) (𝕜 := ℂ) (statePrepB Γ Q Δt)
        (Cslib.Quantum.ket ((0 : Fin Q → Fin (M + 1)), false)) =
      lcuPrepState Γ Q Δt := by
  ext ⟨x, k⟩
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hket : ∑ p : AncIdx Q M,
      statePrepB Γ Q Δt (x, k) p *
        (Cslib.Quantum.ket ((0 : Fin Q → Fin (M + 1)), false)).ofLp p =
      statePrepB Γ Q Δt (x, k) (0, false) := by
    rw [Finset.sum_eq_single ((0 : Fin Q → Fin (M + 1)), false)]
    · simp [Cslib.Quantum.ket_apply]
    · intro p _ hp; simp [Cslib.Quantum.ket_apply, hp]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hket]
  have hhad : Cslib.Quantum.Gate.hadamardMatrix k false = ((Real.sqrt 2)⁻¹ : ℂ) := by
    cases k <;> simp [Cslib.Quantum.Gate.hadamardMatrix]
  have hs_pos : 0 < lcuNormFactor Γ Q Δt :=
    lt_of_lt_of_le zero_lt_one (one_le_lcuNormFactor hΓ Q hΔt)
  by_cases h : 0 < M ∧ 0 < gammaSum Γ
  · have hB_eq : statePrepB Γ Q Δt =
        (registerPrepAll h.1 Γ * unaryPrepPrefix h.1 Γ Δt Q le_rfl) ⊗ₖ
          Cslib.Quantum.Gate.hadamardMatrix := by
      unfold statePrepB; exact dite_eq_left h
    rw [hB_eq, Matrix.kroneckerMap_apply, hhad, Matrix.mul_apply]
    simp_rw [unaryPrepPrefix_apply_zero h.1 hΓ hΔt Q le_rfl]
    have htailQ : ∑ q ∈ Finset.Ico Q (Q + 1), (gammaSum Γ * Δt) ^ q / (q.factorial : ℝ) =
        (gammaSum Γ * Δt) ^ Q / (Q.factorial : ℝ) := by simp
    simp_rw [htailQ, ← Finset.sum_range_succ (fun q ↦
      if _ = unaryBasis h.1 q then
        (Real.sqrt ((gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)) : ℂ) else 0) Q]
    have hinner :
        ∑ z : Fin Q → Fin (M + 1),
            registerPrepAll h.1 Γ x z *
              (((1 / Real.sqrt (lcuNormFactor Γ Q Δt) : ℝ) : ℂ) *
                ∑ q ∈ Finset.range (Q + 1),
                  if z = unaryBasis h.1 q then
                    (Real.sqrt ((gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)) : ℂ) else 0) =
          ((1 / Real.sqrt (lcuNormFactor Γ Q Δt) : ℝ) : ℂ) *
            ∑ q ∈ Finset.range (Q + 1),
              registerPrepAll h.1 Γ x (unaryBasis h.1 q) *
                (Real.sqrt ((gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)) : ℂ) := by
      simp_rw [mul_left_comm (registerPrepAll h.1 Γ x _)]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single (unaryBasis h.1 q)]
      · simp
      · intro z _ hz; simp [hz]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hinner]
    -- Compute `registerPrepAll h.1 Γ x (unaryBasis h.1 q)`.
    have hreg : ∀ q ∈ Finset.range (Q + 1),
        registerPrepAll h.1 Γ x (unaryBasis h.1 q) =
          if hx : IsValidSeq x then
            if q = seqOrder x then
              ((Real.sqrt (gammaProd Γ (decodeSeq x hx) / (gammaSum Γ) ^ q) : ℝ) : ℂ)
            else 0
          else 0 := by
      intro q hq
      have hqQ : q ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hprod_eval :
          registerPrepAll h.1 Γ x (unaryBasis h.1 q) =
            ∏ j : Fin Q,
              if j.1 < q then
                if hx0 : x j = 0 then 0
                else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ)
              else if x j = 0 then 1 else 0 := by
        unfold registerPrepAll
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 < q
        · simp only [unaryBasis, hj, ↓reduceIte]
          exact registerPrepMatrix_apply_one h.1 hΓ h.2 (x j)
        · simp only [unaryBasis, hj, ↓reduceIte]
          exact registerPrepMatrix_apply_zero h.1 Γ (x j)
      rw [hprod_eval]
      by_cases hmatch : ∀ j : Fin Q, x j ≠ 0 ↔ j.1 < q
      · have hord : seqOrder x = q := by
          unfold seqOrder
          have hfilt : (Finset.univ.filter fun j : Fin Q ↦ x j ≠ 0) =
              Finset.univ.filter fun j : Fin Q ↦ j.1 < q := by
            ext j; simp [hmatch j]
          rw [hfilt]
          trans (Finset.univ : Finset (Fin q)).card
          · refine Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin q))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val (n := q)) heq))
              (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hqQ⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          · simp
        have hvalid : IsValidSeq x := fun j ↦ by rw [hord]; exact hmatch j
        have hprod_real :
            (∏ j : Fin Q,
              if j.1 < q then
                if hx0 : x j = 0 then (0 : ℂ)
                else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ)
              else if x j = 0 then 1 else 0) =
            ((∏ j : Fin q,
              Real.sqrt (Γ ((x ⟨j.1, lt_of_lt_of_le j.2 hqQ⟩).pred ((hmatch _).mpr j.2)) /
                gammaSum Γ) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          have hsplit :
              (∏ j : Fin Q,
                if j.1 < q then
                  if hx0 : x j = 0 then (0 : ℂ)
                  else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ)
                else if x j = 0 then 1 else 0) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin Q ↦ j.1 < q),
                if hx0 : x j = 0 then (0 : ℂ)
                else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin Q ↦ j.1 < q)]
            have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin Q ↦ j.1 < q),
                (if j.1 < q then
                  if hx0 : x j = 0 then (0 : ℂ)
                  else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ)
                else if x j = 0 then 1 else 0) =
                ∏ j ∈ Finset.univ.filter (fun j : Fin Q ↦ j.1 < q),
                  if hx0 : x j = 0 then (0 : ℂ)
                  else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ) :=
              Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
            have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin Q ↦ ¬ j.1 < q),
                (if j.1 < q then
                  if hx0 : x j = 0 then (0 : ℂ)
                  else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ)
                else if x j = 0 then 1 else 0) = 1 :=
              Finset.prod_eq_one fun j hj ↦ by
                have hnj : ¬ j.1 < q := (Finset.mem_filter.mp hj).2
                have hx0 : x j = 0 := not_not.mp (mt (hmatch j).mp hnj)
                simp [hnj, hx0]
            rw [h1, h2, mul_one]
          rw [hsplit]
          refine Finset.prod_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin q))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val (n := q)) heq))
            (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hqQ⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
            (fun j hj ↦ ?_)
          have hne : x j ≠ 0 := (hmatch j).mpr (Finset.mem_filter.mp hj).2
          simp [hne]
        rw [hprod_real, dite_eq_left hvalid, ite_eq_left hord.symm]
        congr 1
        rw [← Real.sqrt_prod _ (fun j _ ↦ div_nonneg (hΓ _) (le_of_lt h.2))]
        congr 1
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [gammaProd_eq_prod]
        unfold decodeSeq
        refine Finset.prod_bij (fun j _ ↦ (⟨j.1, hord.symm ▸ j.2⟩ : Fin (seqOrder x)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Fin.ext (congrArg (Fin.val (n := seqOrder x)) heq))
          (fun k _ ↦ ⟨⟨k.1, hord ▸ k.2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · have hzero_prod :
            (∏ j : Fin Q,
              if j.1 < q then
                if hx0 : x j = 0 then (0 : ℂ)
                else ((Real.sqrt (Γ ((x j).pred hx0) / gammaSum Γ) : ℝ) : ℂ)
              else if x j = 0 then 1 else 0) = 0 := by
          obtain ⟨j₀, hj₀⟩ : ∃ j : Fin Q, ¬ (x j ≠ 0 ↔ j.1 < q) := by
            by_contra hall; push Not at hall; exact hmatch hall
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          by_cases hlt : j₀.1 < q
          · have hx0 : x j₀ = 0 := by
              by_contra hne; exact hj₀ ⟨fun _ ↦ hlt, fun _ ↦ hne⟩
            simp [hlt, hx0]
          · have hne : x j₀ ≠ 0 := fun hx0 ↦ hj₀ ⟨fun h ↦ (h hx0).elim, fun h ↦ (hlt h).elim⟩
            simp [hlt, hne]
        rw [hzero_prod]
        by_cases hvalid : IsValidSeq x
        · have hqne : q ≠ seqOrder x := fun heq ↦ hmatch (fun j ↦ by rw [heq]; exact hvalid j)
          simp [hvalid, hqne]
        · simp [hvalid]
    unfold lcuPrepState
    by_cases hvalid : IsValidSeq x
    · simp only [hvalid, ↓reduceDIte]
      have hmem : seqOrder x ∈ Finset.range (Q + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (seqOrder_le x))
      rw [Finset.sum_eq_single (seqOrder x)]
      · rw [hreg _ hmem]
        simp only [hvalid, ↓reduceDIte, ↓reduceIte]
        have hgp_nn : 0 ≤ gammaProd Γ (decodeSeq x hvalid) := by
          rw [gammaProd_eq_prod]; exact Finset.prod_nonneg fun _ _ ↦ hΓ _
        have hnum :
            Real.sqrt (gammaProd Γ (decodeSeq x hvalid) / (gammaSum Γ) ^ seqOrder x) *
                Real.sqrt ((gammaSum Γ * Δt) ^ seqOrder x / ((seqOrder x).factorial : ℝ)) =
              Real.sqrt (gammaProd Γ (decodeSeq x hvalid) * Δt ^ seqOrder x /
                ((seqOrder x).factorial : ℝ)) := by
          rw [← Real.sqrt_mul (div_nonneg hgp_nn (pow_nonneg (le_of_lt h.2) _)), mul_pow]
          congr 1
          have hgpow : (gammaSum Γ) ^ seqOrder x ≠ 0 := pow_ne_zero _ (ne_of_gt h.2)
          field_simp [hgpow]
        have hden : Real.sqrt (2 * lcuNormFactor Γ Q Δt) =
            Real.sqrt 2 * Real.sqrt (lcuNormFactor Γ Q Δt) :=
          Real.sqrt_mul (by norm_num) _
        push_cast
        rw [hden]
        have hnumC :
            (Real.sqrt (gammaProd Γ (decodeSeq x hvalid) / (gammaSum Γ) ^ seqOrder x) : ℂ) *
              (Real.sqrt ((gammaSum Γ * Δt) ^ seqOrder x / ((seqOrder x).factorial : ℝ)) : ℂ) =
            (Real.sqrt (gammaProd Γ (decodeSeq x hvalid) * Δt ^ seqOrder x /
              ((seqOrder x).factorial : ℝ)) : ℂ) := by exact_mod_cast hnum
        push_cast at hnumC ⊢
        rw [one_div]
        calc
          ((Real.sqrt (lcuNormFactor Γ Q Δt) : ℂ))⁻¹ *
              ((Real.sqrt (gammaProd Γ (decodeSeq x hvalid) / (gammaSum Γ) ^ seqOrder x) : ℂ) *
                (Real.sqrt ((gammaSum Γ * Δt) ^ seqOrder x / ((seqOrder x).factorial : ℝ)) : ℂ)) *
              (Real.sqrt 2 : ℂ)⁻¹
            = ((Real.sqrt (lcuNormFactor Γ Q Δt) : ℂ))⁻¹ *
                (Real.sqrt (gammaProd Γ (decodeSeq x hvalid) * Δt ^ seqOrder x /
                  ((seqOrder x).factorial : ℝ)) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by rw [hnumC]
          _ = (Real.sqrt (gammaProd Γ (decodeSeq x hvalid) * Δt ^ seqOrder x /
                ((seqOrder x).factorial : ℝ)) : ℂ) /
              ((Real.sqrt 2 : ℂ) * (Real.sqrt (lcuNormFactor Γ Q Δt) : ℂ)) := by ring
      · intro q hq hqne
        rw [hreg q hq]
        simp [hvalid, hqne]
      · intro hnot; exact (hnot hmem).elim
    · simp only [hvalid, ↓reduceDIte]
      have hsum0 : ∑ q ∈ Finset.range (Q + 1),
          registerPrepAll h.1 Γ x (unaryBasis h.1 q) *
            (Real.sqrt ((gammaSum Γ * Δt) ^ q / (q.factorial : ℝ)) : ℂ) = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by rw [hreg q hq]; simp [hvalid]
      rw [hsum0, mul_zero, zero_mul]
  · -- Degenerate case: `M = 0` or `gammaSum Γ = 0`, so `Γ_i = 0` for all `i` and `s = 1`.
    have hΓ0 : ∀ i : Fin M, Γ i = 0 := by
      intro i
      have hMpos : 0 < M := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact i.elim0)
      have hgs0 : gammaSum Γ = 0 := by
        have hnotpos : ¬ (0 < gammaSum Γ) := fun hp ↦ h ⟨hMpos, hp⟩
        exact le_antisymm (not_lt.mp hnotpos)
          (by rw [gammaSum_eq_sum]; exact Finset.sum_nonneg fun j _ ↦ hΓ j)
      have hle : Γ i ≤ gammaSum Γ := by
        rw [gammaSum_eq_sum]; exact Finset.single_le_sum (fun j _ ↦ hΓ j) (Finset.mem_univ i)
      linarith [hΓ i]
    have hs1 : lcuNormFactor Γ Q Δt = 1 := by
      unfold lcuNormFactor
      rw [Finset.sum_eq_single 0]
      · simp
      · intro q _ hq0
        have hgs : gammaSum Γ = 0 := by
          rw [gammaSum_eq_sum]; exact Finset.sum_eq_zero fun i _ ↦ hΓ0 i
        rw [hgs, zero_mul, zero_pow hq0, zero_div]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos Q))).elim
    have hB_eq : statePrepB Γ Q Δt =
        (1 : Matrix (Fin Q → Fin (M + 1)) (Fin Q → Fin (M + 1)) ℂ) ⊗ₖ
          Cslib.Quantum.Gate.hadamardMatrix := by
      unfold statePrepB; exact dite_eq_right h
    rw [hB_eq, Matrix.kroneckerMap_apply, Matrix.one_apply, hhad]
    unfold lcuPrepState
    simp only [hs1, mul_one]
    by_cases hx0 : x = 0
    · subst hx0
      have hord0 : seqOrder (0 : Fin Q → Fin (M + 1)) = 0 := by
        unfold seqOrder; simp
      have hvalid0 : IsValidSeq (0 : Fin Q → Fin (M + 1)) := by
        intro j; simp [hord0]
      simp [hvalid0, hord0, gammaProd_eq_prod, div_eq_mul_inv]
    · rw [ite_eq_right hx0, zero_mul]
      by_cases hvalid : IsValidSeq x
      · have hord_pos : 0 < seqOrder x := by
          obtain ⟨j₀, hj₀⟩ : ∃ j : Fin Q, x j ≠ 0 := by
            by_contra hall; push Not at hall; exact hx0 (funext hall)
          exact Nat.lt_of_le_of_lt (Nat.zero_le j₀.1) ((hvalid j₀).mp hj₀)
        have hgp0 : gammaProd Γ (decodeSeq x hvalid) = 0 := by
          rw [gammaProd_eq_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hord_pos⟩) (hΓ0 _)
        simp [hvalid, hgp0]
      · simp [hvalid]


end Papers.arxiv_2006_02539
