module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youle Wang, Guangxi Li, Xin Wang,
   "Variational quantum Gibbs state preparation with a truncated Taylor series",
   arXiv:2005.08797 (v1), https://arxiv.org/abs/2005.08797v1, DOI:
   https://doi.org/10.1103/PhysRevApplied.16.054035. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Periodic Ising Chain Hamiltonian, Variational Quantum Circuits, and Boltzmann Partition Bounds

This module formalizes the periodic spin-$1/2$ Ising chain Hamiltonian, its doubly degenerate
ground space and exact spectral gap $\Delta = 4$, both the $(1 + n)$-parameter and one-parameter
$(1 + n)$-qubit variational quantum circuits together with their ancilla partial trace and
zero-angle reduction, and diagonal functional-calculus and Boltzmann partition-function bounds for
diagonal Hamiltonians and the Ising chain (all proved under standard Lean axioms), reusing the
shared spin eigenvalues, single-qubit gates, projectors, and controlled-NOT gates from
`QuantumInformation`.

## Main declarations

- `Papers.arxiv_2005_08797.QubitConfig`, `Papers.arxiv_2005_08797.allZeroConfig`,
  `Papers.arxiv_2005_08797.allOneConfig`, `Papers.arxiv_2005_08797.singleFlipConfig`,
  `Papers.arxiv_2005_08797.bitSpin_mul_bitSpin`.
- `Papers.arxiv_2005_08797.pauliZSite`, `Papers.arxiv_2005_08797.isingHamiltonian`,
  `Papers.arxiv_2005_08797.isingEnergy`,
  `Papers.arxiv_2005_08797.isingHamiltonian_eq_diagonal`,
  `Papers.arxiv_2005_08797.isingEnergy_eq_neg_length_iff`,
  `Papers.arxiv_2005_08797.isingEnergy_excited_ge`.
- `Papers.arxiv_2005_08797.hamiltonianSpectralGap`,
  `Papers.arxiv_2005_08797.minEigenvalue_isingHamiltonian`,
  `Papers.arxiv_2005_08797.hamiltonianSpectralGap_isingHamiltonian`.
- `Papers.arxiv_2005_08797.ryWire`, `Papers.arxiv_2005_08797.ryLayer`,
  `Papers.arxiv_2005_08797.cnotAncillaToFirst`, `Papers.arxiv_2005_08797.cnotWire`,
  `Papers.arxiv_2005_08797.cnotChainUpTo`.
- `Papers.arxiv_2005_08797.isingFullCircuitUnitary`,
  `Papers.arxiv_2005_08797.isingCircuitUnitary`,
  `Papers.arxiv_2005_08797.isingFullCircuitUnitary_zero_right`,
  `Papers.arxiv_2005_08797.isingCircuitKet`, `Papers.arxiv_2005_08797.isingJointState`,
  `Papers.arxiv_2005_08797.isingAnsatzState`,
  `Papers.arxiv_2005_08797.isingAnsatzState_eq_sum_single`,
  `Papers.arxiv_2005_08797.isingAnsatzWeight`,
  `Papers.arxiv_2005_08797.isingAnsatzState_eq_diagonal`.
- `Papers.arxiv_2005_08797.cfc_diagonal_ofReal`,
  `Papers.arxiv_2005_08797.gibbsDensity_diagonal_ofReal`,
  `Papers.arxiv_2005_08797.two_mul_ground_boltzmann_ge`,
  `Papers.arxiv_2005_08797.isingPartition_ge_of_seven_le`.

## Source correspondence

From `Gibbs_PRApplied_v3.tex` (`arXiv:2005.08797v1`),
`Fig4a.pdf`, and `Fig4b.pdf`:
- Eq. `\eqref{ising_model}` (lines 435–442) and Lemma `\ref{lemma:facts}` (lines 1819–1845):
  `pauliZSite`, `isingHamiltonian`, `isingEnergy`, `isingHamiltonian_eq_diagonal`,
  `isingEnergy_allZero`, `isingEnergy_allOne`, `isingEnergy_eq_neg_length_iff`,
  `isingEnergy_excited_ge`, `isingEnergy_singleFlip_one`, `hamiltonianSpectralGap`,
  `minEigenvalue_isingHamiltonian`, `hamiltonianSpectralGap_isingHamiltonian`.
- `Fig4a.pdf` and Section III.A (lines 379–387, 444–461):
  `ryWire`, `ryLayer`, `isingFullCircuitUnitary`, `isingFullJointState`, `isingFullAnsatzState`,
  `isingFullCircuitUnitary_zero_right`, `isingFullAnsatzState_zero_right`.
- `Fig4b.pdf` and Appendix B.5 (lines 379–387, 1745–1749):
  `cnotAncillaToFirst`, `cnotWire`, `cnotChainUpTo`, `isingCircuitUnitary`,
  `isingCircuitKet`, `isingJointState`, `isingAnsatzState`, `isingAnsatzState_eq_sum_single`,
  `isingAnsatzWeight`, `isingAnsatzState_eq_diagonal` (built on `QuantumInformation.rotYBool`,
  `QuantumInformation.proj0Bool`, and `QuantumInformation.controlledNot`).
- Eq. `\eqref{eq:Ising_Gibbs}` (line 441) and Appendix B.6 Eqs. `\eqref{eq:experiment:lambda:1}`–
  `\eqref{eq:experiment:lambda:2}` (lines 1791–1802):
  `cfc_diagonal_ofReal`, `gibbsDensity_diagonal_ofReal`, `two_mul_ground_boltzmann_ge`,
  `isingPartition_ge_of_seven_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_08797

open Matrix QuantumInformation
open scoped ComplexOrder Kronecker

/-! ### Section 1: Periodic Ising Chain Hamiltonian and Exact Spectral Gap -/

section IsingModel

/-- Computational-basis bit-string configurations of an `n`-qubit register. -/
abbrev QubitConfig (n : ℕ) : Type := Fin n → Bool

/-- Cardinality of the `n`-qubit computational basis is `2 ^ n`. -/
theorem card_qubitConfig (n : ℕ) : Fintype.card (QubitConfig n) = 2 ^ n := by simp

/-- The all-zero computational basis configuration `|0^n⟩`. -/
def allZeroConfig (n : ℕ) : QubitConfig n := fun _ ↦ false

theorem allZeroConfig_def (n : ℕ) : allZeroConfig n = fun _ ↦ false := by rfl
@[simp, grind =] theorem allZeroConfig_apply (n : ℕ) (i : Fin n) :
    allZeroConfig n i = false := by rfl

/-- The all-one computational basis configuration `|1^n⟩`. -/
def allOneConfig (n : ℕ) : QubitConfig n := fun _ ↦ true

theorem allOneConfig_def (n : ℕ) : allOneConfig n = fun _ ↦ true := by rfl
@[simp, grind =] theorem allOneConfig_apply (n : ℕ) (i : Fin n) :
    allOneConfig n i = true := by rfl

/-- For `n ≥ 1`, the all-zero and all-one basis configurations are distinct. -/
theorem allZeroConfig_ne_allOneConfig {n : ℕ} (hn : 1 ≤ n) :
    allZeroConfig n ≠ allOneConfig n := fun h ↦ by simpa using congrFun h ⟨0, hn⟩

/-- The configuration obtained from `allZeroConfig n` by flipping qubit `i` to `true`. -/
def singleFlipConfig (n : ℕ) (i : Fin n) : QubitConfig n := fun j ↦ decide (j = i)

theorem singleFlipConfig_def (n : ℕ) (i : Fin n) :
    singleFlipConfig n i = fun j ↦ decide (j = i) := by rfl
@[simp, grind =] theorem singleFlipConfig_apply (n : ℕ) (i j : Fin n) :
    singleFlipConfig n i j = decide (j = i) := by rfl

/-- Product of two spin eigenvalues: `bitSpin b₁ * bitSpin b₂` is `1` when `b₁ = b₂` and `-1`
otherwise. -/
theorem bitSpin_mul_bitSpin (b₁ b₂ : Bool) :
    bitSpin b₁ * bitSpin b₂ = if b₁ = b₂ then 1 else -1 := by
  cases b₁ <;> cases b₂ <;> simp

/-- Cyclic next site `(i + 1) mod L` on a ring of `L` sites. -/
def nextSite {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem nextSite_def {L : ℕ} (i : Fin L) :
    nextSite i = ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl
@[simp, grind =] theorem val_nextSite {L : ℕ} (i : Fin L) :
    (nextSite i).1 = (i.1 + 1) % L := by rfl

/-- Single-site Pauli-`Z` operator acting on wire `i` of an `n`-qubit register. -/
def pauliZSite (n : ℕ) (i : Fin n) : Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  diagonal fun x ↦ (bitSpin (x i) : ℂ)

theorem pauliZSite_def (n : ℕ) (i : Fin n) :
    pauliZSite n i = diagonal fun x ↦ (bitSpin (x i) : ℂ) := by rfl

@[simp, grind =] theorem pauliZSite_apply (n : ℕ) (i : Fin n) (x y : QubitConfig n) :
    pauliZSite n i x y = if x = y then (bitSpin (x i) : ℂ) else 0 := by
  rw [pauliZSite_def, diagonal_apply]

/-- `pauliZSite n i` acts as `QuantumInformation.pauliZBool` on wire `i` tensored with the
identity elsewhere. -/
theorem pauliZSite_mulVec_apply (n : ℕ) (i : Fin n) (ψ : QubitConfig n → ℂ)
    (x : QubitConfig n) :
    (pauliZSite n i *ᵥ ψ) x =
      ∑ b : Bool, pauliZBool (x i) b * ψ (Function.update x i b) := by
  rw [pauliZSite_def, mulVec_diagonal, Fintype.sum_eq_single (x i)]
  · rw [Function.update_eq_self]
    cases x i <;> simp
  · intro b hb; simp [Ne.symm hb]

/-- Periodic spin-`1/2` Ising chain Hamiltonian `H_B = - ∑ᵢ Z_{B,i} Z_{B,i+1}` on `L` qubits. -/
def isingHamiltonian (L : ℕ) : Matrix (QubitConfig L) (QubitConfig L) ℂ :=
  -∑ i : Fin L, pauliZSite L i * pauliZSite L (nextSite i)

theorem isingHamiltonian_def (L : ℕ) :
    isingHamiltonian L = -∑ i : Fin L, pauliZSite L i * pauliZSite L (nextSite i) := by rfl

/-- Computational-basis energy `- ∑ᵢ s(xᵢ) s(x_{i+1})` in the periodic Ising chain. -/
def isingEnergy (L : ℕ) (x : QubitConfig L) : ℝ :=
  -∑ i : Fin L, bitSpin (x i) * bitSpin (x (nextSite i))

theorem isingEnergy_def (L : ℕ) (x : QubitConfig L) :
    isingEnergy L x = -∑ i : Fin L, bitSpin (x i) * bitSpin (x (nextSite i)) := by rfl

/-- The periodic Ising chain Hamiltonian is diagonal in the computational basis with diagonal
entries `isingEnergy L x`. -/
theorem isingHamiltonian_eq_diagonal (L : ℕ) :
    isingHamiltonian L = diagonal fun x ↦ (isingEnergy L x : ℂ) := by
  rw [isingHamiltonian_def]
  ext x y
  rw [Matrix.neg_apply, Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [pauliZSite_def, isingEnergy_def, Complex.ofReal_sum]
  · simp [pauliZSite_def, hxy]

/-- The periodic Ising chain Hamiltonian is Hermitian. -/
theorem isingHamiltonian_isHermitian (L : ℕ) : (isingHamiltonian L).IsHermitian := by
  rw [isingHamiltonian_eq_diagonal]
  exact isHermitian_diagonal_iff.mpr fun x ↦ Complex.conj_ofReal _

/-- Every computational basis vector `Pi.single x 1` is an eigenvector of `isingHamiltonian L`
with eigenvalue `isingEnergy L x`. -/
theorem isingHamiltonian_mulVec_single (L : ℕ) (x : QubitConfig L) :
    isingHamiltonian L *ᵥ Pi.single x 1 = (isingEnergy L x : ℂ) • Pi.single x 1 := by
  ext y
  rw [isingHamiltonian_eq_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hyx : y = x <;> simp [hyx]

@[simp, grind =] theorem isingEnergy_allZero (L : ℕ) :
    isingEnergy L (allZeroConfig L) = -(L : ℝ) := by simp [isingEnergy_def]

@[simp, grind =] theorem isingEnergy_allOne (L : ℕ) :
    isingEnergy L (allOneConfig L) = -(L : ℝ) := by simp [isingEnergy_def]

theorem isingHamiltonian_mulVec_allZero (L : ℕ) :
    isingHamiltonian L *ᵥ Pi.single (allZeroConfig L) 1 =
      (-(L : ℂ)) • Pi.single (allZeroConfig L) 1 := by
  simpa using isingHamiltonian_mulVec_single L (allZeroConfig L)

theorem isingHamiltonian_mulVec_allOne (L : ℕ) :
    isingHamiltonian L *ᵥ Pi.single (allOneConfig L) 1 =
      (-(L : ℂ)) • Pi.single (allOneConfig L) 1 := by
  simpa using isingHamiltonian_mulVec_single L (allOneConfig L)

private def domainWalls (L : ℕ) (x : QubitConfig L) : Finset (Fin L) :=
  Finset.univ.filter fun i : Fin L ↦ x i ≠ x (nextSite i)

private lemma isingEnergy_eq_neg_length_add_two_card_domainWalls (L : ℕ) (x : QubitConfig L) :
    isingEnergy L x = -(L : ℝ) + 2 * ((domainWalls L x).card : ℝ) := by
  rw [isingEnergy_def, ← Finset.sum_neg_distrib]
  have hterm : ∀ i : Fin L,
      -(bitSpin (x i) * bitSpin (x (nextSite i))) =
        (-1 : ℝ) + (if i ∈ domainWalls L x then (1 : ℝ) else 0) * 2 := by
    intro i
    rw [bitSpin_mul_bitSpin]
    by_cases h : x i = x (nextSite i)
    · simp only [domainWalls, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h,
        not_true_eq_false, ↓reduceIte]
      norm_num
    · simp only [domainWalls, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h,
        not_false_eq_true, ↓reduceIte]
      norm_num
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp [mul_comm _ (2 : ℝ)]

/-- Every computational basis configuration has Ising energy at least `-L`. -/
theorem isingEnergy_ge_neg_length (L : ℕ) (x : QubitConfig L) :
    -(L : ℝ) ≤ isingEnergy L x := by
  rw [isingEnergy_eq_neg_length_add_two_card_domainWalls]
  have hnn : (0 : ℝ) ≤ 2 * ((domainWalls L x).card : ℝ) := by positivity
  linarith

/-- On a chain of length `L ≥ 1`, `isingEnergy L x = -L` iff `x = allZeroConfig L` or
`x = allOneConfig L`. -/
theorem isingEnergy_eq_neg_length_iff {L : ℕ} (hL : 1 ≤ L) (x : QubitConfig L) :
    isingEnergy L x = -(L : ℝ) ↔ x = allZeroConfig L ∨ x = allOneConfig L := by
  refine ⟨fun hE ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rw [isingEnergy_eq_neg_length_add_two_card_domainWalls] at hE
  have hemp : domainWalls L x = ∅ :=
    Finset.card_eq_zero.mp
      (Nat.cast_eq_zero.mp (by linarith : ((domainWalls L x).card : ℝ) = 0))
  have hstep : ∀ i : Fin L, x i = x (nextSite i) := fun i ↦ by
    by_contra hne
    have hmem : i ∈ domainWalls L x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    simp [hemp] at hmem
  have hind : ∀ (k : ℕ) (hk : k < L), x ⟨k, hk⟩ = x ⟨0, hL⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' := Nat.lt_of_succ_lt hk
      have hnext : nextSite ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      rw [← hnext, ← hstep ⟨k, hk'⟩, ih hk']
  cases h0 : x ⟨0, hL⟩
  · left; ext i; simp [hind i.1 i.2, h0]
  · right; ext i; simp [hind i.1 i.2, h0]

private lemma exists_transition_of_exists_vals {L : ℕ} {x : QubitConfig L} (v : Bool)
    (ha : ∃ a : Fin L, x a = v) (hb : ∃ b : Fin L, x b = !v) :
    ∃ i : Fin L, x i = v ∧ x (nextSite i) = !v := by
  rcases ha with ⟨a, ha⟩
  rcases hb with ⟨b, hb⟩
  have hL : 0 < L := Nat.zero_lt_of_lt a.isLt
  by_contra hall
  push Not at hall
  have hclosed : ∀ i : Fin L, x i = v → x (nextSite i) = v := fun i hi ↦ by
    have hne := hall i hi
    cases hnext : x (nextSite i) <;> cases v <;> simp_all
  have hshift : ∀ k : ℕ, x ⟨(a.1 + k) % L, Nat.mod_lt _ hL⟩ = v := by
    intro k
    induction k with
    | zero =>
      have ha_eq : (⟨(a.1 + 0) % L, Nat.mod_lt _ hL⟩ : Fin L) = a :=
        Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
      rwa [ha_eq]
    | succ k ih =>
      have hstep := hclosed ⟨(a.1 + k) % L, Nat.mod_lt _ hL⟩ ih
      have hnext : nextSite ⟨(a.1 + k) % L, Nat.mod_lt _ hL⟩ =
          ⟨(a.1 + (k + 1)) % L, Nat.mod_lt _ hL⟩ :=
        Fin.ext (by simp [nextSite, ← Nat.add_assoc, Nat.add_mod])
      rwa [hnext] at hstep
  have hreach := hshift (L - a.1 + b.1)
  have hidx : (⟨(a.1 + (L - a.1 + b.1)) % L, Nat.mod_lt _ hL⟩ : Fin L) = b := by
    apply Fin.ext
    dsimp only
    have hsum : a.1 + (L - a.1 + b.1) = L + b.1 := by have := a.isLt; omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]
  rw [hidx, hb] at hreach
  cases v <;> simp at hreach

/-- Every excited computational basis configuration (`x ≠ allZeroConfig L` and
`x ≠ allOneConfig L`) has energy at least `-L + 4`. -/
theorem isingEnergy_excited_ge {L : ℕ} {x : QubitConfig L}
    (hx₀ : x ≠ allZeroConfig L) (hx₁ : x ≠ allOneConfig L) :
    -(L : ℝ) + 4 ≤ isingEnergy L x := by
  have hex_true : ∃ a : Fin L, x a = true := by
    by_contra h; push Not at h
    exact hx₀ (funext fun i ↦ by cases hxi : x i <;> simp_all)
  have hex_false : ∃ b : Fin L, x b = false := by
    by_contra h; push Not at h
    exact hx₁ (funext fun i ↦ by cases hxi : x i <;> simp_all)
  obtain ⟨i, hi_true, hi_next⟩ := exists_transition_of_exists_vals true hex_true hex_false
  obtain ⟨j, hj_false, hj_next⟩ := exists_transition_of_exists_vals false hex_false hex_true
  have hi_mem : i ∈ domainWalls L x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi_true]; simpa using hi_next.symm⟩
  have hj_mem : j ∈ domainWalls L x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hj_false]; simpa using hj_next.symm⟩
  have hij : i ≠ j := fun h ↦ by subst h; rw [hi_true] at hj_false; simp at hj_false
  have hcard : (2 : ℝ) ≤ ((domainWalls L x).card : ℝ) := by
    exact_mod_cast Finset.one_lt_card.mpr ⟨i, hi_mem, j, hj_mem, hij⟩
  rw [isingEnergy_eq_neg_length_add_two_card_domainWalls]
  linarith

/-- Contiguous block configuration on `Fin L` with `true` on `[p, q]` (`1 ≤ p ≤ q < L`). -/
private def blockConfig (L p q : ℕ) : QubitConfig L :=
  fun i ↦ decide (p ≤ i.1 ∧ i.1 ≤ q)

private lemma domainWalls_blockConfig {L p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q < L) :
    domainWalls L (blockConfig L p q) = {⟨p - 1, by omega⟩, ⟨q, hq⟩} := by
  set i₀ : Fin L := ⟨p - 1, by omega⟩
  set i₁ : Fin L := ⟨q, hq⟩
  ext k
  simp only [domainWalls, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, blockConfig, ne_eq, decide_eq_decide]
  have hk_lt : k.1 < L := k.isLt
  constructor
  · intro hne
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk_lt) with hk_last | hk_not_last
    · have hnext : (nextSite k).1 = 0 := by
        dsimp [nextSite]; rw [show k.1 + 1 = L by omega, Nat.mod_self]
      have hk_in : p ≤ k.1 ∧ k.1 ≤ q := by
        by_contra hout; exact hne ⟨fun h ↦ absurd h hout, fun h ↦ by omega⟩
      right; apply Fin.ext; dsimp [i₁]; omega
    · have hnext : (nextSite k).1 = k.1 + 1 := by
        dsimp [nextSite]; exact Nat.mod_eq_of_lt (by omega)
      by_cases hk_p : k.1 = p - 1
      · left; exact Fin.ext hk_p
      · by_cases hk_q : k.1 = q
        · right; exact Fin.ext hk_q
        · exfalso; apply hne; rw [hnext]; omega
  · rintro (rfl | rfl)
    · have hnext : (nextSite i₀).1 = p := by
        dsimp [nextSite, i₀]; rw [show p - 1 + 1 = p by omega, Nat.mod_eq_of_lt (by omega)]
      intro hiff; rw [hnext] at hiff
      have hfalse : p ≤ i₀.1 ∧ i₀.1 ≤ q := hiff.mpr ⟨le_rfl, hpq⟩
      dsimp [i₀] at hfalse; omega
    · rcases eq_or_lt_of_le (show q + 1 ≤ L by omega) with hqL | hq_lt
      · have hnext : (nextSite i₁).1 = 0 := by
          dsimp [nextSite, i₁]; rw [hqL, Nat.mod_self]
        intro hiff; rw [hnext] at hiff
        have hfalse : p ≤ 0 ∧ 0 ≤ q := hiff.mp ⟨hpq, le_rfl⟩
        omega
      · have hnext : (nextSite i₁).1 = q + 1 := by
          dsimp [nextSite, i₁]; exact Nat.mod_eq_of_lt hq_lt
        intro hiff; rw [hnext] at hiff
        have hfalse : p ≤ q + 1 ∧ q + 1 ≤ q := hiff.mp ⟨hpq, le_rfl⟩
        omega

private lemma isingEnergy_blockConfig {L p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q < L) :
    isingEnergy L (blockConfig L p q) = -(L : ℝ) + 4 := by
  have hne : (⟨p - 1, by omega⟩ : Fin L) ≠ ⟨q, hq⟩ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp at hval; omega
  rw [isingEnergy_eq_neg_length_add_two_card_domainWalls, domainWalls_blockConfig hp hpq hq,
    Finset.card_pair hne]
  norm_num

private lemma isingEnergy_not (L : ℕ) (x : QubitConfig L) :
    isingEnergy L (fun i ↦ !x i) = isingEnergy L x := by
  have hdom : domainWalls L (fun i ↦ !x i) = domainWalls L x := by ext i; simp [domainWalls]
  simp only [isingEnergy_eq_neg_length_add_two_card_domainWalls, hdom]

/-- For `L ≥ 2`, flipping site `1` (`singleFlipConfig L ⟨1, _⟩`) produces a first-excited
configuration of energy `-L + 4`. -/
theorem isingEnergy_singleFlip_one {L : ℕ} (hL : 2 ≤ L) :
    isingEnergy L (singleFlipConfig L ⟨1, hL⟩) = -(L : ℝ) + 4 := by
  have heq : singleFlipConfig L ⟨1, hL⟩ = blockConfig L 1 1 := by
    ext i; simp only [singleFlipConfig_apply, blockConfig, Fin.ext_iff, decide_eq_decide]; omega
  rw [heq, isingEnergy_blockConfig le_rfl le_rfl hL]

/-- Distinct-eigenvalue spectral gap of a Hermitian matrix `H`: the difference between the
smallest eigenvalue strictly above `hH.minEigenvalue` and `hH.minEigenvalue` (or `0` when all
eigenvalues of `H` coincide). -/
def hamiltonianSpectralGap {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) : ℝ :=
  let excited := (Finset.univ.image hH.eigenvalues).erase hH.minEigenvalue
  if h : excited.Nonempty then excited.min' h - hH.minEigenvalue else 0

theorem hamiltonianSpectralGap_def {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Nonempty m] {H : Matrix m m 𝕜} (hH : H.IsHermitian) :
    hamiltonianSpectralGap hH =
      let excited := (Finset.univ.image hH.eigenvalues).erase hH.minEigenvalue
      if h : excited.Nonempty then excited.min' h - hH.minEigenvalue else 0 := by rfl

private lemma range_eigenvalues_eq_of_eq_diagonal {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {H : Matrix m m 𝕜} (hH : H.IsHermitian) (d : m → ℝ)
    (hEq : H = diagonal fun i ↦ (d i : 𝕜)) :
    Set.range hH.eigenvalues = Set.range d := by
  let U : Matrix m m 𝕜 := hH.eigenvectorUnitary
  have hDU : H * U = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U :=
      hH.spectral_theorem
    calc H * U = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (star U * U) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
          rw [Unitary.coe_star_mul_self, mul_one]
  have hentry (x i : m) : (d x : 𝕜) * U x i = (hH.eigenvalues i : 𝕜) * U x i := by
    have h : ((diagonal fun j ↦ (d j : 𝕜)) * U) x i =
        ((U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix m m 𝕜) x i) := by
      rw [← hEq]
      exact congrFun (congrFun hDU x) i
    simpa only [diagonal_mul, mul_diagonal, Function.comp_apply, mul_comm (U x i)] using h
  ext μ
  constructor
  · rintro ⟨i, rfl⟩
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hex : ∃ x : m, U x i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (star U * U) i i = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun x _ ↦ by simp [hall x]
      rw [hUU, Matrix.one_apply_eq] at h0
      exact one_ne_zero h0
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, RCLike.ofReal_injective (mul_right_cancel₀ hx (hentry x i))⟩
  · rintro ⟨x, rfl⟩
    have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
    have hex : ∃ i : m, U x i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (U * star U) x x = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      rw [hUU', Matrix.one_apply_eq] at h0
      exact one_ne_zero h0
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, RCLike.ofReal_injective (mul_right_cancel₀ hi (hentry x i)).symm⟩

private lemma range_eigenvalues_isingHamiltonian (L : ℕ) :
    Set.range (isingHamiltonian_isHermitian L).eigenvalues = Set.range (isingEnergy L) :=
  range_eigenvalues_eq_of_eq_diagonal (isingHamiltonian_isHermitian L) (isingEnergy L)
    (isingHamiltonian_eq_diagonal L)

/-- Minimum eigenvalue of `isingHamiltonian L` is `-L`. -/
@[simp, grind =] theorem minEigenvalue_isingHamiltonian (L : ℕ) :
    (isingHamiltonian_isHermitian L).minEigenvalue = -(L : ℝ) := by
  have hleast := (isingHamiltonian_isHermitian L).isLeast_range_eigenvalues_minEigenvalue
  rw [range_eigenvalues_isingHamiltonian L] at hleast
  exact hleast.unique ⟨⟨allZeroConfig L, isingEnergy_allZero L⟩,
    by rintro _ ⟨x, rfl⟩; exact isingEnergy_ge_neg_length L x⟩

/-- For all `L ≥ 2`, the spectral gap of the periodic Ising chain Hamiltonian is `4`. -/
theorem hamiltonianSpectralGap_isingHamiltonian {L : ℕ} (hL : 2 ≤ L) :
    hamiltonianSpectralGap (isingHamiltonian_isHermitian L) = 4 := by
  have himg : Finset.univ.image (isingHamiltonian_isHermitian L).eigenvalues =
      Finset.univ.image (isingEnergy L) := by
    apply Finset.coe_inj.mp
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      range_eigenvalues_isingHamiltonian L
  rw [hamiltonianSpectralGap_def, himg, minEigenvalue_isingHamiltonian]
  set excited : Finset ℝ := (Finset.univ.image (isingEnergy L)).erase (-(L : ℝ))
  have hwit_mem : -(L : ℝ) + 4 ∈ excited :=
    Finset.mem_erase.mpr ⟨by linarith,
      Finset.mem_image.mpr ⟨singleFlipConfig L ⟨1, hL⟩, Finset.mem_univ _,
        isingEnergy_singleFlip_one hL⟩⟩
  have hne : excited.Nonempty := ⟨-(L : ℝ) + 4, hwit_mem⟩
  simp only [hne, ↓reduceDIte]
  have hle : excited.min' hne ≤ -(L : ℝ) + 4 := Finset.min'_le excited _ hwit_mem
  have hge : -(L : ℝ) + 4 ≤ excited.min' hne := by
    refine (Finset.le_min'_iff excited hne).mpr fun y hy ↦ ?_
    obtain ⟨hy_ne, hy_img⟩ := Finset.mem_erase.mp hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy_img
    exact isingEnergy_excited_ge (fun h ↦ hy_ne (by simp [h])) (fun h ↦ hy_ne (by simp [h]))
  linarith

end IsingModel

/-! ### Section 2: Multi-Parameter and One-Parameter Ising Circuits and Partial Trace -/

section IsingCircuits

private lemma rotYBool_zero : rotYBool 0 = 1 := by
  ext a b; cases a <;> cases b <;> simp

private def wireUpdateEmbed {n : ℕ} (x : QubitConfig n) (i : Fin n) : Bool ↪ QubitConfig n where
  toFun b := Function.update x i b
  inj' b₁ b₂ h := by simpa using congrFun h i

private lemma wireUpdateEmbed_apply {n : ℕ} (x : QubitConfig n) (i : Fin n) (b : Bool) :
    wireUpdateEmbed x i b = Function.update x i b := rfl

/-- Single-wire Pauli-`Y` rotation gate acting as `QuantumInformation.rotYBool φ` on wire `i`
and as the identity on all other wires of an `n`-qubit register. -/
def ryWire (n : ℕ) (i : Fin n) (φ : ℝ) : Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  of fun x y ↦ if Function.update x i (y i) = y then rotYBool φ (x i) (y i) else 0

theorem ryWire_def (n : ℕ) (i : Fin n) (φ : ℝ) :
    ryWire n i φ =
      of fun x y ↦ if Function.update x i (y i) = y then rotYBool φ (x i) (y i) else 0 := by rfl

@[simp, grind =] theorem ryWire_apply (n : ℕ) (i : Fin n) (φ : ℝ) (x y : QubitConfig n) :
    ryWire n i φ x y =
      if Function.update x i (y i) = y then rotYBool φ (x i) (y i) else 0 := by rfl

@[simp, grind =] theorem ryWire_zero (n : ℕ) (i : Fin n) : ryWire n i 0 = 1 := by
  ext x y
  rw [ryWire_apply, rotYBool_zero]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [Matrix.one_apply_ne hxy]
    split_ifs with hupd
    · have hne : x i ≠ y i := fun hi ↦ hxy (by rw [← hupd, ← hi, Function.update_eq_self])
      exact Matrix.one_apply_ne hne
    · rfl

/-- `ryWire n i φ` acts as `QuantumInformation.rotYBool φ` on wire `i` tensored with the identity
elsewhere. -/
theorem ryWire_mulVec_apply (n : ℕ) (i : Fin n) (φ : ℝ) (ψ : QubitConfig n → ℂ)
    (x : QubitConfig n) :
    (ryWire n i φ *ᵥ ψ) x = ∑ b : Bool, rotYBool φ (x i) b * ψ (Function.update x i b) := by
  rw [mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (wireUpdateEmbed x i)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [wireUpdateEmbed_apply]
    simp
  · intro y _ hy
    have hne : Function.update x i (y i) ≠ y := fun h ↦
      hy (Finset.mem_map.mpr ⟨y i, Finset.mem_univ _, h⟩)
    simp [hne]

/-- `ryWire n i φ` is unitary for every wire `i` and angle `φ`. -/
theorem ryWire_mem_unitaryGroup (n : ℕ) (i : Fin n) (φ : ℝ) :
    ryWire n i φ ∈ unitaryGroup (QubitConfig n) ℂ := by
  have hry : (rotYBool φ)ᴴ * rotYBool φ = 1 :=
    mem_unitaryGroup_iff'.mp (rotYBool_mem_unitaryGroup φ)
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext x z
  rw [Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (wireUpdateEmbed x i)))]
  · rw [Finset.sum_map]
    by_cases hxz_off : Function.update x i (z i) = z
    · have hterm : ∀ b : Bool,
          ((ryWire n i φ)ᴴ x (wireUpdateEmbed x i b)) *
              ryWire n i φ (wireUpdateEmbed x i b) z =
            ((rotYBool φ)ᴴ (x i) b) * rotYBool φ b (z i) := by
        intro b
        rw [wireUpdateEmbed_apply, conjTranspose_apply, conjTranspose_apply, ryWire_apply,
          ryWire_apply]
        simp [hxz_off]
      simp_rw [hterm]
      have hmul := congrFun (congrFun hry (x i)) (z i)
      rw [Matrix.mul_apply] at hmul
      rw [hmul]
      by_cases hxz : x = z
      · subst hxz; simp
      · have hne : x i ≠ z i := fun hi ↦
          hxz (by rw [← hxz_off, ← hi, Function.update_eq_self])
        simp [hxz, hne]
    · refine (Finset.sum_eq_zero fun b _ ↦ ?_).trans ?_
      · rw [wireUpdateEmbed_apply, ryWire_apply]
        simp [hxz_off]
      · have hxz : x ≠ z := fun h ↦ hxz_off (by subst h; simp)
        simp [hxz]
  · intro y _ hy
    have hne : Function.update y i (x i) ≠ x := by
      intro h
      apply hy
      refine Finset.mem_map.mpr ⟨y i, Finset.mem_univ _, ?_⟩
      rw [wireUpdateEmbed_apply]
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · have hj := congrFun h j
        simpa [hji] using hj.symm
    rw [conjTranspose_apply, ryWire_apply]
    simp [hne]

/-- Product layer of single-qubit Pauli-`Y` rotations across all `n` wires of register `B`. -/
def ryLayer (n : ℕ) (φ : Fin n → ℝ) : Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  (List.finRange n).foldr (fun i acc ↦ ryWire n i (φ i) * acc) 1

theorem ryLayer_def (n : ℕ) (φ : Fin n → ℝ) :
    ryLayer n φ = (List.finRange n).foldr (fun i acc ↦ ryWire n i (φ i) * acc) 1 := by rfl

/-- `ryLayer n φ` is unitary for every parameter vector `φ : Fin n → ℝ`. -/
theorem ryLayer_mem_unitaryGroup (n : ℕ) (φ : Fin n → ℝ) :
    ryLayer n φ ∈ unitaryGroup (QubitConfig n) ℂ := by
  rw [ryLayer_def]
  suffices ∀ l : List (Fin n),
      l.foldr (fun i acc ↦ ryWire n i (φ i) * acc) 1 ∈ unitaryGroup (QubitConfig n) ℂ from
    this (List.finRange n)
  intro l
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons i tl ih => exact Submonoid.mul_mem _ (ryWire_mem_unitaryGroup n i (φ i)) ih

@[simp, grind =] theorem ryLayer_zero (n : ℕ) : ryLayer n 0 = 1 := by
  rw [ryLayer_def]
  suffices ∀ l : List (Fin n),
      l.foldr (fun i acc ↦ ryWire n i ((0 : Fin n → ℝ) i) * acc) 1 = 1 from
    this (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons i tl ih => rw [List.foldr_cons, Pi.zero_apply, ryWire_zero, one_mul, ih]

private def wireSplitEquiv {n : ℕ} (t : Fin n) :
    QubitConfig n ≃ ({j : Fin n // j ≠ t} → Bool) × Bool where
  toFun x := (fun j ↦ x j.1, x t)
  invFun p j := if h : j = t then p.2 else p.1 ⟨j, h⟩
  left_inv x := funext fun j ↦ by
    by_cases hj : j = t
    · subst hj; simp
    · simp [hj]
  right_inv p := Prod.ext (funext fun ⟨j, hj⟩ ↦ by simp [hj]) (by simp)

private def ancillaSplitEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Bool × QubitConfig n) ≃ (Bool × ({j : Fin n // j ≠ ⟨0, hn⟩} → Bool)) × Bool :=
  (Equiv.prodCongr (Equiv.refl Bool) (wireSplitEquiv ⟨0, hn⟩)).trans
    (Equiv.prodAssoc _ _ _).symm

private lemma reindex_mulVec_single_of_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) {x y : β} {z : α}
    (hM : M *ᵥ Pi.single (e.symm x) 1 = Pi.single z 1) (hy : e z = y) :
    M.reindex e e *ᵥ Pi.single x 1 = Pi.single y 1 := by
  subst hy
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have hcomp : Pi.single x (1 : ℂ) ∘ e = Pi.single (e.symm x) 1 := by
    ext a; simp [Pi.single_apply, e.eq_symm_apply]
  rw [Equiv.symm_symm, hcomp, Function.comp_def, hM]
  ext w; simp [Pi.single_apply, e.symm_apply_eq]

private lemma mulVec_single_one_apply {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℂ) (j : β) (i : α) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single j (fun k hk ↦ by simp [hk])]
  simp

/-- Controlled-NOT gate from ancilla `A` (`Bool`) to the first system qubit `B_0` (`n ≥ 1`),
built from `QuantumInformation.controlledNot` via coordinate reindexing. -/
def cnotAncillaToFirst (n : ℕ) (hn : 1 ≤ n) :
    Matrix (Bool × QubitConfig n) (Bool × QubitConfig n) ℂ :=
  (controlledNot fun s : Bool × ({j : Fin n // j ≠ ⟨0, hn⟩} → Bool) ↦ s.1 = true).reindex
    (ancillaSplitEquiv hn).symm (ancillaSplitEquiv hn).symm

private lemma cnotAncillaToFirst_mulVec_single (n : ℕ) (hn : 1 ≤ n)
    (q : Bool × QubitConfig n) :
    cnotAncillaToFirst n hn *ᵥ Pi.single q 1 =
      Pi.single (q.1, Function.update q.2 ⟨0, hn⟩ (bne q.1 (q.2 ⟨0, hn⟩))) 1 := by
  rw [cnotAncillaToFirst]
  refine reindex_mulVec_single_of_eq (ancillaSplitEquiv hn).symm _
    (z := ((q.1, fun j ↦ q.2 j.1), if q.1 = true then !(q.2 ⟨0, hn⟩) else q.2 ⟨0, hn⟩)) ?_ ?_
  · have hcn := controlledNot_mulVec_single
      (fun s : Bool × ({j : Fin n // j ≠ ⟨0, hn⟩} → Bool) ↦ s.1 = true)
      (q.1, fun j ↦ q.2 j.1) (q.2 ⟨0, hn⟩)
    have hsymm : (ancillaSplitEquiv hn).symm.symm q =
        ((q.1, fun j ↦ q.2 j.1), q.2 ⟨0, hn⟩) := rfl
    rw [hsymm]
    exact hcn
  · refine Prod.ext rfl (funext fun j ↦ ?_)
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; cases q.1 <;> simp [ancillaSplitEquiv, wireSplitEquiv]
    · simp [ancillaSplitEquiv, wireSplitEquiv, hj]

theorem cnotAncillaToFirst_def (n : ℕ) (hn : 1 ≤ n) :
    cnotAncillaToFirst n hn =
      of fun p q ↦
        if p = (q.1, Function.update q.2 ⟨0, hn⟩ (bne q.1 (q.2 ⟨0, hn⟩))) then 1 else 0 := by
  ext p q
  rw [← mulVec_single_one_apply (cnotAncillaToFirst n hn) q p,
    cnotAncillaToFirst_mulVec_single, of_apply, Pi.single_apply, eq_comm]

theorem cnotAncillaToFirst_mem_unitaryGroup (n : ℕ) (hn : 1 ≤ n) :
    cnotAncillaToFirst n hn ∈ unitaryGroup (Bool × QubitConfig n) ℂ :=
  (reindex_mem_unitaryGroup_iff (ancillaSplitEquiv hn).symm _).mpr
    (controlledNot_mem_unitaryGroup _)

/-- Two-qubit CNOT gate on `QubitConfig n` with control wire `c` and target wire `t`,
built for `c ≠ t` from `QuantumInformation.controlledNot` via coordinate reindexing. -/
def cnotWire (n : ℕ) (c t : Fin n) : Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  if hct : c = t then 1
  else
    (controlledNot fun r : {j : Fin n // j ≠ t} → Bool ↦ r ⟨c, hct⟩ = true).reindex
      (wireSplitEquiv t).symm (wireSplitEquiv t).symm

private lemma cnotWire_mulVec_single {n : ℕ} {c t : Fin n} (hct : c ≠ t) (y : QubitConfig n) :
    cnotWire n c t *ᵥ Pi.single y 1 =
      Pi.single (Function.update y t (bne (y c) (y t))) 1 := by
  simp only [cnotWire, hct, ↓reduceDIte]
  refine reindex_mulVec_single_of_eq (wireSplitEquiv t).symm _
    (z := (fun j ↦ y j.1, if y c = true then !(y t) else y t)) ?_ ?_
  · have hcn := controlledNot_mulVec_single
      (fun r : {j : Fin n // j ≠ t} → Bool ↦ r ⟨c, hct⟩ = true)
      (fun j ↦ y j.1) (y t)
    have hsymm : (wireSplitEquiv t).symm.symm y = (fun j ↦ y j.1, y t) := rfl
    rw [hsymm]
    exact hcn
  · ext j
    by_cases hj : j = t
    · subst hj; cases y c <;> simp [wireSplitEquiv]
    · simp [wireSplitEquiv, hj]

theorem cnotWire_def (n : ℕ) (c t : Fin n) :
    cnotWire n c t =
      if c = t then 1
      else of fun x y ↦ if x = Function.update y t (bne (y c) (y t)) then 1 else 0 := by
  by_cases hct : c = t
  · simp [cnotWire, hct]
  · simp only [hct, ↓reduceIte]
    ext x y
    rw [← mulVec_single_one_apply (cnotWire n c t) y x, cnotWire_mulVec_single hct, of_apply,
      Pi.single_apply, eq_comm]

theorem cnotWire_mem_unitaryGroup (n : ℕ) (c t : Fin n) :
    cnotWire n c t ∈ unitaryGroup (QubitConfig n) ℂ := by
  rw [cnotWire]
  split_ifs with hct
  · exact Submonoid.one_mem _
  · exact (reindex_mem_unitaryGroup_iff (wireSplitEquiv t).symm _).mpr
      (controlledNot_mem_unitaryGroup _)

/-- Cascade of nearest-neighbour CNOT gates `CNOT(0 → 1), ..., CNOT((k-1) → k)` for `k < n`. -/
def cnotChainUpTo (n : ℕ) : ∀ k : ℕ, k < n → Matrix (QubitConfig n) (QubitConfig n) ℂ
  | 0, _ => 1
  | k + 1, hk =>
      cnotWire n ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ *
        cnotChainUpTo n k (Nat.lt_of_succ_lt hk)

@[simp, grind =] theorem cnotChainUpTo_zero (n : ℕ) (h0 : 0 < n) :
    cnotChainUpTo n 0 h0 = 1 := by rfl

theorem cnotChainUpTo_succ (n k : ℕ) (hk : k + 1 < n) :
    cnotChainUpTo n (k + 1) hk =
      cnotWire n ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ *
        cnotChainUpTo n k (Nat.lt_of_succ_lt hk) := by rfl

theorem cnotChainUpTo_mem_unitaryGroup (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n), cnotChainUpTo n k hk ∈ unitaryGroup (QubitConfig n) ℂ
  | 0, _ => Submonoid.one_mem _
  | k + 1, hk =>
      Submonoid.mul_mem _ (cnotWire_mem_unitaryGroup n _ _)
        (cnotChainUpTo_mem_unitaryGroup n k (Nat.lt_of_succ_lt hk))

private lemma kronecker_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ unitaryGroup α ℂ) (hV : V ∈ unitaryGroup β ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (α × β) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU hV ⊢
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

/-- Full `(1 + n)`-qubit circuit unitary of the one-parameter Ising ansatz. -/
def isingCircuitUnitary (n : ℕ) (θ : ℝ) :
    Matrix (Bool × QubitConfig n) (Bool × QubitConfig n) ℂ :=
  if hn : 1 ≤ n then
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ cnotChainUpTo n (n - 1) (Nat.sub_lt hn Nat.one_pos)) *
      cnotAncillaToFirst n hn *
      (rotYBool θ ⊗ₖ (1 : Matrix (QubitConfig n) (QubitConfig n) ℂ))
  else
    rotYBool θ ⊗ₖ (1 : Matrix (QubitConfig n) (QubitConfig n) ℂ)

theorem isingCircuitUnitary_def (n : ℕ) (θ : ℝ) :
    isingCircuitUnitary n θ =
      if hn : 1 ≤ n then
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ cnotChainUpTo n (n - 1) (Nat.sub_lt hn Nat.one_pos)) *
          cnotAncillaToFirst n hn *
          (rotYBool θ ⊗ₖ (1 : Matrix (QubitConfig n) (QubitConfig n) ℂ))
      else
        rotYBool θ ⊗ₖ (1 : Matrix (QubitConfig n) (QubitConfig n) ℂ) := by rfl

theorem isingCircuitUnitary_mem_unitaryGroup (n : ℕ) (θ : ℝ) :
    isingCircuitUnitary n θ ∈ unitaryGroup (Bool × QubitConfig n) ℂ := by
  rw [isingCircuitUnitary_def]
  split_ifs with hn
  · refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (cnotAncillaToFirst_mem_unitaryGroup n hn))
      (kronecker_mem_unitaryGroup (rotYBool_mem_unitaryGroup θ) (Submonoid.one_mem _))
    exact kronecker_mem_unitaryGroup (Submonoid.one_mem _) (cnotChainUpTo_mem_unitaryGroup n _ _)
  · exact kronecker_mem_unitaryGroup (rotYBool_mem_unitaryGroup θ) (Submonoid.one_mem _)

/-- Full `(1 + n)`-qubit circuit unitary of the `(1 + n)`-parameter Ising ansatz: single-qubit
Pauli-`Y` rotations `R_y(θA)` on ancilla `A` and `ryLayer n θB` across register `B`, followed by
the nearest-neighbour CNOT cascade from `A` through `B`. -/
def isingFullCircuitUnitary (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    Matrix (Bool × QubitConfig n) (Bool × QubitConfig n) ℂ :=
  if hn : 1 ≤ n then
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ cnotChainUpTo n (n - 1) (Nat.sub_lt hn Nat.one_pos)) *
      cnotAncillaToFirst n hn *
      (rotYBool θA ⊗ₖ ryLayer n θB)
  else
    rotYBool θA ⊗ₖ ryLayer n θB

theorem isingFullCircuitUnitary_def (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    isingFullCircuitUnitary n θA θB =
      if hn : 1 ≤ n then
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ cnotChainUpTo n (n - 1) (Nat.sub_lt hn Nat.one_pos)) *
          cnotAncillaToFirst n hn *
          (rotYBool θA ⊗ₖ ryLayer n θB)
      else
        rotYBool θA ⊗ₖ ryLayer n θB := by rfl

/-- `isingFullCircuitUnitary n θA θB` is unitary for all parameters `θA` and `θB`. -/
theorem isingFullCircuitUnitary_mem_unitaryGroup (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    isingFullCircuitUnitary n θA θB ∈ unitaryGroup (Bool × QubitConfig n) ℂ := by
  rw [isingFullCircuitUnitary_def]
  split_ifs with hn
  · refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ (cnotAncillaToFirst_mem_unitaryGroup n hn))
      (kronecker_mem_unitaryGroup (rotYBool_mem_unitaryGroup θA) (ryLayer_mem_unitaryGroup n θB))
    exact kronecker_mem_unitaryGroup (Submonoid.one_mem _) (cnotChainUpTo_mem_unitaryGroup n _ _)
  · exact kronecker_mem_unitaryGroup (rotYBool_mem_unitaryGroup θA)
      (ryLayer_mem_unitaryGroup n θB)

/-- When all system-`B` rotation angles vanish (`θB = 0`), the `(1 + n)`-parameter Ising circuit
reduces identically to the one-parameter Ising circuit `isingCircuitUnitary n θA`. -/
@[simp, grind =] theorem isingFullCircuitUnitary_zero_right (n : ℕ) (θA : ℝ) :
    isingFullCircuitUnitary n θA 0 = isingCircuitUnitary n θA := by
  rw [isingFullCircuitUnitary_def, isingCircuitUnitary_def, ryLayer_zero]

/-- Output pure state vector `|ψ(θ)⟩_{AB} = U(θ) |0⟩_A |0^n⟩_B` of the one-parameter circuit. -/
def isingCircuitKet (n : ℕ) (θ : ℝ) : Bool × QubitConfig n → ℂ :=
  isingCircuitUnitary n θ *ᵥ Pi.single (false, allZeroConfig n) 1

theorem isingCircuitKet_def (n : ℕ) (θ : ℝ) :
    isingCircuitKet n θ =
      isingCircuitUnitary n θ *ᵥ Pi.single (false, allZeroConfig n) 1 := by rfl

private def prefixOnes (n m : ℕ) : QubitConfig n := fun j ↦ decide (j.1 < m)

private lemma cnotChainUpTo_mulVec_allZero (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n),
      cnotChainUpTo n k hk *ᵥ Pi.single (allZeroConfig n) 1 = Pi.single (allZeroConfig n) 1
  | 0, _ => by rw [cnotChainUpTo_zero, one_mulVec]
  | k + 1, hk => by
    rw [cnotChainUpTo_succ, ← mulVec_mulVec, cnotChainUpTo_mulVec_allZero n k]
    have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    rw [cnotWire_mulVec_single hne]
    congr 1; ext j; by_cases hj : j = ⟨k + 1, hk⟩ <;> simp [hj]

private lemma cnotChainUpTo_mulVec_prefixOnes (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n),
      cnotChainUpTo n k hk *ᵥ Pi.single (prefixOnes n 1) 1 = Pi.single (prefixOnes n (k + 1)) 1
  | 0, _ => by rw [cnotChainUpTo_zero, one_mulVec]
  | k + 1, hk => by
    rw [cnotChainUpTo_succ, ← mulVec_mulVec, cnotChainUpTo_mulVec_prefixOnes n k]
    have hne : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    rw [cnotWire_mulVec_single hne]
    congr 1; ext j
    by_cases hj : j = ⟨k + 1, hk⟩
    · subst hj; simp [prefixOnes]
    · have hj_ne : j.1 ≠ k + 1 := fun h ↦ hj (Fin.ext h)
      simp only [Function.update_of_ne hj, prefixOnes, decide_eq_decide]; omega

/-- For `n ≥ 1`, the circuit prepares `cos(θ/2) |0⟩_A |0^n⟩_B + sin(θ/2) |1⟩_A |1^n⟩_B`. -/
theorem isingCircuitKet_eq {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    isingCircuitKet n θ =
      (Real.cos (θ / 2) : ℂ) • Pi.single (false, allZeroConfig n) 1 +
        (Real.sin (θ / 2) : ℂ) • Pi.single (true, allOneConfig n) 1 := by
  rw [isingCircuitKet_def, isingCircuitUnitary_def]
  simp only [hn, ↓reduceDIte, Matrix.mul_assoc, ← mulVec_mulVec]
  have hry : (rotYBool θ ⊗ₖ (1 : Matrix (QubitConfig n) (QubitConfig n) ℂ)) *ᵥ
      Pi.single (false, allZeroConfig n) 1 =
      (Real.cos (θ / 2) : ℂ) • Pi.single (false, allZeroConfig n) 1 +
        (Real.sin (θ / 2) : ℂ) • Pi.single (true, allZeroConfig n) 1 := by
    ext ⟨a, x⟩
    rw [mulVec_single_one_apply, kroneckerMap_apply, Matrix.one_apply,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    cases a <;> by_cases hx : x = allZeroConfig n <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hx]
  have hcnotA_zero : cnotAncillaToFirst n hn *ᵥ Pi.single (false, allZeroConfig n) 1 =
      Pi.single (false, allZeroConfig n) 1 := by
    rw [cnotAncillaToFirst_mulVec_single]
    congr 1; refine Prod.ext rfl (funext fun j ↦ ?_)
    by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
  have hcnotA_one : cnotAncillaToFirst n hn *ᵥ Pi.single (true, allZeroConfig n) 1 =
      Pi.single (true, prefixOnes n 1) 1 := by
    rw [cnotAncillaToFirst_mulVec_single]
    congr 1; refine Prod.ext rfl (funext fun j ↦ ?_)
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [prefixOnes]
    · have hj0 : ¬ j.1 < 1 := by have : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); omega
      simp [hj, prefixOnes, hj0]
  have hkron_single (a : Bool) (y : QubitConfig n) :
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ cnotChainUpTo n (n - 1) (Nat.sub_lt hn Nat.one_pos)) *ᵥ
        Pi.single (a, y) 1 =
      fun p ↦ if p.1 = a then (cnotChainUpTo n (n - 1) (Nat.sub_lt hn Nat.one_pos) *ᵥ
        Pi.single y 1) p.2 else 0 := by
    ext ⟨b, z⟩
    rw [mulVec_single_one_apply, kroneckerMap_apply, Matrix.one_apply]
    by_cases hba : b = a <;> simp [hba, mulVec_single_one_apply]
  rw [hry, mulVec_add, mulVec_smul, mulVec_smul, hcnotA_zero, hcnotA_one,
    mulVec_add, mulVec_smul, mulVec_smul, hkron_single, hkron_single,
    cnotChainUpTo_mulVec_allZero, cnotChainUpTo_mulVec_prefixOnes]
  have hpref_n : prefixOnes n (n - 1 + 1) = allOneConfig n :=
    funext fun j ↦ by simp [prefixOnes, Nat.sub_add_cancel hn, j.isLt]
  rw [hpref_n]
  ext ⟨b, z⟩
  cases b <;> by_cases hz0 : z = allZeroConfig n <;> by_cases hz1 : z = allOneConfig n <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Pi.single_apply, hz0, hz1]

private lemma proj0Bool_kronecker_single_allZero (n : ℕ) :
    proj0Bool ⊗ₖ Matrix.single (allZeroConfig n) (allZeroConfig n) (1 : ℂ) =
      Matrix.single (false, allZeroConfig n) (false, allZeroConfig n) (1 : ℂ) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  cases a <;> cases b <;> simp [Matrix.single_apply, Prod.ext_iff, eq_comm]

private lemma single_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m] (x : m) :
    (Matrix.single x x (1 : ℂ)).IsDensityMatrix := by
  have heq : Matrix.single x x (1 : ℂ) = diagonal fun y ↦ if y = x then (1 : ℂ) else 0 := by
    ext a b
    simp only [Matrix.single_apply, diagonal_apply]
    by_cases ha : x = a <;> by_cases hb : x = b <;> subst_vars <;> simp_all [eq_comm]
  rw [isDensityMatrix_iff, heq]
  refine ⟨posSemidef_diagonal_iff.mpr fun p ↦ by split_ifs <;> simp, ?_⟩
  rw [trace_diagonal]; simp

/-- Output joint pure density matrix `|ψ(θ)⟩⟨ψ(θ)|_{AB}` of the `(1 + n)`-qubit circuit. -/
def isingJointState (n : ℕ) (θ : ℝ) :
    Matrix (Bool × QubitConfig n) (Bool × QubitConfig n) ℂ :=
  isingCircuitUnitary n θ *
    (proj0Bool ⊗ₖ Matrix.single (allZeroConfig n) (allZeroConfig n) 1) *
    (isingCircuitUnitary n θ)ᴴ

theorem isingJointState_def (n : ℕ) (θ : ℝ) :
    isingJointState n θ =
      isingCircuitUnitary n θ *
        (proj0Bool ⊗ₖ Matrix.single (allZeroConfig n) (allZeroConfig n) 1) *
        (isingCircuitUnitary n θ)ᴴ := by rfl

theorem isingJointState_apply (n : ℕ) (θ : ℝ) (p q : Bool × QubitConfig n) :
    isingJointState n θ p q = isingCircuitKet n θ p * star (isingCircuitKet n θ q) := by
  rw [isingJointState_def, proj0Bool_kronecker_single_allZero, Matrix.mul_apply,
    Fintype.sum_eq_single (false, allZeroConfig n)]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single (false, allZeroConfig n)]
    · have hk (r : Bool × QubitConfig n) :
          isingCircuitKet n θ r = isingCircuitUnitary n θ r (false, allZeroConfig n) := by
        rw [isingCircuitKet_def, mulVec_single_one_apply]
      simp [hk, conjTranspose_apply]
    · intro r hr; simp [hr.symm]
  · intro r hr
    have hzero : (isingCircuitUnitary n θ *
        Matrix.single (false, allZeroConfig n) (false, allZeroConfig n) (1 : ℂ)) p r = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun s _ ↦ by simp [hr.symm]
    rw [hzero, zero_mul]

/-- Output state `ρ_B(θ) = Tr_A (|ψ(θ)⟩⟨ψ(θ)|_{AB})` on register `B`. -/
def isingAnsatzState (n : ℕ) (θ : ℝ) : Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  partialTraceLeft (isingJointState n θ)

theorem isingAnsatzState_def (n : ℕ) (θ : ℝ) :
    isingAnsatzState n θ = partialTraceLeft (isingJointState n θ) := by rfl

theorem isingJointState_isDensityMatrix (n : ℕ) (θ : ℝ) :
    (isingJointState n θ).IsDensityMatrix := by
  rw [isingJointState_def, proj0Bool_kronecker_single_allZero]
  exact (single_isDensityMatrix _).conj_of_conjTranspose_mul_self
    (mem_unitaryGroup_iff'.mp (isingCircuitUnitary_mem_unitaryGroup n θ))

theorem isingAnsatzState_isDensityMatrix (n : ℕ) (θ : ℝ) :
    (isingAnsatzState n θ).IsDensityMatrix := by
  have hjoint := isingJointState_isDensityMatrix n θ
  rw [isDensityMatrix_iff]
  refine ⟨hjoint.posSemidef.partialTraceLeft, ?_⟩
  rw [isingAnsatzState_def, trace_partialTraceLeft, hjoint.trace]

/-- Output joint pure density matrix of the `(1 + n)`-parameter Ising circuit on `|0⟩_A |0^n⟩_B`. -/
def isingFullJointState (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    Matrix (Bool × QubitConfig n) (Bool × QubitConfig n) ℂ :=
  isingFullCircuitUnitary n θA θB *
    (proj0Bool ⊗ₖ Matrix.single (allZeroConfig n) (allZeroConfig n) 1) *
    (isingFullCircuitUnitary n θA θB)ᴴ

theorem isingFullJointState_def (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    isingFullJointState n θA θB =
      isingFullCircuitUnitary n θA θB *
        (proj0Bool ⊗ₖ Matrix.single (allZeroConfig n) (allZeroConfig n) 1) *
        (isingFullCircuitUnitary n θA θB)ᴴ := by rfl

theorem isingFullJointState_isDensityMatrix (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    (isingFullJointState n θA θB).IsDensityMatrix := by
  rw [isingFullJointState_def, proj0Bool_kronecker_single_allZero]
  exact (single_isDensityMatrix _).conj_of_conjTranspose_mul_self
    (mem_unitaryGroup_iff'.mp (isingFullCircuitUnitary_mem_unitaryGroup n θA θB))

@[simp, grind =] theorem isingFullJointState_zero_right (n : ℕ) (θA : ℝ) :
    isingFullJointState n θA 0 = isingJointState n θA := by
  rw [isingFullJointState_def, isingJointState_def, isingFullCircuitUnitary_zero_right]

/-- Ancilla-traced output state on register `B` of the `(1 + n)`-parameter Ising circuit. -/
def isingFullAnsatzState (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    Matrix (QubitConfig n) (QubitConfig n) ℂ :=
  partialTraceLeft (isingFullJointState n θA θB)

theorem isingFullAnsatzState_def (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    isingFullAnsatzState n θA θB = partialTraceLeft (isingFullJointState n θA θB) := by rfl

theorem isingFullAnsatzState_isDensityMatrix (n : ℕ) (θA : ℝ) (θB : Fin n → ℝ) :
    (isingFullAnsatzState n θA θB).IsDensityMatrix := by
  have hjoint := isingFullJointState_isDensityMatrix n θA θB
  rw [isDensityMatrix_iff]
  refine ⟨hjoint.posSemidef.partialTraceLeft, ?_⟩
  rw [isingFullAnsatzState_def, trace_partialTraceLeft, hjoint.trace]

@[simp, grind =] theorem isingFullAnsatzState_zero_right (n : ℕ) (θA : ℝ) :
    isingFullAnsatzState n θA 0 = isingAnsatzState n θA := by
  rw [isingFullAnsatzState_def, isingAnsatzState_def, isingFullJointState_zero_right]

/-- Closed-form decomposition of the ancilla-traced output state for `n ≥ 1`:
`ρ_B(θ) = cos²(θ/2) |0^n⟩⟨0^n| + sin²(θ/2) |1^n⟩⟨1^n|`. -/
theorem isingAnsatzState_eq_sum_single {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    isingAnsatzState n θ =
      (Real.cos (θ / 2) ^ 2) •
          Matrix.single (allZeroConfig n) (allZeroConfig n) (1 : ℂ) +
        (Real.sin (θ / 2) ^ 2) •
          Matrix.single (allOneConfig n) (allOneConfig n) (1 : ℂ) := by
  have hne := allZeroConfig_ne_allOneConfig hn
  ext x y
  rw [isingAnsatzState_def, partialTraceLeft_apply, Fintype.sum_bool,
    isingJointState_apply, isingJointState_apply, isingCircuitKet_eq hn θ]
  by_cases hx0 : x = allZeroConfig n <;> by_cases hy0 : y = allZeroConfig n <;>
    by_cases hx1 : x = allOneConfig n <;> by_cases hy1 : y = allOneConfig n <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin,
      hx0, hy0, hx1, hy1, hne, hne.symm, Complex.real_smul, pow_two, eq_comm]

/-- Computational-basis diagonal probability weights of `isingAnsatzState n θ` (`n ≥ 1`). -/
def isingAnsatzWeight (n : ℕ) (θ : ℝ) (x : QubitConfig n) : ℝ :=
  if x = allZeroConfig n then Real.cos (θ / 2) ^ 2
  else if x = allOneConfig n then Real.sin (θ / 2) ^ 2
  else 0

theorem isingAnsatzWeight_def (n : ℕ) (θ : ℝ) (x : QubitConfig n) :
    isingAnsatzWeight n θ x =
      if x = allZeroConfig n then Real.cos (θ / 2) ^ 2
      else if x = allOneConfig n then Real.sin (θ / 2) ^ 2
      else 0 := by rfl

@[simp, grind =] theorem isingAnsatzWeight_allZero (n : ℕ) (θ : ℝ) :
    isingAnsatzWeight n θ (allZeroConfig n) = Real.cos (θ / 2) ^ 2 := by
  simp [isingAnsatzWeight_def]

@[simp, grind =] theorem isingAnsatzWeight_allOne {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    isingAnsatzWeight n θ (allOneConfig n) = Real.sin (θ / 2) ^ 2 := by
  simp [isingAnsatzWeight_def, (allZeroConfig_ne_allOneConfig hn).symm]

theorem isingAnsatzWeight_of_ne {n : ℕ} (θ : ℝ) {x : QubitConfig n}
    (hx₀ : x ≠ allZeroConfig n) (hx₁ : x ≠ allOneConfig n) :
    isingAnsatzWeight n θ x = 0 := by simp [isingAnsatzWeight_def, hx₀, hx₁]

theorem isingAnsatzWeight_nonneg (n : ℕ) (θ : ℝ) (x : QubitConfig n) :
    0 ≤ isingAnsatzWeight n θ x := by
  rw [isingAnsatzWeight_def]; split_ifs <;> positivity

/-- For `n ≥ 1`, `isingAnsatzState n θ` is diagonal with diagonal `isingAnsatzWeight n θ`. -/
theorem isingAnsatzState_eq_diagonal {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    isingAnsatzState n θ = diagonal fun x ↦ (isingAnsatzWeight n θ x : ℂ) := by
  rw [isingAnsatzState_eq_sum_single hn]
  have hne := allZeroConfig_ne_allOneConfig hn
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases hx0 : x = allZeroConfig n
    · subst hx0
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hne.symm, Complex.real_smul]
    · by_cases hx1 : x = allOneConfig n
      · subst hx1
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hne,
          isingAnsatzWeight_allOne hn, Complex.real_smul]
      · simp [isingAnsatzWeight_def, hx0, hx1, eq_comm]
  · have h0 : ¬(allZeroConfig n = x ∧ allZeroConfig n = y) := fun ⟨h1, h2⟩ ↦
      hxy (h1.symm.trans h2)
    have h1 : ¬(allOneConfig n = x ∧ allOneConfig n = y) := fun ⟨h1, h2⟩ ↦
      hxy (h1.symm.trans h2)
    simp [hxy, h0, h1]

end IsingCircuits

/-! ### Section 3: Diagonal Functional Calculus, Diagonal Gibbs State, and Partition Bounds -/

section DiagonalGibbsAndPartition

/-- Continuous functional calculus of a real diagonal matrix acts entrywise on the diagonal. -/
theorem cfc_diagonal_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    (f : ℝ → ℝ) (d : m → ℝ) :
    cfc f (diagonal fun i ↦ (d i : ℂ)) = diagonal fun i ↦ (f (d i) : ℂ) := by
  let D : Matrix m m ℂ := diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_iff.mpr fun j ↦ Complex.conj_ofReal _
  ext r i
  let V : Matrix m Unit ℂ := of fun s _ ↦ if s = i then 1 else 0
  let B : Matrix Unit Unit ℂ := algebraMap ℝ (Matrix Unit Unit ℂ) (d i)
  have hB_eq : B = (d i) • (1 : Matrix Unit Unit ℂ) := Algebra.algebraMap_eq_smul_one (d i)
  have hB : B.IsHermitian := hB_eq ▸ isHermitian_one.smul (IsSelfAdjoint.all (d i))
  have hDV : D * V = V * B := by
    ext s ⟨⟩
    rw [Matrix.mul_apply, Fintype.sum_eq_single s (fun t hts ↦ by simp [D, Ne.symm hts])]
    rw [hB_eq, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
    simp only [D, V, diagonal_apply, ↓reduceIte, of_apply]
    split_ifs with hsi
    · subst hsi; simp [Complex.real_smul]
    · simp
  have hcfc := congrFun (congrFun (hD.cfc_mul_eq_mul_cfc hB hDV f) r) ()
  have hcfcB : cfc f B = (f (d i)) • (1 : Matrix Unit Unit ℂ) := by
    change cfc f (algebraMap ℝ (Matrix Unit Unit ℂ) (d i)) = _
    rw [cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  rw [hcfcB] at hcfc
  have hlhs : (cfc f D * V) r () = cfc f D r i := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single i (fun t hti ↦ by simp [V, hti])]; simp [V]
  have hrhs : (V * ((f (d i)) • (1 : Matrix Unit Unit ℂ))) r () =
      diagonal (fun j ↦ (f (d j) : ℂ)) r i := by
    rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
    simp only [V, of_apply, diagonal_apply]
    split_ifs with hri <;> simp [hri, Complex.real_smul]
  rw [← hlhs, hcfc, hrhs]

/-- Von Neumann entropy of a real diagonal matrix equals the sum of `Real.negMulLog` over its
diagonal entries. -/
theorem vonNeumannEntropy_diagonal_ofReal (m : Type*) [Fintype m] [DecidableEq m]
    (d : m → ℝ) :
    (diagonal fun i ↦ (d i : ℂ)).vonNeumannEntropy = ∑ i, Real.negMulLog (d i) := by
  rw [vonNeumannEntropy_def, cfc_diagonal_ofReal, trace_diagonal, map_sum]; simp

/-- Sum over `QubitConfig n` (`n ≥ 1`) of a function supported on `{allZeroConfig n,
allOneConfig n}`. -/
theorem sum_two_configs {n : ℕ} (hn : 1 ≤ n) {f : QubitConfig n → ℝ}
    (hrest : ∀ x, x ≠ allZeroConfig n → x ≠ allOneConfig n → f x = 0) :
    ∑ x : QubitConfig n, f x = f (allZeroConfig n) + f (allOneConfig n) := by
  rw [← Finset.sum_subset (Finset.subset_univ ({allZeroConfig n, allOneConfig n} : Finset _)),
    Finset.sum_pair (allZeroConfig_ne_allOneConfig hn)]
  intro x _ hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact hrest x hx.1 hx.2

/-- For a diagonal Hamiltonian `diag(E)`, the Gibbs density matrix at temperature `β⁻¹` is
diagonal with normalized Boltzmann weights `exp(-β E(x)) / ∑_y exp(-β E(y))`. -/
theorem gibbsDensity_diagonal_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    (E : m → ℝ) (β : ℝ) :
    gibbsDensity (diagonal fun x ↦ (E x : ℂ)) β⁻¹ =
      diagonal fun x ↦ ((Real.exp (-β * E x) / ∑ y : m, Real.exp (-β * E y) : ℝ) : ℂ) := by
  set K : Matrix m m ℂ := -((β⁻¹)⁻¹ • diagonal fun x ↦ (E x : ℂ))
  have hK_eq : K = diagonal fun x ↦ ((-β * E x : ℝ) : ℂ) := by
    dsimp [K]; rw [inv_inv]
    ext x y; by_cases hxy : x = y <;> simp [hxy, Complex.real_smul]
  have hK_herm : K.IsHermitian := by
    rw [hK_eq]; exact isHermitian_diagonal_iff.mpr fun x ↦ Complex.conj_ofReal _
  have hexp : NormedSpace.exp K = diagonal fun x ↦ (Real.exp (-β * E x) : ℂ) := by
    rw [← hK_herm.cfc_exp, hK_eq, cfc_diagonal_ofReal Real.exp (fun x ↦ -β * E x)]
  rw [gibbsDensity_def]
  change (RCLike.re (NormedSpace.exp K).trace)⁻¹ • NormedSpace.exp K = _
  rw [hexp, trace_diagonal, map_sum]
  have hsum : (∑ y : m, RCLike.re (Real.exp (-β * E y) : ℂ)) = ∑ y : m, Real.exp (-β * E y) :=
    Finset.sum_congr rfl fun y _ ↦ Complex.ofReal_re _
  rw [hsum]
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [Complex.real_smul, div_eq_inv_mul]
  · simp [hxy]

/-- Spectral-gap lower bound on twice a doubly degenerate ground-state Boltzmann weight: if
`E(|0^n⟩) = E(|1^n⟩) = E₀` and every other configuration has energy at least `E₀ + Δ`, then for
`β ≥ 0`, `2 exp(-β E₀) / Z ≥ 1 / (1 + (2^n / 2 - 1) exp(-β Δ))`. -/
theorem two_mul_ground_boltzmann_ge {n : ℕ} (hn : 1 ≤ n) {E : QubitConfig n → ℝ}
    {E₀ Δ β : ℝ} (hβ : 0 ≤ β) (h₀ : E (allZeroConfig n) = E₀) (h₁ : E (allOneConfig n) = E₀)
    (hgap : ∀ x, x ≠ allZeroConfig n → x ≠ allOneConfig n → E₀ + Δ ≤ E x) :
    1 / (1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-β * Δ)) ≤
      2 * (Real.exp (-β * E₀) / ∑ x : QubitConfig n, Real.exp (-β * E x)) := by
  have hne := allZeroConfig_ne_allOneConfig hn
  let rest : Finset (QubitConfig n) :=
    (Finset.univ.erase (allZeroConfig n)).erase (allOneConfig n)
  have hmem₀ : allZeroConfig n ∈ (Finset.univ : Finset (QubitConfig n)) := Finset.mem_univ _
  have hmem₁ : allOneConfig n ∈ Finset.univ.erase (allZeroConfig n) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hZ_split : ∑ x : QubitConfig n, Real.exp (-β * E x) =
      2 * Real.exp (-β * E₀) + ∑ x ∈ rest, Real.exp (-β * E x) := by
    rw [← Finset.add_sum_erase _ _ hmem₀, ← Finset.add_sum_erase _ _ hmem₁, h₀, h₁]
    dsimp [rest]; ring
  have hrest_le : ∑ x ∈ rest, Real.exp (-β * E x) ≤
      (rest.card : ℝ) * Real.exp (-β * (E₀ + Δ)) := by
    refine (Finset.sum_le_card_nsmul rest (fun x ↦ Real.exp (-β * E x))
      (Real.exp (-β * (E₀ + Δ))) fun x hx ↦ ?_).trans_eq (by simp)
    have hx₁ : x ≠ allOneConfig n := (Finset.mem_erase.mp hx).1
    have hx₀ : x ≠ allZeroConfig n := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact Real.exp_le_exp.mpr (by nlinarith [hgap x hx₀ hx₁])
  have hcard_rest : (rest.card : ℝ) = (2 ^ n : ℝ) - 2 := by
    have hc1 : (Finset.univ.erase (allZeroConfig n)).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem hmem₀, Finset.card_univ, card_qubitConfig]
    have hc2 : rest.card = 2 ^ n - 1 - 1 := by
      dsimp [rest]; rw [Finset.card_erase_of_mem hmem₁, hc1]
    have hge2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    rw [hc2, show 2 ^ n - 1 - 1 = 2 ^ n - 2 by omega, Nat.cast_sub hge2]
    norm_num
  have hexp_split : Real.exp (-β * (E₀ + Δ)) = Real.exp (-β * E₀) * Real.exp (-β * Δ) := by
    rw [← Real.exp_add]; ring_nf
  have hZ_le : ∑ x : QubitConfig n, Real.exp (-β * E x) ≤
      Real.exp (-β * E₀) * (2 * (1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-β * Δ))) := by
    rw [hZ_split]; rw [hcard_rest, hexp_split] at hrest_le; linarith
  have hZ_pos : 0 < ∑ x : QubitConfig n, Real.exp (-β * E x) :=
    Finset.sum_pos (fun x _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hden_pos : 0 < 1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-β * Δ) := by
    have hge2 : (2 : ℝ) ≤ 2 ^ n := by
      have : (2 : ℕ) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      exact_mod_cast this
    have hnn : 0 ≤ ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-β * Δ) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  rw [div_le_iff₀ hden_pos]
  have hmul : 2 * (Real.exp (-β * E₀) / ∑ x, Real.exp (-β * E x)) *
      (1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-β * Δ)) =
      (Real.exp (-β * E₀) * (2 * (1 + ((2 ^ n : ℝ) / 2 - 1) * Real.exp (-β * Δ)))) /
        ∑ x, Real.exp (-β * E x) := by ring
  rw [hmul, le_div_iff₀ hZ_pos, one_mul]
  exact hZ_le

private def firstExcitedEmbed {n : ℕ} (_hn : 7 ≤ n) :
    (Bool × {pq : Fin 6 × Fin 6 // pq.1 ≤ pq.2}) ↪ QubitConfig n where
  toFun s :=
    let u := blockConfig n (s.2.1.1.1 + 1) (s.2.1.2.1 + 1)
    if s.1 then fun i ↦ !u i else u
  inj' := by
    rintro ⟨b₁, ⟨⟨p₁, q₁⟩, hpq₁⟩⟩ ⟨b₂, ⟨⟨p₂, q₂⟩, hpq₂⟩⟩ heq
    have hb : b₁ = b₂ := by
      have h0 := congrFun heq ⟨0, by omega⟩
      cases b₁ <;> cases b₂ <;> first | rfl | simp [blockConfig] at h0
    subst hb
    have hu : blockConfig n (p₁.1 + 1) (q₁.1 + 1) = blockConfig n (p₂.1 + 1) (q₂.1 + 1) := by
      ext i
      have hi := congrFun heq i
      dsimp only at hi
      cases b₁
      · exact hi
      · exact Bool.not_inj hi
    have hp : p₁ = p₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hi := congrFun hu ⟨p₁.1 + 1, by omega⟩
        have hpq₁' : p₁.1 ≤ q₁.1 := hpq₁
        simp only [blockConfig, decide_eq_decide] at hi; omega
      · have hi := congrFun hu ⟨p₂.1 + 1, by omega⟩
        have hpq₂' : p₂.1 ≤ q₂.1 := hpq₂
        simp only [blockConfig, decide_eq_decide] at hi; omega
    subst hp
    have hq : q₁ = q₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hi := congrFun hu ⟨q₂.1 + 1, by omega⟩
        have hpq₂' : p₁.1 ≤ q₂.1 := hpq₂
        simp only [blockConfig, decide_eq_decide] at hi; omega
      · have hi := congrFun hu ⟨q₁.1 + 1, by omega⟩
        have hpq₁' : p₁.1 ≤ q₁.1 := hpq₁
        simp only [blockConfig, decide_eq_decide] at hi; omega
    subst hq; rfl

private lemma firstExcitedEmbed_apply {n : ℕ} (hn : 7 ≤ n)
    (b : Bool) (pq : {pq : Fin 6 × Fin 6 // pq.1 ≤ pq.2}) :
    firstExcitedEmbed hn (b, pq) =
      let u := blockConfig n (pq.1.1.1 + 1) (pq.1.2.1 + 1)
      if b then fun i ↦ !u i else u := rfl

/-- Partition-function lower bound for `n ≥ 7`: accounting for the `2` ground states of energy
`-n` and `42` distinct single-domain-block first-excited configurations of energy `-n + 4` gives
`Z ≥ exp(n β) * (2 + 42 exp(-4 β))`. -/
theorem isingPartition_ge_of_seven_le {n : ℕ} (hn : 7 ≤ n) (β : ℝ) :
    Real.exp ((n : ℝ) * β) * (2 + 42 * Real.exp (-4 * β)) ≤
      ∑ x : QubitConfig n, Real.exp (-β * isingEnergy n x) := by
  let S₀ : Finset (QubitConfig n) := {allZeroConfig n, allOneConfig n}
  let S₁ : Finset (QubitConfig n) := Finset.univ.map (firstExcitedEmbed hn)
  have hE_S₁ : ∀ x ∈ S₁, isingEnergy n x = -(n : ℝ) + 4 := by
    intro x hx
    obtain ⟨⟨b, ⟨⟨p, q⟩, hpq⟩⟩, _, rfl⟩ := Finset.mem_map.mp hx
    have hblock : isingEnergy n (blockConfig n (p.1 + 1) (q.1 + 1)) = -(n : ℝ) + 4 :=
      isingEnergy_blockConfig (by omega) (Nat.add_le_add_right hpq 1) (by omega)
    rw [firstExcitedEmbed_apply]
    cases b <;> simp [isingEnergy_not, hblock]
  have hdisj : Disjoint S₀ S₁ := by
    refine Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_
    have hE₁ := hE_S₁ x hx₁
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx₀
    rcases hx₀ with rfl | rfl <;>
      simp only [isingEnergy_allZero, isingEnergy_allOne] at hE₁ <;>
      linarith
  have hcard_S₁ : S₁.card = 42 := by
    dsimp [S₁]; rw [Finset.card_map, Finset.card_univ]; decide
  have hsub : ∑ x ∈ S₀ ∪ S₁, Real.exp (-β * isingEnergy n x) ≤
      ∑ x : QubitConfig n, Real.exp (-β * isingEnergy n x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le
  rw [Finset.sum_union hdisj] at hsub
  have hsum₀ : ∑ x ∈ S₀, Real.exp (-β * isingEnergy n x) = 2 * Real.exp ((n : ℝ) * β) := by
    dsimp [S₀]
    rw [Finset.sum_pair (allZeroConfig_ne_allOneConfig (by omega)),
      isingEnergy_allZero, isingEnergy_allOne]
    ring_nf
  have hsum₁ : ∑ x ∈ S₁, Real.exp (-β * isingEnergy n x) =
      42 * (Real.exp ((n : ℝ) * β) * Real.exp (-4 * β)) := by
    have hcongr : ∑ x ∈ S₁, Real.exp (-β * isingEnergy n x) =
        ∑ _x ∈ S₁, Real.exp ((n : ℝ) * β + -4 * β) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hE_S₁ x hx]; congr 1; ring
    rw [hcongr, Finset.sum_const, hcard_S₁, nsmul_eq_mul, Real.exp_add]
    norm_num
  linarith

end DiagonalGibbsAndPartition

end Papers.arxiv_2005_08797
