module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelly Garion, Andrew W. Cross, "Synthesis
   of CNOT-Dihedral circuits with optimal number of two qubit gates", arXiv:2006.12042 (v1),
   https://arxiv.org/abs/2006.12042v1, DOI: https://doi.org/10.22331/q-2020-12-07-369. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12042.Gates
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.GroupTheory.OrderOfElement

/-!
# Dihedral, CNOT-Dihedral, and CS Identities and Group Definitions

Formalizes the group definitions and algebraic identities of `arXiv:2006.12042v1`:
- Single-qubit dihedral isomorphism `qubitDihedralSubgroup n m i ≃* DihedralGroup m` and order `2m`.
- The local dihedral subgroup `localDihedralGroup n m`, the $CS$-Dihedral subgroup
  `csDihedralGroup n m`, and the $n$-qubit CNOT-Dihedral group `cnotDihedralGroup n m`.
- The 11 Section 2 projective gate identities (, , ,
  , , , , , ,
  , , Eqs. (6)–(16) of the paper's 16 numbered equations).

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), Section 1 (lines 124–169, ,
) and Section 2 (lines 292–386, Eqs. (6)–(16) following Eqs. (1)–(5)).
-/

public section

namespace Papers.arxiv_2006_12042

section DihedralAndCommutation

private lemma projMk_diag_comm (n : ℕ) (φ₁ φ₂ : (Fin n → Bool) → Circle) :
    projMk n (permPhaseUnitary 1 φ₁) * projMk n (permPhaseUnitary 1 φ₂) =
      projMk n (permPhaseUnitary 1 φ₂) * projMk n (permPhaseUnitary 1 φ₁) := by
  rw [← projMk_mul, ← projMk_mul, permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul]
  congr 2
  ext x
  exact mul_comm _ _

lemma pT_comm (n m : ℕ) (i j : Fin n) : pT n m i * pT n m j = pT n m j * pT n m i := by
  rw [pT_def, pT_def, gateTU_def, gateTU_def]
  exact projMk_diag_comm n _ _

lemma pS_comm (n m : ℕ) (i j : Fin n) : pS n m i * pS n m j = pS n m j * pS n m i := by
  rw [pS_eq_pT_sq, pS_eq_pT_sq]
  exact Commute.pow_pow (pT_comm n m i j) 2 2

lemma pZ_comm (n : ℕ) (i j : Fin n) : pZ n i * pZ n j = pZ n j * pZ n i := by
  rw [pZ_def, pZ_def, gateZU_def, gateZU_def]
  exact projMk_diag_comm n _ _

lemma pT_comm_pZ (n m : ℕ) (i j : Fin n) : pT n m i * pZ n j = pZ n j * pT n m i := by
  rw [pT_def, pZ_def, gateTU_def, gateZU_def]
  exact projMk_diag_comm n _ _

lemma pX_comm (n : ℕ) (i j : Fin n) : pX n i * pX n j = pX n j * pX n i := by
  rw [pX_def, pX_def, gateXU_def, gateXU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul]
  congr 2
  ext x k
  simp only [Equiv.Perm.mul_apply, QuantumInformation.bitFlipEquiv_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hik : k = i
    · subst hik
      simp [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hij]
    · by_cases hjk : k = j
      · subst hjk
        simp [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ (Ne.symm hij)]
      · simp [QuantumInformation.bitFlip_ne _ hik, QuantumInformation.bitFlip_ne _ hjk]

lemma pX_pT_comm (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pX n i * pT n m j = pT n m j * pX n i := by
  rw [pX_def, pT_def, gateXU_def, gateTU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_ne x hij.symm]

lemma pX_pS_comm (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pX n i * pS n m j = pS n m j * pX n i := by
  rw [pS_eq_pT_sq, pow_two]
  calc pX n i * (pT n m j * pT n m j)
      = (pX n i * pT n m j) * pT n m j := by rw [mul_assoc]
    _ = (pT n m j * pX n i) * pT n m j := by rw [pX_pT_comm n m hij]
    _ = pT n m j * (pX n i * pT n m j) := by rw [mul_assoc]
    _ = (pT n m j * pT n m j) * pX n i := by rw [pX_pT_comm n m hij, mul_assoc]

lemma pX_pZ_comm (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pX n i * pZ n j = pZ n j * pX n i := by
  rw [pX_def, pZ_def, gateXU_def, gateZU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_ne x hij.symm]

/-- Inverse of $T_i(m)$: $T_i^\dagger = T_i^{m-1}$ in `projUnitary n` for `0 < m`. -/
lemma pT_inv_eq_pow {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    (pT n m i)⁻¹ = pT n m i ^ (m - 1) := by
  refine inv_eq_of_mul_eq_one_right ?_
  nth_rw 1 [← pow_one (pT n m i)]
  rw [← pow_add, Nat.add_sub_cancel' hm, pT_pow_self hm i]

/-- Dihedral conjugation relation: $X_i T_i X_i = T_i^{-1}$ in $PU(2^n)$. -/
lemma pX_pT_pX (n m : ℕ) (i : Fin n) :
    pX n i * pT n m i * pX n i = (pT n m i)⁻¹ := by
  rw [pX_def, pT_def, gateXU_def, gateTU_def, ← projMk_inv, permPhaseUnitary_inv,
    ← projMk_mul, ← projMk_mul, permPhaseUnitary_mul, permPhaseUnitary_mul, mul_one, inv_one]
  have hperm : QuantumInformation.bitFlipEquiv i * QuantumInformation.bitFlipEquiv i = 1 := by
    ext x k
    simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_bitFlip]
  rw [hperm, projMk_permPhaseUnitary_eq_iff]
  refine ⟨rfl, phaseRootCircle m, fun x ↦ ?_⟩
  cases hxi : x i <;> simp [QuantumInformation.bitFlipEquiv_apply,
    QuantumInformation.bitFlip_same, hxi]

/-- Dihedral reflection relation: $T_i X_i T_i = X_i$ in $PU(2^n)$. -/
lemma pT_pX_pT (n m : ℕ) (i : Fin n) :
    pT n m i * pX n i * pT n m i = pX n i := by
  rw [pT_def, pX_def, gateTU_def, gateXU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one,
    projMk_permPhaseUnitary_eq_iff]
  refine ⟨rfl, phaseRootCircle m, fun x ↦ ?_⟩
  cases hxi : x i <;> simp [QuantumInformation.bitFlipEquiv_apply,
    QuantumInformation.bitFlip_same, hxi]

/-- Dihedral conjugation relation: $T_i X_i T_i^{-1} = S_i X_i$ in $PU(2^n)$. -/
lemma pT_pX_pT_inv (n m : ℕ) (i : Fin n) :
    pT n m i * pX n i * (pT n m i)⁻¹ = pS n m i * pX n i := by
  have h1 : pT n m i * pX n i = pX n i * (pT n m i)⁻¹ := by
    have h := congrArg (fun g ↦ g * (pT n m i)⁻¹) (pT_pX_pT n m i)
    simpa [mul_assoc] using h
  calc pT n m i * pX n i * (pT n m i)⁻¹
      = pT n m i * (pX n i * (pT n m i)⁻¹) := by rw [mul_assoc]
    _ = pT n m i * (pT n m i * pX n i) := by rw [h1]
    _ = pS n m i * pX n i := by rw [← mul_assoc, ← pow_two, pS_eq_pT_sq]

lemma pX_pT_zpow_pX (n m : ℕ) (i : Fin n) (k : ℤ) :
    pX n i * pT n m i ^ k * pX n i = pT n m i ^ (-k) := by
  have hs : SemiconjBy (pX n i) (pT n m i) (pT n m i)⁻¹ := by
    rw [SemiconjBy]
    have h := congrArg (fun g ↦ g * pX n i) (pX_pT_pX n m i)
    simpa [mul_assoc, pX_mul_self] using h
  have hz := congrArg (fun g ↦ g * pX n i) (hs.zpow_right k).eq
  simpa [mul_assoc, pX_mul_self, inv_zpow, zpow_neg] using hz

lemma pT_zpow_pX (n m : ℕ) (i : Fin n) (k : ℤ) :
    pT n m i ^ k * pX n i = pX n i * pT n m i ^ (-k) := by
  have h := congrArg (fun g ↦ pX n i * g) (pX_pT_zpow_pX n m i k)
  rw [← mul_assoc, ← mul_assoc, pX_mul_self, one_mul] at h
  exact h

end DihedralAndCommutation

section CSAndCXIdentities

private lemma cnotPerm_fst {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    cnotPerm hij x i = x i := by
  rw [cnotPerm_apply]
  split_ifs
  · exact QuantumInformation.bitFlip_ne x hij
  · rfl

private lemma cnotPerm_snd {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    cnotPerm hij x j = xor (x i) (x j) := by
  rw [cnotPerm_apply]
  cases hxi : x i
  · simp
  · simp [QuantumInformation.bitFlip_same]

/-- Factorizations of $CS_{i,j}$: $CS_{i,j} = T_i T_j CX_{i,j} T_j^{-1} CX_{i,j} =
CX_{i,j} T_j^{-1} CX_{i,j} T_i T_j$. -/
theorem pCS_eq_forms (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCS n m hij = pT n m i * pT n m j * pCX n hij * (pT n m j)⁻¹ * pCX n hij ∧
      pCS n m hij = pCX n hij * (pT n m j)⁻¹ * pCX n hij * pT n m i * pT n m j := by
  have h1 : pCS n m hij = pT n m i * pT n m j * pCX n hij * (pT n m j)⁻¹ * pCX n hij := by
    simp only [pCS_def, gateCSU_def, projMk_mul, projMk_inv, pT_def, pCX_def]
  refine ⟨h1, ?_⟩
  have hconj : pCX n hij * (pT n m j)⁻¹ * pCX n hij =
      projMk n (permPhaseUnitary 1
        (fun x ↦ if xor (x i) (x j) then (phaseRootCircle m)⁻¹ else 1)) := by
    rw [pCX_def, pT_def, gateCXU_def, gateTU_def, ← projMk_inv, permPhaseUnitary_inv,
      ← projMk_mul, ← projMk_mul, permPhaseUnitary_mul, permPhaseUnitary_mul,
      inv_one, mul_one, cnotPerm_mul_self]
    congr 2
    ext x
    rw [Equiv.Perm.one_apply, cnotPerm_snd hij x]
    cases x i <;> cases x j <;> simp
  have hcomm : (pT n m i * pT n m j) * (pCX n hij * (pT n m j)⁻¹ * pCX n hij) =
      (pCX n hij * (pT n m j)⁻¹ * pCX n hij) * (pT n m i * pT n m j) := by
    rw [hconj, pT_def, pT_def, gateTU_def, gateTU_def, ← projMk_mul, permPhaseUnitary_mul,
      one_mul]
    exact projMk_diag_comm n _ _
  calc pCS n m hij
      = (pT n m i * pT n m j) * (pCX n hij * (pT n m j)⁻¹ * pCX n hij) := by
        rw [h1]; simp only [mul_assoc]
    _ = (pCX n hij * (pT n m j)⁻¹ * pCX n hij) * (pT n m i * pT n m j) := hcomm
    _ = pCX n hij * (pT n m j)⁻¹ * pCX n hij * pT n m i * pT n m j := by
        simp only [mul_assoc]

/-- Product identity $CS_{i,j} \cdot CX_{i,j} = T_i T_j \cdot CX_{i,j} \cdot T_j^{-1}$. -/
theorem pCS_mul_pCX (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCS n m hij * pCX n hij = pT n m i * pT n m j * pCX n hij * (pT n m j)⁻¹ := by
  rw [(pCS_eq_forms n m hij).1]
  simp only [mul_assoc, pCX_mul_self, mul_one]

/-- Product identity $CX_{i,j} \cdot CS_{i,j} = T_j^{-1} \cdot CX_{i,j} \cdot T_i T_j$. -/
theorem pCX_mul_pCS (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCX n hij * pCS n m hij = (pT n m j)⁻¹ * pCX n hij * pT n m i * pT n m j := by
  rw [(pCS_eq_forms n m hij).2]
  simp only [← mul_assoc, pCX_mul_self, one_mul]

private lemma circle_sq_zpow (a : Circle) (e : ℤ) : (a ^ 2) ^ e = a ^ e * a ^ e := by
  rw [← zpow_natCast, ← zpow_mul, Nat.cast_two, two_mul, zpow_add]

/-- Integer-power product identity:
$CX_{i,j} \cdot CS_{i,j}^e = T_j^{-e} \cdot CX_{i,j} \cdot T_i^e T_j^e$. -/
lemma pCX_mul_pCS_zpow (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    pCX n hij * pCS n m hij ^ e =
      pT n m j ^ (-e) * pCX n hij * pT n m i ^ e * pT n m j ^ e := by
  rw [pCS_def, pCX_def, pT_def, pT_def, ← projMk_zpow, ← projMk_zpow, ← projMk_zpow,
    ← projMk_zpow, gateCSU_pow_eq_permPhaseUnitary, gateCXU_def, gateTU_def, gateTU_def,
    permPhaseUnitary_zpow_diag, permPhaseUnitary_zpow_diag, permPhaseUnitary_zpow_diag,
    ← projMk_mul, ← projMk_mul, ← projMk_mul, ← projMk_mul]
  simp only [permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  cases hxi : x i <;> cases hxj : x j <;>
    simp [cnotPerm_snd hij x, hxi, hxj, zpow_neg, circle_sq_zpow, mul_comm]

/-- Integer-power product identity:
$CS_{i,j}^e \cdot CX_{i,j} = T_i^e T_j^e \cdot CX_{i,j} \cdot T_j^{-e}$. -/
lemma pCS_zpow_mul_pCX (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    pCS n m hij ^ e * pCX n hij =
      pT n m i ^ e * pT n m j ^ e * pCX n hij * pT n m j ^ (-e) := by
  rw [pCS_def, pCX_def, pT_def, pT_def, ← projMk_zpow, ← projMk_zpow, ← projMk_zpow,
    ← projMk_zpow, gateCSU_pow_eq_permPhaseUnitary, gateCXU_def, gateTU_def, gateTU_def,
    permPhaseUnitary_zpow_diag, permPhaseUnitary_zpow_diag, permPhaseUnitary_zpow_diag,
    ← projMk_mul, ← projMk_mul, ← projMk_mul, ← projMk_mul]
  simp only [permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  cases hxi : x i <;> cases hxj : x j <;>
    simp [cnotPerm_fst hij x, cnotPerm_snd hij x, hxi, hxj, zpow_neg, circle_sq_zpow, mul_comm]

/-- Factorizations of $CS_{i,j}^\dagger$:
$CS_{i,j}^\dagger = T_i^{-1} T_j^{-1} CX_{i,j} T_j CX_{i,j} =
CX_{i,j} T_j CX_{i,j} T_i^{-1} T_j^{-1}$. -/
theorem pCS_inv_eq_forms (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (pCS n m hij)⁻¹ = (pT n m i)⁻¹ * (pT n m j)⁻¹ * pCX n hij * pT n m j * pCX n hij ∧
      (pCS n m hij)⁻¹ = pCX n hij * pT n m j * pCX n hij * (pT n m i)⁻¹ * (pT n m j)⁻¹ := by
  have hcomm_inv : (pT n m j)⁻¹ * (pT n m i)⁻¹ = (pT n m i)⁻¹ * (pT n m j)⁻¹ := by
    have := congrArg Inv.inv (pT_comm n m i j)
    simpa [mul_inv_rev] using this
  constructor
  · have h := congrArg Inv.inv (pCS_eq_forms n m hij).2
    simpa [mul_inv_rev, mul_assoc, hcomm_inv] using h
  · have h := congrArg Inv.inv (pCS_eq_forms n m hij).1
    simpa [mul_inv_rev, mul_assoc, hcomm_inv] using h

/-- Conjugating $T_j^e$ by $CX_{i,j}$: $CX_{i,j} T_j^e CX_{i,j} = CS_{i,j}^{-e} T_i^e T_j^e$. -/
lemma pCX_pT_zpow_pCX (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    pCX n hij * pT n m j ^ e * pCX n hij =
      pCS n m hij ^ (-e) * pT n m i ^ e * pT n m j ^ e := by
  rw [pCX_def, pT_def, pCS_def, pT_def, ← projMk_zpow, ← projMk_zpow, ← projMk_zpow,
    gateCXU_def, gateTU_def, gateCSU_pow_eq_permPhaseUnitary, gateTU_def,
    permPhaseUnitary_zpow_diag, permPhaseUnitary_zpow_diag,
    ← projMk_mul, ← projMk_mul, ← projMk_mul, ← projMk_mul, permPhaseUnitary_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one,
    cnotPerm_mul_self]
  congr 2
  ext x
  cases hxi : x i <;> cases hxj : x j <;>
    simp [cnotPerm_snd hij x, hxi, hxj, zpow_neg, circle_sq_zpow, mul_comm]

/-- Symmetry of $CS$: $CS_{j,i} = CS_{i,j}$ and $CS_{j,i}^\dagger = CS_{i,j}^\dagger$. -/
theorem pCS_symm (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCS n m hij.symm = pCS n m hij ∧ (pCS n m hij.symm)⁻¹ = (pCS n m hij)⁻¹ := by
  have h : pCS n m hij.symm = pCS n m hij := by
    rw [pCS_def, pCS_def, gateCSU_eq_permPhaseUnitary, gateCSU_eq_permPhaseUnitary]
    congr 2
    ext x
    rw [Bool.and_comm]
  exact ⟨h, congrArg Inv.inv h⟩

/-- Commutativity: any single-qubit phase $T_k$ commutes with $CS_{i,j}$. -/
theorem pT_comm_pCS (n m : ℕ) (k : Fin n) {i j : Fin n} (hij : i ≠ j) :
    pT n m k * pCS n m hij = pCS n m hij * pT n m k := by
  rw [pT_def, pCS_def, gateTU_def, gateCSU_eq_permPhaseUnitary]
  exact projMk_diag_comm n _ _

lemma pT_zpow_comm_pCS_zpow (n m : ℕ) (k : Fin n) {i j : Fin n} (hij : i ≠ j) (l e : ℤ) :
    pT n m k ^ l * pCS n m hij ^ e = pCS n m hij ^ e * pT n m k ^ l :=
  Commute.zpow_zpow (pT_comm_pCS n m k hij) l e

/-- Conjugating $CS_{i,j}^e$ by $X_i$: $X_i \cdot CS_{i,j}^e \cdot X_i = CS_{i,j}^{-e} S_j^e$. -/
lemma pX_fst_conj_pCS_zpow (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    pX n i * pCS n m hij ^ e * pX n i = pCS n m hij ^ (-e) * pS n m j ^ e := by
  rw [pX_def, pCS_def, pS_def, ← projMk_zpow, ← projMk_zpow, ← projMk_zpow,
    gateXU_def, gateCSU_pow_eq_permPhaseUnitary, gateCSU_pow_eq_permPhaseUnitary,
    gateSU_eq_permPhaseUnitary, permPhaseUnitary_zpow_diag, ← projMk_mul, ← projMk_mul,
    ← projMk_mul, permPhaseUnitary_mul, permPhaseUnitary_mul, permPhaseUnitary_mul]
  have hperm : QuantumInformation.bitFlipEquiv i * (1 : Equiv.Perm (Fin n → Bool)) *
      QuantumInformation.bitFlipEquiv i = 1 := by
    ext x q
    simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_bitFlip]
  rw [hperm, one_mul]
  congr 2
  ext x
  cases hxi : x i <;> cases hxj : x j <;>
    simp [Equiv.Perm.one_apply, QuantumInformation.bitFlipEquiv_apply,
      QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hij.symm,
      hxi, hxj, zpow_neg]

/-- Conjugating $CS_{i,j}$ by $X_i$:
$X_i \cdot CS_{i,j} \cdot X_i = CS_{i,j}^\dagger S_j = S_j CS_{i,j}^\dagger$. -/
theorem pX_fst_conj_pCS (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pX n i * pCS n m hij * pX n i = (pCS n m hij)⁻¹ * pS n m j ∧
      (pCS n m hij)⁻¹ * pS n m j = pS n m j * (pCS n m hij)⁻¹ := by
  have h := pX_fst_conj_pCS_zpow n m hij 1
  simp only [zpow_one, zpow_neg_one] at h
  refine ⟨h, ?_⟩
  have hcomm : Commute (pS n m j) (pCS n m hij) := by
    rw [Commute, SemiconjBy, pS_eq_pT_sq, pow_two, mul_assoc, pT_comm_pCS, ← mul_assoc,
      pT_comm_pCS, mul_assoc]
  exact hcomm.inv_right.symm

/-- Conjugating $CS_{i,j}^e$ by $X_j$: $X_j \cdot CS_{i,j}^e \cdot X_j = CS_{i,j}^{-e} S_i^e$. -/
lemma pX_snd_conj_pCS_zpow (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    pX n j * pCS n m hij ^ e * pX n j = pCS n m hij ^ (-e) * pS n m i ^ e := by
  rw [← (pCS_symm n m hij).1]
  simpa using pX_fst_conj_pCS_zpow n m hij.symm e

/-- Conjugating $CS_{i,j}$ by $X_j$:
$X_j \cdot CS_{i,j} \cdot X_j = CS_{i,j}^\dagger S_i = S_i CS_{i,j}^\dagger$. -/
theorem pX_snd_conj_pCS (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pX n j * pCS n m hij * pX n j = (pCS n m hij)⁻¹ * pS n m i ∧
      (pCS n m hij)⁻¹ * pS n m i = pS n m i * (pCS n m hij)⁻¹ := by
  rw [← (pCS_symm n m hij).1]
  exact pX_fst_conj_pCS n m hij.symm

/-- Conjugating $CS_{i,j}^e$ by $X_i X_j$:
$(X_i X_j) CS_{i,j}^e (X_i X_j) = CS_{i,j}^e S_i^{-e} S_j^{-e}$. -/
lemma pX_both_conj_pCS_zpow (n m : ℕ) {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    (pX n i * pX n j) * pCS n m hij ^ e * (pX n i * pX n j) =
      pCS n m hij ^ e * pS n m i ^ (-e) * pS n m j ^ (-e) := by
  rw [pX_def, pX_def, pCS_def, pS_def, pS_def, ← projMk_zpow, ← projMk_zpow, ← projMk_zpow,
    gateXU_def, gateXU_def, gateCSU_pow_eq_permPhaseUnitary, gateSU_eq_permPhaseUnitary,
    gateSU_eq_permPhaseUnitary, permPhaseUnitary_zpow_diag, permPhaseUnitary_zpow_diag,
    ← projMk_mul, ← projMk_mul, ← projMk_mul, ← projMk_mul, ← projMk_mul]
  simp only [permPhaseUnitary_mul, one_mul, mul_one]
  have hperm : QuantumInformation.bitFlipEquiv i * QuantumInformation.bitFlipEquiv j *
      (QuantumInformation.bitFlipEquiv i * QuantumInformation.bitFlipEquiv j) = 1 := by
    ext x q
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, QuantumInformation.bitFlipEquiv_apply,
      QuantumInformation.bitFlip_apply]
    by_cases hqi : q = i
    · subst hqi; simp [Function.update_apply, hij]
    · by_cases hqj : q = j
      · subst hqj; simp [Function.update_apply, hij.symm]
      · simp [Function.update_of_ne hqi, Function.update_of_ne hqj]
  rw [hperm, projMk_permPhaseUnitary_eq_iff]
  refine ⟨rfl, (phaseRootCircle m ^ 2) ^ e, fun x ↦ ?_⟩
  cases hxi : x i <;> cases hxj : x j <;>
    simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same,
      QuantumInformation.bitFlip_ne _ hij, QuantumInformation.bitFlip_ne _ hij.symm,
      hxi, hxj, zpow_neg]

/-- Conjugating $CS_{i,j}$ by $X_i X_j$:
$X_i X_j \cdot CS_{i,j} \cdot X_i X_j = CS_{i,j} S_i^\dagger S_j^\dagger =
S_i^\dagger S_j^\dagger \cdot CS_{i,j}$. -/
theorem pX_both_conj_pCS (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (pX n i * pX n j) * pCS n m hij * (pX n i * pX n j) =
        pCS n m hij * (pS n m i)⁻¹ * (pS n m j)⁻¹ ∧
      pCS n m hij * (pS n m i)⁻¹ * (pS n m j)⁻¹ =
        (pS n m i)⁻¹ * (pS n m j)⁻¹ * pCS n m hij := by
  have h := pX_both_conj_pCS_zpow n m hij 1
  simp only [zpow_one, zpow_neg_one] at h
  refine ⟨h, ?_⟩
  have hci : Commute (pS n m i) (pCS n m hij) := by
    rw [Commute, SemiconjBy, pS_eq_pT_sq, pow_two, mul_assoc, pT_comm_pCS, ← mul_assoc,
      pT_comm_pCS, mul_assoc]
  have hcj : Commute (pS n m j) (pCS n m hij) := by
    rw [Commute, SemiconjBy, pS_eq_pT_sq, pow_two, mul_assoc, pT_comm_pCS, ← mul_assoc,
      pT_comm_pCS, mul_assoc]
  calc pCS n m hij * (pS n m i)⁻¹ * (pS n m j)⁻¹
      = (pS n m i)⁻¹ * pCS n m hij * (pS n m j)⁻¹ := by rw [hci.inv_left.eq]
    _ = (pS n m i)⁻¹ * (pCS n m hij * (pS n m j)⁻¹) := by rw [mul_assoc]
    _ = (pS n m i)⁻¹ * ((pS n m j)⁻¹ * pCS n m hij) := by rw [hcj.inv_left.eq]
    _ = (pS n m i)⁻¹ * (pS n m j)⁻¹ * pCS n m hij := by rw [← mul_assoc]

lemma pX_other_comm_pCS (n m : ℕ) {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    pX n k * pCS n m hij = pCS n m hij * pX n k := by
  rw [pX_def, pCS_def, gateXU_def, gateCSU_eq_permPhaseUnitary, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_ne x hki.symm,
    QuantumInformation.bitFlip_ne x hkj.symm]

/-- Target Pauli $X_j$ commutes with $CX_{i,j}$ in `projUnitary n`. -/
theorem pX_snd_comm_pCX (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pX n j * pCX n hij = pCX n hij * pX n j := by
  rw [pX_def, pCX_def, gateXU_def, gateCXU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul]
  congr 2
  ext x q
  simp only [Equiv.Perm.mul_apply, QuantumInformation.bitFlipEquiv_apply, cnotPerm_apply]
  rw [QuantumInformation.bitFlip_ne x hij]
  by_cases hxi : x i
  · by_cases hqj : q = j
    · subst hqj; simp [hxi, QuantumInformation.bitFlip_same]
    · simp [hxi, QuantumInformation.bitFlip_ne _ hqj]
  · simp [hxi]

/-- Control phase $T_i$ commutes with $CX_{i,j}$ in `projUnitary n`. -/
theorem pT_fst_comm_pCX (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pT n m i * pCX n hij = pCX n hij * pT n m i := by
  rw [pT_def, pCX_def, gateTU_def, gateCXU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  simp [cnotPerm_fst hij x]

lemma pX_other_comm_pCX (n : ℕ) {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    pX n k * pCX n hij = pCX n hij * pX n k := by
  rw [pX_def, pCX_def, gateXU_def, gateCXU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul]
  congr 2
  ext x q
  simp only [Equiv.Perm.mul_apply, QuantumInformation.bitFlipEquiv_apply, cnotPerm_apply,
    QuantumInformation.bitFlip_ne x hki.symm]
  by_cases hxi : x i
  · by_cases hqj : q = j <;> by_cases hqk : q = k
    · exact False.elim (hkj (hqk.symm.trans hqj))
    · subst hqj
      simp [hxi, QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hkj.symm]
    · subst hqk
      simp [hxi, QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hkj]
    · simp [hxi, QuantumInformation.bitFlip_ne _ hqj, QuantumInformation.bitFlip_ne _ hqk]
  · simp [hxi]

lemma pT_other_comm_pCX (n m : ℕ) {i j k : Fin n} (hij : i ≠ j) (hkj : k ≠ j) :
    pT n m k * pCX n hij = pCX n hij * pT n m k := by
  rw [pT_def, pCX_def, gateTU_def, gateCXU_def, ← projMk_mul, ← projMk_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  rw [cnotPerm_apply]
  by_cases hxi : x i
  · simp [hxi, QuantumInformation.bitFlip_ne x hkj]
  · simp [hxi]

private lemma bitFlip_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    QuantumInformation.bitFlip i (QuantumInformation.bitFlip j x) =
      QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) := by
  ext q
  by_cases hqi : q = i
  · subst hqi
    rw [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hij,
      QuantumInformation.bitFlip_ne _ hij, QuantumInformation.bitFlip_same]
  · by_cases hqj : q = j
    · subst hqj
      rw [QuantumInformation.bitFlip_ne _ hqi, QuantumInformation.bitFlip_same,
        QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hqi]
    · rw [QuantumInformation.bitFlip_ne _ hqi, QuantumInformation.bitFlip_ne _ hqj,
        QuantumInformation.bitFlip_ne _ hqj, QuantumInformation.bitFlip_ne _ hqi]

/-- Conjugating $X_i$ by $CX_{i,j}$: $CX_{i,j} \cdot X_i \cdot CX_{i,j} = X_i X_j$. -/
theorem pCX_conj_pX_fst (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCX n hij * pX n i * pCX n hij = pX n i * pX n j := by
  rw [pCX_def, pX_def, pX_def, gateCXU_def, gateXU_def, gateXU_def,
    ← projMk_mul, ← projMk_mul, ← projMk_mul, permPhaseUnitary_mul, permPhaseUnitary_mul,
    permPhaseUnitary_mul]
  congr 2
  · apply Equiv.Perm.ext
    intro x
    simp only [Equiv.Perm.mul_apply, QuantumInformation.bitFlipEquiv_apply]
    cases hxi : x i
    · have hc : cnotPerm hij x = x := by rw [cnotPerm_apply, hxi]; simp
      have hb : (QuantumInformation.bitFlip i x) i = true := by
        rw [QuantumInformation.bitFlip_same, hxi]; rfl
      rw [hc, cnotPerm_apply, hb]
      simp only [ite_true]
      exact (bitFlip_comm hij x).symm
    · have hc : cnotPerm hij x = QuantumInformation.bitFlip j x := by
        rw [cnotPerm_apply, hxi]; simp
      have hb : (QuantumInformation.bitFlip i (QuantumInformation.bitFlip j x)) i = false := by
        rw [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hij, hxi]; rfl
      rw [hc, cnotPerm_apply, hb]
      simp only [Bool.false_eq_true, ite_false]
  · ext x; simp

lemma pX_fst_mul_pCX (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pX n i * pCX n hij = pCX n hij * (pX n i * pX n j) := by
  have h := congrArg (fun g ↦ pCX n hij * g) (pCX_conj_pX_fst n hij)
  simpa [← mul_assoc, pCX_mul_self] using h

/-- Conjugating $Z_j$ by $CX_{i,j}$: $CX_{i,j} \cdot Z_j \cdot CX_{i,j} = Z_i Z_j$. -/
theorem pCX_conj_pZ_snd (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCX n hij * pZ n j * pCX n hij = pZ n i * pZ n j := by
  rw [pCX_def, pZ_def, pZ_def, gateCXU_def, gateZU_def, gateZU_def,
    ← projMk_mul, ← projMk_mul, ← projMk_mul, permPhaseUnitary_mul, permPhaseUnitary_mul,
    permPhaseUnitary_mul, mul_one, cnotPerm_mul_self]
  congr 2
  ext x
  cases hxi : x i <;> cases hxj : x j <;>
    simp [Equiv.Perm.one_apply, cnotPerm_snd hij x, hxi, hxj]

lemma pZ_snd_mul_pCX (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pZ n j * pCX n hij = pCX n hij * (pZ n i * pZ n j) := by
  have h := congrArg (fun g ↦ pCX n hij * g) (pCX_conj_pZ_snd n hij)
  simpa [← mul_assoc, pCX_mul_self] using h

/-- Commuting a phase gate through two opposite $CX$ gates:
$T_j \cdot CX_{i,j} \cdot CX_{j,i} = CX_{i,j} \cdot CX_{j,i} \cdot T_i$. -/
theorem pT_snd_mul_pCX_pCX (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pT n m j * pCX n hij * pCX n hij.symm = pCX n hij * pCX n hij.symm * pT n m i := by
  rw [pT_def, pT_def, pCX_def, pCX_def, gateTU_def, gateTU_def, gateCXU_def, gateCXU_def,
    ← projMk_mul, ← projMk_mul, ← projMk_mul, ← projMk_mul, permPhaseUnitary_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul, permPhaseUnitary_mul, one_mul, mul_one]
  congr 2
  ext x
  have hcoord : cnotPerm hij (cnotPerm hij.symm x) j = x i := by
    rw [cnotPerm_apply, cnotPerm_apply]
    cases hxi : x i <;> cases hxj : x j <;>
      simp [hxi, hxj, QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hij.symm]
  simp [hcoord]

lemma pCX_braid (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCX n hij * pCX n hij.symm * pCX n hij = pCX n hij.symm * pCX n hij * pCX n hij.symm := by
  rw [pCX_def, pCX_def, gateCXU_def, gateCXU_def, ← projMk_mul, ← projMk_mul,
    ← projMk_mul, ← projMk_mul, permPhaseUnitary_mul, permPhaseUnitary_mul,
    permPhaseUnitary_mul, permPhaseUnitary_mul]
  congr 2
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply]
  cases hxi : x i <;> cases hxj : x j
  · have h1 : cnotPerm hij x = x := by rw [cnotPerm_apply, hxi]; simp
    have h2 : cnotPerm hij.symm x = x := by rw [cnotPerm_apply, hxj]; simp
    rw [h1, h2, h1, h2]
  · have h1 : cnotPerm hij x = x := by rw [cnotPerm_apply, hxi]; simp
    have h2 : cnotPerm hij.symm x = QuantumInformation.bitFlip i x := by
      rw [cnotPerm_apply, hxj]; simp
    have h3 : cnotPerm hij (QuantumInformation.bitFlip i x) =
        QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) := by
      have hi' : (QuantumInformation.bitFlip i x) i = true := by
        rw [QuantumInformation.bitFlip_same, hxi]; rfl
      rw [cnotPerm_apply, hi']; simp
    have hj' : (QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x)) j = false := by
      rw [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hij.symm, hxj]; rfl
    have h4 : cnotPerm hij.symm (QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x)) =
        QuantumInformation.bitFlip j (QuantumInformation.bitFlip i x) := by
      rw [cnotPerm_apply, hj']; simp
    rw [h1, h2, h3, h4]
  · have h1 : cnotPerm hij x = QuantumInformation.bitFlip j x := by
      rw [cnotPerm_apply, hxi]; simp
    have h2 : cnotPerm hij.symm x = x := by rw [cnotPerm_apply, hxj]; simp
    have h3 : cnotPerm hij.symm (QuantumInformation.bitFlip j x) =
        QuantumInformation.bitFlip i (QuantumInformation.bitFlip j x) := by
      have hj' : (QuantumInformation.bitFlip j x) j = true := by
        rw [QuantumInformation.bitFlip_same, hxj]; rfl
      rw [cnotPerm_apply, hj']; simp
    have hi' : (QuantumInformation.bitFlip i (QuantumInformation.bitFlip j x)) i = false := by
      rw [QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_ne _ hij, hxi]; rfl
    have h4 : cnotPerm hij (QuantumInformation.bitFlip i (QuantumInformation.bitFlip j x)) =
        QuantumInformation.bitFlip i (QuantumInformation.bitFlip j x) := by
      rw [cnotPerm_apply, hi']; simp
    rw [h1, h2, h1, h3, h4]
  · have h1 : cnotPerm hij x = QuantumInformation.bitFlip j x := by
      rw [cnotPerm_apply, hxi]; simp
    have hj' : (QuantumInformation.bitFlip j x) j = false := by
      rw [QuantumInformation.bitFlip_same, hxj]; rfl
    have h2 : cnotPerm hij.symm (QuantumInformation.bitFlip j x) =
        QuantumInformation.bitFlip j x := by
      rw [cnotPerm_apply, hj']; simp
    have hi' : (QuantumInformation.bitFlip j x) i = true := by
      rw [QuantumInformation.bitFlip_ne _ hij, hxi]
    have h3 : cnotPerm hij (QuantumInformation.bitFlip j x) = x := by
      rw [cnotPerm_apply, hi']; simp [QuantumInformation.bitFlip_bitFlip]
    have h4 : cnotPerm hij.symm x = QuantumInformation.bitFlip i x := by
      rw [cnotPerm_apply, hxj]; simp
    have hi'' : (QuantumInformation.bitFlip i x) i = false := by
      rw [QuantumInformation.bitFlip_same, hxi]; rfl
    have h5 : cnotPerm hij (QuantumInformation.bitFlip i x) = QuantumInformation.bitFlip i x := by
      rw [cnotPerm_apply, hi'']; simp
    have hj'' : (QuantumInformation.bitFlip i x) j = true := by
      rw [QuantumInformation.bitFlip_ne _ hij.symm, hxj]
    have h6 : cnotPerm hij.symm (QuantumInformation.bitFlip i x) = x := by
      rw [cnotPerm_apply, hj'']; simp [QuantumInformation.bitFlip_bitFlip]
    rw [h1, h2, h3, h4, h5, h6]

end CSAndCXIdentities

section Groups

/-- The single-qubit Dihedral subgroup $\langle X_i, T_i(m) \rangle$ on qubit `i` inside
`projUnitary n`. -/
noncomputable def qubitDihedralSubgroup (n m : ℕ) (i : Fin n) : Subgroup (projUnitary n) :=
  Subgroup.closure {pX n i, pT n m i}

private lemma qubitDihedralSubgroup_def (n m : ℕ) (i : Fin n) :
    qubitDihedralSubgroup n m i = Subgroup.closure {pX n i, pT n m i} := by rfl

/-- The single-qubit Dihedral subgroup `qubitDihedralSubgroup 1 m 0`. -/
noncomputable def singleDihedralSubgroup (m : ℕ) : Subgroup (projUnitary 1) :=
  qubitDihedralSubgroup 1 m 0

lemma pX_mem_qubitDihedralSubgroup (n m : ℕ) (i : Fin n) :
    pX n i ∈ qubitDihedralSubgroup n m i :=
  Subgroup.subset_closure (Set.mem_insert _ _)

lemma pT_mem_qubitDihedralSubgroup (n m : ℕ) (i : Fin n) :
    pT n m i ∈ qubitDihedralSubgroup n m i :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

private lemma pX_ne_one {n : ℕ} (i : Fin n) : pX n i ≠ 1 := by
  intro h
  rw [pX_def, gateXU_def, show (1 : projUnitary n) = projMk n (permPhaseUnitary 1 (fun _ ↦ 1)) by
    rw [permPhaseUnitary_one, projMk_one], projMk_permPhaseUnitary_eq_iff] at h
  have hf := congrArg (fun σ : Equiv.Perm (Fin n → Bool) ↦ σ (fun _ ↦ false) i) h.1
  simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same] at hf

private lemma pX_mul_pT_ne_one {n m : ℕ} (i : Fin n) : pX n i * pT n m i ≠ 1 := by
  intro h
  rw [pX_def, pT_def, gateXU_def, gateTU_def, ← projMk_mul, permPhaseUnitary_mul, mul_one,
    show (1 : projUnitary n) = projMk n (permPhaseUnitary 1 (fun _ ↦ 1)) by
      rw [permPhaseUnitary_one, projMk_one], projMk_permPhaseUnitary_eq_iff] at h
  have hf := congrArg (fun σ : Equiv.Perm (Fin n → Bool) ↦ σ (fun _ ↦ false) i) h.1
  simp [QuantumInformation.bitFlipEquiv_apply, QuantumInformation.bitFlip_same] at hf

/-- Group isomorphism `DihedralGroup m ≃* qubitDihedralSubgroup n m i` for `0 < m`. -/
noncomputable def qubitDihedralEquiv (n m : ℕ) (hm : 0 < m) (i : Fin n) :
    DihedralGroup m ≃* qubitDihedralSubgroup n m i := by
  let s : qubitDihedralSubgroup n m i := ⟨pX n i, pX_mem_qubitDihedralSubgroup n m i⟩
  let t : qubitDihedralSubgroup n m i :=
    ⟨pX n i * pT n m i,
      mul_mem (pX_mem_qubitDihedralSubgroup n m i) (pT_mem_qubitDihedralSubgroup n m i)⟩
  have hs : s * s = 1 := Subtype.ext (pX_mul_self n i)
  have ht : t * t = 1 := by
    apply Subtype.ext
    change pX n i * pT n m i * (pX n i * pT n m i) = 1
    calc pX n i * pT n m i * (pX n i * pT n m i)
        = pX n i * (pT n m i * pX n i * pT n m i) := by simp only [mul_assoc]
      _ = pX n i * pX n i := by rw [pT_pX_pT]
      _ = 1 := pX_mul_self n i
  have hs1 : s ≠ 1 := fun h ↦ pX_ne_one i (congrArg Subtype.val h)
  have ht1 : t ≠ 1 := fun h ↦ pX_mul_pT_ne_one i (congrArg Subtype.val h)
  have hst : s * t = ⟨pT n m i, pT_mem_qubitDihedralSubgroup n m i⟩ := by
    apply Subtype.ext
    change pX n i * (pX n i * pT n m i) = pT n m i
    rw [← mul_assoc, pX_mul_self, one_mul]
  have hn : orderOf (s * t) = m := by
    rw [hst, ← Subgroup.orderOf_coe ⟨pT n m i, pT_mem_qubitDihedralSubgroup n m i⟩]
    exact orderOf_pT hm i
  have hgen : Subgroup.closure ({s, t} : Set (qubitDihedralSubgroup n m i)) = ⊤ := by
    apply le_antisymm le_top
    have hsub : qubitDihedralSubgroup n m i ≤
        (Subgroup.closure ({s, t} : Set (qubitDihedralSubgroup n m i))).map
          (qubitDihedralSubgroup n m i).subtype := by
      nth_rw 1 [qubitDihedralSubgroup_def]
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ⟨s, Subgroup.subset_closure (Set.mem_insert s _), rfl⟩
      · exact ⟨s * t, mul_mem (Subgroup.subset_closure (Set.mem_insert s _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem s rfl)),
          by rw [hst]; rfl⟩
    rintro ⟨g, hg⟩ _
    obtain ⟨⟨x, hx⟩, hmem, hval⟩ := hsub hg
    have hx' : (⟨x, hx⟩ : qubitDihedralSubgroup n m i) = ⟨g, hg⟩ := Subtype.ext hval
    rwa [← hx']
  exact TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hn hgen

/-- Group isomorphism `DihedralGroup m ≃* singleDihedralSubgroup m` for `0 < m`. -/
noncomputable def singleDihedralEquiv (m : ℕ) (hm : 0 < m) :
    DihedralGroup m ≃* singleDihedralSubgroup m :=
  qubitDihedralEquiv 1 m hm 0

/-- Order `2 * m` of the single-qubit Dihedral group `singleDihedralSubgroup m` for `0 < m`. -/
theorem card_singleDihedralSubgroup {m : ℕ} (hm : 0 < m) :
    Nat.card (singleDihedralSubgroup m) = 2 * m := by
  have hne : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [← Nat.card_congr (singleDihedralEquiv m hm).toEquiv, Nat.card_eq_fintype_card,
    DihedralGroup.card]

/-- The local (single-qubit) Dihedral subgroup $\langle X_i, T_i(m) : i \in \{0,\dots,n-1\}\rangle$
inside `projUnitary n`. -/
noncomputable def localDihedralGroup (n m : ℕ) : Subgroup (projUnitary n) :=
  Subgroup.closure (Set.range (pX n) ∪ Set.range (pT n m))

/-- The $CS$-Dihedral subgroup $\langle X_i, T_i(m), CS_{i,j} \rangle$ inside `projUnitary n`. -/
noncomputable def csDihedralGroup (n m : ℕ) : Subgroup (projUnitary n) :=
  Subgroup.closure
    (Set.range (pX n) ∪ Set.range (pT n m) ∪
      {g : projUnitary n | ∃ (i j : Fin n) (hij : i ≠ j), g = pCS n m hij})

/-- The $n$-qubit CNOT-Dihedral group $\langle X_i, T_i(m), CX_{i,j} \rangle$ inside
`projUnitary n`. -/
noncomputable def cnotDihedralGroup (n m : ℕ) : Subgroup (projUnitary n) :=
  Subgroup.closure
    (Set.range (pX n) ∪ Set.range (pT n m) ∪
      {g : projUnitary n | ∃ (i j : Fin n) (hij : i ≠ j), g = pCX n hij})

lemma localDihedralGroup_def (n m : ℕ) :
    localDihedralGroup n m = Subgroup.closure (Set.range (pX n) ∪ Set.range (pT n m)) := by rfl

lemma csDihedralGroup_def (n m : ℕ) :
    csDihedralGroup n m = Subgroup.closure
      (Set.range (pX n) ∪ Set.range (pT n m) ∪
        {g : projUnitary n | ∃ (i j : Fin n) (hij : i ≠ j), g = pCS n m hij}) := by rfl

lemma cnotDihedralGroup_def (n m : ℕ) :
    cnotDihedralGroup n m = Subgroup.closure
      (Set.range (pX n) ∪ Set.range (pT n m) ∪
        {g : projUnitary n | ∃ (i j : Fin n) (hij : i ≠ j), g = pCX n hij}) := by rfl

lemma pX_mem_localDihedral (n m : ℕ) (i : Fin n) : pX n i ∈ localDihedralGroup n m :=
  Subgroup.subset_closure (Set.mem_union_left _ ⟨i, rfl⟩)

lemma pT_mem_localDihedral (n m : ℕ) (i : Fin n) : pT n m i ∈ localDihedralGroup n m :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨i, rfl⟩)

lemma pCX_mem_cnotDihedralGroup (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCX n hij ∈ cnotDihedralGroup n m :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨i, j, hij, rfl⟩)

lemma pCS_mem_csDihedralGroup (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCS n m hij ∈ csDihedralGroup n m :=
  Subgroup.subset_closure (Set.mem_union_right _ ⟨i, j, hij, rfl⟩)

lemma localDihedralGroup_le_csDihedralGroup (n m : ℕ) :
    localDihedralGroup n m ≤ csDihedralGroup n m := by
  rw [localDihedralGroup, csDihedralGroup, Subgroup.closure_le]
  intro g hg
  exact Subgroup.subset_closure (Set.mem_union_left _ hg)

lemma localDihedralGroup_le_cnotDihedralGroup (n m : ℕ) :
    localDihedralGroup n m ≤ cnotDihedralGroup n m := by
  rw [localDihedralGroup, cnotDihedralGroup, Subgroup.closure_le]
  intro g hg
  exact Subgroup.subset_closure (Set.mem_union_left _ hg)

lemma pCS_mem_cnotDihedralGroup (n m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    pCS n m hij ∈ cnotDihedralGroup n m := by
  rw [(pCS_eq_forms n m hij).1]
  have hx : pT n m i ∈ cnotDihedralGroup n m :=
    localDihedralGroup_le_cnotDihedralGroup n m (pT_mem_localDihedral n m i)
  have hy : pT n m j ∈ cnotDihedralGroup n m :=
    localDihedralGroup_le_cnotDihedralGroup n m (pT_mem_localDihedral n m j)
  have hcx : pCX n hij ∈ cnotDihedralGroup n m :=
    Subgroup.subset_closure (Set.mem_union_right _ ⟨i, j, hij, rfl⟩)
  exact mul_mem (mul_mem (mul_mem (mul_mem hx hy) hcx) (inv_mem hy)) hcx

lemma csDihedralGroup_le_cnotDihedralGroup (n m : ℕ) :
    csDihedralGroup n m ≤ cnotDihedralGroup n m := by
  rw [csDihedralGroup, Subgroup.closure_le]
  rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩)
  · exact localDihedralGroup_le_cnotDihedralGroup n m (pX_mem_localDihedral n m i)
  · exact localDihedralGroup_le_cnotDihedralGroup n m (pT_mem_localDihedral n m i)
  · exact pCS_mem_cnotDihedralGroup n m hij

/-- Adding $CS_{i,j}$ to the generators of `cnotDihedralGroup n m` yields the same subgroup. -/
theorem cnotDihedralGroup_eq_closure_with_CS (n m : ℕ) :
    cnotDihedralGroup n m = Subgroup.closure
      (Set.range (pX n) ∪ Set.range (pT n m) ∪
        {g : projUnitary n | ∃ (i j : Fin n) (hij : i ≠ j), g = pCX n hij} ∪
        {g : projUnitary n | ∃ (i j : Fin n) (hij : i ≠ j), g = pCS n m hij}) := by
  apply le_antisymm
  · rw [cnotDihedralGroup, Subgroup.closure_le]
    intro g hg
    exact Subgroup.subset_closure (Set.mem_union_left _ hg)
  · rw [Subgroup.closure_le]
    rintro g (hg | ⟨i, j, hij, rfl⟩)
    · exact Subgroup.subset_closure hg
    · exact pCS_mem_cnotDihedralGroup n m hij

end Groups

end Papers.arxiv_2006_12042
