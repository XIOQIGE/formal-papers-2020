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

public import Papers.arxiv_2006_12042.Circuits
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Two-Qubit CS-Dihedral Canonical Form and Single-CS/Single-CX Rewriting

Formalizes the shared two-qubit circuit/permutation helpers, Theorem 1, and
Lemma 6 of `arXiv:2006.12042v1`:
- Theorem 1: canonical representation `CS_{0,1}^e * X_0^{k_0} X_1^{k_1}
  T_0^{l_0} T_1^{l_1}` for `csDihedralGroup 2 m` of order `4 * m ^ 3 / gcd m 2`, plus the
  repaired modular signed-exponent representation `|e'| ≤ ⌈(m - d) / (2d)⌉`.
- Lemma 6: rewriting any two-qubit circuit with one `CS` gate and one
  `CX` gate into `fSet 2 m 1` (no `CS` gates and one `CX` gate).

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), Section 1 (Theorem , lines 179–186) and Section 3
(lines 430–494).

## Formalization notes

Theorem 1 (, line 185 and proof line 442) has minor literal formulation
discrepancies disproved in `Papers/arxiv_2006_12042/Errata.lean` and repaired here
(`thm_CS_signed_exponent`).
-/

public section

namespace Papers.arxiv_2006_12042

section TwoQubitHelpers

private lemma fin2_01 : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_10 : (1 : Fin 2) ≠ 0 := by decide

lemma fin2_cases_ne {i j : Fin 2} (hij : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> simp_all

lemma fin_eq_of_sub_dvd {N : ℕ} {a b : Fin N} (hdvd : (N : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    a = b := by
  have h1z : (0 : ℤ) ≤ (a : ℕ) := Int.natCast_nonneg _
  have h2z : (0 : ℤ) ≤ (b : ℕ) := Int.natCast_nonneg _
  have hlt1z : ((a : ℕ) : ℤ) < (N : ℕ) := Int.ofNat_lt.mpr a.isLt
  have hlt2z : ((b : ℕ) : ℤ) < (N : ℕ) := Int.ofNat_lt.mpr b.isLt
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by nlinarith
  subst hq0
  have heq : (a : ℕ) = (b : ℕ) := by omega
  exact Fin.ext heq

lemma pCS_fin2_eq {i j : Fin 2} (hij : i ≠ j) (m : ℕ) :
    pCS 2 m hij = pCS 2 m (by decide : (0 : Fin 2) ≠ 1) := by
  rcases fin2_cases_ne hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (pCS_symm 2 m fin2_01).1

/-- Expansion of `localDihedralEval 2 m k l` into
`X_0^{k_0} X_1^{k_1} T_0^{l_0} T_1^{l_1}`. -/
lemma localDihedralEval_two_eq (m : ℕ) (k : Fin 2 → Bool) (l : Fin 2 → Fin m) :
    localDihedralEval 2 m k l =
      (if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
        pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ) := by
  rw [localDihedralEval_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [Fin.reduceSucc, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Fin.isValue]
  have hcomm : pT 2 m 0 ^ (l 0 : ℕ) * (if k 1 then pX 2 1 else 1) =
      (if k 1 then pX 2 1 else 1) * pT 2 m 0 ^ (l 0 : ℕ) := by
    cases k 1
    · simp
    · exact (Commute.pow_right (pX_pT_comm 2 m fin2_10) (l 0 : ℕ)).eq.symm
  calc (if k 0 then pX 2 0 else 1) * pT 2 m 0 ^ (l 0 : ℕ) *
        ((if k 1 then pX 2 1 else 1) * pT 2 m 1 ^ (l 1 : ℕ))
      = (if k 0 then pX 2 0 else 1) *
          (pT 2 m 0 ^ (l 0 : ℕ) * (if k 1 then pX 2 1 else 1)) * pT 2 m 1 ^ (l 1 : ℕ) := by
        simp only [mul_assoc]
    _ = (if k 0 then pX 2 0 else 1) *
          ((if k 1 then pX 2 1 else 1) * pT 2 m 0 ^ (l 0 : ℕ)) * pT 2 m 1 ^ (l 1 : ℕ) := by
        rw [hcomm]
    _ = (if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
          pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ) := by
        simp only [mul_assoc]

/-- Exact characterization of integer powers of `pCS` equal to `1`. -/
lemma pCS_zpow_eq_one_iff {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j) (e : ℤ) :
    pCS n m hij ^ e = 1 ↔ ((m / Nat.gcd m 2 : ℕ) : ℤ) ∣ e := by
  have hord : orderOf (pCS n m hij) = m / Nat.gcd m 2 := orderOf_pCS hm hij
  rw [← orderOf_dvd_iff_zpow_eq_one, hord]

lemma pCX_mem_fSet_one {n m : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pCX n hij ∈ fSet n m 1 := by
  rw [mem_fSet_iff]
  refine ⟨[.cx i j hij], ?_, by simp, by simp⟩
  rw [isXTCXCircuit_iff]
  intro g hg
  rcases List.mem_singleton.mp hg with rfl
  simp

lemma fSet_mul_localDihedral {n m r : ℕ} (hm : 0 < m) {u v : projUnitary n}
    (hu : u ∈ fSet n m r) (hv : v ∈ localDihedralGroup n m) :
    u * v ∈ fSet n m r := by
  rw [mem_fSet_iff] at hu ⊢
  obtain ⟨cu, hcu, hcnt, rfl⟩ := hu
  obtain ⟨cv, hcv, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hv
  refine ⟨cu ++ cv, ?_, ?_, evalCircuit_append n m cu cv⟩
  · rw [isXTCXCircuit_iff]
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (isXTCXCircuit_iff cu).mp hcu g hg
    · exact (isXTCXCircuit_iff cv).mp (isXTCircuit_isXTCXCircuit hcv) g hg
  · rw [cxCount_append, hcnt, cxCount_eq_zero_of_isXTCircuit hcv, add_zero]

lemma pCX_mul_fSet {n m r : ℕ} {i j : Fin n} (hij : i ≠ j) {u : projUnitary n}
    (hu : u ∈ fSet n m r) : pCX n hij * u ∈ fSet n m (r + 1) := by
  rw [mem_fSet_iff] at hu ⊢
  obtain ⟨cu, hcu, hcnt, rfl⟩ := hu
  refine ⟨.cx i j hij :: cu, ?_, ?_, by simp⟩
  · rw [isXTCXCircuit_iff]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · exact (isXTCXCircuit_iff cu).mp hcu g hg
  · simp [hcnt]

private lemma isXTCSCircuit_of_cxCount_zero {n m : ℕ} {c : List (CircuitGate n m)}
    (h0 : cxCount c = 0) : isXTCSCircuit c := by
  rw [isXTCSCircuit_iff]
  intro g hg
  induction c with
  | nil => cases hg
  | cons hd tl ih =>
    have h0' : cxCount tl = 0 := by cases hd <;> simp_all
    rcases List.mem_cons.mp hg with rfl | hmem
    · cases g <;> simp_all
    · exact ih h0' hmem

private lemma isXTCXCircuit_of_csCount_zero {n m : ℕ} {c : List (CircuitGate n m)}
    (h0 : csCount c = 0) : isXTCXCircuit c := by
  rw [isXTCXCircuit_iff]
  intro g hg
  induction c with
  | nil => cases hg
  | cons hd tl ih =>
    have h0' : csCount tl = 0 := by cases hd <;> simp_all
    rcases List.mem_cons.mp hg with rfl | hmem
    · cases g <;> simp_all
    · exact ih h0' hmem

private lemma pCX_mul_pT_block {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j) (q : ℕ) :
    ∃ w : projUnitary n, w ∈ localDihedralGroup n m ∧
      pCX n hij * (pT n m j ^ (m / Nat.gcd m 2)) ^ q = w * pCX n hij := by
  have hdvd : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · rw [h1, Nat.div_one, pT_pow_self hm j, one_pow, mul_one]
    exact ⟨1, one_mem _, by rw [one_mul]⟩
  · have heven : Even m := even_iff_two_dvd.mpr (h2 ▸ Nat.gcd_dvd_left m 2)
    rw [h2, pT_half_eq_pZ hm heven j]
    have hpow : pCX n hij * pZ n j ^ q = (pZ n i * pZ n j) ^ q * pCX n hij := by
      induction q with
      | zero => simp
      | succ q ih =>
        calc pCX n hij * pZ n j ^ (q + 1)
            = (pCX n hij * pZ n j ^ q) * pZ n j := by rw [pow_succ, mul_assoc]
          _ = (pZ n i * pZ n j) ^ q * (pCX n hij * pZ n j) := by rw [ih, mul_assoc]
          _ = (pZ n i * pZ n j) ^ (q + 1) * pCX n hij := by
              have hstep : pCX n hij * pZ n j = (pZ n i * pZ n j) * pCX n hij := by
                have h := congrArg (fun g ↦ g * pCX n hij) (pCX_conj_pZ_snd n hij)
                simpa [mul_assoc, pCX_mul_self] using h
              rw [hstep, pow_succ]
              simp only [mul_assoc]
    have hz_mem : ∀ k : Fin n, pZ n k ∈ localDihedralGroup n m := fun k ↦ by
      rw [← pT_half_eq_pZ hm heven k]
      exact pow_mem (pT_mem_localDihedral n m k) _
    exact ⟨(pZ n i * pZ n j) ^ q, pow_mem (mul_mem (hz_mem i) (hz_mem j)) q, hpow⟩

private lemma pCX_mul_xt_circuit_raw {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j)
    (c : List (CircuitGate n m)) (hc : isXTCircuit c) :
    ∃ (w : projUnitary n) (l : ℕ), w ∈ localDihedralGroup n m ∧
      pCX n hij * evalCircuit n m c = w * pCX n hij * pT n m j ^ l := by
  induction c using List.reverseRecOn with
  | nil => exact ⟨1, 0, one_mem _, by simp⟩
  | append_singleton c g ih =>
    have hc_mem := (isXTCircuit_iff (c ++ [g])).mp hc
    have hc' : isXTCircuit c := (isXTCircuit_iff c).mpr fun g' hg' ↦
      hc_mem g' (List.mem_append_left [g] hg')
    have hg : gateIsXT g = true := hc_mem g (List.mem_append_right c List.mem_cons_self)
    obtain ⟨w, l, hw, heq⟩ := ih hc'
    rw [evalCircuit_append, evalCircuit_singleton, ← mul_assoc, heq]
    cases g with
    | x q =>
      rw [evalGate_x]
      by_cases hqj : q = j
      · subst hqj
        have hpow_neg : (pT n m q ^ l)⁻¹ = pT n m q ^ (l * (m - 1)) := by
          rw [← inv_pow, pT_inv_eq_pow hm q, ← pow_mul, mul_comm]
        have hX_flip : pT n m q ^ l * pX n q = pX n q * pT n m q ^ (l * (m - 1)) := by
          have h := pT_zpow_pX n m q (l : ℤ)
          rw [zpow_natCast, zpow_neg, zpow_natCast, hpow_neg] at h
          exact h
        rw [mul_assoc (w * pCX n hij), hX_flip, ← mul_assoc (w * pCX n hij),
          mul_assoc w (pCX n hij) (pX n q), ← pX_snd_comm_pCX n hij, ← mul_assoc w]
        exact ⟨w * pX n q, l * (m - 1), mul_mem hw (pX_mem_localDihedral n m q), rfl⟩
      · have hX_comm : pT n m j ^ l * pX n q = pX n q * pT n m j ^ l :=
          (Commute.pow_right (pX_pT_comm n m hqj) l).eq.symm
        rw [mul_assoc (w * pCX n hij), hX_comm, ← mul_assoc (w * pCX n hij),
          mul_assoc w (pCX n hij) (pX n q)]
        by_cases hqi : q = i
        · subst hqi
          have hstep : pCX n hij * pX n q = (pX n q * pX n j) * pCX n hij := by
            have h := congrArg (fun g ↦ g * pCX n hij) (pCX_conj_pX_fst n hij)
            simpa [mul_assoc, pCX_mul_self] using h
          rw [hstep, ← mul_assoc w]
          exact ⟨w * (pX n q * pX n j), l,
            mul_mem hw (mul_mem (pX_mem_localDihedral n m q) (pX_mem_localDihedral n m j)), rfl⟩
        · rw [← pX_other_comm_pCX n hij hqi hqj, ← mul_assoc w]
          exact ⟨w * pX n q, l, mul_mem hw (pX_mem_localDihedral n m q), rfl⟩
    | t q =>
      rw [evalGate_t]
      by_cases hqj : q = j
      · subst hqj
        refine ⟨w, l + 1, hw, ?_⟩
        rw [mul_assoc, pow_succ]
      · rw [mul_assoc (w * pCX n hij), (Commute.pow_left (pT_comm n m j q) l).eq,
          ← mul_assoc (w * pCX n hij), mul_assoc w (pCX n hij) (pT n m q),
          ← pT_other_comm_pCX n m hij hqj, ← mul_assoc w]
        exact ⟨w * pT n m q, l, mul_mem hw (pT_mem_localDihedral n m q), rfl⟩
    | cx _ _ _ => simp at hg
    | cs _ _ _ => simp at hg
    | csInv _ _ _ => simp at hg

lemma pCX_mul_localDihedral_canonical {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j)
    {v : projUnitary n} (hv : v ∈ localDihedralGroup n m) :
    ∃ (w : projUnitary n) (l : ℕ), w ∈ localDihedralGroup n m ∧ l < m / Nat.gcd m 2 ∧
      pCX n hij * v = w * pCX n hij * pT n m j ^ l := by
  obtain ⟨c, hc, rfl⟩ := exists_xt_circuit_of_mem_localDihedral hm hv
  obtain ⟨w₀, l₀, hw₀, heq⟩ := pCX_mul_xt_circuit_raw hm hij c hc
  let d := Nat.gcd m 2
  have hd_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m 2))
    (Nat.gcd_pos_of_pos_left 2 hm)
  let q := l₀ / (m / d)
  let l := l₀ % (m / d)
  have hl : l < m / d := Nat.mod_lt l₀ hd_pos
  have hdiv : (m / d) * q + l = l₀ := Nat.div_add_mod l₀ (m / d)
  obtain ⟨wz, hwz, hwz_eq⟩ := pCX_mul_pT_block hm hij q
  refine ⟨w₀ * wz, l, mul_mem hw₀ hwz, hl, ?_⟩
  rw [heq, ← hdiv, pow_add, pow_mul]
  calc w₀ * pCX n hij * ((pT n m j ^ (m / d)) ^ q * pT n m j ^ l)
      = w₀ * (pCX n hij * (pT n m j ^ (m / d)) ^ q) * pT n m j ^ l := by simp only [mul_assoc]
    _ = w₀ * (wz * pCX n hij) * pT n m j ^ l := by rw [hwz_eq]
    _ = (w₀ * wz) * pCX n hij * pT n m j ^ l := by simp only [mul_assoc]

private lemma cnotPerm01_0 (x : Fin 2 → Bool) : cnotPerm fin2_01 x 0 = x 0 := by
  rw [cnotPerm_apply]
  split_ifs
  · exact QuantumInformation.bitFlip_ne x fin2_01
  · rfl

private lemma cnotPerm01_1 (x : Fin 2 → Bool) : cnotPerm fin2_01 x 1 = xor (x 0) (x 1) := by
  rw [cnotPerm_apply]
  cases hx0 : x 0 <;> simp [QuantumInformation.bitFlip_same]

private lemma cnotPerm10_0 (x : Fin 2 → Bool) : cnotPerm fin2_10 x 0 = xor (x 1) (x 0) := by
  rw [cnotPerm_apply]
  cases hx1 : x 1 <;> simp [QuantumInformation.bitFlip_same]

private lemma cnotPerm10_1 (x : Fin 2 → Bool) : cnotPerm fin2_10 x 1 = x 1 := by
  rw [cnotPerm_apply]
  split_ifs
  · exact QuantumInformation.bitFlip_ne x fin2_10
  · rfl

private lemma fin2_permPhase_eq_of_bool
    {σ₁ σ₂ : Equiv.Perm (Fin 2 → Bool)} {φ₁ φ₂ : (Fin 2 → Bool) → Circle}
    (hσ0 : ∀ b0 b1 : Bool,
      σ₁ (fun k : Fin 2 ↦ if k = 0 then b0 else b1) 0 =
        σ₂ (fun k : Fin 2 ↦ if k = 0 then b0 else b1) 0)
    (hσ1 : ∀ b0 b1 : Bool,
      σ₁ (fun k : Fin 2 ↦ if k = 0 then b0 else b1) 1 =
        σ₂ (fun k : Fin 2 ↦ if k = 0 then b0 else b1) 1)
    (hφ : ∀ b0 b1 : Bool,
      φ₁ (fun k : Fin 2 ↦ if k = 0 then b0 else b1) =
        φ₂ (fun k : Fin 2 ↦ if k = 0 then b0 else b1)) :
    projMk 2 (permPhaseUnitary σ₁ φ₁) = projMk 2 (permPhaseUnitary σ₂ φ₂) := by
  apply congrArg (projMk 2)
  congr 1
  · ext x k
    have hx : x = fun q : Fin 2 ↦ if q = 0 then x 0 else x 1 := by
      ext q; fin_cases q <;> rfl
    rw [hx]
    fin_cases k
    · exact hσ0 (x 0) (x 1)
    · exact hσ1 (x 0) (x 1)
  · apply funext
    intro x
    have hx : x = fun q : Fin 2 ↦ if q = 0 then x 0 else x 1 := by
      ext q; fin_cases q <;> rfl
    rw [hx]
    exact hφ (x 0) (x 1)

lemma pCX10_pT0_pCX01_pCX10_pT1 (m a e : ℕ) :
    pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 0 ^ a *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
        pT 2 m 1 ^ e =
      pT 2 m 0 ^ e * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
        pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 1 ^ a *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) := by
  simp only [pCX_def, pT_def, gateCXU_def, gateTU_def, ← projMk_pow, permPhaseUnitary_pow_diag,
    ← projMk_mul, permPhaseUnitary_mul, one_mul, mul_one]
  refine fin2_permPhase_eq_of_bool ?_ ?_ ?_ <;>
    intro b0 b1 <;> cases b0 <;> cases b1 <;>
    simp [cnotPerm01_0, cnotPerm01_1, cnotPerm10_0, cnotPerm10_1, mul_comm]

lemma evalCX3_left_pCX01 (m a e : ℕ) :
    pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pT 2 m 1 ^ a *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
        pT 2 m 1 ^ e * pCX 2 (by decide : (0 : Fin 2) ≠ 1) =
      pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 0 ^ a * pT 2 m 1 ^ e *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) := by
  simp only [pCX_def, pT_def, gateCXU_def, gateTU_def, ← projMk_pow, permPhaseUnitary_pow_diag,
    ← projMk_mul, permPhaseUnitary_mul, one_mul, mul_one]
  refine fin2_permPhase_eq_of_bool ?_ ?_ ?_ <;>
    intro b0 b1 <;> cases b0 <;> cases b1 <;>
    simp [cnotPerm01_0, cnotPerm01_1, cnotPerm10_0, cnotPerm10_1, mul_comm]

lemma evalCX3_left_pCX10 (m a e : ℕ) :
    pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 m 0 ^ a *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
        pT 2 m 1 ^ e * pCX 2 (by decide : (0 : Fin 2) ≠ 1) =
      pT 2 m 0 ^ e * pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pT 2 m 1 ^ a *
        pCX 2 (by decide : (1 : Fin 2) ≠ 0) := by
  have h := congrArg (fun g ↦ g * pCX 2 fin2_01) (pCX10_pT0_pCX01_pCX10_pT1 m a e)
  calc pCX 2 fin2_10 * pT 2 m 0 ^ a * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ e *
        pCX 2 fin2_01
      = (pT 2 m 0 ^ e * pCX 2 fin2_01 * pCX 2 fin2_10 * pT 2 m 1 ^ a * pCX 2 fin2_01) *
          pCX 2 fin2_01 := h
    _ = pT 2 m 0 ^ e * (pCX 2 fin2_01 * (pCX 2 fin2_10 * pT 2 m 1 ^ a)) := by
        simp only [mul_assoc, pCX_mul_self, mul_one]
    _ = pT 2 m 0 ^ e * pCX 2 fin2_01 * pT 2 m 1 ^ a * pCX 2 fin2_10 := by
        rw [(Commute.pow_left (pT_fst_comm_pCX 2 m fin2_10) a).eq.symm]
        simp only [← mul_assoc]

lemma pT_snd_pow_mul_pCX_pCX {n m : ℕ} {i j : Fin n} (hij : i ≠ j) (e : ℕ) :
    pT n m j ^ e * pCX n hij * pCX n hij.symm =
      pCX n hij * pCX n hij.symm * pT n m i ^ e := by
  have h : SemiconjBy (pCX n hij * pCX n hij.symm) (pT n m i) (pT n m j) := by
    rw [SemiconjBy]
    have h1 := pT_snd_mul_pCX_pCX n m hij
    simpa [mul_assoc] using h1.symm
  have hz := (h.pow_right e).eq
  simpa [mul_assoc] using hz.symm

lemma card_fin2_params (m : ℕ) (hm : 0 < m) :
    Fintype.card (Fin (m / Nat.gcd m 2) × (Fin 2 → Bool) × (Fin 2 → Fin m)) =
      4 * m ^ 3 / Nat.gcd m 2 := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : Fintype.card (Fin (m / Nat.gcd m 2) × (Fin 2 → Bool) × (Fin 2 → Fin m)) =
      (m / Nat.gcd m 2) * (4 * m ^ 2) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [h1, Nat.div_mul_right_comm (Nat.gcd_dvd_left m 2) (4 * m ^ 2)]
  congr 1
  ring

end TwoQubitHelpers

section TheoremCS

/-- Canonical element `CS_{0,1}^e * X_0^{k_0} X_1^{k_1} T_0^{l_0} T_1^{l_1}` of
`csDihedralGroup 2 m`. -/
noncomputable def csCanonicalEval (m : ℕ) (e : Fin (m / Nat.gcd m 2))
    (k : Fin 2 → Bool) (l : Fin 2 → Fin m) : projUnitary 2 :=
  pCS 2 m (by decide : (0 : Fin 2) ≠ 1) ^ (e : ℕ) * localDihedralEval 2 m k l

lemma csCanonicalEval_def (m : ℕ) (e : Fin (m / Nat.gcd m 2))
    (k : Fin 2 → Bool) (l : Fin 2 → Fin m) :
    csCanonicalEval m e k l =
      pCS 2 m (by decide : (0 : Fin 2) ≠ 1) ^ (e : ℕ) * localDihedralEval 2 m k l := by rfl

lemma csCanonicalEval_eq (m : ℕ) (e : Fin (m / Nat.gcd m 2))
    (k : Fin 2 → Bool) (l : Fin 2 → Fin m) :
    csCanonicalEval m e k l =
      pCS 2 m (by decide : (0 : Fin 2) ≠ 1) ^ (e : ℕ) *
        ((if k 0 then pX 2 0 else 1) * (if k 1 then pX 2 1 else 1) *
          pT 2 m 0 ^ (l 0 : ℕ) * pT 2 m 1 ^ (l 1 : ℕ)) := by
  rw [csCanonicalEval, localDihedralEval_two_eq]

lemma csCanonicalEval_mem_csDihedral (m : ℕ) (e : Fin (m / Nat.gcd m 2))
    (k : Fin 2 → Bool) (l : Fin 2 → Fin m) :
    csCanonicalEval m e k l ∈ csDihedralGroup 2 m :=
  mul_mem (pow_mem (pCS_mem_csDihedralGroup 2 m fin2_01) (e : ℕ))
    (localDihedralGroup_le_csDihedralGroup 2 m (localDihedralEval_mem_localDihedralGroup 2 m k l))

lemma csCanonicalEval_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun p : Fin (m / Nat.gcd m 2) × (Fin 2 → Bool) × (Fin 2 → Fin m) ↦
      csCanonicalEval m p.1 p.2.1 p.2.2) := by
  rintro ⟨e₁, k₁, l₁⟩ ⟨e₂, k₂, l₂⟩ heq
  dsimp only at heq
  rw [csCanonicalEval, csCanonicalEval] at heq
  have hcs : pCS 2 m fin2_01 ^ ((e₁ : ℤ) - (e₂ : ℤ)) =
      localDihedralEval 2 m k₂ l₂ * (localDihedralEval 2 m k₁ l₁)⁻¹ := by
    rw [sub_eq_add_neg, add_comm (e₁ : ℤ), zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
    calc (pCS 2 m fin2_01 ^ (e₂ : ℕ))⁻¹ * pCS 2 m fin2_01 ^ (e₁ : ℕ)
        = (pCS 2 m fin2_01 ^ (e₂ : ℕ))⁻¹ *
            (pCS 2 m fin2_01 ^ (e₁ : ℕ) * localDihedralEval 2 m k₁ l₁) *
            (localDihedralEval 2 m k₁ l₁)⁻¹ := by
          simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = (pCS 2 m fin2_01 ^ (e₂ : ℕ))⁻¹ *
            (pCS 2 m fin2_01 ^ (e₂ : ℕ) * localDihedralEval 2 m k₂ l₂) *
            (localDihedralEval 2 m k₁ l₁)⁻¹ := by rw [heq]
      _ = localDihedralEval 2 m k₂ l₂ * (localDihedralEval 2 m k₁ l₁)⁻¹ := by
          simp only [← mul_assoc, inv_mul_cancel, one_mul]
  have hmem : pCS 2 m fin2_01 ^ ((e₁ : ℤ) - (e₂ : ℤ)) ∈ localDihedralGroup 2 m := by
    rw [hcs]
    exact mul_mem (localDihedralEval_mem_localDihedralGroup 2 m k₂ l₂)
      (inv_mem (localDihedralEval_mem_localDihedralGroup 2 m k₁ l₁))
  have he : e₁ = e₂ := fin_eq_of_sub_dvd ((pCS_zpow_mem_localDihedral_iff hm fin2_01 _).mp hmem)
  subst he
  have hw : localDihedralEval 2 m k₁ l₁ = localDihedralEval 2 m k₂ l₂ := mul_left_cancel heq
  have hkl : (k₁, l₁) = (k₂, l₂) := localDihedralEval_injective hm hw
  rcases Prod.ext_iff.mp hkl with ⟨rfl, rfl⟩
  rfl

/-- Inductive representation of `hSet 2 m r` as `CS_{0,1}^e * w` with `|e| ≤ r` and
`w ∈ localDihedralGroup 2 m`. -/
lemma hSet_two_subset_csPow_local {m r : ℕ} (hm : 0 < m) {u : projUnitary 2}
    (hu : u ∈ hSet 2 m r) :
    ∃ (e : ℤ) (w : projUnitary 2),
      e.natAbs ≤ r ∧ w ∈ localDihedralGroup 2 m ∧
        u = pCS 2 m (by decide : (0 : Fin 2) ≠ 1) ^ e * w := by
  induction r generalizing u with
  | zero =>
    rw [mem_hSet_zero_iff hm] at hu
    exact ⟨0, u, Nat.zero_le _, hu, by simp⟩
  | succ r ih =>
    obtain ⟨i, j, hij, e₁, he₁, u', hu', rfl⟩ := hSet_succ_decomposition hm hu
    have hij_eq : i = 0 ∧ j = 1 := by constructor <;> ext <;> omega
    rcases hij_eq with ⟨rfl, rfl⟩
    obtain ⟨e₂, w, he₂, hw, rfl⟩ := ih hu'
    refine ⟨e₁ + e₂, w, ?_, hw, ?_⟩
    · have h1 : e₁.natAbs = 1 := by rcases he₁ with rfl | rfl <;> decide
      calc (e₁ + e₂).natAbs ≤ e₁.natAbs + e₂.natAbs := Int.natAbs_add_le e₁ e₂
        _ ≤ 1 + r := Nat.add_le_add h1.le he₂
        _ = r + 1 := Nat.add_comm 1 r
    · rw [zpow_add, mul_assoc]

lemma exists_csCanonicalEval_of_mem_csDihedral {m : ℕ} (hm : 0 < m) {u : projUnitary 2}
    (hu : u ∈ csDihedralGroup 2 m) :
    ∃ (e : Fin (m / Nat.gcd m 2)) (k : Fin 2 → Bool) (l : Fin 2 → Fin m),
      u = csCanonicalEval m e k l := by
  obtain ⟨c, hc, rfl⟩ := exists_xt_cs_circuit_of_mem_csDihedral hm hu
  have hmem : evalCircuit 2 m c ∈ hSet 2 m (csCount c) := mem_hSet_iff.mpr ⟨c, hc, rfl, rfl⟩
  obtain ⟨e, w, _, hw, heq⟩ := hSet_two_subset_csPow_local hm hmem
  let q := m / Nat.gcd m 2
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m 2))
    (Nat.gcd_pos_of_pos_left 2 hm)
  let rInt : ℤ := e % (q : ℤ)
  have hr0 : 0 ≤ rInt := Int.emod_nonneg e (Int.natCast_ne_zero.mpr hq_pos.ne')
  have hr_lt : rInt < (q : ℤ) := Int.emod_lt_of_pos e (Int.natCast_pos.mpr hq_pos)
  have hdiv : (q : ℤ) * (e / (q : ℤ)) + rInt = e := Int.mul_ediv_add_emod e (q : ℤ)
  let eFin : Fin q := ⟨rInt.toNat, by omega⟩
  have hePow : pCS 2 m fin2_01 ^ e = pCS 2 m fin2_01 ^ (eFin : ℕ) := by
    have hrCast : ((eFin : ℕ) : ℤ) = rInt := by dsimp [eFin]; omega
    have hq1 : pCS 2 m fin2_01 ^ ((q : ℤ) * (e / (q : ℤ))) = 1 :=
      (pCS_zpow_eq_one_iff hm fin2_01 _).mpr ⟨e / (q : ℤ), rfl⟩
    rw [← hdiv, zpow_add, hq1, one_mul, ← hrCast, zpow_natCast]
  obtain ⟨k, l, rfl⟩ := exists_localDihedralEval_of_mem hm hw
  exact ⟨eFin, k, l, by rw [heq, hePow, csCanonicalEval]⟩

/-- Explicit bijection `Fin (m / gcd m 2) × (Fin 2 → Bool) × (Fin 2 → Fin m) ≃ csDihedralGroup 2 m`.
-/
noncomputable def csDihedralEquiv (m : ℕ) (hm : 0 < m) :
    Fin (m / Nat.gcd m 2) × (Fin 2 → Bool) × (Fin 2 → Fin m) ≃ csDihedralGroup 2 m :=
  Equiv.ofBijective
    (fun p ↦ ⟨csCanonicalEval m p.1 p.2.1 p.2.2,
      csCanonicalEval_mem_csDihedral m p.1 p.2.1 p.2.2⟩)
    ⟨fun _ _ h ↦ csCanonicalEval_injective hm (congrArg Subtype.val h),
     fun ⟨u, hu⟩ ↦ by
       obtain ⟨e, k, l, rfl⟩ := exists_csCanonicalEval_of_mem_csDihedral hm hu
       exact ⟨(e, k, l), rfl⟩⟩

/-- Order of the two-qubit $CS$-Dihedral group:
`|csDihedralGroup 2 m| = 4 * m ^ 3 / gcd m 2`. -/
theorem card_csDihedralGroup {m : ℕ} (hm : 0 < m) :
    Nat.card (csDihedralGroup 2 m) = 4 * m ^ 3 / Nat.gcd m 2 := by
  rw [← Nat.card_congr (csDihedralEquiv m hm), Nat.card_eq_fintype_card, card_fin2_params m hm]

/-- Signed-exponent residue representation for `CS_{0,1}^e`: every `e : Fin (m / d)` agrees modulo
`m / d` with an integer `e'` satisfying `|e'| ≤ ⌈(m - d) / (2 * d)⌉`. -/
theorem thm_CS_signed_exponent {m : ℕ} (hm : 0 < m) (e : Fin (m / Nat.gcd m 2)) :
    ∃ e' : ℤ, e'.natAbs ≤ (m - Nat.gcd m 2) ⌈/⌉ (2 * Nat.gcd m 2) ∧
      pCS 2 m (by decide : (0 : Fin 2) ≠ 1) ^ (e : ℕ) =
        pCS 2 m (by decide : (0 : Fin 2) ≠ 1) ^ e' := by
  let d := Nat.gcd m 2
  let q := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left 2 hm
  have hmd : m = q * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left m 2)).symm
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m 2)) hd_pos
  have hceil : (m - d) ⌈/⌉ (2 * d) = q / 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hqd : d ≤ q * d := Nat.le_mul_of_pos_left d hq_pos
    have hnum : m - d + 2 * d - 1 = (q + 1) * d - 1 := by
      rw [hmd, Nat.add_mul, one_mul]
      omega
    rw [hnum]
    have hqd1 : 1 ≤ (q + 1) * d := Nat.mul_pos (Nat.succ_pos q) hd_pos
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hq2 : q = 2 * k := by omega
      have hlo : k * (2 * d) ≤ (q + 1) * d - 1 :=
        Nat.le_sub_one_of_lt (by rw [hq2]; nlinarith)
      have hhi : (q + 1) * d - 1 < (k + 1) * (2 * d) :=
        Nat.lt_of_lt_of_le (Nat.sub_lt hqd1 Nat.one_pos) (by rw [hq2]; nlinarith)
      have hres : ((q + 1) * d - 1) / (2 * d) = k := Nat.div_eq_of_lt_le hlo hhi
      omega
    · have hq2 : q = 2 * k + 1 := by omega
      have hlo : k * (2 * d) ≤ (q + 1) * d - 1 :=
        Nat.le_sub_one_of_lt (by rw [hq2]; nlinarith)
      have hhi : (q + 1) * d - 1 < (k + 1) * (2 * d) :=
        Nat.lt_of_lt_of_le (Nat.sub_lt hqd1 Nat.one_pos) (by rw [hq2]; nlinarith)
      have hres : ((q + 1) * d - 1) / (2 * d) = k := Nat.div_eq_of_lt_le hlo hhi
      omega
  rw [hceil]
  by_cases hle : (e : ℕ) ≤ q / 2
  · exact ⟨(e : ℤ), by simpa using hle, (zpow_natCast _ _).symm⟩
  · refine ⟨(e : ℤ) - (q : ℤ), ?_, ?_⟩
    · have hlt : (e : ℕ) < q := e.isLt
      omega
    · have hq1 : pCS 2 m fin2_01 ^ (q : ℤ) = 1 :=
        (pCS_zpow_eq_one_iff hm fin2_01 _).mpr dvd_rfl
      rw [sub_eq_add_neg, zpow_add, zpow_neg, hq1, inv_one, mul_one, zpow_natCast]

end TheoremCS

section LemmaCS1CX1

lemma pCS_zpow_mul_fSet_one {m : ℕ} (hm : 0 < m) {i j : Fin 2} (hij : i ≠ j)
    (e : ℤ) {u : projUnitary 2} (hu : u ∈ fSet 2 m 1) :
    pCS 2 m hij ^ e * u ∈ fSet 2 m 1 := by
  obtain ⟨a, b, hab, l, _, w, hw, rfl⟩ := fSet_succ_decomposition hm hu
  have hw_loc : w ∈ localDihedralGroup 2 m := (mem_fSet_zero_iff hm w).mp hw
  have hcs_eq : pCS 2 m hij = pCS 2 m hab := (pCS_fin2_eq hij m).trans (pCS_fin2_eq hab m).symm
  have hcomm : pCS 2 m hab ^ e * pT 2 m b ^ l = pT 2 m b ^ l * pCS 2 m hab ^ e := by
    rw [← zpow_natCast]
    exact (pT_zpow_comm_pCS_zpow 2 m b hab (l : ℤ) e).symm
  rw [hcs_eq, ← mul_assoc, ← mul_assoc, hcomm, mul_assoc (pT 2 m b ^ l), pCS_zpow_mul_pCX 2 m hab e]
  have hT_L : pT 2 m b ^ l * (pT 2 m a ^ e * pT 2 m b ^ e) ∈ localDihedralGroup 2 m :=
    mul_mem (pow_mem (pT_mem_localDihedral 2 m b) l)
      (mul_mem (zpow_mem (pT_mem_localDihedral 2 m a) e)
        (zpow_mem (pT_mem_localDihedral 2 m b) e))
  have hT_R : pT 2 m b ^ (-e) * w ∈ localDihedralGroup 2 m :=
    mul_mem (zpow_mem (pT_mem_localDihedral 2 m b) _) hw_loc
  have hmid : (pT 2 m b ^ l * (pT 2 m a ^ e * pT 2 m b ^ e)) *
      pCX 2 hab * (pT 2 m b ^ (-e) * w) ∈ fSet 2 m 1 :=
    fSet_mul_localDihedral hm (mul_fSet_of_mem_localDihedral hm hT_L (pCX_mem_fSet_one hab)) hT_R
  simpa only [mul_assoc] using hmid

/-- Any two-qubit circuit with one `CS`/`CS†` gate and one `CX` gate evaluates to an element of
`fSet 2 m 1`, i.e., can be rewritten with no `CS` gates and one `CX` gate. -/
theorem lem_CS1CX1 {m : ℕ} (hm : 0 < m) (c : List (CircuitGate 2 m))
    (hcs : csCount c = 1) (hcx : cxCount c = 1) :
    evalCircuit 2 m c ∈ fSet 2 m 1 := by
  induction c with
  | nil => simp at hcs
  | cons g c ih =>
    rw [evalCircuit_cons]
    cases g with
    | x q =>
      rw [csCount_x] at hcs
      rw [cxCount_x] at hcx
      rw [evalGate_x]
      exact mul_fSet_of_mem_localDihedral hm (pX_mem_localDihedral 2 m q) (ih hcs hcx)
    | t q =>
      rw [csCount_t] at hcs
      rw [cxCount_t] at hcx
      rw [evalGate_t]
      exact mul_fSet_of_mem_localDihedral hm (pT_mem_localDihedral 2 m q) (ih hcs hcx)
    | cx i j hij =>
      rw [csCount_cx] at hcs
      rw [cxCount_cx] at hcx
      have hmemH : evalCircuit 2 m c ∈ hSet 2 m 1 :=
        mem_hSet_iff.mpr ⟨c, isXTCSCircuit_of_cxCount_zero (by omega), hcs, rfl⟩
      obtain ⟨a, b, hab, e, _, w, hw, heq⟩ := hSet_succ_decomposition hm hmemH
      have hw_loc : w ∈ localDihedralGroup 2 m := (mem_hSet_zero_iff hm w).mp hw
      have hcs_eq : pCS 2 m hab.ne = pCS 2 m hij :=
        (pCS_fin2_eq hab.ne m).trans (pCS_fin2_eq hij m).symm
      rw [evalGate_cx, heq, hcs_eq, ← mul_assoc, pCX_mul_pCS_zpow 2 m hij e]
      have hT_L : pT 2 m j ^ (-e) ∈ localDihedralGroup 2 m :=
        zpow_mem (pT_mem_localDihedral 2 m j) _
      have hT_R : pT 2 m i ^ e * pT 2 m j ^ e * w ∈ localDihedralGroup 2 m :=
        mul_mem (mul_mem (zpow_mem (pT_mem_localDihedral 2 m i) e)
          (zpow_mem (pT_mem_localDihedral 2 m j) e)) hw_loc
      have hmid : pT 2 m j ^ (-e) * (pCX 2 hij * (pT 2 m i ^ e * pT 2 m j ^ e * w)) ∈
          fSet 2 m 1 :=
        mul_fSet_of_mem_localDihedral hm hT_L
          (fSet_mul_localDihedral hm (pCX_mem_fSet_one hij) hT_R)
      simpa only [mul_assoc] using hmid
    | cs i j hij =>
      rw [csCount_cs] at hcs
      rw [cxCount_cs] at hcx
      have hmemF : evalCircuit 2 m c ∈ fSet 2 m 1 :=
        mem_fSet_iff.mpr ⟨c, isXTCXCircuit_of_csCount_zero (by omega), hcx, rfl⟩
      rw [evalGate_cs, ← zpow_one (pCS 2 m hij)]
      exact pCS_zpow_mul_fSet_one hm hij 1 hmemF
    | csInv i j hij =>
      rw [csCount_csInv] at hcs
      rw [cxCount_csInv] at hcx
      have hmemF : evalCircuit 2 m c ∈ fSet 2 m 1 :=
        mem_fSet_iff.mpr ⟨c, isXTCXCircuit_of_csCount_zero (by omega), hcx, rfl⟩
      rw [evalGate_csInv, ← zpow_neg_one (pCS 2 m hij)]
      exact pCS_zpow_mul_fSet_one hm hij (-1) hmemF

end LemmaCS1CX1

end Papers.arxiv_2006_12042
