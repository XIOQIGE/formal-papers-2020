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

public import Papers.arxiv_2006_12042.TwoQubit

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Source Discrepancies and Joint Non-Vacuity Witnesses

Formalizes counterexamples and disproofs under standard Lean axioms for the four literal source
discrepancies in `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), together with concrete non-vacuity checks on the two-qubit benchmark
$m = 8$:
- Corollary 5 (`CNOT_Dihedral_CS_general_paper_final.tex:265-271`): the formula
  $(2m)^n (m/d)^r (n^2 - n)^r$ bounds only the single layer $F(r)$ (`card_fSet_le`) and fails
  for elements with at most $r$ $CX$ gates (`erratum_cor1_fLeSet_two_one_false`,
  `erratum_cor1_witness_m8`, `erratum_cor1_minCXCountCS_m8`).
- Remark 4 (, `CNOT_Dihedral_CS_general_paper_final.tex:256-263`): $|H(1)| = 2|H(0)|$
  at $n = 2$ requires $3 \le m / \gcd(m, 2)$ and fails for $m \in \{1, 2, 4\}$
  (`erratum_rem_hSet_m4`, `erratum_rem_hSet_le_two`).
- Theorem 1 (, `CNOT_Dihedral_CS_general_paper_final.tex:185, 442`): the
  literal integer set equality fails for all $m / d \ge 2$ (`erratum_thmCS_set_ne`,
  `erratum_thmCS_m8_card_ne`), and the proof's strict bound $r < \lceil (m-d)/(2d) \rceil$ fails
  for $CS^2$ at $m = 8$ and $CS$ at $m = 3$ (`erratum_thmCS_strict_bound_m8`,
  `erratum_thmCS_strict_bound_m3`).
- Section 2 `T(m)` typo (`CNOT_Dihedral_CS_general_paper_final.tex:278` vs line `120`):
  $e^{i\pi/m} \ne e^{2\pi i/m}$ for all $m \ge 1$ (`erratum_sec2_T_formula`,
  `erratum_sec2_T_matrix_entry`).

## Source correspondence

Corresponds to `CNOT_Dihedral_CS_general_paper_final.tex`
(`arXiv:2006.12042v1`), lines 120, 185, 256–263, 265–271, 278, and 442.

## Formalization notes

All four items documented under `## Formalization Notes` in `Papers/arxiv_2006_12042/README.md`
are formally disproved here under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2006_12042

section CorollaryOneErratum

/-- Exact cumulative cardinality $|F(0) \cup F(1)| = (2m)^2 + 8m^3 / \gcd(m, 2)$ on two qubits
for all `0 < m`. -/
theorem card_fLeSet_two_one {m : ℕ} (hm : 0 < m) :
    (fLeSet 2 m 1).ncard = (2 * m) ^ 2 + 8 * m ^ 3 / Nat.gcd m 2 := by
  rw [card_fLeSet_one hm, rem_fSet_two_one hm, card_fSet_zero hm]
  have hd1 : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
  have hd3 : Nat.gcd m 2 ∣ m ^ 3 := hd1.trans (dvd_pow_self m (by decide))
  rw [Nat.mul_div_assoc 2 hd1, Nat.mul_div_assoc 8 hd3, mul_assoc 2,
    Nat.div_mul_right_comm hd1 ((2 * m) ^ 2)]
  have hpow : m * (2 * m) ^ 2 = 4 * m ^ 3 := by ring
  rw [hpow, Nat.mul_div_assoc 4 hd3]
  ring

/-- For every `0 < m`, `|(fLeSet 2 m 1)|` strictly exceeds `(2m)^2 (m / gcd m 2)^1 (2^2 - 2)^1`,
refuting the single-layer count formula as a bound on elements with at most `1` `CX` gate. -/
theorem erratum_cor1_fLeSet_two_one_false {m : ℕ} (hm : 0 < m) :
    ¬ ((fLeSet 2 m 1).ncard ≤ (2 * m) ^ 2 * (m / Nat.gcd m 2) ^ 1 * (2 ^ 2 - 2) ^ 1) := by
  rw [card_fLeSet_two_one hm]
  have hd1 : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
  have hd3 : Nat.gcd m 2 ∣ m ^ 3 := hd1.trans (dvd_pow_self m (by decide))
  have hpow1 : (m / Nat.gcd m 2) ^ 1 = m / Nat.gcd m 2 := pow_one _
  have hpow2 : (2 ^ 2 - 2 : ℕ) ^ 1 = 2 := by decide
  rw [hpow1, hpow2, ← Nat.mul_div_assoc ((2 * m) ^ 2) hd1,
    Nat.div_mul_right_comm (hd1.trans (dvd_mul_left m _)) 2]
  have hmul : (2 * m) ^ 2 * m * 2 = 8 * m ^ 3 := by ring
  rw [hmul]
  have hpos : 0 < (2 * m) ^ 2 := by positivity
  omega

/-- At `(n = 2, m = 8, r = 1)`, `|(fLeSet 2 8 1)| = 2304 > 2048`. -/
theorem erratum_cor1_witness_m8 :
    (fLeSet 2 8 1).ncard = 2304 ∧
      (2 * 8) ^ 2 * (8 / Nat.gcd 8 2) ^ 1 * (2 ^ 2 - 2) ^ 1 = 2048 ∧
      ¬ ((fLeSet 2 8 1).ncard ≤ (2 * 8) ^ 2 * (8 / Nat.gcd 8 2) ^ 1 * (2 ^ 2 - 2) ^ 1) := by
  have hcard : (fLeSet 2 8 1).ncard = 2304 := by
    rw [card_fLeSet_two_one (by decide), show Nat.gcd 8 2 = 2 by decide]
    norm_num
  have hbound : (2 * 8) ^ 2 * (8 / Nat.gcd 8 2) ^ 1 * (2 ^ 2 - 2) ^ 1 = 2048 := by decide
  rw [hcard, hbound]
  exact ⟨rfl, rfl, by decide⟩

/-- Allowing `CS` and `CS†` gates at `(n = 2, m = 8, r = 1)` gives
`{u ∈ cnotDihedralGroup 2 8 | minCXCountCS 2 8 u ≤ 1}.ncard = 3072 > 2048`. -/
theorem erratum_cor1_minCXCountCS_m8 :
    {u : projUnitary 2 | u ∈ cnotDihedralGroup 2 8 ∧ minCXCountCS 2 8 u ≤ 1}.ncard = 3072 ∧
      ¬ (3072 ≤ (2 * 8) ^ 2 * (8 / Nat.gcd 8 2) ^ 1 * (2 ^ 2 - 2) ^ 1) := by
  have hset : {u : projUnitary 2 | u ∈ cnotDihedralGroup 2 8 ∧ minCXCountCS 2 8 u ≤ 1} =
      (csDihedralGroup 2 8 : Set (projUnitary 2)) ∪ classCX1 8 := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hu, hle⟩
      rcases thm_CSCX_partition (by decide : 0 < 8) hu with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hm2⟩ | ⟨_, hm3⟩
      · exact Or.inl h
      · exact Or.inr h
      · omega
      · omega
    · rintro (hcs | hcx1)
      · have hu := csDihedralGroup_le_cnotDihedralGroup 2 8 hcs
        refine ⟨hu, ?_⟩
        rcases thm_CSCX_partition (by decide : 0 < 8) hu with
          ⟨_, hm0⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · omega
        · exact False.elim ((Set.disjoint_left.mp (disjoint_csDihedral_classCX1 8)) hcs h)
        · exact False.elim ((Set.disjoint_left.mp (disjoint_csDihedral_classCX2 8)) hcs h)
        · exact False.elim ((Set.disjoint_left.mp (disjoint_csDihedral_classCX3 8)) hcs h)
      · have hu := classCX1_subset_cnotDihedral 8 hcx1
        refine ⟨hu, ?_⟩
        rcases thm_CSCX_partition (by decide : 0 < 8) hu with
          ⟨h, _⟩ | ⟨_, hm1⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact False.elim ((Set.disjoint_left.mp (disjoint_csDihedral_classCX1 8)) h hcx1)
        · omega
        · exact False.elim ((Set.disjoint_left.mp (disjoint_classCX1_classCX2 8)) hcx1 h)
        · exact False.elim ((Set.disjoint_left.mp (disjoint_classCX1_classCX3 8)) hcx1 h)
  have hfin_cs : (csDihedralGroup 2 8 : Set (projUnitary 2)).Finite := by
    have : Finite (csDihedralGroup 2 8) := Nat.finite_of_card_ne_zero (by
      rw [card_csDihedralGroup (by decide)]; decide)
    exact Set.toFinite _
  have hfin_cx1 : (classCX1 8).Finite := by
    rw [← fSet_two_one_eq_classCX1 (by decide)]
    exact fSet_finite (by decide) 1
  have hcs_nc : (csDihedralGroup 2 8 : Set (projUnitary 2)).ncard =
      Nat.card (csDihedralGroup 2 8) := by
    rw [← Nat.card_coe_set_eq]
    rfl
  have hcard : {u : projUnitary 2 | u ∈ cnotDihedralGroup 2 8 ∧ minCXCountCS 2 8 u ≤ 1}.ncard =
      3072 := by
    rw [hset, Set.ncard_union_eq (disjoint_csDihedral_classCX1 8) hfin_cs hfin_cx1,
      hcs_nc, card_csDihedralGroup (by decide), card_classCX1 (by decide),
      show Nat.gcd 8 2 = 2 by decide]
    norm_num
  rw [hcard]
  exact ⟨rfl, by decide⟩

private lemma cxCount_eq_zero_one_qubit {m : ℕ} (c : List (CircuitGate 1 m)) :
    cxCount c = 0 := by
  induction c with
  | nil => simp
  | cons g c ih =>
    cases g with
    | x _ | t _ => simp [ih]
    | cx i j hij | cs i j hij | csInv i j hij =>
      exact False.elim (hij (Subsingleton.elim i j))

/-- On one qubit (`n = 1`), `fLeSet 1 m r = fSet 1 m 0` has cardinality `2 * m` for all
`0 < m` and every `r : ℕ`. -/
theorem card_fLeSet_one_qubit {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (fLeSet 1 m r).ncard = 2 * m := by
  have heq : fLeSet 1 m r = fSet 1 m 0 := by
    ext u
    simp only [mem_fLeSet_iff, mem_fSet_iff]
    constructor
    · rintro ⟨k, _, c, hc, _, rfl⟩
      exact ⟨c, hc, cxCount_eq_zero_one_qubit c, rfl⟩
    · intro hu
      exact ⟨0, Nat.zero_le r, hu⟩
  rw [heq, card_fSet_zero hm, pow_one]

/-- On one qubit (`n = 1`), for every `0 < m` and `1 ≤ r`, `|(fLeSet 1 m r)| = 2 * m > 0`,
refuting the Corollary 5 bound `(2m)^n (m/d)^r (n^2 - n)^r = 0`. -/
theorem erratum_cor5_fLeSet_one_false {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) :
    ¬ ((fLeSet 1 m r).ncard ≤ (2 * m) ^ 1 * (m / Nat.gcd m 2) ^ r * (1 ^ 2 - 1) ^ r) := by
  rw [card_fLeSet_one_qubit hm r]
  have hsub : 1 ^ 2 - 1 = 0 := by decide
  have hpow : (1 ^ 2 - 1 : ℕ) ^ r = 0 := by rw [hsub, zero_pow (by omega)]
  rw [hpow, mul_zero]
  omega

end CorollaryOneErratum

section RemarkOneErratum

/-- Concrete counterexample at `m = 4`: `|H(1)| = |H(0)| = 64 ≠ 128 = 2 * |H(0)|`. -/
theorem erratum_rem_hSet_m4 :
    (hSet 2 4 0).ncard = 64 ∧ (hSet 2 4 1).ncard = 64 ∧
      (hSet 2 4 1).ncard ≠ 2 * (hSet 2 4 0).ncard := by
  have h0 : (hSet 2 4 0).ncard = 64 := by
    rw [card_hSet_zero (by decide)]
    norm_num
  have h1 : (hSet 2 4 1).ncard = 64 := by
    rw [card_hSet_two_one_of_le_two (by decide) (by decide), h0]
  exact ⟨h0, h1, by omega⟩

/-- General refutation of `|H(1)| = 2 * |H(0)|` on two qubits whenever `0 < m` and
`m / gcd m 2 ≤ 2` (i.e., `m ∈ {1, 2, 4}`). -/
theorem erratum_rem_hSet_le_two {m : ℕ} (hm : 0 < m) (hle : m / Nat.gcd m 2 ≤ 2) :
    (hSet 2 m 1).ncard ≠ 2 * (hSet 2 m 0).ncard := by
  have hiff := (rem_hSet_two_one_iff hm).not
  omega

end RemarkOneErratum

section TheoremCSErrata

/-- Whenever `0 < m` and `2 ≤ m / gcd m 2`, `{0, ..., m / gcd m 2 - 1}` differs as a subset of
`ℤ` from `{e : ℤ | |e| ≤ ⌈(m - gcd m 2) / (2 * gcd m 2)⌉}`. -/
theorem erratum_thmCS_set_ne {m : ℕ} (hm : 0 < m) (hq : 2 ≤ m / Nat.gcd m 2) :
    ({e : ℤ | 0 ≤ e ∧ e < (m / Nat.gcd m 2 : ℕ)} : Set ℤ) ≠
      {e : ℤ | e.natAbs ≤ (m - Nat.gcd m 2) ⌈/⌉ (2 * Nat.gcd m 2)} := by
  let d := Nat.gcd m 2
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left 2 hm
  have h2d_le : 2 * d ≤ m := by
    have hmul : (m / d) * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m 2)
    have hle : 2 * d ≤ (m / d) * d := Nat.mul_le_mul_right d hq
    omega
  have hceil_ge : 1 ≤ (m - d) ⌈/⌉ (2 * d) := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_pos (by omega) (by positivity)
  intro heq
  have hmemR : (-1 : ℤ) ∈ {e : ℤ | e.natAbs ≤ (m - d) ⌈/⌉ (2 * d)} := by
    simpa [Set.mem_ofPred_eq] using hceil_ge
  rw [← heq] at hmemR
  have hneg : ¬ (0 ≤ (-1 : ℤ)) := by omega
  exact hneg hmemR.1

/-- At `m = 8`, `{0, 1, 2, 3}` has cardinality `4`, whereas `{-2, -1, 0, 1, 2}` has cardinality
`5`. -/
theorem erratum_thmCS_m8_card_ne :
    ({e : ℤ | 0 ≤ e ∧ e < (8 / Nat.gcd 8 2 : ℕ)} : Set ℤ).ncard = 4 ∧
      ({e : ℤ | e.natAbs ≤ (8 - Nat.gcd 8 2) ⌈/⌉ (2 * Nat.gcd 8 2)} : Set ℤ).ncard = 5 := by
  have hgcd : Nat.gcd 8 2 = 2 := by decide
  have hceil : (8 - Nat.gcd 8 2) ⌈/⌉ (2 * Nat.gcd 8 2) = 2 := by
    rw [hgcd, Nat.ceilDiv_eq_add_pred_div]
  have hL : ({e : ℤ | 0 ≤ e ∧ e < (8 / Nat.gcd 8 2 : ℕ)} : Set ℤ) =
      Set.range (fun k : Fin 4 ↦ (k : ℤ)) := by
    ext e
    rw [hgcd]
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨h0, h4⟩
      exact ⟨⟨e.toNat, by omega⟩, by dsimp; omega⟩
    · rintro ⟨k, rfl⟩
      have hk := k.isLt
      omega
  have hR : ({e : ℤ | e.natAbs ≤ (8 - Nat.gcd 8 2) ⌈/⌉ (2 * Nat.gcd 8 2)} : Set ℤ) =
      Set.range (fun k : Fin 5 ↦ (k : ℤ) - 2) := by
    ext e
    rw [hceil]
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hle
      exact ⟨⟨(e + 2).toNat, by omega⟩, by dsimp; omega⟩
    · rintro ⟨k, rfl⟩
      have hk := k.isLt
      omega
  have hinjL : Function.Injective (fun k : Fin 4 ↦ (k : ℤ)) :=
    fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)
  have hinjR : Function.Injective (fun k : Fin 5 ↦ (k : ℤ) - 2) :=
    fun _ _ h ↦ Fin.ext (Int.ofNat.inj (sub_left_inj.mp h))
  rw [hL, hR, ← Set.image_univ, ← Set.image_univ,
    Set.ncard_image_of_injective _ hinjL, Set.ncard_image_of_injective _ hinjR,
    Set.ncard_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- At `m = 8`, `CS_{0,1}^2 ∈ H(2)`, and no `r < ⌈(8 - gcd 8 2) / (2 * gcd 8 2)⌉ = 2` realizes
`CS_{0,1}^2` in `H(r)`, refuting a strict inequality in the signed-exponent bound. -/
theorem erratum_thmCS_strict_bound_m8 :
    let u := pCS 2 8 (by decide : (0 : Fin 2) ≠ 1) ^ 2
    u ∈ hSet 2 8 2 ∧
      ∀ r < (8 - Nat.gcd 8 2) ⌈/⌉ (2 * Nat.gcd 8 2), u ∉ hSet 2 8 r := by
  dsimp only
  have hmem2 : pCS 2 8 (by decide : (0 : Fin 2) ≠ 1) ^ 2 ∈ hSet 2 8 2 := by
    rw [mem_hSet_iff]
    refine ⟨[.cs 0 1 (by decide), .cs 0 1 (by decide)], ?_, by simp, by simp [pow_two]⟩
    rw [isXTCSCircuit_iff]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · rcases List.mem_singleton.mp hg with rfl
      simp
  refine ⟨hmem2, fun r hr hmem ↦ ?_⟩
  have hceil : (8 - Nat.gcd 8 2) ⌈/⌉ (2 * Nat.gcd 8 2) = 2 := by
    rw [show Nat.gcd 8 2 = 2 by decide, Nat.ceilDiv_eq_add_pred_div]
  rw [hceil] at hr
  obtain ⟨e, w, he, hw, heq⟩ := hSet_two_subset_csPow_local (by decide : 0 < 8) hmem
  have hcs : pCS 2 8 (by decide : (0 : Fin 2) ≠ 1) ^ ((2 : ℤ) - e) = w := by
    rw [show (2 : ℤ) - e = -e + ((2 : ℕ) : ℤ) by omega, zpow_add, zpow_neg, zpow_natCast, heq,
      ← mul_assoc, inv_mul_cancel, one_mul]
  have hwmem : pCS 2 8 (by decide : (0 : Fin 2) ≠ 1) ^ ((2 : ℤ) - e) ∈
      localDihedralGroup 2 8 := hcs ▸ hw
  have hdvd := (pCS_zpow_mem_localDihedral_iff (by decide : 0 < 8)
    (by decide : (0 : Fin 2) ≠ 1) ((2 : ℤ) - e)).mp hwmem
  rw [show (8 / Nat.gcd 8 2 : ℕ) = 4 by decide] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- At `m = 3`, `CS_{0,1} ∈ H(1)` while `⌈(3 - gcd 3 2) / (2 * gcd 3 2)⌉ = 1` and
`CS_{0,1} ∉ H(0)`. -/
theorem erratum_thmCS_strict_bound_m3 :
    let u := pCS 2 3 (by decide : (0 : Fin 2) ≠ 1)
    u ∈ hSet 2 3 1 ∧
      ∀ r < (3 - Nat.gcd 3 2) ⌈/⌉ (2 * Nat.gcd 3 2), u ∉ hSet 2 3 r := by
  dsimp only
  have hmem1 : pCS 2 3 (by decide : (0 : Fin 2) ≠ 1) ∈ hSet 2 3 1 := by
    rw [mem_hSet_iff]
    refine ⟨[.cs 0 1 (by decide)], ?_, by simp, by simp⟩
    rw [isXTCSCircuit_iff]
    intro g hg
    rcases List.mem_singleton.mp hg with rfl
    simp
  refine ⟨hmem1, fun r hr hmem ↦ ?_⟩
  have hceil : (3 - Nat.gcd 3 2) ⌈/⌉ (2 * Nat.gcd 3 2) = 1 := by
    rw [show Nat.gcd 3 2 = 1 by decide, Nat.ceilDiv_eq_add_pred_div]
  rw [hceil] at hr
  have hr0 : r = 0 := by omega
  subst hr0
  rw [mem_hSet_zero_iff (by decide : 0 < 3), ← zpow_one (pCS 2 3 (by decide : (0 : Fin 2) ≠ 1))]
    at hmem
  have hdvd := (pCS_zpow_mem_localDihedral_iff (by decide : 0 < 3)
    (by decide : (0 : Fin 2) ≠ 1) 1).mp hmem
  rw [show (3 / Nat.gcd 3 2 : ℕ) = 3 by decide] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  omega

private lemma isXTCSCircuit_replicate {n m : ℕ} (r : ℕ) (g : CircuitGate n m)
    (hg : gateIsXTCS g = true) : isXTCSCircuit (List.replicate r g) := by
  rw [isXTCSCircuit_iff]
  intro g' hg'
  rw [(List.mem_replicate.mp hg').2]
  exact hg

private lemma csCount_replicate_of_cs {n m : ℕ} (r : ℕ) {i j : Fin n} (hij : i ≠ j)
    (b : Bool) :
    csCount (List.replicate r (if b then .cs i j hij else .csInv i j hij : CircuitGate n m)) =
      r := by
  cases b
  · induction r with
    | zero => simp
    | succ r ih => simpa [List.replicate_succ] using ih
  · induction r with
    | zero => simp
    | succ r ih => simpa [List.replicate_succ] using ih

private lemma evalCircuit_replicate_of_cs {n m : ℕ} (r : ℕ) {i j : Fin n} (hij : i ≠ j)
    (b : Bool) :
    evalCircuit n m
        (List.replicate r (if b then .cs i j hij else .csInv i j hij : CircuitGate n m)) =
      (if b then pCS n m hij else (pCS n m hij)⁻¹) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, evalCircuit_cons, ih, pow_succ']
    cases b <;> simp

/-- General signed-exponent and minimal-$CS$ count representation for Theorem 1:
for every `0 < m` and `u ∈ csDihedralGroup 2 m`, there exist `e' : ℤ` with
`e'.natAbs ≤ ⌈(m - gcd m 2) / (2 * gcd m 2)⌉` and local parameters `k, l` such that
`u = CS_{0,1}^{e'} * localDihedralEval 2 m k l`, `u ∈ hSet 2 m e'.natAbs`, and
`u ∉ hSet 2 m r` for all `r < e'.natAbs`. -/
theorem thm_CS_signed_exponent_min_cs {m : ℕ} (hm : 0 < m) {u : projUnitary 2}
    (hu : u ∈ csDihedralGroup 2 m) :
    ∃ (e' : ℤ) (k : Fin 2 → Bool) (l : Fin 2 → Fin m),
      e'.natAbs ≤ (m - Nat.gcd m 2) ⌈/⌉ (2 * Nat.gcd m 2) ∧
      u = pCS 2 m (by decide : (0 : Fin 2) ≠ 1) ^ e' * localDihedralEval 2 m k l ∧
      u ∈ hSet 2 m e'.natAbs ∧
      ∀ r < e'.natAbs, u ∉ hSet 2 m r := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨e, k, l, rfl⟩ := exists_csCanonicalEval_of_mem_csDihedral hm hu
  obtain ⟨e', he'_bound, he'_eq⟩ := thm_CS_signed_exponent hm e
  have hrepr : csCanonicalEval m e k l = pCS 2 m h01 ^ e' * localDihedralEval 2 m k l := by
    rw [csCanonicalEval_def, he'_eq]
  refine ⟨e', k, l, he'_bound, hrepr, ?_, ?_⟩
  · obtain ⟨c₀, hc₀, heval₀⟩ :=
      exists_xt_circuit_of_mem_localDihedral hm (localDihedralEval_mem_localDihedralGroup 2 m k l)
    let b : Bool := decide (0 ≤ e')
    let g : CircuitGate 2 m := if b then .cs 0 1 h01 else .csInv 0 1 h01
    let cs : List (CircuitGate 2 m) := List.replicate e'.natAbs g
    have hg : gateIsXTCS g = true := by dsimp [g]; cases b <;> simp
    have hcs_circ : isXTCSCircuit (cs ++ c₀) := by
      rw [isXTCSCircuit_iff]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (isXTCSCircuit_iff _).mp (isXTCSCircuit_replicate e'.natAbs g hg) x hx
      · exact (isXTCSCircuit_iff _).mp (isXTCircuit_isXTCSCircuit hc₀) x hx
    have hcnt : csCount (cs ++ c₀) = e'.natAbs := by
      rw [csCount_append, csCount_replicate_of_cs e'.natAbs h01 b,
        csCount_eq_zero_of_isXTCircuit hc₀, add_zero]
    have hpow : (if b then pCS 2 m h01 else (pCS 2 m h01)⁻¹) ^ e'.natAbs = pCS 2 m h01 ^ e' := by
      by_cases h0 : 0 ≤ e'
      · simp only [b, h0, decide_true, ↓reduceIte, ← zpow_natCast, Int.natAbs_of_nonneg h0]
      · simp only [b, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1
        omega
    have heval : evalCircuit 2 m (cs ++ c₀) = csCanonicalEval m e k l := by
      rw [evalCircuit_append, evalCircuit_replicate_of_cs e'.natAbs h01 b, hpow, heval₀, ← hrepr]
    exact mem_hSet_iff.mpr ⟨cs ++ c₀, hcs_circ, hcnt, heval⟩
  · intro r hr hmem
    obtain ⟨e'', w'', he'', hw'', heq''⟩ := hSet_two_subset_csPow_local hm hmem
    have hcs : pCS 2 m h01 ^ (e' - e'') = w'' * (localDihedralEval 2 m k l)⁻¹ := by
      calc pCS 2 m h01 ^ (e' - e'')
          = pCS 2 m h01 ^ (-e'' + e') := by ring_nf
        _ = (pCS 2 m h01 ^ e'')⁻¹ * pCS 2 m h01 ^ e' := by rw [zpow_add, zpow_neg]
        _ = (pCS 2 m h01 ^ e'')⁻¹ *
              (pCS 2 m h01 ^ e' * localDihedralEval 2 m k l * (localDihedralEval 2 m k l)⁻¹) := by
            simp [mul_assoc]
        _ = (pCS 2 m h01 ^ e'')⁻¹ *
              (pCS 2 m h01 ^ e'' * w'' * (localDihedralEval 2 m k l)⁻¹) := by
            rw [← hrepr, heq'']
        _ = w'' * (localDihedralEval 2 m k l)⁻¹ := by simp [← mul_assoc]
    have hwmem : pCS 2 m h01 ^ (e' - e'') ∈ localDihedralGroup 2 m := by
      rw [hcs]
      exact mul_mem hw'' (inv_mem (localDihedralEval_mem_localDihedralGroup 2 m k l))
    have hdvd : ((m / Nat.gcd m 2 : ℕ) : ℤ) ∣ e' - e'' :=
      (pCS_zpow_mem_localDihedral_iff hm h01 (e' - e'')).mp hwmem
    let d := Nat.gcd m 2
    let q := m / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left 2 hm
    have hdm : d ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m 2)
    have hmd : m = q * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left m 2)).symm
    have hq_pos : 0 < q := Nat.div_pos hdm hd_pos
    have hqd_pos : 1 ≤ q * d + d := by nlinarith
    have hsub_lt : q * d + d - 1 < q * d + d := Nat.sub_lt hqd_pos Nat.one_pos
    have hceil_lt : (m - d) ⌈/⌉ (2 * d) < q / 2 + 1 := by
      rw [Nat.ceilDiv_eq_add_pred_div, Nat.div_lt_iff_lt_mul (by positivity)]
      have hadd : m - d + 2 * d - 1 = q * d + d - 1 := by omega
      rw [hadd]
      rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hq2 : q / 2 = t := by omega
        have hmul : q * d + d ≤ (t + 1) * (2 * d) := by rw [ht]; nlinarith
        rw [hq2]
        omega
      · have hq2 : q / 2 = t := by omega
        have hmul : q * d + d ≤ (t + 1) * (2 * d) := by rw [ht]; nlinarith
        rw [hq2]
        omega
    have hceil_le : e'.natAbs ≤ q / 2 := by
      have h1 : e'.natAbs ≤ (m - d) ⌈/⌉ (2 * d) := he'_bound
      have h2 : (m - d) ⌈/⌉ (2 * d) ≤ q / 2 := Nat.lt_succ_iff.mp hceil_lt
      omega
    have hlt_q : (e' - e'').natAbs < q := by omega
    have hdvd_nat : q ∣ (e' - e'').natAbs := Int.natCast_dvd.mp hdvd
    have hzero : (e' - e'').natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_q
    omega

end TheoremCSErrata

section SectionTwoPhaseFormulaErratum

/-- For every `0 < m`, `Complex.exp (π * I / m) ≠ phaseRoot m` (i.e., `e^{iπ/m} ≠ e^{2πi/m}`),
refuting the missing factor of `2` in the phase exponent formula `e^{iπu/m}`. -/
theorem erratum_sec2_T_formula {m : ℕ} (hm : 0 < m) :
    Complex.exp (Real.pi * Complex.I / (m : ℂ)) ≠ phaseRoot m := by
  rw [phaseRoot_eq_exp]
  intro heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ z * (m : ℂ)) hk
  have hfac : (1 : ℂ) * ((Real.pi : ℂ) * Complex.I) =
      ((2 + 2 * k * (m : ℤ) : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    calc (1 : ℂ) * ((Real.pi : ℂ) * Complex.I)
        = (Real.pi * Complex.I / (m : ℂ)) * (m : ℂ) := by field_simp [hm0]
      _ = (2 * Real.pi * Complex.I / (m : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I)) *
            (m : ℂ) := hmul
      _ = ((2 + 2 * k * (m : ℤ) : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
            push_cast
            field_simp [hm0]
  have hcoef := mul_right_cancel₀ hpi hfac
  have hint0 : (1 : ℤ) = 2 + 2 * k * (m : ℤ) := by exact_mod_cast hcoef
  have hint : (1 : ℤ) = 2 + 2 * (k * (m : ℤ)) := by rw [← mul_assoc]; exact hint0
  have hmod := congrArg (· % 2) hint
  omega

/-- Direct matrix-entry comparison at `n = 1` confirming that `gateTU 1 m 0` has `(1, 1)` entry
`phaseRoot m ≠ e^{iπ/m}` for all `0 < m`. -/
theorem erratum_sec2_T_matrix_entry {m : ℕ} (hm : 0 < m) :
    Complex.exp (Real.pi * Complex.I / (m : ℂ)) ≠
      (Matrix.reindexRingEquiv ℂ QuantumInformation.singleQubitIndexEquiv
        ((gateTU 1 m 0 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) : Matrix _ _ ℂ)) 1 1 := by
  rw [reindex_gateTU_one]
  simpa using erratum_sec2_T_formula hm

end SectionTwoPhaseFormulaErratum

section NonVacuityWitness

/-- Joint non-vacuity witness at `n = 2, m = 8`: single-qubit, local, `CS`-Dihedral, and
two-qubit CNOT-Dihedral group orders, canonical class sizes, one-step `fSet` and `hSet`
cardinalities, and minimal `CX` counts `0, 1, 2, 3` are jointly realized in
`cnotDihedralGroup 2 8`. -/
theorem non_vacuity_benchmark_two_qubit :
    Nat.card (singleDihedralSubgroup 8) = 16 ∧
      Nat.card (localDihedralGroup 2 8) = 256 ∧
      Nat.card (csDihedralGroup 2 8) = 1024 ∧
      (classCX1 8).ncard = 2048 ∧
      (classCX2 8).ncard = 2048 ∧
      (classCX3 8).ncard = 1024 ∧
      Nat.card (cnotDihedralGroup 2 8) = 6144 ∧
      (fSet 2 8 1).ncard = (2 * 8 / Nat.gcd 8 2) * (fSet 2 8 0).ncard ∧
      (hSet 2 8 1).ncard = 2 * (hSet 2 8 0).ncard ∧
      minCXCountCS 2 8 1 = 0 ∧
      minCXCountCS 2 8 (pCX 2 (by decide : (0 : Fin 2) ≠ 1)) = 1 ∧
      minCXCountCS 2 8
        (pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0)) = 2 ∧
      minCXCountCS 2 8
        (pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
          pCX 2 (by decide : (0 : Fin 2) ≠ 1)) = 3 := by
  have hm : 0 < (8 : ℕ) := by decide
  have hsing : Nat.card (singleDihedralSubgroup 8) = 16 := by
    rw [card_singleDihedralSubgroup hm]
  have hloc : Nat.card (localDihedralGroup 2 8) = 256 := by
    rw [card_localDihedralGroup hm]
    norm_num
  have hcs : Nat.card (csDihedralGroup 2 8) = 1024 := by
    rw [card_csDihedralGroup hm, show Nat.gcd 8 2 = 2 by decide]
    norm_num
  have h1 : (classCX1 8).ncard = 2048 := by
    rw [card_classCX1 hm, show Nat.gcd 8 2 = 2 by decide]
    norm_num
  have h2 : (classCX2 8).ncard = 2048 := by
    rw [card_classCX2 hm, show Nat.gcd 8 2 = 2 by decide]
    norm_num
  have h3 : (classCX3 8).ncard = 1024 := by
    rw [card_classCX3 hm, show Nat.gcd 8 2 = 2 by decide]
    norm_num
  have hG : Nat.card (cnotDihedralGroup 2 8) = 6144 := by
    rw [card_cnotDihedralGroup_two hm, show Nat.gcd 8 2 = 2 by decide]
    norm_num
  have hf : (fSet 2 8 1).ncard = (2 * 8 / Nat.gcd 8 2) * (fSet 2 8 0).ncard :=
    rem_fSet_two_one hm
  have hh : (hSet 2 8 1).ncard = 2 * (hSet 2 8 0).ncard :=
    (rem_hSet_two_one_iff hm).mpr (by decide)
  have hm0 : minCXCountCS 2 8 1 = 0 := by
    rcases thm_CSCX_partition hm (one_mem (cnotDihedralGroup 2 8)) with
      ⟨_, r⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact r
    · exact False.elim ((Set.disjoint_left.mp (disjoint_csDihedral_classCX1 8)) (one_mem _) h)
    · exact False.elim ((Set.disjoint_left.mp (disjoint_csDihedral_classCX2 8)) (one_mem _) h)
    · exact False.elim ((Set.disjoint_left.mp (disjoint_csDihedral_classCX3 8)) (one_mem _) h)
  have hcx1_mem : pCX 2 (by decide : (0 : Fin 2) ≠ 1) ∈ classCX1 8 := by
    have heq : (1 : projUnitary 2) * pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pT 2 8 1 ^ 0 =
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) := by simp
    rw [← heq]
    exact classCX1_mem_of_parts hm (by decide) (one_mem _) (by decide)
  have hm1 : minCXCountCS 2 8 (pCX 2 (by decide : (0 : Fin 2) ≠ 1)) = 1 :=
    minCXCountCS_eq_of_hasExact (classCX1_hasExactCXCountCS hm hcx1_mem)
  have hcx2_mem : pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
      pCX 2 (by decide : (1 : Fin 2) ≠ 0) ∈ classCX2 8 := by
    have heq : (1 : projUnitary 2) * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
        pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 8 1 ^ 0 =
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) := by simp
    rw [← heq]
    exact classCX2_mem_of_parts hm (by decide : (0 : Fin 2) ≠ 1) (one_mem _) (by decide)
  have hm2 : minCXCountCS 2 8
      (pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0)) = 2 :=
    minCXCountCS_eq_of_hasExact (classCX2_hasExactCXCountCS hm hcx2_mem)
  have hcx3_mem : pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
      pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pCX 2 (by decide : (0 : Fin 2) ≠ 1) ∈
      classCX3 8 := by
    have heq : (1 : projUnitary 2) * pCX 2 (by decide : (0 : Fin 2) ≠ 1) *
        pCX 2 (by decide : (1 : Fin 2) ≠ 0) * pT 2 8 1 ^ 0 *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) =
        pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
          pCX 2 (by decide : (0 : Fin 2) ≠ 1) := by simp
    rw [← heq]
    exact classCX3_mem_of_parts hm (one_mem _) (by decide)
  have hm3 : minCXCountCS 2 8
      (pCX 2 (by decide : (0 : Fin 2) ≠ 1) * pCX 2 (by decide : (1 : Fin 2) ≠ 0) *
        pCX 2 (by decide : (0 : Fin 2) ≠ 1)) = 3 :=
    minCXCountCS_eq_of_hasExact (classCX3_hasExactCXCountCS hm hcx3_mem)
  exact ⟨hsing, hloc, hcs, h1, h2, h3, hG, hf, hh, hm0, hm1, hm2, hm3⟩

end NonVacuityWitness

end Papers.arxiv_2006_12042
