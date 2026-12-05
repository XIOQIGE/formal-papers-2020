module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_34.Defs
import Papers.lipics_ccc_2020_34.DiophantineFarkas
import Mathlib.Tactic.Linarith

/-!
# Substitution Sequences and Algorithm 1 (`LongToShort`)

Formalization of Remark 25, Algorithm 1 (`LongToShort`), and Lemma 26 from Daniel Dadush and
Samarth Tiwari, "On the Complexity of Branching Proofs" (LIPIcs CCC 2020).

## Main definitions

- `prefixMinGamma`, `SubstitutionSeq.withMonotoneGamma`: prefix-minimum precision parameters
  `γ̄ᵢ = min_{j ≤ i} γⱼ` from Remark 25.
- `SubstitutionSeq.flip`: flipped substitution sequence for `-a · x ≤ -b - 1`.

## Main results

- `isValidSubstitutionSeq_monotoneGamma`: Remark 25 (prefix-minimum precision preserves validity
  and makes `gamma` antitone).
- `longToShort_valid`, `exists_substitutionSeq_pair`: Algorithm 1 and Lemma 26 (existence of
  a simultaneously valid substitution sequence pair for `a · x ≤ b` and `-a · x ≤ -b - 1`).
-/

namespace Papers.lipics_ccc_2020_34

open Optimization Matrix

public section

/-! ### Remark 25: Monotone Precision Parameters -/

/-- Prefix-minimum precision parameter `γ̄ᵢ = min_{j ≤ i} γⱼ` from Remark 25. -/
noncomputable def prefixMinGamma {n : ℕ} (s : SubstitutionSeq n) (i : Fin s.k) : ℝ :=
  (Finset.univ.filter fun j : Fin s.k ↦ j ≤ i).inf'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩ s.gamma

/-- Replace `s.gamma` with its antitone prefix minimum `prefixMinGamma s`. -/
@[expose] noncomputable def SubstitutionSeq.withMonotoneGamma {n : ℕ}
    (s : SubstitutionSeq n) : SubstitutionSeq n where
  a' := s.a'
  b' := s.b'
  k := s.k
  aSeq := s.aSeq
  bSeq := s.bSeq
  gamma := prefixMinGamma s

/-- The flipped substitution sequence corresponding to `-a · x ≤ -b - 1` (Algorithm 1). -/
@[expose] def SubstitutionSeq.flip {n : ℕ} (s : SubstitutionSeq n) : SubstitutionSeq n where
  a' := -s.a'
  b' := -s.b' - 1
  k := s.k
  aSeq := fun i ↦ -s.aSeq i
  bSeq := fun i ↦ if i.1 + 1 = s.k then -s.bSeq i - 1 else -s.bSeq i
  gamma := s.gamma

private theorem prefixMinGamma_le {n : ℕ} (s : SubstitutionSeq n)
    {i j : Fin s.k} (hji : j ≤ i) : prefixMinGamma s i ≤ s.gamma j := by
  unfold prefixMinGamma
  exact Finset.inf'_le s.gamma (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)

private theorem exists_le_eq_prefixMinGamma {n : ℕ} (s : SubstitutionSeq n) (i : Fin s.k) :
    ∃ j : Fin s.k, j ≤ i ∧ s.gamma j = prefixMinGamma s i := by
  unfold prefixMinGamma
  have hne : (Finset.univ.filter fun j : Fin s.k ↦ j ≤ i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' hne s.gamma
  exact ⟨j, (Finset.mem_filter.mp hj).2, hmin.symm⟩

/-- Remark 25: Replacing `s.gamma` by its prefix minimum `γ̄ᵢ = min_{j ≤ i} γⱼ` preserves
`IsValidSubstitutionSeq` and yields antitone (non-increasing) precision parameters. -/
theorem isValidSubstitutionSeq_monotoneGamma {n R N M : ℕ} {a : Fin n → ℤ} {b : ℤ}
    {s : SubstitutionSeq n} (hs : IsValidSubstitutionSeq a b R N M s) :
    IsValidSubstitutionSeq a b R N M s.withMonotoneGamma ∧
      Antitone s.withMonotoneGamma.gamma := by
  rw [isValidSubstitutionSeq_iff] at hs ⊢
  obtain ⟨hk1, hkn, ha', hb', haSeq, hbSeq, hγ_nn, hγ_last, hP2, hP3, hP4⟩ := hs
  have hanti : Antitone (prefixMinGamma s) := fun i₁ i₂ hle ↦ by
    obtain ⟨j, hj, hjeq⟩ := exists_le_eq_prefixMinGamma s i₁
    rw [← hjeq]
    exact prefixMinGamma_le s (le_trans hj hle)
  refine ⟨⟨hk1, hkn, ha', hb', haSeq, hbSeq, ?_, ?_, hP2, ?_, ?_⟩, hanti⟩
  · intro i
    obtain ⟨j, _, hjeq⟩ := exists_le_eq_prefixMinGamma s i
    change 0 ≤ prefixMinGamma s i
    rw [← hjeq]; exact hγ_nn j
  · intro hk
    obtain ⟨j, _, hjeq⟩ := exists_le_eq_prefixMinGamma s ⟨s.k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have hge : 0 ≤ prefixMinGamma s ⟨s.k - 1, Nat.sub_lt hk Nat.one_pos⟩ := hjeq ▸ hγ_nn j
    have hle : prefixMinGamma s ⟨s.k - 1, Nat.sub_lt hk Nat.one_pos⟩ ≤ 0 :=
      (prefixMinGamma_le s le_rfl).trans_eq (hγ_last hk)
    exact le_antisymm hle hge
  · intro l x hx ha'x hpre
    obtain ⟨j, hjl, hjeq⟩ := exists_le_eq_prefixMinGamma s l
    change intVec a ⬝ᵥ x ≤ (b : ℝ) + prefixMinGamma s l
    rw [← hjeq]
    exact hP3 j x hx ha'x fun i hij ↦ hpre i (lt_of_lt_of_le hij hjl)
  · intro l hl x hx hle hpre
    change intVec a ⬝ᵥ x ≤ (b : ℝ) - (n : ℝ) * prefixMinGamma s l
    have h1 := hP4 l hl x hx hle hpre
    have h3 : (n : ℝ) * prefixMinGamma s l ≤ (n : ℝ) * s.gamma l :=
      mul_le_mul_of_nonneg_left (prefixMinGamma_le s le_rfl) (Nat.cast_nonneg n)
    linarith

/-! ### Private Arithmetic and Vector Helpers -/

private theorem param_M_eq {n R N M : ℕ} (hN : N = 10 * n * R)
    (hM : M = (10 * n * R) ^ (n + 2)) :
    (M : ℝ) = 100 * (n : ℝ) ^ 2 * (R : ℝ) ^ 2 * (N : ℝ) ^ n := by
  have hM' : M = N ^ 2 * N ^ n := by rw [hM, ← hN, ← pow_add, add_comm]
  have hN_r : (N : ℝ) = 10 * (n : ℝ) * (R : ℝ) := by exact_mod_cast hN
  have hM_r : (M : ℝ) = (N : ℝ) ^ 2 * (N : ℝ) ^ n := by exact_mod_cast hM'
  rw [hM_r, hN_r]; ring

private theorem param_Nn_ge_10 {n R N : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hN : N = 10 * n * R) :
    (10 : ℝ) ≤ (N : ℝ) ^ n := by
  have hN10 : 10 ≤ N := by nlinarith
  have h1 : 10 ≤ N ^ n :=
    calc 10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ N ^ 1 := Nat.pow_le_pow_left hN10 1
      _ ≤ N ^ n := Nat.pow_le_pow_right (by omega) hn
  exact_mod_cast h1

private theorem param_M_ge_1000 {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) :
    (1000 : ℝ) ≤ (M : ℝ) := by
  have hN10 : 10 ≤ N := by nlinarith
  have h1 : 1000 ≤ M := by
    rw [hM, ← hN]
    calc 1000 = 10 ^ 3 := by norm_num
      _ ≤ N ^ 3 := Nat.pow_le_pow_left hN10 3
      _ ≤ N ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h1

private theorem param_RN_eq {n R N : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hN : N = 10 * n * R) :
    (R : ℝ) / (N : ℝ) = 1 / (10 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hN_r : (N : ℝ) = 10 * (n : ℝ) * (R : ℝ) := by exact_mod_cast hN
  rw [hN_r]
  field_simp [ne_of_gt hn_pos, ne_of_gt hR_pos]

private theorem abs_intVec_dot_le {n R : ℕ} (a : Fin n → ℤ) {x : Fin n → ℝ}
    (hx : x ∈ l1Ball (R : ℝ)) :
    |intVec a ⬝ᵥ x| ≤ (R : ℝ) * (lInfNormInt a : ℝ) := by
  calc |intVec a ⬝ᵥ x|
      ≤ lInfNorm (intVec a) * l1Norm x := abs_dotProduct_le_lInfNorm_mul_l1Norm _ _
    _ = (lInfNormInt a : ℝ) * l1Norm x := by rw [lInfNorm_intVec]
    _ ≤ (lInfNormInt a : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
    _ = (R : ℝ) * (lInfNormInt a : ℝ) := mul_comm _ _

private theorem neg_intVec_dot_le {n R : ℕ} (a : Fin n → ℤ) {x : Fin n → ℝ}
    (hx : x ∈ l1Ball (R : ℝ)) :
    -(intVec a ⬝ᵥ x) ≤ (R : ℝ) * (lInfNormInt a : ℝ) := by
  have h := (abs_le.mp (abs_intVec_dot_le a hx)).1
  linarith

private theorem int_cast_le_of_natAbs_le {b : ℤ} {k : ℕ} (h : b.natAbs ≤ k) :
    (b : ℝ) ≤ (k : ℝ) := by
  have h1 : (b : ℝ) ≤ |(b : ℝ)| := le_abs_self _
  have h2 : |(b : ℝ)| = (b.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h3 : (b.natAbs : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
  linarith

private def clampRhs (B : ℕ) (bTilde : ℤ) : ℤ :=
  if bTilde ≤ -(B : ℤ) - 1 then -(B : ℤ) - 1
  else if (B : ℤ) ≤ bTilde then (B : ℤ)
  else bTilde

private theorem clampRhs_natAbs_le (B : ℕ) (bTilde : ℤ) :
    (clampRhs B bTilde).natAbs ≤ B + 1 := by
  unfold clampRhs; split_ifs <;> omega

private theorem clampRhs_flip (B : ℕ) (bTilde : ℤ) :
    clampRhs B (-bTilde - 1) = -clampRhs B bTilde - 1 := by
  unfold clampRhs; split_ifs <;> omega

private theorem clampRhs_le_of_gt {B : ℕ} {bTilde : ℤ} (h : -(B : ℤ) - 1 < bTilde) :
    clampRhs B bTilde ≤ bTilde := by
  unfold clampRhs; split_ifs <;> omega

private theorem clampRhs_dotProduct_le {n R : ℕ} {a : Fin n → ℤ} {bTilde : ℤ} {x : Fin n → ℝ}
    (hx : x ∈ l1Ball (R : ℝ))
    (hle : intVec a ⬝ᵥ x ≤ (clampRhs (R * lInfNormInt a) bTilde : ℝ)) :
    intVec a ⬝ᵥ x ≤ (bTilde : ℝ) := by
  have habs := abs_intVec_dot_le a hx
  have hlo : -((R : ℝ) * (lInfNormInt a : ℝ)) ≤ intVec a ⬝ᵥ x := (abs_le.mp habs).1
  have hhi : intVec a ⬝ᵥ x ≤ (R : ℝ) * (lInfNormInt a : ℝ) := (abs_le.mp habs).2
  unfold clampRhs at hle
  split_ifs at hle with h1 h2
  · push_cast at hle; linarith
  · have h2r : (R : ℝ) * (lInfNormInt a : ℝ) ≤ (bTilde : ℝ) := by exact_mod_cast h2
    linarith
  · exact hle

private theorem intVec_zsmul {n : ℕ} (c : ℤ) (a : Fin n → ℤ) :
    intVec (c • a) = (c : ℝ) • intVec a := by
  ext i; simp [intVec_apply]

private theorem intVec_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℤ) :
    intVec (∑ i ∈ s, f i) = ∑ i ∈ s, intVec (f i) := by
  ext j; simp [intVec_apply, Finset.sum_apply]

private theorem sum_dotProduct_eq {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin n → ℝ) (x : Fin n → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ x = ∑ i ∈ s, f i ⬝ᵥ x := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem natAbs_sum_le_sum_natAbs {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private noncomputable def supportSet {n : ℕ} (v : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter _ (fun i : Fin n ↦ v i ≠ 0) (Classical.decPred _) Finset.univ

private theorem mem_supportSet {n : ℕ} {v : Fin n → ℝ} {i : Fin n} :
    i ∈ supportSet v ↔ v i ≠ 0 := by
  unfold supportSet
  simp

private noncomputable def supportCard {n : ℕ} (v : Fin n → ℝ) : ℕ :=
  (supportSet v).card

private theorem supportCard_le {n : ℕ} (v : Fin n → ℝ) : supportCard v ≤ n := by
  unfold supportCard
  exact (Finset.card_le_univ (supportSet v)).trans_eq (Fintype.card_fin n)

private theorem eq_zero_of_supportCard_eq_zero {n : ℕ} {v : Fin n → ℝ}
    (hv : supportCard v = 0) : v = 0 := by
  unfold supportCard at hv
  rw [Finset.card_eq_zero] at hv
  ext i
  by_contra hne
  have hmem : i ∈ supportSet v := mem_supportSet.mpr hne
  rw [hv] at hmem
  exact Finset.notMem_empty i hmem

private theorem supportCard_step_lt {n N : ℕ} {a : Fin n → ℝ} {a' : Fin n → ℤ}
    (hApprox : IsDiophantineApprox N a a') :
    supportCard (a - (lInfNorm a / (lInfNormInt a' : ℝ)) • intVec a') < supportCard a := by
  have ha_ne : a ≠ 0 := (isDiophantineApprox_iff.mp hApprox).2.1
  have : Nonempty (Fin n) := by
    by_contra h; exact ha_ne (funext fun i ↦ absurd ⟨i⟩ h)
  obtain ⟨p, hp⟩ := exists_abs_eq_lInfNorm a
  have hnorm_pos : 0 < lInfNorm a := lInfNorm_pos_of_ne_zero ha_ne
  have hap_ne : a p ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hp; linarith
  set v : Fin n → ℝ := a - (lInfNorm a / (lInfNormInt a' : ℝ)) • intVec a'
  have hvp_zero : v p = 0 := by
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec_apply]
    exact diophantineApprox_max_coord hApprox hp
  unfold supportCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, mem_supportSet.mpr hap_ne, by simp [mem_supportSet, hvp_zero]⟩
  · intro i hi
    have hvi : v i ≠ 0 := mem_supportSet.mp hi
    refine mem_supportSet.mpr fun hai ↦ hvi ?_
    have ha'i : a' i = 0 := diophantineApprox_zero_coord hApprox hai
    simp [v, hai, ha'i]

/-! ### Algorithm 1 Trace Structures -/

private structure AlgoPrefix (n R N : ℕ) (aOrig : Fin n → ℤ) (bOrig : ℤ) where
  m : ℕ
  aHat : Fin (m + 1) → Fin n → ℝ
  bHat : Fin (m + 1) → ℝ
  aStep : Fin m → Fin n → ℤ
  bStep : Fin m → ℤ
  aHat_zero : aHat 0 = intVec aOrig
  bHat_zero : bHat 0 = (bOrig : ℝ)
  step_large : ∀ i : Fin m, 10 * (n : ℝ) * (N : ℝ) ^ n < lInfNorm (aHat i.castSucc)
  step_approx : ∀ i : Fin m, IsDiophantineApprox N (aHat i.castSucc) (aStep i)
  step_nonDom : ∀ i : Fin m,
    IsRNonDominating N R (aHat i.castSucc) (bHat i.castSucc) (aStep i) (bStep i)
  aHat_succ : ∀ i : Fin m,
    aHat i.succ = aHat i.castSucc -
      (lInfNorm (aHat i.castSucc) / (lInfNormInt (aStep i) : ℝ)) • intVec (aStep i)
  bHat_succ : ∀ i : Fin m,
    bHat i.succ = bHat i.castSucc -
      (lInfNorm (aHat i.castSucc) / (lInfNormInt (aStep i) : ℝ)) * (bStep i : ℝ)
  support_bound : supportCard (aHat (Fin.last m)) + m ≤ n

private structure AlgoTrace (n R N : ℕ) (aOrig : Fin n → ℤ) (bOrig : ℤ) where
  m : ℕ
  hm : m ≤ n
  aHat : Fin (m + 1) → Fin n → ℝ
  bHat : Fin (m + 1) → ℝ
  aSeq : Fin (m + 1) → Fin n → ℤ
  bSeq : Fin (m + 1) → ℤ
  aHat_zero : aHat 0 = intVec aOrig
  bHat_zero : bHat 0 = (bOrig : ℝ)
  step_large : ∀ i : Fin m, 10 * (n : ℝ) * (N : ℝ) ^ n < lInfNorm (aHat i.castSucc)
  step_approx : ∀ i : Fin m, IsDiophantineApprox N (aHat i.castSucc) (aSeq i.castSucc)
  step_nonDom : ∀ i : Fin m,
    IsRNonDominating N R (aHat i.castSucc) (bHat i.castSucc)
      (aSeq i.castSucc) (bSeq i.castSucc)
  aHat_succ : ∀ i : Fin m,
    aHat i.succ = aHat i.castSucc -
      (lInfNorm (aHat i.castSucc) / (lInfNormInt (aSeq i.castSucc) : ℝ)) •
        intVec (aSeq i.castSucc)
  bHat_succ : ∀ i : Fin m,
    bHat i.succ = bHat i.castSucc -
      (lInfNorm (aHat i.castSucc) / (lInfNormInt (aSeq i.castSucc) : ℝ)) *
        (bSeq i.castSucc : ℝ)
  last_case :
    (10 * (n : ℝ) * (N : ℝ) ^ n < lInfNorm (aHat (Fin.last m)) ∧
      IsDiophantineApprox N (aHat (Fin.last m)) (aSeq (Fin.last m)) ∧
      IsRDominating N R (aHat (Fin.last m)) (bHat (Fin.last m))
        (aSeq (Fin.last m)) (bSeq (Fin.last m))) ∨
    (lInfNorm (aHat (Fin.last m)) ≤ 10 * (n : ℝ) * (N : ℝ) ^ n ∧
      aSeq (Fin.last m) =
        aOrig - ∑ i : Fin m,
          round (lInfNorm (aHat i.castSucc) / (lInfNormInt (aSeq i.castSucc) : ℝ)) •
            aSeq i.castSucc ∧
      bSeq (Fin.last m) =
        clampRhs (R * lInfNormInt (aSeq (Fin.last m)))
          (bOrig - ∑ i : Fin m,
            round (lInfNorm (aHat i.castSucc) / (lInfNormInt (aSeq i.castSucc) : ℝ)) *
              bSeq i.castSucc))

private noncomputable def AlgoTrace.alpha {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (i : Fin T.m) : ℝ :=
  lInfNorm (T.aHat i.castSucc) / (lInfNormInt (T.aSeq i.castSucc) : ℝ)

private noncomputable def AlgoTrace.toSubstitutionSeq {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (M : ℕ) : SubstitutionSeq n where
  a' := ∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) • T.aSeq i
  b' := ∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) * T.bSeq i
  k := T.m + 1
  aSeq := T.aSeq
  bSeq := T.bSeq
  gamma := fun i ↦ if h : i.1 < T.m then 2 * T.alpha ⟨i.1, h⟩ / (5 * (n : ℝ)) else 0

/-! ### Existence of Algorithm 1 Execution Trace -/

private noncomputable def AlgoPrefix.finishSmall {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (P : AlgoPrefix n R N aOrig bOrig)
    (hsmall : lInfNorm (P.aHat (Fin.last P.m)) ≤ 10 * (n : ℝ) * (N : ℝ) ^ n) :
    AlgoTrace n R N aOrig bOrig :=
  let aLast : Fin n → ℤ :=
    aOrig - ∑ i : Fin P.m,
      round (lInfNorm (P.aHat i.castSucc) / (lInfNormInt (P.aStep i) : ℝ)) • P.aStep i
  let bTilde : ℤ :=
    bOrig - ∑ i : Fin P.m,
      round (lInfNorm (P.aHat i.castSucc) / (lInfNormInt (P.aStep i) : ℝ)) * P.bStep i
  { m := P.m
    hm := by have := P.support_bound; omega
    aHat := P.aHat
    bHat := P.bHat
    aSeq := Fin.snoc P.aStep aLast
    bSeq := Fin.snoc P.bStep (clampRhs (R * lInfNormInt aLast) bTilde)
    aHat_zero := P.aHat_zero
    bHat_zero := P.bHat_zero
    step_large := P.step_large
    step_approx := fun i ↦ by simpa [Fin.snoc_castSucc] using P.step_approx i
    step_nonDom := fun i ↦ by simpa [Fin.snoc_castSucc] using P.step_nonDom i
    aHat_succ := fun i ↦ by simpa [Fin.snoc_castSucc] using P.aHat_succ i
    bHat_succ := fun i ↦ by simpa [Fin.snoc_castSucc] using P.bHat_succ i
    last_case := Or.inr ⟨hsmall,
      by simp [Fin.snoc_last, Fin.snoc_castSucc, aLast],
      by simp [Fin.snoc_last, Fin.snoc_castSucc, bTilde]⟩ }

private theorem AlgoPrefix.extend_exists {n R N : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) {aOrig : Fin n → ℤ} {bOrig : ℤ} :
    ∀ (fuel : ℕ) (P : AlgoPrefix n R N aOrig bOrig),
      supportCard (P.aHat (Fin.last P.m)) ≤ fuel →
      Nonempty (AlgoTrace n R N aOrig bOrig) := by
  intro fuel
  induction fuel with
  | zero =>
    intro P hfuel
    have hzero : P.aHat (Fin.last P.m) = 0 := eq_zero_of_supportCard_eq_zero (Nat.le_zero.mp hfuel)
    have hnorm_zero : lInfNorm (P.aHat (Fin.last P.m)) = 0 :=
      le_antisymm ((lInfNorm_le_iff le_rfl).mpr fun i ↦ by simp [hzero]) (lInfNorm_nonneg _)
    exact ⟨P.finishSmall (by rw [hnorm_zero]; positivity)⟩
  | succ fuel ih =>
    intro P hfuel
    by_cases hsmall : lInfNorm (P.aHat (Fin.last P.m)) ≤ 10 * (n : ℝ) * (N : ℝ) ^ n
    · exact ⟨P.finishSmall hsmall⟩
    · push Not at hsmall
      have hN1 : 1 ≤ N := by nlinarith
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have ha_ne : P.aHat (Fin.last P.m) ≠ 0 := fun h0 ↦ by
        have : lInfNorm (P.aHat (Fin.last P.m)) ≤ 0 :=
          (lInfNorm_le_iff le_rfl).mpr fun i ↦ by simp [h0]
        have : (0 : ℝ) ≤ 10 * (n : ℝ) * (N : ℝ) ^ n := by positivity
        linarith
      obtain ⟨aCur, hApprox⟩ := exists_diophantineApprox ha_ne hN1
      obtain ⟨hl_ge, hl_le⟩ := diophantineApprox_norm_le hApprox
      have hl_pos : (0 : ℝ) < (lInfNormInt aCur : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hα_ge : 2 ≤ lInfNorm (P.aHat (Fin.last P.m)) / (lInfNormInt aCur : ℝ) := by
        rw [le_div_iff₀ hl_pos]
        have hl_r : (lInfNormInt aCur : ℝ) ≤ (N : ℝ) ^ n := by exact_mod_cast hl_le
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [pow_nonneg (le_of_lt hN_pos) n]
      have hRN : (R : ℝ) / (N : ℝ) < 1 / 4 := by
        rw [param_RN_eq hn hR hN, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rcases diophantine_approx_cases hApprox hRN hα_ge (P.bHat (Fin.last P.m)) with
        ⟨⟨bCur, hND, _⟩, _⟩ | ⟨⟨bCur, hDom, _⟩, _, _⟩
      · set αCur := lInfNorm (P.aHat (Fin.last P.m)) / (lInfNormInt aCur : ℝ)
        let aNext : Fin n → ℝ := P.aHat (Fin.last P.m) - αCur • intVec aCur
        let bNext : ℝ := P.bHat (Fin.last P.m) - αCur * (bCur : ℝ)
        have hdrop : supportCard aNext < supportCard (P.aHat (Fin.last P.m)) :=
          supportCard_step_lt hApprox
        let P' : AlgoPrefix n R N aOrig bOrig := {
          m := P.m + 1
          aHat := Fin.snoc P.aHat aNext
          bHat := Fin.snoc P.bHat bNext
          aStep := Fin.snoc P.aStep aCur
          bStep := Fin.snoc P.bStep bCur
          aHat_zero := by
            have h0 : (0 : Fin (P.m + 2)) = (0 : Fin (P.m + 1)).castSucc := rfl
            rw [h0, Fin.snoc_castSucc]; exact P.aHat_zero
          bHat_zero := by
            have h0 : (0 : Fin (P.m + 2)) = (0 : Fin (P.m + 1)).castSucc := rfl
            rw [h0, Fin.snoc_castSucc]; exact P.bHat_zero
          step_large := Fin.lastCases (by simpa [Fin.snoc_castSucc] using hsmall)
            (fun j ↦ by simpa [Fin.snoc_castSucc] using P.step_large j)
          step_approx := Fin.lastCases (by simpa [Fin.snoc_castSucc, Fin.snoc_last] using hApprox)
            (fun j ↦ by simpa [Fin.snoc_castSucc] using P.step_approx j)
          step_nonDom := Fin.lastCases (by simpa [Fin.snoc_castSucc, Fin.snoc_last] using hND)
            (fun j ↦ by simpa [Fin.snoc_castSucc] using P.step_nonDom j)
          aHat_succ := Fin.lastCases (by simp [Fin.snoc_last, Fin.snoc_castSucc, aNext, αCur])
            (fun j ↦ by
              have hsc : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact P.aHat_succ j)
          bHat_succ := Fin.lastCases (by simp [Fin.snoc_last, Fin.snoc_castSucc, bNext, αCur])
            (fun j ↦ by
              have hsc : j.castSucc.succ = j.succ.castSucc := rfl
              rw [hsc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
                Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact P.bHat_succ j)
          support_bound := by simp only [Fin.snoc_last]; have := P.support_bound; omega
        }
        exact ih P' (by simp only [P', Fin.snoc_last]; omega)
      · refine ⟨{
          m := P.m
          hm := by have := P.support_bound; omega
          aHat := P.aHat
          bHat := P.bHat
          aSeq := Fin.snoc P.aStep aCur
          bSeq := Fin.snoc P.bStep bCur
          aHat_zero := P.aHat_zero
          bHat_zero := P.bHat_zero
          step_large := P.step_large
          step_approx := fun i ↦ by simpa [Fin.snoc_castSucc] using P.step_approx i
          step_nonDom := fun i ↦ by simpa [Fin.snoc_castSucc] using P.step_nonDom i
          aHat_succ := fun i ↦ by simpa [Fin.snoc_castSucc] using P.aHat_succ i
          bHat_succ := fun i ↦ by simpa [Fin.snoc_castSucc] using P.bHat_succ i
          last_case := Or.inl ⟨hsmall, by simpa [Fin.snoc_last] using hApprox,
            by simpa [Fin.snoc_last] using hDom⟩
        }⟩

private theorem exists_algoTrace {n R N : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (aOrig : Fin n → ℤ) (bOrig : ℤ) :
    Nonempty (AlgoTrace n R N aOrig bOrig) := by
  let P0 : AlgoPrefix n R N aOrig bOrig := {
    m := 0
    aHat := fun _ ↦ intVec aOrig
    bHat := fun _ ↦ (bOrig : ℝ)
    aStep := Fin.elim0
    bStep := Fin.elim0
    aHat_zero := rfl
    bHat_zero := rfl
    step_large := fun i ↦ Fin.elim0 i
    step_approx := fun i ↦ Fin.elim0 i
    step_nonDom := fun i ↦ Fin.elim0 i
    aHat_succ := fun i ↦ Fin.elim0 i
    bHat_succ := fun i ↦ Fin.elim0 i
    support_bound := by simpa using supportCard_le (intVec aOrig)
  }
  exact AlgoPrefix.extend_exists hn hR hN n P0 (supportCard_le (intVec aOrig))

/-! ### Flip Symmetry of Traces -/

private def AlgoTrace.flip {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hN2 : 2 ≤ N) :
    AlgoTrace n R N (-aOrig) (-bOrig - 1) where
  m := T.m
  hm := T.hm
  aHat := fun i ↦ -T.aHat i
  bHat := fun i ↦ -T.bHat i - 1
  aSeq := fun i ↦ -T.aSeq i
  bSeq := fun i ↦ if i.1 + 1 = T.m + 1 then -T.bSeq i - 1 else -T.bSeq i
  aHat_zero := by rw [T.aHat_zero, intVec_neg]
  bHat_zero := by rw [T.bHat_zero]; push_cast; ring
  step_large := fun i ↦ by rw [lInfNorm_neg]; exact T.step_large i
  step_approx := fun i ↦ diophantineApprox_neg hN2 (T.step_approx i)
  step_nonDom := fun i ↦ by
    have hne : i.castSucc.1 + 1 ≠ T.m + 1 := by simp; omega
    simp only [hne, ↓reduceIte]
    exact (diophantine_flip_symmetry _ _ _ _).2.mp (T.step_nonDom i)
  aHat_succ := fun i ↦ by
    rw [lInfNorm_neg, lInfNormInt_neg, T.aHat_succ i, intVec_neg, smul_neg, neg_sub, sub_neg_eq_add]
    abel
  bHat_succ := fun i ↦ by
    have hne : i.castSucc.1 + 1 ≠ T.m + 1 := by simp; omega
    simp only [hne, ↓reduceIte, lInfNorm_neg, lInfNormInt_neg, T.bHat_succ i, Int.cast_neg]
    ring
  last_case := by
    rcases T.last_case with ⟨hL, hA, hD⟩ | ⟨hS, haL, hbL⟩
    · left
      refine ⟨by rwa [lInfNorm_neg], diophantineApprox_neg hN2 hA, ?_⟩
      simp only [Fin.val_last, ↓reduceIte]
      exact (diophantine_flip_symmetry _ _ _ _).1.mp hD
    · right
      refine ⟨by rwa [lInfNorm_neg], ?_, ?_⟩
      · rw [haL]; simp only [lInfNorm_neg, lInfNormInt_neg, smul_neg, Finset.sum_neg_distrib]; abel
      · simp only [Fin.val_last, ↓reduceIte, lInfNorm_neg, lInfNormInt_neg]
        rw [hbL, ← clampRhs_flip]
        congr 1
        have hsum :
            (∑ i : Fin T.m,
              round (lInfNorm (T.aHat i.castSucc) / (lInfNormInt (T.aSeq i.castSucc) : ℝ)) *
                (if i.castSucc.1 + 1 = T.m + 1 then -T.bSeq i.castSucc - 1
                  else -T.bSeq i.castSucc)) =
            -(∑ i : Fin T.m,
              round (lInfNorm (T.aHat i.castSucc) / (lInfNormInt (T.aSeq i.castSucc) : ℝ)) *
                T.bSeq i.castSucc) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hne : i.castSucc.1 + 1 ≠ T.m + 1 := by simp; omega
          simp only [hne, ↓reduceIte, mul_neg]
        rw [hsum]; ring

private theorem AlgoTrace.toSubstitutionSeq_flip {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hN2 : 2 ≤ N) (M : ℕ) :
    (T.flip hN2).toSubstitutionSeq M = (T.toSubstitutionSeq M).flip := by
  ext
  · change (∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) • (-T.aSeq i)) _ =
      (-(∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) • T.aSeq i)) _
    simp [Finset.sum_neg_distrib]
  · change (∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) *
        (if i.1 + 1 = T.m + 1 then -T.bSeq i - 1 else -T.bSeq i)) =
      -(∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) * T.bSeq i) - 1
    have hsplit : ∀ i : Fin (T.m + 1),
        ((M ^ (T.m - i.1) : ℕ) : ℤ) *
            (if i.1 + 1 = T.m + 1 then -T.bSeq i - 1 else -T.bSeq i) =
          -((M ^ (T.m - i.1) : ℕ) : ℤ) * T.bSeq i + if i = Fin.last T.m then -1 else 0 := by
      intro i
      by_cases hi : i = Fin.last T.m
      · subst hi; simp; ring
      · have hne : i.1 ≠ T.m := fun h ↦ hi (Fin.ext h)
        simp [hi, hne]
    calc (∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) *
            (if i.1 + 1 = T.m + 1 then -T.bSeq i - 1 else -T.bSeq i))
        = ∑ i : Fin (T.m + 1),
            (-((M ^ (T.m - i.1) : ℕ) : ℤ) * T.bSeq i + if i = Fin.last T.m then -1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = (∑ i : Fin (T.m + 1), -((M ^ (T.m - i.1) : ℕ) : ℤ) * T.bSeq i) +
            ∑ i : Fin (T.m + 1), if i = Fin.last T.m then (-1 : ℤ) else 0 :=
          Finset.sum_add_distrib
      _ = -(∑ i : Fin (T.m + 1), ((M ^ (T.m - i.1) : ℕ) : ℤ) * T.bSeq i) - 1 := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul,
            Finset.sum_neg_distrib]
          ring
  · rfl
  · exact heq_of_eq (by ext i j; rfl)
  · exact heq_of_eq (by ext i; rfl)
  · exact heq_of_eq (by
      ext i
      simp only [AlgoTrace.toSubstitutionSeq, AlgoTrace.flip, SubstitutionSeq.flip,
        AlgoTrace.alpha, lInfNorm_neg, lInfNormInt_neg])

/-! ### Soundness of Algorithm 1 Traces -/

private theorem AlgoTrace.alpha_gt {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (i : Fin T.m) :
    10 * (n : ℝ) < T.alpha i := by
  obtain ⟨hl_ge, hl_le⟩ := diophantineApprox_norm_le (T.step_approx i)
  have hl_pos : (0 : ℝ) < (lInfNormInt (T.aSeq i.castSucc) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [AlgoTrace.alpha, lt_div_iff₀ hl_pos]
  have hl_r : (lInfNormInt (T.aSeq i.castSucc) : ℝ) ≤ (N : ℝ) ^ n := by exact_mod_cast hl_le
  have hlarge := T.step_large i
  have _h10n : (0 : ℝ) ≤ 10 * (n : ℝ) := by positivity
  nlinarith

private theorem AlgoTrace.aHat_eq {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) :
    ∀ l : Fin (T.m + 1),
      T.aHat l = intVec aOrig -
        ∑ i ∈ Finset.univ.filter (fun i : Fin T.m ↦ i.1 < l.1),
          T.alpha i • intVec (T.aSeq i.castSucc) := by
  intro l
  induction l using Fin.induction with
  | zero => simp [T.aHat_zero]
  | succ l ih =>
    have hstep : T.aHat l.succ = T.aHat l.castSucc - T.alpha l • intVec (T.aSeq l.castSucc) :=
      T.aHat_succ l
    rw [hstep, ih]
    have hfilt : (Finset.univ.filter fun i : Fin T.m ↦ i.1 < l.succ.1) =
        insert l (Finset.univ.filter fun i : Fin T.m ↦ i.1 < l.castSucc.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
    have hnot : l ∉ Finset.univ.filter (fun i : Fin T.m ↦ i.1 < l.castSucc.1) := by simp
    rw [hfilt, Finset.sum_insert hnot]; abel

private theorem AlgoTrace.bHat_eq {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) :
    ∀ l : Fin (T.m + 1),
      T.bHat l = (bOrig : ℝ) -
        ∑ i ∈ Finset.univ.filter (fun i : Fin T.m ↦ i.1 < l.1),
          T.alpha i * (T.bSeq i.castSucc : ℝ) := by
  intro l
  induction l using Fin.induction with
  | zero => simp [T.bHat_zero]
  | succ l ih =>
    have hstep : T.bHat l.succ = T.bHat l.castSucc - T.alpha l * (T.bSeq l.castSucc : ℝ) :=
      T.bHat_succ l
    rw [hstep, ih]
    have hfilt : (Finset.univ.filter fun i : Fin T.m ↦ i.1 < l.succ.1) =
        insert l (Finset.univ.filter fun i : Fin T.m ↦ i.1 < l.castSucc.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
    have hnot : l ∉ Finset.univ.filter (fun i : Fin T.m ↦ i.1 < l.castSucc.1) := by simp
    rw [hfilt, Finset.sum_insert hnot]; ring

private theorem AlgoTrace.dot_sub_eq_of_prefix {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (l : Fin (T.m + 1)) (x : Fin n → ℝ)
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ)) :
    intVec aOrig ⬝ᵥ x - (bOrig : ℝ) = T.aHat l ⬝ᵥ x - T.bHat l := by
  rw [T.aHat_eq l, T.bHat_eq l, sub_dotProduct, sum_dotProduct_eq]
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin T.m ↦ i.1 < l.1),
        (T.alpha i • intVec (T.aSeq i.castSucc)) ⬝ᵥ x) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin T.m ↦ i.1 < l.1),
        T.alpha i * (T.bSeq i.castSucc : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [smul_dotProduct, smul_eq_mul, hpre i.castSucc (Finset.mem_filter.mp hi).2]
  rw [hsum]; ring

private theorem AlgoTrace.sub_eq_sum_weighted {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (x : Fin n → ℝ) :
    intVec (T.toSubstitutionSeq M).a' ⬝ᵥ x - ((T.toSubstitutionSeq M).b' : ℝ) =
      ∑ i : Fin (T.m + 1),
        (M : ℝ) ^ (T.m - i.1) * (intVec (T.aSeq i) ⬝ᵥ x - (T.bSeq i : ℝ)) := by
  simp only [AlgoTrace.toSubstitutionSeq, intVec_sum, sum_dotProduct_eq, Int.cast_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intVec_zsmul, smul_dotProduct, smul_eq_mul]; push_cast; ring

private theorem AlgoTrace.norm_aSeq_last_le_real {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) :
    (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) ≤ (21 / 2 : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
  rcases T.last_case with ⟨_, hA, _⟩ | ⟨hsmall, haL, _⟩
  · have hle : (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) ≤ (N : ℝ) ^ n := by
      exact_mod_cast (diophantineApprox_norm_le hA).2
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have _hNn : (0 : ℝ) ≤ (N : ℝ) ^ n := by positivity
    nlinarith
  · rw [← lInfNorm_intVec, lInfNorm_le_iff (by positivity)]
    intro c
    have hhat : T.aHat (Fin.last T.m) =
        intVec aOrig - ∑ i : Fin T.m, T.alpha i • intVec (T.aSeq i.castSucc) := by
      have hfilt : (Finset.univ.filter fun i : Fin T.m ↦ i.1 < T.m) = Finset.univ := by
        ext i; simp
      simpa [hfilt] using T.aHat_eq (Fin.last T.m)
    have hdiff : intVec (T.aSeq (Fin.last T.m)) c =
        T.aHat (Fin.last T.m) c +
          ∑ i : Fin T.m, (T.alpha i - (round (T.alpha i) : ℝ)) * (T.aSeq i.castSucc c : ℝ) := by
      have h1 : intVec (T.aSeq (Fin.last T.m)) =
          intVec aOrig - ∑ i : Fin T.m, (round (T.alpha i) : ℝ) • intVec (T.aSeq i.castSucc) := by
        rw [haL, intVec_sub, intVec_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [intVec_zsmul]; rfl
      have h2 := congrFun h1 c
      have h3 := congrFun hhat c
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intVec_apply] at h2 h3
      rw [intVec_apply, h2, h3]
      have hsub :
          (∑ i : Fin T.m, (T.alpha i - (round (T.alpha i) : ℝ)) * (T.aSeq i.castSucc c : ℝ)) =
          (∑ i : Fin T.m, T.alpha i * (T.aSeq i.castSucc c : ℝ)) -
            ∑ i : Fin T.m, (round (T.alpha i) : ℝ) * (T.aSeq i.castSucc c : ℝ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsub]; ring
    rw [hdiff]
    have h1 : |T.aHat (Fin.last T.m) c| ≤ 10 * (n : ℝ) * (N : ℝ) ^ n :=
      le_trans (abs_le_lInfNorm _ c) hsmall
    have h2 :
        |∑ i : Fin T.m, (T.alpha i - (round (T.alpha i) : ℝ)) * (T.aSeq i.castSucc c : ℝ)| ≤
          (T.m : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ n) := by
      calc _ ≤ ∑ i : Fin T.m,
              |(T.alpha i - (round (T.alpha i) : ℝ)) * (T.aSeq i.castSucc c : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin T.m, (1 / 2 : ℝ) * (N : ℝ) ^ n := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            have ha : |(T.aSeq i.castSucc c : ℝ)| ≤ (N : ℝ) ^ n := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact_mod_cast le_trans (natAbs_le_lInfNormInt (T.aSeq i.castSucc) c)
                (diophantineApprox_norm_le (T.step_approx i)).2
            exact mul_le_mul (abs_sub_round _) ha (abs_nonneg _) (by norm_num)
        _ = (T.m : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_r : (T.m : ℝ) ≤ (n : ℝ) := by exact_mod_cast T.hm
    have hNn : (0 : ℝ) ≤ (N : ℝ) ^ n := by positivity
    exact (abs_add_le _ _).trans (by nlinarith)

private theorem AlgoTrace.bHat_sub_bTilde_le {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) :
    |T.bHat (Fin.last T.m) -
        ((bOrig - ∑ i : Fin T.m, round (T.alpha i) * T.bSeq i.castSucc : ℤ) : ℝ)| ≤
      ((n : ℝ) / 2) * (R : ℝ) * (N : ℝ) ^ n := by
  have hbhat : T.bHat (Fin.last T.m) =
      (bOrig : ℝ) - ∑ i : Fin T.m, T.alpha i * (T.bSeq i.castSucc : ℝ) := by
    have hfilt : (Finset.univ.filter fun i : Fin T.m ↦ i.1 < T.m) = Finset.univ := by
      ext i; simp
    simpa [hfilt] using T.bHat_eq (Fin.last T.m)
  have hrew : T.bHat (Fin.last T.m) -
      ((bOrig - ∑ i : Fin T.m, round (T.alpha i) * T.bSeq i.castSucc : ℤ) : ℝ) =
      ∑ i : Fin T.m, ((round (T.alpha i) : ℝ) - T.alpha i) * (T.bSeq i.castSucc : ℝ) := by
    rw [hbhat]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul]
    have hsub :
        (∑ i : Fin T.m, ((round (T.alpha i) : ℝ) - T.alpha i) * (T.bSeq i.castSucc : ℝ)) =
        (∑ i : Fin T.m, (round (T.alpha i) : ℝ) * (T.bSeq i.castSucc : ℝ)) -
          ∑ i : Fin T.m, T.alpha i * (T.bSeq i.castSucc : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [hrew]
  calc _ ≤ ∑ i : Fin T.m, |((round (T.alpha i) : ℝ) - T.alpha i) * (T.bSeq i.castSucc : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin T.m, (1 / 2 : ℝ) * ((R : ℝ) * (N : ℝ) ^ n) := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_sub_comm]
        have hbi : |(T.bSeq i.castSucc : ℝ)| ≤ (R : ℝ) * (N : ℝ) ^ n := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h1 := (isRNonDominating_iff.mp (T.step_nonDom i)).2.2.1
          have h2 := (diophantineApprox_norm_le (T.step_approx i)).2
          exact_mod_cast le_trans h1 (Nat.mul_le_mul_left R h2)
        exact mul_le_mul (abs_sub_round _) hbi (abs_nonneg _) (by norm_num)
    _ = (T.m : ℝ) * ((1 / 2 : ℝ) * ((R : ℝ) * (N : ℝ) ^ n)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((n : ℝ) / 2) * (R : ℝ) * (N : ℝ) ^ n := by
        have hm_r : (T.m : ℝ) ≤ (n : ℝ) := by exact_mod_cast T.hm
        have hRNn : (0 : ℝ) ≤ (R : ℝ) * (N : ℝ) ^ n := by positivity
        nlinarith

private theorem AlgoTrace.norm_bounds {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) :
    let s := T.toSubstitutionSeq M
    lInfNormInt s.a' ≤ N ^ n * M ^ (n + 1) ∧
    s.b'.natAbs ≤ R * N ^ n * M ^ (n + 1) ∧
    (∀ i : Fin s.k, lInfNormInt (s.aSeq i) ≤ 11 * n * N ^ n) ∧
    (∀ i : Fin s.k, (s.bSeq i).natAbs ≤ R * lInfNormInt (s.aSeq i) + 1) := by
  have hM_ge : 13 * n ≤ M := by
    have h1 : 10 * n ≤ 10 * n * R := by nlinarith
    have h2 : (10 * n) ^ 2 ≤ (10 * n * R) ^ (n + 2) :=
      (Nat.pow_le_pow_left h1 2).trans (Nat.pow_le_pow_right (by nlinarith) (by omega))
    rw [hM]; nlinarith
  have hM1 : 1 ≤ M := by omega
  have hMn1 : 1 ≤ M ^ n := Nat.one_le_pow n M hM1
  have hNn1 : 1 ≤ N ^ n := Nat.one_le_pow n N (by nlinarith)
  have haLast : lInfNormInt (T.aSeq (Fin.last T.m)) ≤ 11 * n * N ^ n := by
    have h := T.norm_aSeq_last_le_real hn
    have h2 : (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) ≤ ((11 * n * N ^ n : ℕ) : ℝ) := by
      push_cast
      have _hnn : (0 : ℝ) ≤ (n : ℝ) * (N : ℝ) ^ n := by positivity
      linarith
    exact_mod_cast h2
  have haSeq : ∀ i : Fin (T.m + 1), lInfNormInt (T.aSeq i) ≤ 11 * n * N ^ n :=
    Fin.lastCases haLast fun j ↦ by
      have h := (diophantineApprox_norm_le (T.step_approx j)).2
      calc lInfNormInt (T.aSeq j.castSucc) ≤ 1 * N ^ n := by simpa using h
        _ ≤ (11 * n) * N ^ n := Nat.mul_le_mul_right _ (by omega)
  have hbSeq : ∀ i : Fin (T.m + 1), (T.bSeq i).natAbs ≤ R * lInfNormInt (T.aSeq i) + 1 :=
    Fin.lastCases
      (by rcases T.last_case with ⟨_, _, hD⟩ | ⟨_, _, hbL⟩
          · exact isRDominating_natAbs_le hD
          · rw [hbL]; exact clampRhs_natAbs_le _ _)
      (fun j ↦ isRNonDominating_natAbs_le (T.step_nonDom j))
  have hsumM : ∑ i : Fin T.m, M ^ (T.m - i.1) ≤ n * M ^ n := by
    calc ∑ i : Fin T.m, M ^ (T.m - i.1)
        ≤ ∑ _i : Fin T.m, M ^ n := Finset.sum_le_sum fun i _ ↦
          Nat.pow_le_pow_right hM1 (by have := T.hm; omega)
      _ = T.m * M ^ n := by simp
      _ ≤ n * M ^ n := Nat.mul_le_mul_right _ T.hm
  refine ⟨?_, ?_, haSeq, hbSeq⟩
  · rw [lInfNormInt_le_iff]; intro c
    simp only [AlgoTrace.toSubstitutionSeq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    have h1 :
        ((∑ i : Fin T.m, ((M ^ (T.m - i.castSucc.1) : ℕ) : ℤ) * T.aSeq i.castSucc c) +
          ((M ^ (T.m - (Fin.last T.m).1) : ℕ) : ℤ) * T.aSeq (Fin.last T.m) c).natAbs ≤
        (∑ i : Fin T.m, M ^ (T.m - i.1) * N ^ n) + 11 * n * N ^ n := by
      refine (Int.natAbs_add_le _ _).trans
        (Nat.add_le_add ((natAbs_sum_le_sum_natAbs _ _).trans ?_) ?_)
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (le_trans (natAbs_le_lInfNormInt _ c)
          (diophantineApprox_norm_le (T.step_approx i)).2)
      · simp only [Fin.val_last, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
        exact le_trans (natAbs_le_lInfNormInt _ c) haLast
    calc _ ≤ (∑ i : Fin T.m, M ^ (T.m - i.1)) * N ^ n + 11 * n * N ^ n := by
          rwa [← Finset.sum_mul] at h1
      _ ≤ (n * M ^ n) * N ^ n + (11 * n * M ^ n) * N ^ n :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hsumM)
            (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
      _ = (12 * n) * M ^ n * N ^ n := by ring
      _ ≤ M * M ^ n * N ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = N ^ n * M ^ (n + 1) := by rw [pow_succ']; ring
  · simp only [AlgoTrace.toSubstitutionSeq]
    rw [Fin.sum_univ_castSucc]
    have hbLast : (T.bSeq (Fin.last T.m)).natAbs ≤ (11 * n + 1) * (R * N ^ n) := by
      have h1 := hbSeq (Fin.last T.m)
      have h2 := Nat.mul_le_mul_left R haLast
      have hRNn : 1 ≤ R * N ^ n := Nat.mul_pos hR hNn1
      nlinarith
    have h1 :
        ((∑ i : Fin T.m, ((M ^ (T.m - i.castSucc.1) : ℕ) : ℤ) * T.bSeq i.castSucc) +
          ((M ^ (T.m - (Fin.last T.m).1) : ℕ) : ℤ) * T.bSeq (Fin.last T.m)).natAbs ≤
        (∑ i : Fin T.m, M ^ (T.m - i.1) * (R * N ^ n)) + (11 * n + 1) * (R * N ^ n) := by
      refine (Int.natAbs_add_le _ _).trans
        (Nat.add_le_add ((natAbs_sum_le_sum_natAbs _ _).trans ?_) ?_)
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hbi := (isRNonDominating_iff.mp (T.step_nonDom i)).2.2.1
        have hai := (diophantineApprox_norm_le (T.step_approx i)).2
        exact Nat.mul_le_mul_left _ (le_trans hbi (Nat.mul_le_mul_left R hai))
      · simp only [Fin.val_last, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]; exact hbLast
    calc _ ≤ (∑ i : Fin T.m, M ^ (T.m - i.1)) * (R * N ^ n) + (11 * n + 1) * (R * N ^ n) := by
          rwa [← Finset.sum_mul] at h1
      _ ≤ (n * M ^ n) * (R * N ^ n) + ((11 * n + 1) * M ^ n) * (R * N ^ n) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hsumM)
            (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
      _ = (12 * n + 1) * M ^ n * (R * N ^ n) := by ring
      _ ≤ M * M ^ n * (R * N ^ n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = R * N ^ n * M ^ (n + 1) := by rw [pow_succ']; ring

private theorem AlgoTrace.tail_bound_general {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    (l : Fin (T.m + 1)) (x : Fin n → ℝ)
    (ha'x : intVec (T.toSubstitutionSeq M).a' ⬝ᵥ x ≤ ((T.toSubstitutionSeq M).b' : ℝ))
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ)) :
    intVec (T.aSeq l) ⬝ᵥ x - (T.bSeq l : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (T.m + 1) ↦ l.1 < i.1),
        ((T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x) / (M : ℝ) ^ (i.1 - l.1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by norm_num) (param_M_ge_1000 hn hR hN hM)
  have hsum_le :
      ∑ i : Fin (T.m + 1),
        (M : ℝ) ^ (T.m - i.1) * (intVec (T.aSeq i) ⬝ᵥ x - (T.bSeq i : ℝ)) ≤ 0 := by
    linarith [T.sub_eq_sum_weighted (M := M) x]
  have hsub :
      (Finset.univ : Finset (Fin (T.m + 1))) =
        (Finset.univ.filter fun i : Fin (T.m + 1) ↦ i.1 < l.1) ∪
        insert l (Finset.univ.filter fun i : Fin (T.m + 1) ↦ l.1 < i.1) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      true_and, Fin.ext_iff, true_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (T.m + 1) ↦ i.1 < l.1)
      (insert l (Finset.univ.filter fun i : Fin (T.m + 1) ↦ l.1 < i.1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff] at hi1 hi2; omega
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (T.m + 1) ↦ i.1 < l.1),
        (M : ℝ) ^ (T.m - i.1) * (intVec (T.aSeq i) ⬝ᵥ x - (T.bSeq i : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hpre i (Finset.mem_filter.mp hi).2, sub_self, mul_zero]
  rw [hsub, Finset.sum_union hdisj, Finset.sum_insert (by simp), hzero, zero_add] at hsum_le
  have hMl_pos : (0 : ℝ) < (M : ℝ) ^ (T.m - l.1) := pow_pos hM_pos _
  have hmul :
      (M : ℝ) ^ (T.m - l.1) * (intVec (T.aSeq l) ⬝ᵥ x - (T.bSeq l : ℝ)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (T.m + 1) ↦ l.1 < i.1),
        (M : ℝ) ^ (T.m - i.1) * ((T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x) := by
    have hneg :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (T.m + 1) ↦ l.1 < i.1),
          (M : ℝ) ^ (T.m - i.1) * ((T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin (T.m + 1) ↦ l.1 < i.1),
          (M : ℝ) ^ (T.m - i.1) * (intVec (T.aSeq i) ⬝ᵥ x - (T.bSeq i : ℝ))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [← le_div_iff₀' hMl_pos] at hmul
  refine le_trans hmul ?_
  rw [Finset.sum_div]
  refine le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hli : l.1 < i.1 := (Finset.mem_filter.mp hi).2
  have _him : i.1 ≤ T.m := Nat.lt_succ_iff.mp i.2
  rw [show T.m - l.1 = (T.m - i.1) + (i.1 - l.1) by omega, pow_add]
  have h1 : (M : ℝ) ^ (T.m - i.1) ≠ 0 := ne_of_gt (pow_pos hM_pos _)
  have h2 : (M : ℝ) ^ (i.1 - l.1) ≠ 0 := ne_of_gt (pow_pos hM_pos _)
  field_simp [h1, h2]

private theorem AlgoTrace.part2_tight {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    (l : Fin (T.m + 1)) (hl : l.1 < T.m)
    (hcase : l.1 + 1 < T.m ∨
      (10 * (n : ℝ) * (N : ℝ) ^ n < lInfNorm (T.aHat (Fin.last T.m)) ∧
        IsDiophantineApprox N (T.aHat (Fin.last T.m)) (T.aSeq (Fin.last T.m)) ∧
        IsRDominating N R (T.aHat (Fin.last T.m)) (T.bHat (Fin.last T.m))
          (T.aSeq (Fin.last T.m)) (T.bSeq (Fin.last T.m))))
    (x : Fin n → ℝ) (hx : x ∈ l1Ball (R : ℝ))
    (ha'x : intVec (T.toSubstitutionSeq M).a' ⬝ᵥ x ≤ ((T.toSubstitutionSeq M).b' : ℝ))
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ)) :
    intVec (T.aSeq l) ⬝ᵥ x ≤ (T.bSeq l : ℝ) + 1 / (10 * (n : ℝ)) := by
  have htail := T.tail_bound_general hn hR hN hM l x ha'x hpre
  have hM_eq := param_M_eq hN hM
  have hM_ge1000 := param_M_ge_1000 hn hR hN hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hNn : (0 : ℝ) ≤ (N : ℝ) ^ n := by positivity
  have hterm_nonlast : ∀ i : Fin (T.m + 1), l.1 < i.1 → i ≠ Fin.last T.m →
      ((T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x) / (M : ℝ) ^ (i.1 - l.1) ≤
        (2 * (R : ℝ) * (N : ℝ) ^ n) / (M : ℝ) := by
    intro i hli hne
    have him : i.1 < T.m := by
      have := i.2; have : i.1 ≠ T.m := fun h ↦ hne (Fin.ext h); omega
    let j : Fin T.m := ⟨i.1, him⟩
    have hj_eq : j.castSucc = i := Fin.ext rfl
    have hbi := hj_eq ▸ (isRNonDominating_iff.mp (T.step_nonDom j)).2.2.1
    have hai := hj_eq ▸ (diophantineApprox_norm_le (T.step_approx j)).2
    have hb_le : (T.bSeq i : ℝ) ≤ (R : ℝ) * (N : ℝ) ^ n := by
      simpa [Nat.cast_mul, Nat.cast_pow] using
        int_cast_le_of_natAbs_le (le_trans hbi (Nat.mul_le_mul_left R hai))
    have hdot_le : -(intVec (T.aSeq i) ⬝ᵥ x) ≤ (R : ℝ) * (N : ℝ) ^ n := by
      have h1 := neg_intVec_dot_le (T.aSeq i) hx
      have h2 : (R : ℝ) * (lInfNormInt (T.aSeq i) : ℝ) ≤ (R : ℝ) * (N : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hai) (Nat.cast_nonneg R)
      linarith
    have hnum : (T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x ≤ 2 * (R : ℝ) * (N : ℝ) ^ n := by linarith
    have hden : (M : ℝ) ≤ (M : ℝ) ^ (i.1 - l.1) := by
      calc (M : ℝ) = (M : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (M : ℝ) ^ (i.1 - l.1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact (div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt hM_pos) _)).trans
      (div_le_div_of_nonneg_left (by positivity) hM_pos hden)
  have hlast_mem : Fin.last T.m ∈ Finset.univ.filter (fun i : Fin (T.m + 1) ↦ l.1 < i.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]; exact hl
  let S' := (Finset.univ.filter (fun i : Fin (T.m + 1) ↦ l.1 < i.1)).erase (Fin.last T.m)
  have hsplit :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (T.m + 1) ↦ l.1 < i.1),
        ((T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x) / (M : ℝ) ^ (i.1 - l.1) =
      ((T.bSeq (Fin.last T.m) : ℝ) - intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x) /
          (M : ℝ) ^ (T.m - l.1) +
        ∑ i ∈ S', ((T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x) / (M : ℝ) ^ (i.1 - l.1) := by
    rw [← Finset.add_sum_erase _ _ hlast_mem, Fin.val_last]
  have hS'_card : S'.card ≤ n := by
    have h1 := Finset.card_le_card (show S' ⊆ Finset.univ.erase (Fin.last T.m) from
      fun i hi ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    have := T.hm; omega
  have hS'_sum :
      ∑ i ∈ S', ((T.bSeq i : ℝ) - intVec (T.aSeq i) ⬝ᵥ x) / (M : ℝ) ^ (i.1 - l.1) ≤
        2 / (100 * (n : ℝ)) := by
    calc _ ≤ ∑ _i ∈ S', (2 * (R : ℝ) * (N : ℝ) ^ n) / (M : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ hterm_nonlast i
            (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2 (Finset.mem_erase.mp hi).1
      _ = (S'.card : ℝ) * ((2 * (R : ℝ) * (N : ℝ) ^ n) / (M : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((2 * (R : ℝ) * (N : ℝ) ^ n) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS'_card) (by positivity)
      _ ≤ 2 / (100 * (n : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hM_pos (by positivity), hM_eq]
          nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hNn]
  have hlast_bound :
      ((T.bSeq (Fin.last T.m) : ℝ) - intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x) /
          (M : ℝ) ^ (T.m - l.1) ≤ 3 / (100 * (n : ℝ)) := by
    rcases hcase with hlm2 | ⟨_, hA, hD⟩
    · have haL := T.norm_aSeq_last_le_real hn
      have hbL_nat : (T.bSeq (Fin.last T.m)).natAbs ≤ R * lInfNormInt (T.aSeq (Fin.last T.m)) + 1 :=
        (T.norm_bounds hn hR hN hM).2.2.2 (Fin.last T.m)
      have hbL_r : (T.bSeq (Fin.last T.m) : ℝ) ≤
          (R : ℝ) * (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using int_cast_le_of_natAbs_le hbL_nat
      have hdot_le : -(intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x) ≤
          (R : ℝ) * (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) :=
        neg_intVec_dot_le (T.aSeq (Fin.last T.m)) hx
      have hR_haL : (R : ℝ) * (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) ≤
          (21 / 2 : ℝ) * ((R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) := by
        have := mul_le_mul_of_nonneg_left haL (Nat.cast_nonneg R); linarith
      have hRnNn : (1 : ℝ) ≤ (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
        have h1 : 1 ≤ R * n * N ^ n :=
          Nat.mul_pos (Nat.mul_pos hR hn) (Nat.one_le_pow n N (by nlinarith))
        exact_mod_cast h1
      have hnum : (T.bSeq (Fin.last T.m) : ℝ) - intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x ≤
          22 * ((R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) := by linarith
      have hden : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ (T.m - l.1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ (22 * ((R : ℝ) * (n : ℝ) * (N : ℝ) ^ n)) / (M : ℝ) ^ (T.m - l.1) :=
            div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt hM_pos) _)
        _ ≤ (22 * ((R : ℝ) * (n : ℝ) * (N : ℝ) ^ n)) / (M : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hM_pos 2) hden
        _ ≤ 3 / (100 * (n : ℝ)) := by
            rw [div_le_div_iff₀ (pow_pos hM_pos 2) (by positivity)]
            have hM2 : 1000 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
            rw [hM_eq] at hM2 ⊢
            nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hNn]
    · have hai := (diophantineApprox_norm_le hA).2
      have hbi := isRDominating_natAbs_le hD
      have hbL_r : (T.bSeq (Fin.last T.m) : ℝ) ≤ (R : ℝ) * (N : ℝ) ^ n + 1 := by
        have hbn : (T.bSeq (Fin.last T.m)).natAbs ≤ R * N ^ n + 1 :=
          le_trans hbi (Nat.add_le_add_right (Nat.mul_le_mul_left R hai) 1)
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using
          int_cast_le_of_natAbs_le hbn
      have hdot_le : -(intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x) ≤ (R : ℝ) * (N : ℝ) ^ n := by
        have h1 := neg_intVec_dot_le (T.aSeq (Fin.last T.m)) hx
        have h2 : (R : ℝ) * (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) ≤ (R : ℝ) * (N : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hai) (Nat.cast_nonneg R)
        linarith
      have hRNn : (1 : ℝ) ≤ (R : ℝ) * (N : ℝ) ^ n := by
        have h1 : 1 ≤ R * N ^ n := Nat.mul_pos hR (Nat.one_le_pow n N (by nlinarith))
        exact_mod_cast h1
      have hnum : (T.bSeq (Fin.last T.m) : ℝ) - intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x ≤
          3 * ((R : ℝ) * (N : ℝ) ^ n) := by linarith
      have hden : (M : ℝ) ≤ (M : ℝ) ^ (T.m - l.1) := by
        calc (M : ℝ) = (M : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (M : ℝ) ^ (T.m - l.1) := pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ (3 * ((R : ℝ) * (N : ℝ) ^ n)) / (M : ℝ) ^ (T.m - l.1) :=
            div_le_div_of_nonneg_right hnum (pow_nonneg (le_of_lt hM_pos) _)
        _ ≤ (3 * ((R : ℝ) * (N : ℝ) ^ n)) / (M : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hM_pos hden
        _ ≤ 3 / (100 * (n : ℝ)) := by
            rw [div_le_div_iff₀ hM_pos (by positivity), hM_eq]
            have h1 : (1 : ℝ) ≤ (n : ℝ) * (R : ℝ) := by nlinarith
            have h2 := mul_le_mul_of_nonneg_right h1
              (show (0 : ℝ) ≤ (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n by positivity)
            linarith
  have h5_le : 3 / (100 * (n : ℝ)) + 2 / (100 * (n : ℝ)) ≤ 1 / (10 * (n : ℝ)) := by
    have : 3 / (100 * (n : ℝ)) + 2 / (100 * (n : ℝ)) = 5 / (100 * (n : ℝ)) := by ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith [htail, hsplit, hS'_sum, hlast_bound, h5_le]

private theorem AlgoTrace.part2 {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    (l : Fin (T.m + 1)) (hl : l.1 + 1 < T.m + 1)
    (x : Fin n → ℝ) (hx : x ∈ l1Ball (R : ℝ))
    (ha'x : intVec (T.toSubstitutionSeq M).a' ⬝ᵥ x ≤ ((T.toSubstitutionSeq M).b' : ℝ))
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ)) :
    intVec (T.aSeq l) ⬝ᵥ x < (T.bSeq l : ℝ) + 1 := by
  have hl' : l.1 < T.m := by omega
  by_cases hlm : l.1 + 1 < T.m
  · have h1 := T.part2_tight hn hR hN hM l hl' (Or.inl hlm) x hx ha'x hpre
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : 1 / (10 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  · have htail := T.tail_bound_general hn hR hN hM l x ha'x hpre
    have hfilt : (Finset.univ.filter fun i : Fin (T.m + 1) ↦ l.1 < i.1) = {Fin.last T.m} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_last]; have := i.2; omega
    rw [hfilt, Finset.sum_singleton, Fin.val_last, show T.m - l.1 = 1 by omega, pow_one] at htail
    have haL := T.norm_aSeq_last_le_real hn
    have hbL_nat : (T.bSeq (Fin.last T.m)).natAbs ≤ R * lInfNormInt (T.aSeq (Fin.last T.m)) + 1 :=
      (T.norm_bounds hn hR hN hM).2.2.2 (Fin.last T.m)
    have hbL_r : (T.bSeq (Fin.last T.m) : ℝ) ≤
        (R : ℝ) * (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using int_cast_le_of_natAbs_le hbL_nat
    have hdot_le : -(intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x) ≤
        (R : ℝ) * (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) :=
      neg_intVec_dot_le (T.aSeq (Fin.last T.m)) hx
    have hR_haL : (R : ℝ) * (lInfNormInt (T.aSeq (Fin.last T.m)) : ℝ) ≤
        (21 / 2 : ℝ) * ((R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) := by
      have := mul_le_mul_of_nonneg_left haL (Nat.cast_nonneg R); linarith
    have hM_eq := param_M_eq hN hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by norm_num) (param_M_ge_1000 hn hR hN hM)
    have hRnNn : (1 : ℝ) ≤ (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
      have h1 : 1 ≤ R * n * N ^ n :=
        Nat.mul_pos (Nat.mul_pos hR hn) (Nat.one_le_pow n N (by nlinarith))
      exact_mod_cast h1
    have hM_big : 100 * ((R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) ≤ (M : ℝ) := by
      rw [hM_eq]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hRn1 : (1 : ℝ) ≤ (n : ℝ) * (R : ℝ) := by nlinarith
      have hprod := mul_le_mul_of_nonneg_right hRn1 (show (0 : ℝ) ≤
        (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n by positivity)
      linarith
    have hlt1 :
        ((T.bSeq (Fin.last T.m) : ℝ) - intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x) / (M : ℝ) < 1 := by
      rw [div_lt_one hM_pos]; linarith
    linarith

private theorem AlgoTrace.part3_from_step_bound {n R N : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R) (hN : N = 10 * n * R)
    (l : Fin T.m) (x : Fin n → ℝ) (hx : x ∈ l1Ball (R : ℝ))
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ))
    (hle : intVec (T.aSeq l.castSucc) ⬝ᵥ x ≤ (T.bSeq l.castSucc : ℝ) + 1 / (10 * (n : ℝ))) :
    intVec aOrig ⬝ᵥ x ≤ (bOrig : ℝ) + 2 * T.alpha l / (5 * (n : ℝ)) := by
  have himp := (diophantine_approx_impl (R := R) (T.step_approx l)
    ((T.bSeq l.castSucc : ℝ) + 1 / (10 * (n : ℝ)))).1 x hx hle
  obtain ⟨y, ⟨_, hy_lt⟩, ⟨hy_lo, _⟩⟩ := (isRNonDominating_iff.mp (T.step_nonDom l)).2.2.2
  have hRN := param_RN_eq hn hR hN
  have h1_lt : 1 < T.alpha l / (10 * (n : ℝ)) := by
    rw [one_lt_div (by positivity)]; exact T.alpha_gt l
  have hhat_le : T.aHat l.castSucc ⬝ᵥ x ≤ T.bHat l.castSucc + 2 * T.alpha l / (5 * (n : ℝ)) := by
    change T.aHat l.castSucc ⬝ᵥ x ≤ T.alpha l * ((T.bSeq l.castSucc : ℝ) +
      1 / (10 * (n : ℝ)) + (R : ℝ) / (N : ℝ)) at himp
    change T.alpha l * ((T.bSeq l.castSucc : ℝ) - (R : ℝ) / (N : ℝ)) ≤ y at hy_lo
    rw [hRN] at himp hy_lo
    have halg : T.alpha l * ((T.bSeq l.castSucc : ℝ) + 1 / (10 * (n : ℝ)) + 1 / (10 * (n : ℝ))) =
        T.alpha l * ((T.bSeq l.castSucc : ℝ) - 1 / (10 * (n : ℝ))) +
          3 * (T.alpha l / (10 * (n : ℝ))) := by ring
    have hgamma : 2 * T.alpha l / (5 * (n : ℝ)) = 4 * (T.alpha l / (10 * (n : ℝ))) := by ring
    linarith
  linarith [T.dot_sub_eq_of_prefix l.castSucc x hpre]

private theorem part3_penultimate_arith_lt {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    {α u v M' : ℝ} (hu : 0 < u) (hM'_ge : (M : ℝ) - 1 / 2 ≤ M') (hαM' : M' < α)
    (hM'u : M' * u + v ≤ 0) (hneg_v : -v ≤ 21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) :
    α * u + v ≤ 2 * α / (5 * (n : ℝ)) := by
  have hM_eq := param_M_eq hN hM
  have hM_ge1000 := param_M_ge_1000 hn hR hN hM
  have hM'_pos : 0 < M' := by linarith
  have hα_pos : 0 < α := by linarith
  have hu_le : u ≤ (-v) / M' := (le_div_iff₀' hM'_pos).mpr (by linarith)
  have hcomb : α * u + v ≤ (α / M') * (21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) := by
    have h1 : α * u ≤ (α / M') * (-v) := by
      have := mul_le_mul_of_nonneg_left hu_le (le_of_lt hα_pos)
      have heq : α * ((-v) / M') = (α / M') * (-v) := by ring
      linarith
    have h2 : (α / M') * (-v) ≤ (α / M') * (21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hneg_v (div_nonneg (le_of_lt hα_pos) (le_of_lt hM'_pos))
    have hv_neg : v < 0 := by nlinarith
    linarith
  have hratio : (21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) / M' ≤ 2 / (5 * (n : ℝ)) := by
    rw [div_le_div_iff₀ hM'_pos (by positivity)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hNn10 := param_Nn_ge_10 hn hR hN
    have _hRn2 : (10 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ 2 * (N : ℝ) ^ n := by
      have : (1 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hR2 : (R : ℝ) * (n : ℝ) ^ 2 * (N : ℝ) ^ n ≤ (R : ℝ) ^ 2 * (n : ℝ) ^ 2 * (N : ℝ) ^ n := by
      have := mul_le_mul_of_nonneg_right hR1
        (show (0 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ 2 * (N : ℝ) ^ n by positivity)
      linarith
    linarith [hM_eq]
  have hfinal : (α / M') * (21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) ≤ 2 * α / (5 * (n : ℝ)) := by
    have heq1 : (α / M') * (21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) =
        α * ((21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) / M') := by ring
    have heq2 : 2 * α / (5 * (n : ℝ)) = α * (2 / (5 * (n : ℝ))) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hratio (le_of_lt hα_pos)
  linarith

private theorem part3_penultimate_arith_ge {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    {α u v M' : ℝ} (hM'_ge : (M : ℝ) - 1 / 2 ≤ M') (hαM' : M' < α)
    (hMu : (M : ℝ) * u ≤ 21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n)
    (hv_le : v ≤ (21 / 2 : ℝ) * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) :
    α * u + v ≤ 2 * α / (5 * (n : ℝ)) := by
  have hM_eq := param_M_eq hN hM
  have hM_ge1000 := param_M_ge_1000 hn hR hN hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hα_pos : 0 < α := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hNn10 := param_Nn_ge_10 hn hR hN
  have _hRn2 : (10 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ 2 * (N : ℝ) ^ n := by
    have : (1 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hR2 : (R : ℝ) * (n : ℝ) ^ 2 * (N : ℝ) ^ n ≤ (R : ℝ) ^ 2 * (n : ℝ) ^ 2 * (N : ℝ) ^ n := by
    have := mul_le_mul_of_nonneg_right hR1
      (show (0 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ 2 * (N : ℝ) ^ n by positivity)
    linarith
  have hu_le : u ≤ 21 / (100 * (n : ℝ)) := by
    have h1 : u ≤ (21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) / (M : ℝ) :=
      (le_div_iff₀' hM_pos).mpr hMu
    have h2 : (21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n) / (M : ℝ) ≤ 21 / (100 * (n : ℝ)) := by
      rw [div_le_div_iff₀ hM_pos (by positivity), hM_eq]; linarith
    linarith
  have hv_α : v ≤ (15 / (100 * (n : ℝ))) * α := by
    have h1 : (21 / 2 : ℝ) * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n ≤ (15 * M') / (100 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hM_eq, hM'_ge]
    have h1' : (15 * M') / (100 * (n : ℝ)) = (15 / (100 * (n : ℝ))) * M' := by ring
    have h2 : (15 / (100 * (n : ℝ))) * M' ≤ (15 / (100 * (n : ℝ))) * α :=
      mul_le_mul_of_nonneg_left (le_of_lt hαM') (by positivity)
    linarith
  have hαu : α * u ≤ α * (21 / (100 * (n : ℝ))) :=
    mul_le_mul_of_nonneg_left hu_le (le_of_lt hα_pos)
  have hcoeff : α * (21 / (100 * (n : ℝ))) + (15 / (100 * (n : ℝ))) * α ≤
      2 * α / (5 * (n : ℝ)) := by
    have h1 : α * (21 / (100 * (n : ℝ))) + (15 / (100 * (n : ℝ))) * α =
        36 * (α / (100 * (n : ℝ))) := by ring
    have h2 : 2 * α / (5 * (n : ℝ)) = 40 * (α / (100 * (n : ℝ))) := by ring
    have h3 : 0 ≤ α / (100 * (n : ℝ)) := by positivity
    linarith
  linarith

private theorem AlgoTrace.part3_penultimate_small {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    (l : Fin T.m) (hlm : l.1 + 1 = T.m)
    (hsmall : lInfNorm (T.aHat (Fin.last T.m)) ≤ 10 * (n : ℝ) * (N : ℝ) ^ n)
    (haL : T.aSeq (Fin.last T.m) =
      aOrig - ∑ i : Fin T.m, round (T.alpha i) • T.aSeq i.castSucc)
    (hbL : T.bSeq (Fin.last T.m) =
      clampRhs (R * lInfNormInt (T.aSeq (Fin.last T.m)))
        (bOrig - ∑ i : Fin T.m, round (T.alpha i) * T.bSeq i.castSucc))
    (x : Fin n → ℝ) (hx : x ∈ l1Ball (R : ℝ))
    (ha'x : intVec (T.toSubstitutionSeq M).a' ⬝ᵥ x ≤ ((T.toSubstitutionSeq M).b' : ℝ))
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ)) :
    intVec aOrig ⬝ᵥ x ≤ (bOrig : ℝ) + 2 * T.alpha l / (5 * (n : ℝ)) := by
  set u : ℝ := intVec (T.aSeq l.castSucc) ⬝ᵥ x - (T.bSeq l.castSucc : ℝ)
  by_cases hu0 : u ≤ 0
  · refine T.part3_from_step_bound hn hR hN l x hx hpre ?_
    have : (0 : ℝ) ≤ 1 / (10 * (n : ℝ)) := by positivity
    linarith
  push Not at hu0
  set v : ℝ := T.aHat (Fin.last T.m) ⬝ᵥ x - T.bHat (Fin.last T.m)
  set bTilde : ℤ := bOrig - ∑ i : Fin T.m, round (T.alpha i) * T.bSeq i.castSucc
  set B : ℕ := R * lInfNormInt (T.aSeq (Fin.last T.m))
  have hl_succ : l.succ = Fin.last T.m := Fin.ext (by simp [hlm])
  have hid1 : intVec aOrig ⬝ᵥ x - (bOrig : ℝ) = T.alpha l * u + v := by
    have hdot := T.dot_sub_eq_of_prefix l.castSucc x hpre
    have ha_s : T.aHat (Fin.last T.m) =
        T.aHat l.castSucc - T.alpha l • intVec (T.aSeq l.castSucc) := hl_succ ▸ T.aHat_succ l
    have hb_s : T.bHat (Fin.last T.m) =
        T.bHat l.castSucc - T.alpha l * (T.bSeq l.castSucc : ℝ) := hl_succ ▸ T.bHat_succ l
    have h1 : T.aHat (Fin.last T.m) ⬝ᵥ x =
        T.aHat l.castSucc ⬝ᵥ x - T.alpha l * (intVec (T.aSeq l.castSucc) ⬝ᵥ x) := by
      rw [ha_s, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hdot]; dsimp only [u, v]; rw [h1, hb_s]; ring
  have hid2 : intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x - (bTilde : ℝ) =
      v + (T.alpha l - (round (T.alpha l) : ℝ)) * u := by
    have h1 : intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x - (bTilde : ℝ) =
        (intVec aOrig ⬝ᵥ x - (bOrig : ℝ)) -
          ∑ i : Fin T.m, (round (T.alpha i) : ℝ) *
            (intVec (T.aSeq i.castSucc) ⬝ᵥ x - (T.bSeq i.castSucc : ℝ)) := by
      rw [haL, intVec_sub, intVec_sum, sub_dotProduct, sum_dotProduct_eq]
      simp only [bTilde, Int.cast_sub, Int.cast_sum, Int.cast_mul]
      have hsum :
          ∑ i : Fin T.m, (round (T.alpha i) : ℝ) *
            (intVec (T.aSeq i.castSucc) ⬝ᵥ x - (T.bSeq i.castSucc : ℝ)) =
          (∑ i : Fin T.m, intVec (round (T.alpha i) • T.aSeq i.castSucc) ⬝ᵥ x) -
            ∑ i : Fin T.m, (round (T.alpha i) : ℝ) * (T.bSeq i.castSucc : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intVec_zsmul, smul_dotProduct, smul_eq_mul]; ring
      linarith
    have hsingle :
        ∑ i : Fin T.m, (round (T.alpha i) : ℝ) *
          (intVec (T.aSeq i.castSucc) ⬝ᵥ x - (T.bSeq i.castSucc : ℝ)) =
        (round (T.alpha l) : ℝ) * u := by
      rw [Finset.sum_eq_single l]
      · intro i _ hne
        have hilt : i.1 < l.1 := by
          have := i.2; have : i.1 ≠ l.1 := fun h ↦ hne (Fin.ext h); omega
        rw [hpre i.castSucc hilt, sub_self, mul_zero]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [h1, hsingle, hid1]; ring
  have hid3 :
      (M : ℝ) * u + (intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x - (T.bSeq (Fin.last T.m) : ℝ)) ≤ 0 := by
    have htail := T.tail_bound_general hn hR hN hM l.castSucc x ha'x hpre
    have hfilt : (Finset.univ.filter fun i : Fin (T.m + 1) ↦ l.castSucc.1 < i.1) =
        {Fin.last T.m} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_last, Fin.val_castSucc]; have := i.2; omega
    rw [hfilt, Finset.sum_singleton, Fin.val_last, Fin.val_castSucc,
      show T.m - l.1 = 1 by omega, pow_one] at htail
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by norm_num) (param_M_ge_1000 hn hR hN hM)
    linarith [(le_div_iff₀ hM_pos).mp htail]
  have hB_dot : |intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x| ≤ (B : ℝ) := by
    simpa [B, Nat.cast_mul] using abs_intVec_dot_le (T.aSeq (Fin.last T.m)) hx
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by norm_num) (param_M_ge_1000 hn hR hN hM)
  have hbTilde_gt : -(B : ℤ) - 1 < bTilde := by
    by_contra hle; push Not at hle
    have hbk : T.bSeq (Fin.last T.m) = -(B : ℤ) - 1 := by rw [hbL]; unfold clampRhs; simp [hle]
    rw [hbk] at hid3; push_cast at hid3
    have := (abs_le.mp hB_dot).1
    nlinarith
  have hbk_le : (T.bSeq (Fin.last T.m) : ℝ) ≤ (bTilde : ℝ) := by
    rw [hbL]; exact_mod_cast clampRhs_le_of_gt hbTilde_gt
  set M' : ℝ := (M : ℝ) + (T.alpha l - (round (T.alpha l) : ℝ))
  have hM'_ge : (M : ℝ) - 1 / 2 ≤ M' := by linarith [(abs_le.mp (abs_sub_round (T.alpha l))).1]
  have hM'u : M' * u + v ≤ 0 := by
    have : M' * u + v = (M : ℝ) * u + (v + (T.alpha l - (round (T.alpha l) : ℝ)) * u) := by
      dsimp only [M']; ring
    linarith [hid2, hid3, hbk_le]
  by_cases hαM' : T.alpha l ≤ M'
  · have hα_pos : 0 < T.alpha l := lt_trans (by positivity) (T.alpha_gt l)
    have hγ_nn : 0 ≤ 2 * T.alpha l / (5 * (n : ℝ)) := by positivity
    nlinarith
  push Not at hαM'
  have hB_le : (B : ℝ) ≤ (21 / 2 : ℝ) * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
    have := mul_le_mul_of_nonneg_left (T.norm_aSeq_last_le_real hn) (Nat.cast_nonneg R)
    simp only [B, Nat.cast_mul]; linarith
  have hbHat_diff := T.bHat_sub_bTilde_le
  have haHat_dot : |T.aHat (Fin.last T.m) ⬝ᵥ x| ≤ 10 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
    calc _ ≤ lInfNorm (T.aHat (Fin.last T.m)) * l1Norm x :=
      abs_dotProduct_le_lInfNorm_mul_l1Norm _ _
      _ ≤ (10 * (n : ℝ) * (N : ℝ) ^ n) * (R : ℝ) :=
          mul_le_mul hsmall hx (l1Norm_nonneg x) (by positivity)
      _ = 10 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by ring
  by_cases hbt : bTilde < (B : ℤ)
  · have hbt_r : (bTilde : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_of_lt hbt
    have hneg_v : -v ≤ 21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
      have h1 := (abs_le.mp hbHat_diff).2
      have h2 := (abs_le.mp haHat_dot).1
      linarith
    have hres := part3_penultimate_arith_lt hn hR hN hM hu0 hM'_ge hαM' hM'u hneg_v
    linarith
  · push Not at hbt
    have hbk : T.bSeq (Fin.last T.m) = (B : ℤ) := by
      rw [hbL]; unfold clampRhs
      have hnot : ¬ (bTilde ≤ -(B : ℤ) - 1) := by omega
      simp [hnot, hbt]
    have hv_le : v ≤ (21 / 2 : ℝ) * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
      have h1 := (abs_le.mp hbHat_diff).1
      have h2 := (abs_le.mp haHat_dot).2
      have hbt_r : (0 : ℝ) ≤ (bTilde : ℝ) := by
        exact_mod_cast le_trans (Int.natCast_nonneg B) hbt
      linarith
    have hMu : (M : ℝ) * u ≤ 21 * (R : ℝ) * (n : ℝ) * (N : ℝ) ^ n := by
      rw [hbk] at hid3; push_cast at hid3
      have := (abs_le.mp hB_dot).1
      linarith
    have hres := part3_penultimate_arith_ge hn hR hN hM hM'_ge hαM' hMu hv_le
    linarith

private theorem AlgoTrace.part3 {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    (l : Fin (T.m + 1)) (x : Fin n → ℝ) (hx : x ∈ l1Ball (R : ℝ))
    (ha'x : intVec (T.toSubstitutionSeq M).a' ⬝ᵥ x ≤ ((T.toSubstitutionSeq M).b' : ℝ))
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ)) :
    intVec aOrig ⬝ᵥ x ≤ (bOrig : ℝ) + (T.toSubstitutionSeq M).gamma l := by
  by_cases hl : l.1 < T.m
  · let l' : Fin T.m := ⟨l.1, hl⟩
    have hl_eq : l'.castSucc = l := Fin.ext rfl
    have hγ : (T.toSubstitutionSeq M).gamma l = 2 * T.alpha l' / (5 * (n : ℝ)) := by
      simp [AlgoTrace.toSubstitutionSeq, hl, l']
    rw [hγ]
    by_cases hlm : l.1 + 1 < T.m
    · have hstep := T.part2_tight hn hR hN hM l hl (Or.inl hlm) x hx ha'x hpre
      rw [← hl_eq] at hstep
      exact T.part3_from_step_bound hn hR hN l' x hx hpre hstep
    · rcases T.last_case with hDom | ⟨hsmall, haL, hbL⟩
      · have hstep := T.part2_tight hn hR hN hM l hl (Or.inr hDom) x hx ha'x hpre
        rw [← hl_eq] at hstep
        exact T.part3_from_step_bound hn hR hN l' x hx hpre hstep
      · exact T.part3_penultimate_small hn hR hN hM l' (show l'.1 + 1 = T.m by dsimp [l']; omega)
          hsmall haL hbL x hx ha'x hpre
  · have hl_last : l = Fin.last T.m := Fin.ext (by have := l.2; simp only [Fin.val_last]; omega)
    subst hl_last
    have hγ : (T.toSubstitutionSeq M).gamma (Fin.last T.m) = 0 := by
      simp [AlgoTrace.toSubstitutionSeq]
    rw [hγ, add_zero]
    have hlast_le : intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x ≤ (T.bSeq (Fin.last T.m) : ℝ) := by
      have heq := T.sub_eq_sum_weighted (M := M) x
      rw [Fin.sum_univ_castSucc] at heq
      have hzero :
          ∑ i : Fin T.m,
            (M : ℝ) ^ (T.m - i.castSucc.1) *
              (intVec (T.aSeq i.castSucc) ⬝ᵥ x - (T.bSeq i.castSucc : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hpre i.castSucc (by simp), sub_self, mul_zero]
      rw [hzero, zero_add] at heq
      simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul] at heq
      linarith
    rcases T.last_case with ⟨_, hA, hD⟩ | ⟨_, haL, hbL⟩
    · have hhat_le := (isRDominating_impl hA hD).1 x hx hlast_le
      linarith [T.dot_sub_eq_of_prefix (Fin.last T.m) x hpre]
    · rw [hbL] at hlast_le
      have hbt := clampRhs_dotProduct_le hx hlast_le
      change intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x ≤
        ((bOrig - ∑ i : Fin T.m, round (T.alpha i) * T.bSeq i.castSucc : ℤ) : ℝ) at hbt
      have haL' : T.aSeq (Fin.last T.m) =
          aOrig - ∑ i : Fin T.m, round (T.alpha i) • T.aSeq i.castSucc := haL
      have hrew :
          intVec (T.aSeq (Fin.last T.m)) ⬝ᵥ x -
            ((bOrig - ∑ i : Fin T.m, round (T.alpha i) * T.bSeq i.castSucc : ℤ) : ℝ) =
          intVec aOrig ⬝ᵥ x - (bOrig : ℝ) := by
        rw [haL', intVec_sub, intVec_sum, sub_dotProduct, sum_dotProduct_eq]
        simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul]
        have hsum :
            (∑ i : Fin T.m, intVec (round (T.alpha i) • T.aSeq i.castSucc) ⬝ᵥ x) =
            ∑ i : Fin T.m, (round (T.alpha i) : ℝ) * (T.bSeq i.castSucc : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [intVec_zsmul, smul_dotProduct, smul_eq_mul, hpre i.castSucc (by simp)]
        rw [hsum]; ring
      linarith

private theorem AlgoTrace.part4 {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R) (hN : N = 10 * n * R)
    (l : Fin (T.m + 1)) (hl : l.1 + 1 < T.m + 1)
    (x : Fin n → ℝ) (hx : x ∈ l1Ball (R : ℝ))
    (hle : intVec (T.aSeq l) ⬝ᵥ x ≤ (T.bSeq l : ℝ) - 1)
    (hpre : ∀ i : Fin (T.m + 1), i.1 < l.1 → intVec (T.aSeq i) ⬝ᵥ x = (T.bSeq i : ℝ)) :
    intVec aOrig ⬝ᵥ x ≤ (bOrig : ℝ) - (n : ℝ) * (T.toSubstitutionSeq M).gamma l := by
  have hl' : l.1 < T.m := by omega
  let l' : Fin T.m := ⟨l.1, hl'⟩
  have hl_eq : l'.castSucc = l := Fin.ext rfl
  have hγ : (T.toSubstitutionSeq M).gamma l = 2 * T.alpha l' / (5 * (n : ℝ)) := by
    simp [AlgoTrace.toSubstitutionSeq, hl', l']
  rw [hγ]
  rw [← hl_eq] at hle
  have himp := (diophantine_approx_impl (R := R) (T.step_approx l')
    ((T.bSeq l'.castSucc : ℝ) - 1)).1 x hx hle
  obtain ⟨y, ⟨_, hy_lt⟩, ⟨hy_lo, _⟩⟩ := (isRNonDominating_iff.mp (T.step_nonDom l')).2.2.2
  have hRN := param_RN_eq hn hR hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1_lt : 1 < T.alpha l' / (10 * (n : ℝ)) := by
    rw [one_lt_div (by positivity)]; exact T.alpha_gt l'
  have hα_pos : 0 < T.alpha l' := lt_trans (by positivity) (T.alpha_gt l')
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : (n : ℝ) * (2 * T.alpha l' / (5 * (n : ℝ))) = (2 / 5 : ℝ) * T.alpha l' := by
    field_simp [ne_of_gt hn_pos]
  have h3_le : 3 * (T.alpha l' / (10 * (n : ℝ))) ≤ (3 / 10 : ℝ) * T.alpha l' := by
    have := div_le_div_of_nonneg_left (le_of_lt hα_pos) (by norm_num) (show (10 : ℝ) ≤
      10 * (n : ℝ) by linarith)
    linarith
  have hhat_le : T.aHat l'.castSucc ⬝ᵥ x ≤ T.bHat l'.castSucc - (2 / 5 : ℝ) * T.alpha l' := by
    change T.aHat l'.castSucc ⬝ᵥ x ≤ T.alpha l' * ((T.bSeq l'.castSucc : ℝ) - 1 +
      (R : ℝ) / (N : ℝ)) at himp
    change T.alpha l' * ((T.bSeq l'.castSucc : ℝ) - (R : ℝ) / (N : ℝ)) ≤ y at hy_lo
    rw [hRN] at himp hy_lo
    have halg : T.alpha l' * ((T.bSeq l'.castSucc : ℝ) - 1 + 1 / (10 * (n : ℝ))) =
        T.alpha l' * ((T.bSeq l'.castSucc : ℝ) - 1 / (10 * (n : ℝ))) - T.alpha l' +
          2 * (T.alpha l' / (10 * (n : ℝ))) := by ring
    linarith
  rw [hdiv]
  linarith [T.dot_sub_eq_of_prefix l'.castSucc x hpre]

private theorem AlgoTrace.isValidSubstitutionSeq {n R N M : ℕ} {aOrig : Fin n → ℤ} {bOrig : ℤ}
    (T : AlgoTrace n R N aOrig bOrig) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2)) :
    IsValidSubstitutionSeq aOrig bOrig R N M (T.toSubstitutionSeq M) := by
  obtain ⟨ha', hb', haSeq, hbSeq⟩ := T.norm_bounds hn hR hN hM
  rw [isValidSubstitutionSeq_iff]
  refine ⟨Nat.succ_pos T.m, Nat.succ_le_succ T.hm, ha', hb', haSeq, hbSeq, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [AlgoTrace.toSubstitutionSeq]
    split_ifs with h
    · have hα : 0 < T.alpha ⟨i.1, h⟩ := lt_trans (by positivity) (T.alpha_gt ⟨i.1, h⟩)
      positivity
    · exact le_rfl
  · intro _; simp [AlgoTrace.toSubstitutionSeq]
  · intro l hl x hx ha'x hpre; exact T.part2 hn hR hN hM l hl x hx ha'x hpre
  · intro l x hx ha'x hpre; exact T.part3 hn hR hN hM l x hx ha'x hpre
  · intro l hl x hx hle hpre; exact T.part4 hn hR hN l hl x hx hle hpre

/-! ### Lemma 26: Algorithm 1 (`LongToShort`) Correctness -/

/-- Algorithm 1 (`LongToShort`) and Lemma 26: For `n ≥ 1`, `R ≥ 1`, `N = 10 * n * R`, and
`M = (10 * n * R) ^ (n + 2)`, every integer inequality `a · x ≤ b` admits a valid substitution
sequence `s` of length `1 ≤ s.k ≤ n + 1` whose flip is simultaneously a valid substitution
sequence for `-a · x ≤ -b - 1`. -/
theorem longToShort_valid {n R N M : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (hN : N = 10 * n * R) (hM : M = (10 * n * R) ^ (n + 2))
    (a : Fin n → ℤ) (b : ℤ) :
    ∃ s : SubstitutionSeq n,
      IsValidSubstitutionSeq a b R N M s ∧
      IsValidSubstitutionSeq (-a) (-b - 1) R N M s.flip := by
  obtain ⟨T⟩ := exists_algoTrace hn hR hN a b
  have hN2 : 2 ≤ N := by nlinarith
  refine ⟨T.toSubstitutionSeq M, T.isValidSubstitutionSeq hn hR hN hM, ?_⟩
  rw [← T.toSubstitutionSeq_flip hN2 M]
  exact (T.flip hN2).isValidSubstitutionSeq hn hR hN hM

/-- Lemma 26 (direct pair form): Existence of a valid substitution sequence for `a · x ≤ b`
together with its flipped sequence for `-a · x ≤ -b - 1` at `N = 10 * n * R` and
`M = (10 * n * R) ^ (n + 2)`. -/
theorem exists_substitutionSeq_pair {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R)
    (a : Fin n → ℤ) (b : ℤ) :
    ∃ s : SubstitutionSeq n,
      IsValidSubstitutionSeq a b R (10 * n * R) ((10 * n * R) ^ (n + 2)) s ∧
      IsValidSubstitutionSeq (-a) (-b - 1) R (10 * n * R) ((10 * n * R) ^ (n + 2))
        ⟨-s.a', -s.b' - 1, s.k, fun i ↦ -s.aSeq i,
          fun i ↦ if i.1 + 1 = s.k then -s.bSeq i - 1 else -s.bSeq i, s.gamma⟩ :=
  longToShort_valid hn hR rfl rfl a b

end

end Papers.lipics_ccc_2020_34
