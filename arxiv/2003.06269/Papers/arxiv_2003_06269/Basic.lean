module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Steinicke, Markus Penz, Bine
   Penz, "On a combinatorial problem in the Secret Santa ritual", arXiv:2003.06269 (v1),
   https://arxiv.org/abs/2003.06269. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.Derangements.Finite
public import PaperLib.Combinatorics.Derangements.Analytic
import PaperLib.Combinatorics.Derangements.CycleClassification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Secret Santa Derangements and Euler Approximations

Core definitions and Section II inclusion-exclusion and Euler nearest-integer approximations for
the Secret Santa gift-exchange problem.

## Main declarations

- `Papers.arxiv_2003_06269.secretSantaConfigs`: the `Finset` of fixed-point-free permutations
  (derangements) on `Fin N`.
- `Papers.arxiv_2003_06269.numPairs`: the number of $2$-cycles (mutual gift-exchange pairs) in a
  permutation on `Fin N`.
- `Papers.arxiv_2003_06269.twoCycleDerangements`: fixed-point-free permutations on `Fin N` with
  at least one $2$-cycle ($P_N$).
- `Papers.arxiv_2003_06269.exactTwoCycleDerangements`: fixed-point-free permutations on `Fin N`
  with exactly $k$ $2$-cycles ($P_N^k$).
- `Papers.arxiv_2003_06269.numDerangements_eq_sum_alternating`: alternating factorial sum for
  $|F_N|$.
- `Papers.arxiv_2003_06269.numDerangements_eq_floor_add_half`: nearest-integer approximation
  $|F_N| = \lfloor N! / e + 1/2 \rfloor$ for $N \ge 2$.

## Source correspondence

- `arXiv:2003.06269v1`, Section II, Eq. (2), Eq. (3), Eq. (4).
-/

public section

namespace Papers.arxiv_2003_06269

open Equiv Equiv.Perm Finset

/-! ### Admissible Secret Santa Configurations and Pair Counts -/

/-- The finite set $F_N$ of admissible Secret Santa configurations on $N$ participants, modeled as
fixed-point-free permutations (derangements) of `Fin N`. -/
noncomputable def secretSantaConfigs (N : ℕ) : Finset (Perm (Fin N)) :=
  (derangements (Fin N)).toFinset

theorem secretSantaConfigs_def (N : ℕ) :
    secretSantaConfigs N = (derangements (Fin N)).toFinset := by
  unfold secretSantaConfigs; rfl

@[simp]
theorem mem_secretSantaConfigs_iff {N : ℕ} {σ : Perm (Fin N)} :
    σ ∈ secretSantaConfigs N ↔ σ ∈ derangements (Fin N) := by
  rw [secretSantaConfigs_def, Set.mem_toFinset]

@[simp]
theorem card_secretSantaConfigs (N : ℕ) :
    (secretSantaConfigs N).card = numDerangements N := by
  rw [secretSantaConfigs_def, Set.toFinset_card, card_derangements_fin_eq_numDerangements]

/-- The number of mutual gift-exchange pairs ($2$-cycles) of a permutation $\sigma \in S_N$. -/
def numPairs {N : ℕ} (σ : Perm (Fin N)) : ℕ :=
  σ.cycleType.count 2

theorem numPairs_def {N : ℕ} (σ : Perm (Fin N)) :
    numPairs σ = σ.cycleType.count 2 := by
  unfold numPairs; rfl

@[simp]
theorem one_le_numPairs_iff {N : ℕ} {σ : Perm (Fin N)} :
    1 ≤ numPairs σ ↔ 2 ∈ σ.cycleType := by
  rw [numPairs_def, Nat.succ_le_iff, Multiset.count_pos]

/-- The finite set $P_N \subseteq F_N$ of fixed-point-free permutations on `Fin N` having at least
one $2$-cycle. -/
noncomputable def twoCycleDerangements (N : ℕ) : Finset (Perm (Fin N)) :=
  (secretSantaConfigs N).filter fun σ ↦ 1 ≤ numPairs σ

theorem twoCycleDerangements_def (N : ℕ) :
    twoCycleDerangements N = (secretSantaConfigs N).filter fun σ ↦ 1 ≤ numPairs σ := by
  unfold twoCycleDerangements; rfl

@[simp]
theorem mem_twoCycleDerangements_iff {N : ℕ} {σ : Perm (Fin N)} :
    σ ∈ twoCycleDerangements N ↔ σ ∈ derangements (Fin N) ∧ 2 ∈ σ.cycleType := by
  rw [twoCycleDerangements_def, mem_filter, mem_secretSantaConfigs_iff, one_le_numPairs_iff]

/-- The finite set $P_N^k \subseteq F_N$ of fixed-point-free permutations on `Fin N` having
exact $k$ $2$-cycles. -/
noncomputable def exactTwoCycleDerangements (N k : ℕ) : Finset (Perm (Fin N)) :=
  (secretSantaConfigs N).filter fun σ ↦ numPairs σ = k

theorem exactTwoCycleDerangements_def (N k : ℕ) :
    exactTwoCycleDerangements N k = (secretSantaConfigs N).filter fun σ ↦ numPairs σ = k := by
  unfold exactTwoCycleDerangements; rfl

@[simp]
theorem mem_exactTwoCycleDerangements_iff {N k : ℕ} {σ : Perm (Fin N)} :
    σ ∈ exactTwoCycleDerangements N k ↔ σ ∈ derangements (Fin N) ∧ σ.cycleType.count 2 = k := by
  rw [exactTwoCycleDerangements_def, mem_filter, mem_secretSantaConfigs_iff, numPairs_def]

theorem exactTwoCycleDerangements_zero_eq (N : ℕ) :
    exactTwoCycleDerangements N 0 =
      (secretSantaConfigs N).filter fun σ ↦ 2 ∉ σ.cycleType := by
  ext σ
  simp [Multiset.count_eq_zero]

theorem sdiff_exactTwoCycleDerangements_zero_eq (N : ℕ) :
    secretSantaConfigs N \ exactTwoCycleDerangements N 0 = twoCycleDerangements N := by
  ext σ
  simp only [mem_sdiff, mem_secretSantaConfigs_iff, mem_exactTwoCycleDerangements_iff,
    Multiset.count_eq_zero, mem_twoCycleDerangements_iff]
  tauto

theorem card_twoCycleDerangements_eq_sub_zero (N : ℕ) :
    (twoCycleDerangements N).card =
      numDerangements N - (exactTwoCycleDerangements N 0).card := by
  have hsub : exactTwoCycleDerangements N 0 ⊆ secretSantaConfigs N := filter_subset _ _
  rw [← sdiff_exactTwoCycleDerangements_zero_eq, card_sdiff_of_subset hsub,
    card_secretSantaConfigs]

/-! ### Small Cases ($N = 0, 1, 2, 3$) -/

@[simp]
theorem card_twoCycleDerangements_zero : (twoCycleDerangements 0).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_twoCycleDerangements_iff] at hσ
  have h1 : σ = 1 := Subsingleton.elim σ 1
  subst h1
  simp at hσ

@[simp]
theorem card_twoCycleDerangements_one : (twoCycleDerangements 1).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_twoCycleDerangements_iff] at hσ
  have h1 : σ = 1 := Subsingleton.elim σ 1
  subst h1
  simp at hσ

theorem twoCycleDerangements_two_eq :
    twoCycleDerangements 2 = {Equiv.swap 0 1} := by
  ext σ
  rw [mem_twoCycleDerangements_iff, mem_singleton]
  constructor
  · rintro ⟨hσ, _⟩
    exact (mem_derangements_fin_two_iff σ).mp hσ
  · rintro rfl
    refine ⟨(mem_derangements_fin_two_iff _).mpr rfl, ?_⟩
    have hsw : IsSwap (Equiv.swap (0 : Fin 2) 1) := ⟨0, 1, by decide, rfl⟩
    rw [isSwap_iff_cycleType.mp hsw]
    simp

@[simp]
theorem card_twoCycleDerangements_two : (twoCycleDerangements 2).card = 1 := by
  rw [twoCycleDerangements_two_eq, card_singleton]

theorem twoCycleDerangements_three_eq :
    twoCycleDerangements 3 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_twoCycleDerangements_iff] at hσ
  have hct := cycleType_of_mem_derangements_fin_three hσ.1
  rw [hct] at hσ
  simp at hσ

@[simp]
theorem card_twoCycleDerangements_three : (twoCycleDerangements 3).card = 0 := by
  rw [twoCycleDerangements_three_eq, card_empty]

/-! ### Inclusion-Exclusion and Euler Approximation for $|F_N|$ -/

/-- The subset $S_{N, j} \subseteq S_N$ of permutations fixing $j \in \mathrm{Fin}\ N$. -/
def fixedPointPerms (N : ℕ) (j : Fin N) : Finset (Perm (Fin N)) :=
  Finset.univ.filter fun σ ↦ σ j = j

theorem mem_fixedPointPerms_iff {N : ℕ} {j : Fin N} {σ : Perm (Fin N)} :
    σ ∈ fixedPointPerms N j ↔ σ j = j := by
  simp [fixedPointPerms]

theorem compl_biUnion_fixedPointPerms (N : ℕ) :
    (Finset.univ \ Finset.univ.biUnion (fixedPointPerms N)) = secretSantaConfigs N := by
  ext σ
  simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_fixedPointPerms_iff, not_exists,
    mem_secretSantaConfigs_iff]
  rfl

theorem card_biUnion_fixedPointPerms_nat (N : ℕ) :
    (Finset.univ.biUnion (fixedPointPerms N)).card = N.factorial - numDerangements N := by
  have hsub : Finset.univ.biUnion (fixedPointPerms N) ⊆ (Finset.univ : Finset (Perm (Fin N))) :=
    subset_univ _
  have h := card_sdiff_add_card_eq_card hsub
  rw [compl_biUnion_fixedPointPerms, card_secretSantaConfigs, card_univ,
    Fintype.card_perm, Fintype.card_fin] at h
  omega

/-- Alternating factorial expansion for the number of derangements $|F_N|$ (Eq. (2)). -/
theorem numDerangements_eq_sum_alternating (N : ℕ) :
    (numDerangements N : ℚ) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k * ((N.factorial : ℚ) / (k.factorial : ℚ)) := by
  have h0 : (numDerangements N : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * Nat.ascFactorial (k + 1) (N - k) :=
    numDerangements_sum N
  have hq : (numDerangements N : ℚ) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k * (Nat.ascFactorial (k + 1) (N - k) : ℚ) := by
    exact_mod_cast h0
  rw [hq]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : k.factorial * Nat.ascFactorial (k + 1) (N - k) = N.factorial := by
    have h1 := Nat.factorial_mul_ascFactorial k (N - k)
    rwa [Nat.add_sub_of_le hkN] at h1
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_q : (Nat.ascFactorial (k + 1) (N - k) : ℚ) =
      (N.factorial : ℚ) / (k.factorial : ℚ) := by
    rw [eq_div_iff hk0, mul_comm]
    exact_mod_cast hfac
  rw [hfac_q]

/-- Inclusion-exclusion formula for the union $\bigcup_{j=1}^N S_{N,j}$ of permutations with at
least one fixed point (Equation (1) of `arXiv:2003.06269v1`). -/
theorem card_biUnion_fixedPointPerms_eq_sum (N : ℕ) :
    ((Finset.univ.biUnion (fixedPointPerms N)).card : ℚ) =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℚ) ^ (k + 1) * ((N.factorial : ℚ) / (k.factorial : ℚ)) := by
  rw [card_biUnion_fixedPointPerms_nat]
  have hle : numDerangements N ≤ N.factorial := by
    rw [← card_secretSantaConfigs]
    calc (secretSantaConfigs N).card ≤ (Finset.univ : Finset (Perm (Fin N))).card :=
          card_le_univ _
      _ = N.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.cast_sub hle, numDerangements_eq_sum_alternating]
  rw [Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul]
  have hIcc : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk1, hkN⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  have hneg : ∀ x ∈ Finset.range N,
      (-1 : ℚ) ^ (x + 1) * ((N.factorial : ℚ) / ((x + 1).factorial : ℚ)) =
      -((-1 : ℚ) ^ (x + 1 + 1) * ((N.factorial : ℚ) / ((x + 1).factorial : ℚ))) := by
    intro x _
    rw [pow_succ (-1 : ℚ) (x + 1)]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  ring

/-- Binomial-coefficient form of the inclusion-exclusion sum for $\bigcup_{j=1}^N S_{N,j}$. -/
theorem card_biUnion_fixedPointPerms_eq_choose_sum (N : ℕ) :
    ((Finset.univ.biUnion (fixedPointPerms N)).card : ℚ) =
      ∑ k ∈ Finset.Icc 1 N,
        (-1 : ℚ) ^ (k + 1) * (N.choose k : ℚ) * ((N - k).factorial : ℚ) := by
  rw [card_biUnion_fixedPointPerms_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  have hch : (N.choose k : ℚ) * (k.factorial : ℚ) * ((N - k).factorial : ℚ) =
      (N.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hch]
  field_simp [hk0]

/-- Taylor remainder $R_N(-1) = N! / e - |F_N|$ for $N!\, e^x$ around $0$ evaluated at $x = -1$. -/
noncomputable def derangementRemainder (N : ℕ) : ℝ :=
  (N.factorial : ℝ) / Real.exp 1 - (numDerangements N : ℝ)

theorem derangementRemainder_def (N : ℕ) :
    derangementRemainder N = (N.factorial : ℝ) / Real.exp 1 - (numDerangements N : ℝ) := by
  unfold derangementRemainder; rfl

/-- Euler relation $|F_N| = N! / e - R_N(-1)$ (Eq. (3)). -/
theorem numDerangements_eq_factorial_div_exp_sub_remainder (N : ℕ) :
    (numDerangements N : ℝ) = (N.factorial : ℝ) / Real.exp 1 - derangementRemainder N := by
  rw [derangementRemainder_def]
  ring

/-- Remainder estimate $|R_N(-1)| < (N + 1)^{-1}$ (Eq. (3)). -/
theorem abs_derangementRemainder_lt_inv_succ (N : ℕ) :
    |derangementRemainder N| < 1 / ((N + 1 : ℕ) : ℝ) :=
  Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ N

/-- For $N \ge 2$, the Taylor remainder satisfies $|R_N(-1)| \le 1/3$. -/
theorem abs_derangementRemainder_le_one_third {N : ℕ} (hN : 2 ≤ N) :
    |derangementRemainder N| ≤ 1 / 3 := by
  have hlt := abs_derangementRemainder_lt_inv_succ N
  have h3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 1 by omega)
  have hle : 1 / ((N + 1 : ℕ) : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) h3
  exact le_of_lt (lt_of_lt_of_le hlt hle)

/-- Nearest-integer formula $|F_N| = \lfloor N! / e + 1/2 \rfloor$ for $N \ge 2$
(Eq. (4)). -/
theorem numDerangements_eq_floor_add_half {N : ℕ} (hN : 2 ≤ N) :
    (numDerangements N : ℤ) = ⌊(N.factorial : ℝ) / Real.exp 1 + 1 / 2⌋ :=
  (Nat.floor_factorial_div_exp_add_half_eq_numDerangements (by omega)).symm

end Papers.arxiv_2003_06269

