module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, published in SciPost Phys. 14, 017 (2023),
https://doi.org/10.21468/SciPostPhys.14.2.017. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2011_09467.MainTheorem
public import Papers.arxiv_2011_09467.BilliardTiling

/-!
# Alternating Billiard Counter `P_i`, `C`-Interval Counter `Q_m`, and Vertical Counter `S_j`

This module formalizes the general alternating-sign and `C`-collision counter reductions from
Section 4 of Hwang, Marx, Seaward, Jitomirskaya, and Olshanii (`arXiv:2011.09467v4`) for an
arbitrary right-triangular billiard event sequence `events : ℕ → BilliardEvent`.

## Main declarations

- `altWcpCounter`, `altWcpCounter_def`, `natAbs_altWcpCounter`, `altWcpCounter_succ_of_ne_C`,
  `altWcpCounter_succ_of_eq_C`: alternating-sign counter `P_i = (-1)^{i+1} K_i`.
- `cEventCount`, `cEventCount_def`, `cEventCount_zero`, `cEventCount_succ_of_eq_C`,
  `cEventCount_succ_of_ne_C`, `cEventCount_mono`, `firstCEventTime`, `firstCEventTime_def`,
  `cIntervalCounter`, `cIntervalCounter_def`, `natAbs_cIntervalCounter`,
  `cEventCount_firstCEventTime`, `cIntervalCounter_succ_of_hasInfCEvents`: `C`-event counting
  index `\bar{m}(i)`, first-passage time `i'(m)`, and reduced counter `Q_m = P_{i'(m)}`
  (Eqs. (10)–(11)).
- `vertCEventCount`, `vertCEventCount_def`, `firstVertCEventTime`, `firstVertCEventTime_def`,
  `vertCounter`, `vertCounter_def`, `natAbs_vertCounter`: vertical `C`-crossing counter
  `\bar{j}(m)`, first-passage index `m'(j)`, and reduced counter `S_j = Q_{m'(j)}`.

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`), Section 4 (lines 382–560):
  - Alternating counter `P_i` and `C`-interval counter `Q_m` (Eqs. (10)–(11), lines 385–458):
    `altWcpCounter`, `natAbs_altWcpCounter`, `altWcpCounter_succ_of_ne_C`,
    `altWcpCounter_succ_of_eq_C`, `cEventCount`, `firstCEventTime`, `cIntervalCounter`,
    `natAbs_cIntervalCounter`, `cIntervalCounter_succ_of_hasInfCEvents`.
  - Vertical `C`-crossing reduction (`\bar{j}(m)`, `m'(j)`, `S_j = Q_{m'(j)}`,
    `|S_j| = |K_{i'(m'(j))}|`, lines 513–560): `vertCEventCount`, `firstVertCEventTime`,
    `vertCounter`, `natAbs_vertCounter`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

/-! ### Alternating Counter `P_i` and `C`-Interval Counter `Q_m` -/

/-- Alternating-sign counter `P_i := (-1)^{i+1} K_i`. -/
def altWcpCounter (events : ℕ → BilliardEvent) (i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (i + 1) * wcpCounter events i

/-- Definitional formula for `altWcpCounter events i`. -/
theorem altWcpCounter_def (events : ℕ → BilliardEvent) (i : ℕ) :
    altWcpCounter events i = (-1 : ℤ) ^ (i + 1) * wcpCounter events i := rfl

/-- `|P_i| = |K_i|` for every collision index `i`. -/
@[simp, grind =]
theorem natAbs_altWcpCounter (events : ℕ → BilliardEvent) (i : ℕ) :
    (altWcpCounter events i).natAbs = (wcpCounter events i).natAbs := by
  rw [altWcpCounter_def, Int.natAbs_mul, Int.natAbs_pow]
  simp

/-- `P_i` is invariant across `L` and `R` collisions (`events i ≠ .C`). -/
theorem altWcpCounter_succ_of_ne_C {events : ℕ → BilliardEvent} {i : ℕ} (h : events i ≠ .C) :
    altWcpCounter events (i + 1) = altWcpCounter events i := by
  rw [altWcpCounter_def, altWcpCounter_def]
  cases he : events i with
  | C => exact absurd he h
  | L =>
    rw [wcpCounter_succ_of_L he, pow_succ]
    ring
  | R =>
    rw [wcpCounter_succ_of_R he, pow_succ]
    ring

/-- On a `C` collision (`events i = .C`), `P_{i+1} = P_i + (-1)^i`. -/
theorem altWcpCounter_succ_of_eq_C {events : ℕ → BilliardEvent} {i : ℕ} (h : events i = .C) :
    altWcpCounter events (i + 1) = altWcpCounter events i + (-1 : ℤ) ^ i := by
  rw [altWcpCounter_def, altWcpCounter_def, wcpCounter_succ_of_C h, pow_succ]
  ring

/-- Number `\bar{m}(i)` of `C`-events strictly before collision `i`. -/
def cEventCount (events : ℕ → BilliardEvent) (i : ℕ) : ℕ :=
  ((Finset.range i).filter (fun k ↦ events k = .C)).card

/-- Definitional formula for `cEventCount events i`. -/
theorem cEventCount_def (events : ℕ → BilliardEvent) (i : ℕ) :
    cEventCount events i = ((Finset.range i).filter (fun k ↦ events k = .C)).card := rfl

/-- At `i = 0`, `cEventCount events 0 = 0`. -/
@[simp, grind =]
theorem cEventCount_zero (events : ℕ → BilliardEvent) : cEventCount events 0 = 0 := by
  simp [cEventCount_def]

/-- One-step update of `cEventCount` when `events i = .C`. -/
theorem cEventCount_succ_of_eq_C {events : ℕ → BilliardEvent} {i : ℕ} (h : events i = .C) :
    cEventCount events (i + 1) = cEventCount events i + 1 := by
  simp [cEventCount_def, Finset.range_add_one, Finset.filter_insert, h]

/-- One-step invariance of `cEventCount` when `events i ≠ .C`. -/
theorem cEventCount_succ_of_ne_C {events : ℕ → BilliardEvent} {i : ℕ} (h : events i ≠ .C) :
    cEventCount events (i + 1) = cEventCount events i := by
  simp [cEventCount_def, Finset.range_add_one, Finset.filter_insert, h]

/-- Monotonicity of `cEventCount events`. -/
theorem cEventCount_mono (events : ℕ → BilliardEvent) : Monotone (cEventCount events) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  by_cases h : events i = .C
  · rw [cEventCount_succ_of_eq_C h]; omega
  · rw [cEventCount_succ_of_ne_C h]

/-- First collision index `i'(m) := inf { i : \bar{m}(i) = m }` entering the `m`-th `C`-interval. -/
noncomputable def firstCEventTime (events : ℕ → BilliardEvent) (m : ℕ) : ℕ :=
  sInf {i : ℕ | cEventCount events i = m}

/-- Definitional formula for `firstCEventTime events m`. -/
theorem firstCEventTime_def (events : ℕ → BilliardEvent) (m : ℕ) :
    firstCEventTime events m = sInf {i : ℕ | cEventCount events i = m} := rfl

/-- Counter `Q_m := P_{i'(m)}` indexed by `C`-collision intervals. -/
noncomputable def cIntervalCounter (events : ℕ → BilliardEvent) (m : ℕ) : ℤ :=
  altWcpCounter events (firstCEventTime events m)

/-- Definitional formula for `cIntervalCounter events m`. -/
theorem cIntervalCounter_def (events : ℕ → BilliardEvent) (m : ℕ) :
    cIntervalCounter events m = altWcpCounter events (firstCEventTime events m) := rfl

/-- `|Q_m| = |K_{i'(m)}|` for every `m : ℕ`. -/
theorem natAbs_cIntervalCounter (events : ℕ → BilliardEvent) (m : ℕ) :
    (cIntervalCounter events m).natAbs =
      (wcpCounter events (firstCEventTime events m)).natAbs :=
  natAbs_altWcpCounter events (firstCEventTime events m)

private lemma exists_cEventCount_eq {events : ℕ → BilliardEvent}
    (hinf : ∀ M : ℕ, ∃ i ≥ M, events i = .C) (m : ℕ) :
    ∃ i : ℕ, cEventCount events i = m := by
  induction m with
  | zero => exact ⟨0, cEventCount_zero events⟩
  | succ m ih =>
    obtain ⟨i₀, hi₀⟩ := ih
    have hinf_m : ∃ i ≥ i₀, events i = .C := hinf i₀
    classical
    let k := Nat.find hinf_m
    have hk : i₀ ≤ k ∧ events k = .C := Nat.find_spec hinf_m
    have hmin : ∀ j < k, ¬ (i₀ ≤ j ∧ events j = .C) := fun j hj ↦ Nat.find_min hinf_m hj
    have hcnt_k : cEventCount events k = m := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk.1
      rw [hd] at hmin ⊢
      clear hk hd
      induction d with
      | zero => simpa using hi₀
      | succ d ihd =>
        have hnotC : events (i₀ + d) ≠ .C := fun hC ↦
          hmin (i₀ + d) (by omega) ⟨by omega, hC⟩
        rw [show i₀ + (d + 1) = (i₀ + d) + 1 by omega, cEventCount_succ_of_ne_C hnotC]
        exact ihd (fun j hj ↦ hmin j (by omega))
    exact ⟨k + 1, by rw [cEventCount_succ_of_eq_C hk.2, hcnt_k]⟩

/-- When `events` has infinitely many `C` collisions,
`cEventCount events (firstCEventTime events m) = m`. -/
theorem cEventCount_firstCEventTime {events : ℕ → BilliardEvent}
    (hinf : ∀ M : ℕ, ∃ i ≥ M, events i = .C) (m : ℕ) :
    cEventCount events (firstCEventTime events m) = m := by
  have hne : {i : ℕ | cEventCount events i = m}.Nonempty := exists_cEventCount_eq hinf m
  exact Nat.sInf_mem hne

/-- Exact recurrence (Eqs. (10)–(11)): when `events` has infinitely many `C`
collisions, `Q_{m+1} = Q_m + (-1)^{i'(m+1) - 1}`. -/
theorem cIntervalCounter_succ_of_hasInfCEvents {events : ℕ → BilliardEvent}
    (hinf : ∀ M : ℕ, ∃ i ≥ M, events i = .C) (m : ℕ) :
    cIntervalCounter events (m + 1) =
      cIntervalCounter events m + (-1 : ℤ) ^ (firstCEventTime events (m + 1) - 1) := by
  have h1 := cEventCount_firstCEventTime hinf (m + 1)
  have h0 := cEventCount_firstCEventTime hinf m
  have hpos : 1 ≤ firstCEventTime events (m + 1) := by
    by_contra hzero
    have heq0 : firstCEventTime events (m + 1) = 0 := by omega
    rw [heq0, cEventCount_zero] at h1
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
  have hk_lt : k < firstCEventTime events (m + 1) := by omega
  have hk_not_m1 : cEventCount events k ≠ m + 1 :=
    fun heq ↦ Nat.not_lt_of_ge (Nat.sInf_le heq) hk_lt
  have hk_C : events k = .C := by
    by_contra hnotC
    have hstep := cEventCount_succ_of_ne_C hnotC
    rw [← hk, h1] at hstep
    exact hk_not_m1 hstep.symm
  have hk_cnt : cEventCount events k = m := by
    have hstep := cEventCount_succ_of_eq_C hk_C
    rw [← hk, h1] at hstep
    omega
  have hle_k : firstCEventTime events m ≤ k := Nat.sInf_le hk_cnt
  have hconst : ∀ d : ℕ, firstCEventTime events m + d ≤ k →
      altWcpCounter events (firstCEventTime events m + d) =
        altWcpCounter events (firstCEventTime events m) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ihd =>
      have hnotC : events (firstCEventTime events m + d) ≠ .C := by
        intro hC
        have hgt : m + 1 ≤ cEventCount events (firstCEventTime events m + d + 1) := by
          rw [cEventCount_succ_of_eq_C hC]
          have hmono := cEventCount_mono events (Nat.le_add_right (firstCEventTime events m) d)
          omega
        have hle1 : firstCEventTime events m + d + 1 ≤ k := by omega
        have hle := cEventCount_mono events hle1
        omega
      rw [show firstCEventTime events m + (d + 1) = (firstCEventTime events m + d) + 1 by omega,
        altWcpCounter_succ_of_ne_C hnotC]
      exact ihd (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_k
  have heq_k : altWcpCounter events k = altWcpCounter events (firstCEventTime events m) := by
    rw [hd]
    exact hconst d (by omega)
  rw [cIntervalCounter, cIntervalCounter, hk, Nat.add_sub_cancel,
    altWcpCounter_succ_of_eq_C hk_C, heq_k]

/-! ### Vertical `C`-Crossings and Reduced Counter `S_j` -/

/-- Number `\bar{j}(m)` of vertical `C`-crossing fragments among the first `m` `C`-intervals,
given a predicate `isVertC : ℕ → Bool` marking vertical `C` collisions. -/
def vertCEventCount (isVertC : ℕ → Bool) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun r ↦ isVertC r = true)).card

/-- Definitional formula for `vertCEventCount isVertC m`. -/
theorem vertCEventCount_def (isVertC : ℕ → Bool) (m : ℕ) :
    vertCEventCount isVertC m = ((Finset.range m).filter (fun r ↦ isVertC r = true)).card := rfl

/-- First `C`-interval index `m'(j) := inf { m : \bar{j}(m) = j }` reaching the `j`-th vertical
`C`-crossing. -/
noncomputable def firstVertCEventTime (isVertC : ℕ → Bool) (j : ℕ) : ℕ :=
  sInf {m : ℕ | vertCEventCount isVertC m = j}

/-- Definitional formula for `firstVertCEventTime isVertC j`. -/
theorem firstVertCEventTime_def (isVertC : ℕ → Bool) (j : ℕ) :
    firstVertCEventTime isVertC j = sInf {m : ℕ | vertCEventCount isVertC m = j} := rfl

/-- Vertical `C`-crossing counter `S_j := Q_{m'(j)}`. -/
noncomputable def vertCounter (events : ℕ → BilliardEvent) (isVertC : ℕ → Bool) (j : ℕ) : ℤ :=
  cIntervalCounter events (firstVertCEventTime isVertC j)

/-- Definitional formula for `vertCounter events isVertC j`. -/
theorem vertCounter_def (events : ℕ → BilliardEvent) (isVertC : ℕ → Bool) (j : ℕ) :
    vertCounter events isVertC j = cIntervalCounter events (firstVertCEventTime isVertC j) := rfl

/-- Exact identity `|S_j| = |K_{i'(m'(j))}|` linking the vertical `C`-crossing counter to the
physical Wang–Casati–Prosen counter. -/
theorem natAbs_vertCounter (events : ℕ → BilliardEvent) (isVertC : ℕ → Bool) (j : ℕ) :
    (vertCounter events isVertC j).natAbs =
      (wcpCounter events (firstCEventTime events (firstVertCEventTime isVertC j))).natAbs :=
  natAbs_cIntervalCounter events (firstVertCEventTime isVertC j)

end Papers.arxiv_2011_09467
