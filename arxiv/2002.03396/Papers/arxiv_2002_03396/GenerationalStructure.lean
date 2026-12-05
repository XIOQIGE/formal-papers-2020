module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altug Alkan, Nathan Fox, Orhan Ozgur Aybar,
   Zehra Akdeniz, "On Some Solutions to Hofstadter's $V$-Recurrence", arXiv:2002.03396,
   https://arxiv.org/abs/2002.03396v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2002_03396.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generational Structure and Noise Statistics for $V_c$

This module formalizes under standard Lean axioms the parent-spot generational structure and the
generational boundary and noise statistics for the long-lived $V$-recurrence sequence $V_c$ with
initial condition $\langle 3, 4, 5, 4, 5, 6 \rangle$, as studied by Altug Alkan, Nathan Fox, Orhan
Ozgur Aybar, and Zehra Akdeniz in Section 2 of "On Some Solutions to Hofstadter's $V$-Recurrence"
(`arXiv:2002.03396v1`).

## Main declarations

- `Papers.arxiv_2002_03396.motherSpot`, `Papers.arxiv_2002_03396.fatherSpot`,
  `Papers.arxiv_2002_03396.vMotherSpot`, `Papers.arxiv_2002_03396.vFatherSpot`,
  `Papers.arxiv_2002_03396.HasGenerationalStructure`: mother and father parent spots and
  contiguous generational partitions for nested recurrences.
- `Papers.arxiv_2002_03396.vcSeq`, `Papers.arxiv_2002_03396.GenWAt`,
  `Papers.arxiv_2002_03396.genW`, `Papers.arxiv_2002_03396.genPs`,
  `Papers.arxiv_2002_03396.genP`, `Papers.arxiv_2002_03396.IsNonSlowStepVc`,
  `Papers.arxiv_2002_03396.genR`: the sequence $V_c$ from $\langle 3, 4, 5, 4, 5, 6 \rangle$ and
  its generational boundary sequences $W(n)$, $P_s(n)$, $P(n)$, and $R(n)$, together with their
  extremal-witness characterizations and verified initial values (`genW_four`, `genW_fourteen`,
  `genPs_three`, `genPs_four`, `genP_three`, `genP_four`, `genR_three`).
- `Papers.arxiv_2002_03396.noiseSc`, `Papers.arxiv_2002_03396.noiseScSq`,
  `Papers.arxiv_2002_03396.genAvg`, `Papers.arxiv_2002_03396.genAvg_eq_some_iff`,
  `Papers.arxiv_2002_03396.genM`, `Papers.arxiv_2002_03396.sq_genAvg_le_genAvg_sq`,
  `Papers.arxiv_2002_03396.genM_eq_some_sq`, `Papers.arxiv_2002_03396.genM_three`,
  `Papers.arxiv_2002_03396.genAlpha`: the noise sequence $S_c(n) = V_c(n) - n / 2$, order-free
  generational averages over $[P(k), R(k)]$, Cauchy-Schwarz variance nonnegativity, generational
  standard deviation $M_k(S_c)$ (evaluated concretely at $k = 3$ as $M_3(S_c) = 3 / 4$), and the
  logarithmic growth ratio $\alpha(k, S_c)$.

## Source correspondence

- `AANFOOAZA_Vpaper.tex` (`arXiv:2002.03396v1`), Section 2.1
  (lines 336-340): mother and father spots and spot-based generational structure.
- `AANFOOAZA_Vpaper.tex` (`arXiv:2002.03396v1`), Section 2.2
  (lines 341-493): $V_c$, Definitions 1-3 ($W$, $P_s$, $P$, $R$), verified initial boundary values
  from Tables 1-2, and Equation (2.1) ($S_c$, $M_k(S_c)$, $\alpha(k, S_c)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_03396

/-! ### Parent spots and spot-based generational structure -/

/-- Mother spot $n - \mathrm{seq}(n - r)$ of index `n` with lag `r`. -/
def motherSpot (seq : ℕ → Option ℤ) (r n : ℕ) : Option ℤ :=
  if r < n then (seq (n - r)).map (fun v => (n : ℤ) - v) else none

/-- Father spot $n - \mathrm{seq}(n - s)$ of index `n` with lag `s`. -/
def fatherSpot (seq : ℕ → Option ℤ) (s n : ℕ) : Option ℤ :=
  if s < n then (seq (n - s)).map (fun v => (n : ℤ) - v) else none

/-- Mother spot $n - \mathrm{seq}(n - 1)$ for the $V$-recurrence. -/
def vMotherSpot (seq : ℕ → Option ℤ) (n : ℕ) : Option ℤ := motherSpot seq 1 n

/-- Father spot $n - \mathrm{seq}(n - 4)$ for the $V$-recurrence. -/
def vFatherSpot (seq : ℕ → Option ℤ) (n : ℕ) : Option ℤ := fatherSpot seq 4 n

/-- Unfolding identity for `motherSpot`. -/
theorem motherSpot_def (seq : ℕ → Option ℤ) (r n : ℕ) :
    motherSpot seq r n = if r < n then (seq (n - r)).map (fun v => (n : ℤ) - v) else none := by
  rfl

/-- Unfolding identity for `fatherSpot`. -/
theorem fatherSpot_def (seq : ℕ → Option ℤ) (s n : ℕ) :
    fatherSpot seq s n = if s < n then (seq (n - s)).map (fun v => (n : ℤ) - v) else none := by
  rfl

/-- Unfolding identity for `vMotherSpot`. -/
theorem vMotherSpot_def (seq : ℕ → Option ℤ) (n : ℕ) :
    vMotherSpot seq n = motherSpot seq 1 n := by rfl

/-- Unfolding identity for `vFatherSpot`. -/
theorem vFatherSpot_def (seq : ℕ → Option ℤ) (n : ℕ) :
    vFatherSpot seq n = fatherSpot seq 4 n := by rfl

/-- Characterization of `motherSpot` evaluating to `some p`. -/
theorem motherSpot_eq_some_iff {seq : ℕ → Option ℤ} {r n : ℕ} {p : ℤ} :
    motherSpot seq r n = some p ↔ r < n ∧ ∃ v : ℤ, seq (n - r) = some v ∧ p = (n : ℤ) - v := by
  unfold motherSpot; split_ifs with hr <;> simp [hr, eq_comm]

/-- Characterization of `fatherSpot` evaluating to `some p`. -/
theorem fatherSpot_eq_some_iff {seq : ℕ → Option ℤ} {s n : ℕ} {p : ℤ} :
    fatherSpot seq s n = some p ↔ s < n ∧ ∃ v : ℤ, seq (n - s) = some v ∧ p = (n : ℤ) - v := by
  unfold fatherSpot; split_ifs with hs <;> simp [hs, eq_comm]

/-- Characterization of `vMotherSpot` evaluating to `some p`. -/
theorem vMotherSpot_eq_some_iff {seq : ℕ → Option ℤ} {n : ℕ} {p : ℤ} :
    vMotherSpot seq n = some p ↔ 1 < n ∧ ∃ v : ℤ, seq (n - 1) = some v ∧ p = (n : ℤ) - v :=
  motherSpot_eq_some_iff

/-- Characterization of `vFatherSpot` evaluating to `some p`. -/
theorem vFatherSpot_eq_some_iff {seq : ℕ → Option ℤ} {n : ℕ} {p : ℤ} :
    vFatherSpot seq n = some p ↔ 4 < n ∧ ∃ v : ℤ, seq (n - 4) = some v ∧ p = (n : ℤ) - v :=
  fatherSpot_eq_some_iff

/-- A sequence has a generational structure with lags `(r, s)` and generation boundaries
`(genStart, genEnd)` if `[genStart k, genEnd k]` partitions positive indices into contiguous
nonempty intervals such that both parents of generation `k + 1` lie in generation `k`. -/
def HasGenerationalStructure (seq : ℕ → Option ℤ) (r s : ℕ) (genStart genEnd : ℕ → ℕ) : Prop :=
  genStart 0 = 1 ∧
    (∀ k : ℕ, genStart k ≤ genEnd k ∧ genStart (k + 1) = genEnd k + 1) ∧
    ∀ k n : ℕ, genStart (k + 1) ≤ n → n ≤ genEnd (k + 1) →
      ∃ pM pF : ℤ,
        motherSpot seq r n = some pM ∧ fatherSpot seq s n = some pF ∧
        (genStart k : ℤ) ≤ pM ∧ pM ≤ (genEnd k : ℤ) ∧
        (genStart k : ℤ) ≤ pF ∧ pF ≤ (genEnd k : ℤ)

/-- Unfolding characterization of `HasGenerationalStructure`. -/
theorem hasGenerationalStructure_def (seq : ℕ → Option ℤ) (r s : ℕ) (genStart genEnd : ℕ → ℕ) :
    HasGenerationalStructure seq r s genStart genEnd ↔
      genStart 0 = 1 ∧
        (∀ k : ℕ, genStart k ≤ genEnd k ∧ genStart (k + 1) = genEnd k + 1) ∧
        ∀ k n : ℕ, genStart (k + 1) ≤ n → n ≤ genEnd (k + 1) →
          ∃ pM pF : ℤ,
            motherSpot seq r n = some pM ∧ fatherSpot seq s n = some pF ∧
            (genStart k : ℤ) ≤ pM ∧ pM ≤ (genEnd k : ℤ) ∧
            (genStart k : ℤ) ≤ pF ∧ pF ≤ (genEnd k : ℤ) := by rfl

/-! ### Generational boundaries of $V_c$ -/

/-- The long-lived chaotic $V$-recurrence sequence $V_c$ with initial condition
`[3, 4, 5, 4, 5, 6]`. -/
def vcSeq : ℕ → Option ℤ := generateV [3, 4, 5, 4, 5, 6]

/-- Unfolding identity for `vcSeq`. -/
theorem vcSeq_def : vcSeq = generateV [3, 4, 5, 4, 5, 6] := by rfl

/-- Pointwise unfolding identity for `vcSeq`. -/
theorem vcSeq_apply (n : ℕ) : vcSeq n = generateV [3, 4, 5, 4, 5, 6] n := by rfl

/-- `vcSeq` evaluates to `none` at index `0`. -/
@[simp] theorem vcSeq_zero : vcSeq 0 = none := generateV_zero [3, 4, 5, 4, 5, 6]

private def vcInitTable : List ℤ :=
  [0, 3, 4, 5, 4, 5, 6, 7, 7, 8, 8, 9, 10, 10, 10, 11, 11, 13, 12, 14, 14,
   14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 22, 24, 23, 23, 25]

private def checkVcTable : Bool :=
  (List.range 41).all fun n =>
    if n = 0 then true
    else if n ≤ 6 then [3, 4, 5, 4, 5, 6][n - 1]? == some (vcInitTable.getD n 0)
    else
      let p₁ : ℤ := (n : ℤ) - vcInitTable.getD (n - 1) 0
      let p₂ : ℤ := (n : ℤ) - vcInitTable.getD (n - 4) 0
      decide (1 ≤ p₁ ∧ p₁ < (n : ℤ) ∧ 1 ≤ p₂ ∧ p₂ < (n : ℤ)) &&
        (vcInitTable.getD n 0 == vcInitTable.getD p₁.toNat 0 + vcInitTable.getD p₂.toNat 0)

private theorem vcSeq_eq_table {n : ℕ} (hn1 : 1 ≤ n) (hn40 : n ≤ 40) :
    vcSeq n = some (vcInitTable.getD n 0) := by
  have hchk : checkVcTable = true := by decide
  unfold checkVcTable at hchk; rw [List.all_eq_true] at hchk
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrow := hchk n (List.mem_range.2 (by omega))
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte] at hrow
    by_cases hle6 : n ≤ 6
    · simp only [hle6, ↓reduceIte, beq_iff_eq] at hrow
      rw [vcSeq_def, generateV_of_le_length _ hn1 (by simpa using hle6), hrow]
    · simp only [hle6, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
      obtain ⟨⟨hp₁a, hp₁b, hp₂a, hp₂b⟩, hsum⟩ := hrow
      have hv₁ := ih (n - 1) (by omega) (by omega) (by omega)
      have hv₂ := ih (n - 4) (by omega) (by omega) (by omega)
      have hlt₁ : ((n : ℤ) - vcInitTable.getD (n - 1) 0).toNat < n :=
        (Int.toNat_lt (by omega)).2 hp₁b
      have hlt₂ : ((n : ℤ) - vcInitTable.getD (n - 4) 0).toNat < n :=
        (Int.toNat_lt (by omega)).2 hp₂b
      have hpos₁ : 1 ≤ ((n : ℤ) - vcInitTable.getD (n - 1) 0).toNat := by
        have := (Int.le_toNat (by omega)).2 hp₁a; omega
      have hpos₂ : 1 ≤ ((n : ℤ) - vcInitTable.getD (n - 4) 0).toNat := by
        have := (Int.le_toNat (by omega)).2 hp₂a; omega
      have hu₁ := ih _ hlt₁ hpos₁ (by omega)
      have hu₂ := ih _ hlt₂ hpos₂ (by omega)
      rw [vcSeq_def] at hv₁ hv₂ hu₁ hu₂ ⊢; rw [hsum]
      exact generateV_eq_some_of_step (by simp; omega) (by omega)
        hv₁ hv₂ hp₁a hp₁b hp₂a hp₂b hu₁ hu₂

/-- Predicate expressing that at index `m ≥ 5`, both the father and mother spots of `vcSeq` are
defined and at least `n`. -/
def GenWAt (n m : ℕ) : Prop :=
  5 ≤ m ∧ ∃ pF pM : ℤ,
    vFatherSpot vcSeq m = some pF ∧ vMotherSpot vcSeq m = some pM ∧ (n : ℤ) ≤ min pF pM

/-- Pointwise characterization of `GenWAt`. -/
@[simp, grind =]
theorem genWAt_iff {n m : ℕ} :
    GenWAt n m ↔
      5 ≤ m ∧ ∃ pF pM : ℤ,
        vFatherSpot vcSeq m = some pF ∧ vMotherSpot vcSeq m = some pM ∧ (n : ℤ) ≤ min pF pM := by
  rfl

private def fastGenWAt (n m : ℕ) : Bool :=
  decide (5 ≤ m) &&
    decide ((n : ℤ) ≤ min ((m : ℤ) - vcInitTable.getD (m - 4) 0)
      ((m : ℤ) - vcInitTable.getD (m - 1) 0))

private theorem fastGenWAt_iff {n m : ℕ} (hm40 : m ≤ 40) :
    fastGenWAt n m = true ↔ GenWAt n m := by
  unfold fastGenWAt
  by_cases hm5 : 5 ≤ m
  · have hF : vFatherSpot vcSeq m = some ((m : ℤ) - vcInitTable.getD (m - 4) 0) :=
      vFatherSpot_eq_some_iff.2 ⟨by omega, _, vcSeq_eq_table (by omega) (by omega), rfl⟩
    have hM : vMotherSpot vcSeq m = some ((m : ℤ) - vcInitTable.getD (m - 1) 0) :=
      vMotherSpot_eq_some_iff.2 ⟨by omega, _, vcSeq_eq_table (by omega) (by omega), rfl⟩
    simp [hm5, hF, hM]
  · simp [hm5]

/-- Auxiliary generational sequence $W(n)$ for $V_c$: the least index `m ≥ 5` whose father and
mother spots are both at least `n`, or `none` if no such index exists. -/
noncomputable def genW (n : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ m : ℕ, GenWAt n m then some (Nat.find h) else none

/-- Exact least-witness characterization of `genW` with zero junk values when undefined. -/
theorem genW_eq_some_iff {n m : ℕ} :
    genW n = some m ↔ GenWAt n m ∧ ∀ m' : ℕ, m' < m → ¬ GenWAt n m' := by
  classical
  unfold genW
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hEq => hEq ▸ ⟨Nat.find_spec h, fun m' hm' => Nat.find_min h hm'⟩,
      fun ⟨hm, hmin⟩ => le_antisymm (Nat.find_min' h hm)
        (not_lt.1 fun hlt => hmin (Nat.find h) hlt (Nat.find_spec h))⟩
  · constructor
    · intro hEq; cases hEq
    · rintro ⟨hm, _⟩; exact False.elim (h ⟨m, hm⟩)

private theorem genW_eq_some_of_fast {n m : ℕ} (hm40 : m ≤ 40) (hm : fastGenWAt n m = true)
    (hmin : ∀ m' ∈ Finset.range m, fastGenWAt n m' = false) : genW n = some m := by
  rw [genW_eq_some_iff]
  refine ⟨(fastGenWAt_iff hm40).1 hm, fun m' hm' hgm' => ?_⟩
  have htrue := (fastGenWAt_iff (by omega)).2 hgm'
  have hfalse := hmin m' (Finset.mem_range.2 hm')
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-- Auxiliary generational seed sequence $P_s(n)$ for $V_c$, with $P_s(1) = 1$, $P_s(2) = 4$, and
$P_s(n) = W(P_s(n - 1))$ for $n > 2$. -/
noncomputable def genPs : ℕ → Option ℕ
  | 0 => none
  | 1 => some 1
  | 2 => some 4
  | k + 3 => (genPs (k + 2)).bind genW

/-- `genPs` evaluates to `none` at index `0`. -/
@[simp] theorem genPs_zero : genPs 0 = none := by rfl

/-- `genPs 1 = some 1`. -/
@[simp] theorem genPs_one : genPs 1 = some 1 := by rfl

/-- `genPs 2 = some 4`. -/
@[simp] theorem genPs_two : genPs 2 = some 4 := by rfl

/-- Recursive unfolding of `genPs` at `k + 3`. -/
@[simp] theorem genPs_add_three (k : ℕ) : genPs (k + 3) = (genPs (k + 2)).bind genW := by rfl

/-- Generational boundary sequence $P(n)$ for $V_c$, equal to $P_s(n)$ for $n \in \{1, 2\}$ and
$P_s(n) + 3$ for $n > 2$. -/
noncomputable def genP : ℕ → Option ℕ
  | 0 => none
  | 1 => some 1
  | 2 => some 4
  | k + 3 => (genPs (k + 3)).map (· + 3)

/-- `genP` evaluates to `none` at index `0`. -/
@[simp] theorem genP_zero : genP 0 = none := by rfl

/-- `genP 1 = some 1`. -/
@[simp] theorem genP_one : genP 1 = some 1 := by rfl

/-- `genP 2 = some 4`. -/
@[simp] theorem genP_two : genP 2 = some 4 := by rfl

/-- Unfolding of `genP` at `k + 3`. -/
@[simp] theorem genP_add_three (k : ℕ) : genP (k + 3) = (genPs (k + 3)).map (· + 3) := by rfl

/-- Predicate expressing that `m ≥ 1` is a non-slow step of `vcSeq`, meaning both `vcSeq m` and
`vcSeq (m + 1)` are defined and their difference is neither `0` nor `1`. -/
def IsNonSlowStepVc (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ a b : ℤ, vcSeq m = some a ∧ vcSeq (m + 1) = some b ∧ b - a ≠ 0 ∧ b - a ≠ 1

/-- Pointwise characterization of `IsNonSlowStepVc`. -/
@[simp, grind =]
theorem isNonSlowStepVc_iff {m : ℕ} :
    IsNonSlowStepVc m ↔
      1 ≤ m ∧ ∃ a b : ℤ, vcSeq m = some a ∧ vcSeq (m + 1) = some b ∧ b - a ≠ 0 ∧ b - a ≠ 1 := by
  rfl

private def fastNonSlowVc (m : ℕ) : Bool :=
  decide (1 ≤ m) &&
    decide (vcInitTable.getD (m + 1) 0 - vcInitTable.getD m 0 ≠ 0 ∧
      vcInitTable.getD (m + 1) 0 - vcInitTable.getD m 0 ≠ 1)

private theorem fastNonSlowVc_iff {m : ℕ} (hm39 : m ≤ 39) :
    fastNonSlowVc m = true ↔ IsNonSlowStepVc m := by
  unfold fastNonSlowVc IsNonSlowStepVc
  by_cases hm1 : 1 ≤ m
  · rw [vcSeq_eq_table hm1 (by omega), vcSeq_eq_table (by omega) (by omega)]; simp [hm1]
  · simp [hm1]

/-- Generational boundary sequence $R(n)$ for $V_c$: $R(1) = 1$, $R(2) = 4$, and for $n > 2$,
the largest index $m < P(n + 1) - 1$ at which $V_c(m + 1) - V_c(m) \notin \{0, 1\}$. -/
noncomputable def genR : ℕ → Option ℕ
  | 0 => none
  | 1 => some 1
  | 2 => some 4
  | k + 3 =>
    (genP (k + 4)).bind fun p =>
      let S := (Finset.range (p - 1)).filter
        (fun m => @decide (IsNonSlowStepVc m) (Classical.propDecidable _))
      if h : S.Nonempty then some (S.max' h) else none

/-- `genR` evaluates to `none` at index `0`. -/
@[simp] theorem genR_zero : genR 0 = none := by rfl

/-- `genR 1 = some 1`. -/
@[simp] theorem genR_one : genR 1 = some 1 := by rfl

/-- `genR 2 = some 4`. -/
@[simp] theorem genR_two : genR 2 = some 4 := by rfl

/-- Greatest-witness characterization of `genR n` for all `n > 2`. -/
theorem genR_eq_some_iff_of_gt_two {n r : ℕ} (hn : 2 < n) :
    genR n = some r ↔
      ∃ p : ℕ, genP (n + 1) = some p ∧ r + 1 < p ∧ IsNonSlowStepVc r ∧
        ∀ m : ℕ, r < m → m + 1 < p → ¬ IsNonSlowStepVc m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 + 1 = k + 4 by omega]; conv_lhs => rw [genR]
  cases hp : genP (k + 4) with
  | none => simp
  | some p =>
    simp only [Option.bind_some]
    set S := (Finset.range (p - 1)).filter
      (fun m => @decide (IsNonSlowStepVc m) (Classical.propDecidable _))
    have hmem : ∀ m, m ∈ S ↔ m + 1 < p ∧ IsNonSlowStepVc m := fun m => by
      simp only [S, Finset.mem_filter, Finset.mem_range, @decide_eq_true_iff]
      exact and_congr_left fun hm => by have := hm.1; omega
    split_ifs with hS
    · simp only [Option.some.injEq, exists_eq_left']
      refine ⟨fun hrEq => ?_, fun ⟨hrp, hrns, hmax⟩ => ?_⟩
      · subst hrEq; obtain ⟨hrp, hrns⟩ := (hmem _).1 (Finset.max'_mem S hS)
        exact ⟨hrp, hrns, fun m hrm hmp hns =>
          not_le_of_gt hrm (Finset.le_max' S m ((hmem m).2 ⟨hmp, hns⟩))⟩
      · refine Nat.le_antisymm ?_ (not_lt.1 fun hlt => ?_)
        · obtain ⟨hmp, hmns⟩ := (hmem _).1 (Finset.max'_mem S hS)
          exact not_lt.1 fun hgt => hmax (S.max' hS) hgt hmp hmns
        · exact not_le_of_gt hlt (Finset.le_max' S r ((hmem r).2 ⟨hrp, hrns⟩))
    · constructor
      · intro hEq; cases hEq
      · rintro ⟨_, hEq, hrp, hrns, _⟩; cases hEq; exact hS ⟨r, (hmem r).2 ⟨hrp, hrns⟩⟩

/-- Concrete value $W(4) = 14$ for $V_c$. -/
theorem genW_four : genW 4 = some 14 := genW_eq_some_of_fast (by omega) (by decide) (by decide)

/-- Concrete value $W(14) = 34$ for $V_c$. -/
theorem genW_fourteen : genW 14 = some 34 :=
  genW_eq_some_of_fast (by omega) (by decide) (by decide)

/-- Concrete value $P_s(3) = 14$ for $V_c$. -/
theorem genPs_three : genPs 3 = some 14 := by
  rw [show (3 : ℕ) = 0 + 3 from rfl, genPs_add_three, genPs_two, Option.bind_some, genW_four]

/-- Concrete value $P_s(4) = 34$ for $V_c$. -/
theorem genPs_four : genPs 4 = some 34 := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, genPs_add_three, genPs_three, Option.bind_some, genW_fourteen]

/-- Concrete value $P(3) = 17$ for $V_c$. -/
theorem genP_three : genP 3 = some 17 := by
  rw [show (3 : ℕ) = 0 + 3 from rfl, genP_add_three, genPs_three]; rfl

/-- Concrete value $P(4) = 37$ for $V_c$. -/
theorem genP_four : genP 4 = some 37 := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, genP_add_three, genPs_four]; rfl

/-- Concrete value $R(3) = 18$ for $V_c$. -/
theorem genR_three : genR 3 = some 18 := by
  rw [genR_eq_some_iff_of_gt_two (by omega)]
  refine ⟨37, genP_four, by omega, (fastNonSlowVc_iff (by omega)).1 (by decide), ?_⟩
  intro m hrm hmp hns
  have hall : ∀ x ∈ Finset.Ico 19 36, fastNonSlowVc x = false := by decide
  have htrue := (fastNonSlowVc_iff (by omega)).2 hns
  have hfalse := hall m (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  rw [htrue] at hfalse; exact Bool.noConfusion hfalse

/-! ### Generational noise statistics for $V_c$ -/

/-- Noise sequence $S_c(n) = V_c(n) - n / 2$ associated with $V_c$. -/
noncomputable def noiseSc (n : ℕ) : Option ℝ := (vcSeq n).map (fun v => (v : ℝ) - (n : ℝ) / 2)

/-- Unfolding identity for `noiseSc`. -/
theorem noiseSc_def (n : ℕ) : noiseSc n = (vcSeq n).map (fun v => (v : ℝ) - (n : ℝ) / 2) := by
  rfl

/-- Characterization of `noiseSc n` evaluating to `some x`. -/
theorem noiseSc_eq_some_iff {n : ℕ} {x : ℝ} :
    noiseSc n = some x ↔ ∃ v : ℤ, vcSeq n = some v ∧ x = (v : ℝ) - (n : ℝ) / 2 := by
  unfold noiseSc; cases vcSeq n <;> simp [eq_comm]

/-- `noiseSc` evaluates to `none` at index `0`. -/
@[simp] theorem noiseSc_zero : noiseSc 0 = none := by simp [noiseSc]

/-- Squared noise sequence $S_c(n)^2$ associated with $V_c$. -/
noncomputable def noiseScSq (n : ℕ) : Option ℝ := (noiseSc n).map (fun x => x ^ 2)

/-- Unfolding identity for `noiseScSq`. -/
theorem noiseScSq_def (n : ℕ) : noiseScSq n = (noiseSc n).map (fun x => x ^ 2) := by rfl

/-- Characterization of `noiseScSq n` evaluating to `some y`. -/
theorem noiseScSq_eq_some_iff {n : ℕ} {y : ℝ} :
    noiseScSq n = some y ↔ ∃ x : ℝ, noiseSc n = some x ∧ y = x ^ 2 := by
  unfold noiseScSq; cases noiseSc n <;> simp [eq_comm]

/-- `noiseScSq` evaluates to `none` at index `0`. -/
@[simp] theorem noiseScSq_zero : noiseScSq 0 = none := by simp [noiseScSq]

/-- Generational average $\langle F(n) \rangle_k$ of a partial real sequence `F` over
`[P(k), R(k)]`, returning `none` unless `1 ≤ P(k) ≤ R(k)` and all interval samples are defined. -/
noncomputable def genAvg (F : ℕ → Option ℝ) (k : ℕ) : Option ℝ :=
  (genP k).bind fun pk =>
    (genR k).bind fun rk =>
      if 1 ≤ pk ∧ pk ≤ rk then
        ((Finset.Icc pk rk).toList.mapM F).map fun xs => xs.sum / ((rk + 1 - pk : ℕ) : ℝ)
      else none

/-- `genAvg` evaluates to `none` at generation `0`. -/
@[simp] theorem genAvg_zero (F : ℕ → Option ℝ) : genAvg F 0 = none := by simp [genAvg]

private theorem list_mapM_eq_some_iff {α β : Type*} {f : α → Option β} :
    ∀ {l : List α} {ys : List β},
      l.mapM f = some ys ↔ List.Forall₂ (fun x y => f x = some y) l ys
  | [], ys => by simp
  | x :: xs, ys => by
    rw [List.mapM_cons]
    cases hx : f x with
    | none =>
      constructor
      · intro h; cases h
      · intro h; cases h with | cons hhead _ => rw [hx] at hhead; cases hhead
    | some b =>
      cases hxs : xs.mapM f with
      | none =>
        constructor
        · intro h; cases h
        · intro h; cases h with | cons _ htail =>
          have hcontra := (list_mapM_eq_some_iff.2 htail).symm.trans hxs
          cases hcontra
      | some bs =>
        change (some (b :: bs) = some ys) ↔ _
        rw [Option.some.injEq]
        refine ⟨fun hEq => hEq ▸ List.Forall₂.cons hx (list_mapM_eq_some_iff.1 hxs), fun h => ?_⟩
        cases h with | cons hhead htail =>
          rw [hx] at hhead; cases hhead
          cases Option.some.inj (hxs.symm.trans (list_mapM_eq_some_iff.2 htail)); rfl

private theorem forall₂_mem_exists {α β : Type*} {f : α → Option β} :
    ∀ {l : List α} {xs : List β},
      List.Forall₂ (fun a b => f a = some b) l xs →
      ∀ a ∈ l, ∃ b : β, f a = some b
  | _, _, .cons hab _, _, .head _ => ⟨_, hab⟩
  | _, _, .cons _ htl, a, .tail _ hmem => forall₂_mem_exists htl a hmem

private theorem forall₂_eq_map {α β : Type*} {f : α → Option β} {g : α → β} :
    ∀ {l : List α} {xs : List β},
      List.Forall₂ (fun a b => f a = some b) l xs →
      (∀ a ∈ l, f a = some (g a)) →
      xs = l.map g
  | [], [], .nil, _ => rfl
  | a :: _, _ :: _, .cons hab htl, hg => by
    have ha := hg a List.mem_cons_self
    rw [hab, Option.some.injEq] at ha
    subst ha
    simp [forall₂_eq_map htl (fun x hx => hg x (List.mem_cons_of_mem a hx))]

private theorem forall₂_map_of_mem {α β : Type*} {f : α → Option β} {g : α → β} :
    ∀ {l : List α},
      (∀ a ∈ l, f a = some (g a)) →
      List.Forall₂ (fun a b => f a = some b) l (l.map g)
  | [], _ => .nil
  | a :: _, hg =>
    .cons (hg a List.mem_cons_self)
      (forall₂_map_of_mem fun x hx => hg x (List.mem_cons_of_mem a hx))

/-- Order-independent characterization of `genAvg F k = some avg` in terms of `Finset.sum` over the
generational interval `Finset.Icc pk rk`. -/
theorem genAvg_eq_some_iff {F : ℕ → Option ℝ} {k : ℕ} {avg : ℝ} :
    genAvg F k = some avg ↔
      ∃ pk rk : ℕ, ∃ g : ℕ → ℝ,
        genP k = some pk ∧ genR k = some rk ∧ 1 ≤ pk ∧ pk ≤ rk ∧
        (∀ n ∈ Finset.Icc pk rk, F n = some (g n)) ∧
        avg = (∑ n ∈ Finset.Icc pk rk, g n) / ((rk + 1 - pk : ℕ) : ℝ) := by
  unfold genAvg
  constructor
  · intro h
    cases hp : genP k with
    | none => simp [hp] at h
    | some pk =>
      cases hr : genR k with
      | none => simp [hp, hr] at h
      | some rk =>
        simp only [hp, hr, Option.bind_some] at h
        split_ifs at h with hbounds
        cases hxs : (Finset.Icc pk rk).toList.mapM F with
        | none => simp [hxs] at h
        | some xs =>
          simp only [hxs, Option.map_some, Option.some.injEq] at h
          have hf := list_mapM_eq_some_iff.1 hxs
          let g : ℕ → ℝ := fun n => (F n).getD 0
          have hg_list : ∀ n ∈ (Finset.Icc pk rk).toList, F n = some (g n) := fun n hn => by
            obtain ⟨b, hb⟩ := forall₂_mem_exists hf n hn
            simp [g, hb]
          have hxs_eq : xs = (Finset.Icc pk rk).toList.map g := forall₂_eq_map hf hg_list
          refine ⟨pk, rk, g, rfl, rfl, hbounds.1, hbounds.2,
            fun n hn => hg_list n (Finset.mem_toList.2 hn), ?_⟩
          rw [← h, hxs_eq, Finset.sum_map_toList]
  · rintro ⟨pk, rk, g, hp, hr, hpk1, hpkrk, hg, rfl⟩
    have hbounds : 1 ≤ pk ∧ pk ≤ rk := ⟨hpk1, hpkrk⟩
    have hxs : (Finset.Icc pk rk).toList.mapM F = some ((Finset.Icc pk rk).toList.map g) :=
      list_mapM_eq_some_iff.2
        (forall₂_map_of_mem fun n hn => hg n (Finset.mem_toList.1 hn))
    rw [hp, Option.bind_some, hr, Option.bind_some, ite_eq_left hbounds, hxs, Option.map_some,
      Finset.sum_map_toList]

/-- Generational root-mean-square deviation $M_k(S_c(n)) =
\sqrt{\langle S_c(n)^2 \rangle_k - \langle S_c(n) \rangle_k^2}$. -/
noncomputable def genM (k : ℕ) : Option ℝ :=
  (genAvg noiseScSq k).bind fun m2 => (genAvg noiseSc k).map fun m1 => Real.sqrt (m2 - m1 ^ 2)

/-- Unfolding identity for `genM`. -/
theorem genM_def (k : ℕ) :
    genM k =
      (genAvg noiseScSq k).bind fun m2 =>
        (genAvg noiseSc k).map fun m1 => Real.sqrt (m2 - m1 ^ 2) := by
  rfl

/-- Characterization of `genM k` evaluating to `some s`. -/
theorem genM_eq_some_iff {k : ℕ} {s : ℝ} :
    genM k = some s ↔
      ∃ m1 m2 : ℝ,
        genAvg noiseSc k = some m1 ∧ genAvg noiseScSq k = some m2 ∧
        s = Real.sqrt (m2 - m1 ^ 2) := by
  unfold genM
  cases genAvg noiseScSq k <;> cases genAvg noiseSc k <;> simp [eq_comm]

/-- `genM` evaluates to `none` at generation `0`. -/
@[simp] theorem genM_zero : genM 0 = none := by simp [genM]

private theorem forall₂_noiseScSq :
    ∀ {l : List ℕ} {xs ys : List ℝ},
      List.Forall₂ (fun n x => noiseSc n = some x) l xs →
      List.Forall₂ (fun n y => noiseScSq n = some y) l ys → ys = xs.map (fun x => x ^ 2)
  | [], _, _, .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons hx hxs, .cons hy hys => by
    unfold noiseScSq at hy; rw [hx, Option.map_some, Option.some.injEq] at hy
    subst hy; simp [forall₂_noiseScSq hxs hys]

private theorem list_sq_sum_le_length_mul_sum_sq (xs : List ℝ) :
    xs.sum ^ 2 ≤ (xs.length : ℝ) * (xs.map (fun x => x ^ 2)).sum := by
  have hnonneg : 0 ≤ (xs.map (fun x => ((xs.length : ℝ) * x - xs.sum) ^ 2)).sum :=
    List.sum_nonneg fun y hy => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy; positivity
  have hexpand : ∀ (l : List ℝ) (a b : ℝ),
      (l.map (fun x => (a * x - b) ^ 2)).sum =
        a ^ 2 * (l.map (fun x => x ^ 2)).sum - 2 * a * b * l.sum + (l.length : ℝ) * b ^ 2 := by
    intro l a b; induction l with
    | nil => simp
    | cons x tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring
  rw [hexpand xs (xs.length : ℝ) xs.sum] at hnonneg
  rcases eq_or_ne xs.length 0 with hlen0 | hlen_pos
  · rw [List.eq_nil_of_length_eq_zero hlen0]; simp
  · have hpos : (0 : ℝ) < (xs.length : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hlen_pos)
    nlinarith

/-- Cauchy-Schwarz variance nonnegativity for the generational averages of `noiseSc` and
`noiseScSq`: whenever both generational averages are defined, $\langle S_c \rangle_k^2 \le
\langle S_c^2 \rangle_k$. -/
theorem sq_genAvg_le_genAvg_sq {k : ℕ} {m1 m2 : ℝ}
    (hm1 : genAvg noiseSc k = some m1) (hm2 : genAvg noiseScSq k = some m2) : m1 ^ 2 ≤ m2 := by
  unfold genAvg at hm1 hm2
  cases hp : genP k with
  | none => simp [hp] at hm1
  | some pk =>
    cases hr : genR k with
    | none => simp [hp, hr] at hm1
    | some rk =>
      simp only [hp, hr, Option.bind_some] at hm1 hm2
      split_ifs at hm1 hm2 with hbounds
      cases hxs : (Finset.Icc pk rk).toList.mapM noiseSc with
      | none => simp [hxs] at hm1
      | some xs =>
        cases hys : (Finset.Icc pk rk).toList.mapM noiseScSq with
        | none => simp [hys] at hm2
        | some ys =>
          simp only [hxs, Option.map_some, Option.some.injEq] at hm1
          simp only [hys, Option.map_some, Option.some.injEq] at hm2
          have hf1 := list_mapM_eq_some_iff.1 hxs
          have hys_eq := forall₂_noiseScSq hf1 (list_mapM_eq_some_iff.1 hys)
          have hlen_xs : xs.length = rk + 1 - pk := by
            rw [← hf1.length_eq, Finset.length_toList, Nat.card_Icc]
          have hN_pos : (0 : ℝ) < ((rk + 1 - pk : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < rk + 1 - pk)
          have hcs := list_sq_sum_le_length_mul_sum_sq xs
          rw [hlen_xs, ← hys_eq] at hcs
          rw [← hm1, ← hm2, div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]; nlinarith

/-- Variance nonnegativity and exact square identity for the generational standard deviation
`genM k`: if `genM k = some s`, then `s ≥ 0` and `s ^ 2 = m2 - m1 ^ 2`. -/
theorem genM_eq_some_sq {k : ℕ} {s m1 m2 : ℝ}
    (hs : genM k = some s) (hm1 : genAvg noiseSc k = some m1)
    (hm2 : genAvg noiseScSq k = some m2) : 0 ≤ s ∧ s ^ 2 = m2 - m1 ^ 2 := by
  have hle : m1 ^ 2 ≤ m2 := sq_genAvg_le_genAvg_sq hm1 hm2
  unfold genM at hs; rw [hm2, Option.bind_some, hm1, Option.map_some, Option.some.injEq] at hs
  subst hs; exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩

/-- Concrete evaluation $M_3(S_c) = 3 / 4$ on generation $3$ ($[P(3), R(3)] = [17, 18]$, where
$V_c(17) = 13$ and $V_c(18) = 12$, giving $S_c(17) = 9 / 2$ and $S_c(18) = 3$). -/
theorem genM_three : genM 3 = some (3 / 4) := by
  have hv17 : vcSeq 17 = some 13 := vcSeq_eq_table (by omega) (by omega)
  have hv18 : vcSeq 18 = some 12 := vcSeq_eq_table (by omega) (by omega)
  have hs17 : noiseSc 17 = some (9 / 2) :=
    noiseSc_eq_some_iff.2 ⟨13, hv17, by norm_num⟩
  have hs18 : noiseSc 18 = some 3 :=
    noiseSc_eq_some_iff.2 ⟨12, hv18, by norm_num⟩
  have hq17 : noiseScSq 17 = some (81 / 4) :=
    noiseScSq_eq_some_iff.2 ⟨9 / 2, hs17, by norm_num⟩
  have hq18 : noiseScSq 18 = some 9 :=
    noiseScSq_eq_some_iff.2 ⟨3, hs18, by norm_num⟩
  have hIcc : Finset.Icc 17 18 = ({17, 18} : Finset ℕ) := by decide
  have hm1 : genAvg noiseSc 3 = some (15 / 4) := by
    rw [genAvg_eq_some_iff]
    refine ⟨17, 18, fun n => if n = 17 then 9 / 2 else 3,
      genP_three, genR_three, by omega, by omega, ?_, ?_⟩
    · intro n hn; rw [hIcc] at hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> simp [hs17, hs18]
    · rw [hIcc]; norm_num
  have hm2 : genAvg noiseScSq 3 = some (117 / 8) := by
    rw [genAvg_eq_some_iff]
    refine ⟨17, 18, fun n => if n = 17 then 81 / 4 else 9,
      genP_three, genR_three, by omega, by omega, ?_, ?_⟩
    · intro n hn; rw [hIcc] at hn; simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> simp [hq17, hq18]
    · rw [hIcc]; norm_num
  rw [genM_eq_some_iff]
  refine ⟨15 / 4, 117 / 8, hm1, hm2, ?_⟩
  rw [show (117 / 8 : ℝ) - (15 / 4 : ℝ) ^ 2 = (3 / 4 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Logarithmic generational noise growth rate
$\alpha(k, S_c(n)) = \log_2(M_k(S_c(n)) / M_{k - 1}(S_c(n)))$ for `k ≥ 2`, guarded to return
`none` unless both generational deviations are strictly positive. -/
noncomputable def genAlpha (k : ℕ) : Option ℝ :=
  if 2 ≤ k then
    (genM k).bind fun mk =>
      (genM (k - 1)).bind fun mk1 =>
        if 0 < mk ∧ 0 < mk1 then some (Real.logb 2 (mk / mk1)) else none
  else none

/-- Unfolding identity for `genAlpha`. -/
theorem genAlpha_def (k : ℕ) :
    genAlpha k =
      if 2 ≤ k then
        (genM k).bind fun mk =>
          (genM (k - 1)).bind fun mk1 =>
            if 0 < mk ∧ 0 < mk1 then some (Real.logb 2 (mk / mk1)) else none
      else none := by
  rfl

/-- Characterization of `genAlpha k` evaluating to `some a`. -/
theorem genAlpha_eq_some_iff {k : ℕ} {a : ℝ} :
    genAlpha k = some a ↔
      2 ≤ k ∧ ∃ mk mk1 : ℝ,
        genM k = some mk ∧ genM (k - 1) = some mk1 ∧
        0 < mk ∧ 0 < mk1 ∧ a = Real.logb 2 (mk / mk1) := by
  unfold genAlpha
  split_ifs with hk2
  · refine ⟨fun h => ⟨hk2, ?_⟩, ?_⟩
    · rcases hm : genM k with _ | mk
      · simp [hm] at h
      · rcases hm1 : genM (k - 1) with _ | mk1
        · simp [hm, hm1] at h
        · simp only [hm, hm1, Option.bind_some] at h
          split_ifs at h with hpos
          · simp only [Option.some.injEq] at h
            exact ⟨mk, mk1, rfl, rfl, hpos.1, hpos.2, h.symm⟩
    · rintro ⟨_, mk, mk1, hm, hm1, hpos1, hpos2, rfl⟩
      have hpos : 0 < mk ∧ 0 < mk1 := ⟨hpos1, hpos2⟩
      rw [hm, Option.bind_some, hm1, Option.bind_some, ite_eq_left hpos]
  · simp [hk2]

/-- `genAlpha` evaluates to `none` at generation `0`. -/
@[simp] theorem genAlpha_zero : genAlpha 0 = none := by simp [genAlpha]

/-- `genAlpha` evaluates to `none` at generation `1`. -/
@[simp] theorem genAlpha_one : genAlpha 1 = none := by simp [genAlpha]

end Papers.arxiv_2002_03396

end
