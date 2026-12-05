module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "Further Results on Pure
   Summing Registers and Complementary Ones", arXiv:2011.09939 (v1),
   https://arxiv.org/abs/2011.09939v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09939.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# CSR Extended Representations, Run-Cycles, and Preferred States

This module formalizes the extended representations, run-cycles, and preferred states of the
$n$-stage complementary summing register ($\mathrm{CSR}_n$) over $\mathbb{F}_2^n$
(`Fin n → ZMod 2`), proved under standard Lean axioms:

1. **Cyclic shifts and $\mathrm{CSR}_n$ extended representations**: `cyclicShiftVec`, rotation of
   `extendedState (csrFeedback n)` under `fsrNext (csrFeedback n)`, invariance of extended weight
   (`csr_hasConstExtendedWeight`), exact cardinality `csr_card_extendedReps_eq_length`, and the
   extended weight and state Hamming weight bounds (`csr_lemma1`).
2. **Cyclic runs of ones, run-cycles, base-$2$ valuation, and preferred states**: `IsCyclicRunVec`,
   `IsRunCycle`, existence and uniqueness of the run-cycle for each odd extended weight
   (`existsUnique_csrRunCycle`), longest cyclic run of ones (`maxCyclicOnesRun`,
   `cycleMaxOnesRun`), big-endian integer valuation (`base2Val`, `ofBase2Val`), canonical extended
   form (`IsCanonicalExtForm`, `canonicalExtFromVec`), and preferred states
   (`preferredStateFromExtVec`, `preferredState`, `preferredState_mem`).

## Main declarations

- `Papers.arxiv_2011_09939.cyclicShiftVec`, `Papers.arxiv_2011_09939.csrFeedback_fsrNext`,
  `Papers.arxiv_2011_09939.extendedState_csr_fsrNext`,
  `Papers.arxiv_2011_09939.csr_hasConstExtendedWeight`, `Papers.arxiv_2011_09939.csr_lemma1`
- `Papers.arxiv_2011_09939.IsCyclicRunVec`, `Papers.arxiv_2011_09939.IsRunCycle`,
  `Papers.arxiv_2011_09939.existsUnique_csrRunCycle`
- `Papers.arxiv_2011_09939.HasLeadingOnes`, `Papers.arxiv_2011_09939.HasCyclicOnesRun`,
  `Papers.arxiv_2011_09939.maxCyclicOnesRun`, `Papers.arxiv_2011_09939.cycleMaxOnesRun`
- `Papers.arxiv_2011_09939.base2Val`, `Papers.arxiv_2011_09939.ofBase2Val`,
  `Papers.arxiv_2011_09939.ofBase2Val_base2Val`,
  `Papers.arxiv_2011_09939.IsCanonicalExtForm`,
  `Papers.arxiv_2011_09939.canonicalExtFromVec`
- `Papers.arxiv_2011_09939.preferredStateFromExtVec`,
  `Papers.arxiv_2011_09939.preferredState`,
  `Papers.arxiv_2011_09939.preferredState_mem`

## Source correspondence

- `20180512els.tex` (`arXiv:2011.09939v1`), Section 3 (lines
  206–217): extended representations and odd extended weight of $\mathrm{CSR}_n$ cycles (Lemma 3 /
  ), cyclic runs of ones, run-cycles and uniqueness of the run-cycle for each odd
  extended weight, canonical extended representations $E^*(C)$, and preferred states $P(C)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_09939

private lemma zmod2_val_eq_ite : ∀ z : ZMod 2, z.val = if z = 1 then 1 else 0 := by decide
private lemma zmod2_add_self : ∀ z : ZMod 2, z + z = 0 := by decide
private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
private lemma zmod2_eq_zero_iff_ne_one : ∀ z : ZMod 2, z = 0 ↔ z ≠ 1 := by decide
private lemma zmod2_eq_one_iff_ne_zero : ∀ z : ZMod 2, z = 1 ↔ z ≠ 0 := by decide
private lemma zmod2_add_one_val : ∀ z : ZMod 2, (z + 1).val = 1 - z.val := by decide

private lemma mem_cycle_toFinset_iff {α : Type*} [DecidableEq α] {C : Cycle α} {x : α} :
    x ∈ C.toFinset ↔ x ∈ C :=
  Quotient.inductionOn' C (by simp)

private lemma card_cycle_toFinset_of_nodup {α : Type*} [DecidableEq α] {C : Cycle α}
    (hC : C.Nodup) : C.toFinset.card = C.length :=
  Quotient.inductionOn' C (fun _ hl ↦ List.toFinset_card_of_nodup (Cycle.nodup_coe_iff.mp hl)) hC

/-! ### 1. Cyclic Shifts and CSR Extended Representations -/

/-- Left cyclic shift of an $m$-bit binary vector by `r` positions, mapping coordinate `i` to
coordinate `(i + r) mod m`. -/
def cyclicShiftVec {m : ℕ} (r : ℕ) (v : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ v ⟨((i : ℕ) + r) % m, Nat.mod_lt _ i.pos⟩

theorem cyclicShiftVec_def {m : ℕ} (r : ℕ) (v : Fin m → ZMod 2) :
    cyclicShiftVec r v = fun i : Fin m ↦ v ⟨((i : ℕ) + r) % m, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =] theorem cyclicShiftVec_apply {m : ℕ} (r : ℕ) (v : Fin m → ZMod 2) (i : Fin m) :
    cyclicShiftVec r v i = v ⟨((i : ℕ) + r) % m, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =] theorem cyclicShiftVec_zero {m : ℕ} (v : Fin m → ZMod 2) :
    cyclicShiftVec 0 v = v := by
  ext i; simp [Nat.mod_eq_of_lt i.isLt]

/-- Composing left cyclic shifts adds their shift amounts. -/
theorem cyclicShiftVec_cyclicShiftVec {m : ℕ} (r s : ℕ) (v : Fin m → ZMod 2) :
    cyclicShiftVec r (cyclicShiftVec s v) = cyclicShiftVec (r + s) v := by
  ext i
  simp only [cyclicShiftVec_apply]
  congr 1; apply Fin.ext
  change (((i : ℕ) + r) % m + s) % m = ((i : ℕ) + (r + s)) % m
  rw [Nat.mod_add_mod, add_assoc]

/-- Reducing the shift amount modulo `m` leaves `cyclicShiftVec` unchanged. -/
theorem cyclicShiftVec_mod {m : ℕ} (r : ℕ) (v : Fin m → ZMod 2) :
    cyclicShiftVec (r % m) v = cyclicShiftVec r v := by
  ext i; simp only [cyclicShiftVec_apply]; congr 1; apply Fin.ext; simp [Nat.add_mod]

@[simp, grind =] theorem cyclicShiftVec_self {m : ℕ} (v : Fin m → ZMod 2) :
    cyclicShiftVec m v = v := by
  rw [← cyclicShiftVec_mod, Nat.mod_self, cyclicShiftVec_zero]

private lemma add_mod_eq_ite {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Shifting by `m - r % m` inverts `cyclicShiftVec r`. -/
@[simp, grind =] theorem cyclicShiftVec_sub_mod_cancel {m : ℕ} (r : ℕ) (v : Fin m → ZMod 2) :
    cyclicShiftVec (m - r % m) (cyclicShiftVec r v) = v := by
  cases m with
  | zero => ext i; exact Fin.elim0 i
  | succ k =>
    have hrm : r % (k + 1) < k + 1 := Nat.mod_lt r (Nat.succ_pos k)
    rw [cyclicShiftVec_cyclicShiftVec, ← cyclicShiftVec_mod (k + 1 - r % (k + 1) + r)]
    have hmod : (k + 1 - r % (k + 1) + r) % (k + 1) = 0 := by
      rcases eq_or_ne (r % (k + 1)) 0 with hr0 | hr0
      · rw [hr0, Nat.sub_zero, Nat.add_mod_left]; exact hr0
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (show k + 1 - r % (k + 1) < k + 1 by omega),
          Nat.sub_add_cancel (le_of_lt hrm), Nat.mod_self]
    rw [hmod, cyclicShiftVec_zero]

private def cyclicShiftPerm {m : ℕ} (r : ℕ) : Equiv.Perm (Fin m) where
  toFun i := ⟨((i : ℕ) + r) % m, Nat.mod_lt _ i.pos⟩
  invFun i := ⟨((i : ℕ) + (m - r % m)) % m, Nat.mod_lt _ i.pos⟩
  left_inv i := by
    have hpos := i.pos
    have hrm : r % m < m := Nat.mod_lt r hpos
    apply Fin.ext
    change (((i : ℕ) + r) % m + (m - r % m)) % m = (i : ℕ)
    rw [Nat.add_mod ((i : ℕ)) r, Nat.mod_eq_of_lt i.isLt]
    rcases eq_or_ne (r % m) 0 with hr0 | hr0
    · simp [hr0, Nat.mod_eq_of_lt i.isLt]
    · rw [add_mod_eq_ite i.isLt hrm, add_mod_eq_ite (by split_ifs <;> omega) (by omega)]
      split_ifs <;> omega
  right_inv i := by
    have hpos := i.pos
    have hrm : r % m < m := Nat.mod_lt r hpos
    apply Fin.ext
    change (((i : ℕ) + (m - r % m)) % m + r) % m = (i : ℕ)
    rw [Nat.add_mod (((i : ℕ) + (m - r % m)) % m) r, Nat.mod_mod]
    rcases eq_or_ne (r % m) 0 with hr0 | hr0
    · simp [hr0, Nat.mod_eq_of_lt i.isLt]
    · rw [add_mod_eq_ite i.isLt (by omega), add_mod_eq_ite (by split_ifs <;> omega) hrm]
      split_ifs <;> omega

/-- Left cyclic shifting preserves Hamming weight. -/
@[simp, grind =] theorem hammingWeight_cyclicShiftVec {m : ℕ} (r : ℕ) (v : Fin m → ZMod 2) :
    hammingWeight (cyclicShiftVec r v) = hammingWeight v :=
  hammingWeight_comp_perm (cyclicShiftPerm r) v

/-- For `1 ≤ n`, applying `csrFeedback n` to the $\mathrm{CSR}_n$ successor of `S` recovers the
leading coordinate `S ⟨0, hn⟩`. -/
theorem csrFeedback_fsrNext {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    csrFeedback n (fsrNext (csrFeedback n) S) = S ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [csrFeedback_apply, Fin.sum_univ_castSucc]
  have hinit : (∑ i : Fin m, fsrNext (csrFeedback (m + 1)) S i.castSucc) =
      ∑ i : Fin m, S i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [Fin.val_castSucc, show (i : ℕ) + 1 < m + 1 by omega]; rfl
  have hlast : fsrNext (csrFeedback (m + 1)) S (Fin.last m) =
      (S 0 + ∑ i : Fin m, S i.succ) + 1 := by
    simp [csrFeedback_apply, Fin.sum_univ_succ]
  rw [hinit, hlast]
  have hcancel : ∀ a b : ZMod 2, b + ((a + b) + 1) + 1 = a := by decide
  exact hcancel (S 0) (∑ i : Fin m, S i.succ)

/-- For every `n : ℕ` (including `n = 0`), `csrFeedback n` is nonsingular. -/
theorem isNonsingular_csrFeedback_all (n : ℕ) : IsNonsingular (csrFeedback n) := by
  cases n with
  | zero =>
    rw [isNonsingular_iff_injective]
    intro S₁ S₂ _
    ext i
    exact Fin.elim0 i
  | succ m => exact isNonsingular_csrFeedback (Nat.succ_pos m)

/-- Advancing a state by one step in $\mathrm{CSR}_n$ rotates its $(n + 1)$-bit extended state
left by one position. -/
theorem extendedState_csr_fsrNext {n : ℕ} (S : Fin n → ZMod 2) :
    extendedState (csrFeedback n) (fsrNext (csrFeedback n) S) =
      cyclicShiftVec 1 (extendedState (csrFeedback n) S) := by
  cases n with
  | zero =>
    have hnext : fsrNext (csrFeedback 0) S = S := by ext i; exact Fin.elim0 i
    rw [hnext]
    ext j
    simp [Fin.eq_zero j]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [extendedState_last, csrFeedback_fsrNext hn S, cyclicShiftVec_apply]
      simp only [Fin.val_last, Nat.mod_self]
      exact (extendedState_castSucc (csrFeedback (m + 1)) S ⟨0, hn⟩).symm
    · rw [extendedState_castSucc, cyclicShiftVec_apply, Fin.val_castSucc, fsrNext_apply]
      have hlt_mod : ((i : ℕ) + 1) % (m + 2) < m + 2 := Nat.mod_lt _ (Nat.succ_pos (m + 1))
      by_cases hi : (i : ℕ) + 1 < m + 1
      · simp only [hi, ↓reduceDIte]
        have hmod : ((i : ℕ) + 1) % (m + 2) = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
        have hfin : (⟨((i : ℕ) + 1) % (m + 2), hlt_mod⟩ : Fin (m + 2)) =
            (⟨(i : ℕ) + 1, hi⟩ : Fin (m + 1)).castSucc := Fin.ext hmod
        rw [hfin, extendedState_castSucc]
      · simp only [hi, ↓reduceDIte]
        have heq : (i : ℕ) + 1 = m + 1 := by have := i.isLt; omega
        have hfin : (⟨((i : ℕ) + 1) % (m + 2), hlt_mod⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
          Fin.ext (by simp [heq])
        rw [hfin, extendedState_last]

/-- Iterating `fsrNext (csrFeedback n)` `k` times rotates `extendedState (csrFeedback n) S` left by
`k` positions. -/
theorem extendedState_csr_iterate_fsrNext {n : ℕ} (S : Fin n → ZMod 2) (k : ℕ) :
    extendedState (csrFeedback n) ((fsrNext (csrFeedback n))^[k] S) =
      cyclicShiftVec k (extendedState (csrFeedback n) S) := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, extendedState_csr_fsrNext S,
      cyclicShiftVec_cyclicShiftVec]

/-- Recovering `S` from `extendedState f S` via `Fin.init`. -/
@[simp, grind =] theorem init_extendedState {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : Fin n → ZMod 2) : Fin.init (extendedState f S) = S := by
  rw [extendedState_def, Fin.init_snoc]

/-- The map `extendedState f` is injective for every feedback function `f`. -/
theorem extendedState_injective {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Function.Injective (extendedState f) := fun S₁ S₂ h ↦ by
  simpa using congr_arg Fin.init h

/-- Every state in $\mathrm{CSR}_n$ has odd extended weight $\le n + 1$. -/
theorem odd_stateExtendedWeight_csr {n : ℕ} (S : Fin n → ZMod 2) :
    Odd (stateExtendedWeight (csrFeedback n) S) := by
  rw [stateExtendedWeight_eq, csrFeedback_apply, ← stateParity_def, zmod2_add_one_val]
  by_cases he : Even (hammingWeight S)
  · have hp0 : stateParity S = 0 := (even_hammingWeight_iff_stateParity_eq_zero S).mp he
    obtain ⟨k, hk⟩ := he
    refine ⟨k, ?_⟩
    have hv : (stateParity S).val = 0 := by rw [hp0]; rfl
    omega
  · have hodd : Odd (hammingWeight S) := Nat.not_even_iff_odd.mp he
    have hp1 : stateParity S = 1 := (odd_hammingWeight_iff_stateParity_eq_one S).mp hodd
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    have hv : (stateParity S).val = 1 := by rw [hp1]; rfl
    omega

/-- Every cycle in $\mathrm{CSR}_n$ has constant extended weight across all of its states. -/
theorem csr_hasConstExtendedWeight {n : ℕ} {C : Cycle (Fin n → ZMod 2)}
    (hC : C ∈ fsrCycles (csrFeedback n)) : HasConstExtendedWeight (csrFeedback n) C := by
  rw [hasConstExtendedWeight_def]
  intro S hS T hT
  obtain ⟨hSp, hOrb, _⟩ := eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS
  rw [← hOrb, Function.mem_periodicOrbit_iff hSp] at hT
  obtain ⟨k, rfl⟩ := hT
  rw [stateExtendedWeight_def, stateExtendedWeight_def, extendedState_csr_iterate_fsrNext S k,
    hammingWeight_cyclicShiftVec]

/-- For `C ∈ fsrCycles (csrFeedback n)` and `S ∈ C`, the extended representations of `C` are
precisely the cyclic shifts of `extendedState (csrFeedback n) S`. -/
theorem mem_csr_extendedReps_iff_exists_cyclicShift {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n))
    {S : Fin n → ZMod 2} (hS : S ∈ C) {e : Fin (n + 1) → ZMod 2} :
    e ∈ extendedReps (csrFeedback n) C ↔
      ∃ r : ℕ, cyclicShiftVec r (extendedState (csrFeedback n) S) = e := by
  rw [mem_extendedReps_iff]
  obtain ⟨hSp, hOrb, _⟩ := eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS
  refine ⟨fun ⟨T, hTC, hTe⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · rw [← hOrb, Function.mem_periodicOrbit_iff hSp] at hTC
    obtain ⟨r, rfl⟩ := hTC
    exact ⟨r, (extendedState_csr_iterate_fsrNext S r).symm.trans hTe⟩
  · refine ⟨(fsrNext (csrFeedback n))^[r] S, iterate_fsrNext_mem_of_mem_fsrCycles hC hS r, ?_⟩
    rw [extendedState_csr_iterate_fsrNext S r, hr]

/-- Every cycle `C` in $\mathrm{CSR}_n$ has `C.length` distinct extended representations. -/
theorem csr_card_extendedReps_eq_length {n : ℕ} {C : Cycle (Fin n → ZMod 2)}
    (hC : C ∈ fsrCycles (csrFeedback n)) :
    (extendedReps (csrFeedback n) C).card = C.length := by
  rw [extendedReps_def, Finset.card_image_of_injective _ (extendedState_injective (csrFeedback n)),
    card_cycle_toFinset_of_nodup (nodup_of_mem_fsrCycles hC)]

/-- Extended representation bound, odd extended weight $W_E(C) = 2k + 1$ ($0 \le k \le \lfloor n / 2
\rfloor$), and state Hamming weight bounds $W_E(C) - 1 \le \mathrm{wt}(S) \le W_E(C)$ for any cycle
`C` of $\mathrm{CSR}_n$. -/
theorem csr_lemma1 {n : ℕ} {C : Cycle (Fin n → ZMod 2)}
    (hC : C ∈ fsrCycles (csrFeedback n)) :
    (extendedReps (csrFeedback n) C).card ≤ C.length ∧
      (∃ k ≤ n / 2, cycleExtendedWeight (csrFeedback n) C = 2 * k + 1) ∧
      (∀ S ∈ C,
        cycleExtendedWeight (csrFeedback n) C - 1 ≤ hammingWeight S ∧
          hammingWeight S ≤ cycleExtendedWeight (csrFeedback n) C) := by
  have hconst := csr_hasConstExtendedWeight hC
  obtain ⟨S₀, _, hOrb⟩ := mem_fsrCycles_iff.mp hC
  have hS₀ : S₀ ∈ C := hOrb ▸ Function.self_mem_periodicOrbit
    ((isNonsingular_csrFeedback_all n).mem_periodicPts S₀)
  have hw_eq : cycleExtendedWeight (csrFeedback n) C = stateExtendedWeight (csrFeedback n) S₀ :=
    hconst.cycleExtendedWeight_eq hS₀
  obtain ⟨k, hk⟩ := odd_stateExtendedWeight_csr S₀
  have hle : stateExtendedWeight (csrFeedback n) S₀ ≤ n + 1 :=
    stateExtendedWeight_le (csrFeedback n) S₀
  refine ⟨card_extendedReps_le_length (csrFeedback n) C, ⟨k, by omega, by omega⟩,
    fun S hS ↦ ?_⟩
  have hSw : cycleExtendedWeight (csrFeedback n) C = hammingWeight S + (csrFeedback n S).val := by
    rw [hconst.cycleExtendedWeight_eq hS, stateExtendedWeight_eq]
  have hlt : (csrFeedback n S).val < 2 := ZMod.val_lt _
  omega

/-! ### 2. Cyclic Runs of Ones, Run-Cycles, Base-2 Valuation, and Preferred States -/

/-- All ones in an $m$-bit vector `v` form a single cyclic run: some cyclic shift of `v` equals
`canonicalWeightVec m (hammingWeight v)`. -/
def IsCyclicRunVec {m : ℕ} (v : Fin m → ZMod 2) : Prop :=
  ∃ r : ℕ, cyclicShiftVec r v = canonicalWeightVec m (hammingWeight v)

theorem isCyclicRunVec_def {m : ℕ} (v : Fin m → ZMod 2) :
    IsCyclicRunVec v ↔ ∃ r : ℕ, cyclicShiftVec r v = canonicalWeightVec m (hammingWeight v) :=
  Iff.rfl

/-- Bounded shift-index characterization of `IsCyclicRunVec` over `Fin m` (`0 < m`). -/
theorem isCyclicRunVec_iff_fin {m : ℕ} (hm : 0 < m) (v : Fin m → ZMod 2) :
    IsCyclicRunVec v ↔
      ∃ r : Fin m, cyclicShiftVec r.val v = canonicalWeightVec m (hammingWeight v) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r % m, Nat.mod_lt r hm⟩, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r.val, hr⟩⟩
  simpa [cyclicShiftVec_mod] using hr

/-- Computable decidability instance for `IsCyclicRunVec`. -/
instance instDecidablePredIsCyclicRunVec {m : ℕ} : DecidablePred (@IsCyclicRunVec m) := fun v ↦
  if hm : 0 < m then
    decidable_of_iff _ (isCyclicRunVec_iff_fin hm v).symm
  else
    isTrue ⟨0, by ext i; exact absurd i.pos hm⟩

/-- Cyclic shifts preserve `IsCyclicRunVec`. -/
@[simp, grind =] theorem isCyclicRunVec_cyclicShiftVec {m : ℕ} (s : ℕ) (v : Fin m → ZMod 2) :
    IsCyclicRunVec (cyclicShiftVec s v) ↔ IsCyclicRunVec v := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r + s, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r + (m - s % m), ?_⟩⟩
  · simpa [cyclicShiftVec_cyclicShiftVec] using hr
  · rw [← cyclicShiftVec_cyclicShiftVec r, cyclicShiftVec_sub_mod_cancel,
      hammingWeight_cyclicShiftVec, hr]

/-- Every canonical weight vector `(1^w 0^{m-w})` satisfies `IsCyclicRunVec`. -/
theorem isCyclicRunVec_canonicalWeightVec (m w : ℕ) :
    IsCyclicRunVec (canonicalWeightVec m w) := by
  refine ⟨0, ?_⟩
  rw [cyclicShiftVec_zero, hammingWeight_canonicalWeightVec]
  ext j; simp [lt_min_iff, j.isLt]

/-- A cycle `C` in $\mathrm{CSR}_n$ is a run-cycle if all ones in its extended representations form
a single cyclic run. -/
def IsRunCycle (n : ℕ) (C : Cycle (Fin n → ZMod 2)) : Prop :=
  ∀ v ∈ extendedReps (csrFeedback n) C, IsCyclicRunVec v

theorem isRunCycle_def (n : ℕ) (C : Cycle (Fin n → ZMod 2)) :
    IsRunCycle n C ↔ ∀ v ∈ extendedReps (csrFeedback n) C, IsCyclicRunVec v := Iff.rfl

/-- For `C ∈ fsrCycles (csrFeedback n)`, `C` is a run-cycle if and only if at least one extended
representation of `C` satisfies `IsCyclicRunVec`. -/
theorem isRunCycle_iff_exists {n : ℕ} {C : Cycle (Fin n → ZMod 2)}
    (hC : C ∈ fsrCycles (csrFeedback n)) :
    IsRunCycle n C ↔ ∃ v ∈ extendedReps (csrFeedback n) C, IsCyclicRunVec v := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hvrun⟩ w hw ↦ ?_⟩
  · obtain ⟨S, _, hOrb⟩ := mem_fsrCycles_iff.mp hC
    have hS : S ∈ C := hOrb ▸ Function.self_mem_periodicOrbit
      ((isNonsingular_csrFeedback_all n).mem_periodicPts S)
    have he : extendedState (csrFeedback n) S ∈ extendedReps (csrFeedback n) C :=
      mem_extendedReps_iff.mpr ⟨S, hS, rfl⟩
    exact ⟨_, he, h _ he⟩
  · obtain ⟨S, hS, rfl⟩ := mem_extendedReps_iff.mp hv
    obtain ⟨r, rfl⟩ := (mem_csr_extendedReps_iff_exists_cyclicShift hC hS).mp hw
    exact (isCyclicRunVec_cyclicShiftVec r _).mpr hvrun

/-- For `0 ≤ k ≤ n / 2`, the $(n + 1)$-bit extended state of `canonicalWeightVec n (2 * k + 1)`
under `csrFeedback n` equals `canonicalWeightVec (n + 1) (2 * k + 1)`. -/
theorem extendedState_csr_canonicalWeightVec_odd {n k : ℕ} (hk : k ≤ n / 2) :
    extendedState (csrFeedback n) (canonicalWeightVec n (2 * k + 1)) =
      canonicalWeightVec (n + 1) (2 * k + 1) := by
  let S₀ := canonicalWeightVec n (2 * k + 1)
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [extendedState_last, canonicalWeightVec_apply, Fin.val_last]
    by_cases hlt : n < 2 * k + 1
    · have heq : n = 2 * k := by omega
      have hw : hammingWeight S₀ = 2 * k := by
        rw [hammingWeight_canonicalWeightVec]; omega
      have hp0 : stateParity S₀ = 0 :=
        (even_hammingWeight_iff_stateParity_eq_zero S₀).mp ⟨k, by omega⟩
      rw [csrFeedback_apply, ← stateParity_def, hp0, zero_add, ite_eq_left hlt]
    · have hw : hammingWeight S₀ = 2 * k + 1 :=
        hammingWeight_canonicalWeightVec_of_le (by omega)
      have hp1 : stateParity S₀ = 1 :=
        (odd_hammingWeight_iff_stateParity_eq_one S₀).mp ⟨k, hw⟩
      rw [csrFeedback_apply, ← stateParity_def, hp1, zmod2_add_self 1]
      simp [hlt]
  · simp [Fin.val_castSucc]

/-- Existence and uniqueness of the $\mathrm{CSR}_n$ run-cycle of extended weight $2k + 1$ for each
`0 ≤ k ≤ n / 2`. -/
theorem existsUnique_csrRunCycle {n k : ℕ} (hk : k ≤ n / 2) :
    ∃! C, C ∈ fsrCycles (csrFeedback n) ∧
      IsRunCycle n C ∧ cycleExtendedWeight (csrFeedback n) C = 2 * k + 1 := by
  let S₀ := canonicalWeightVec n (2 * k + 1)
  let C₀ := Function.periodicOrbit (fsrNext (csrFeedback n)) S₀
  have hns := isNonsingular_csrFeedback_all n
  have hC₀ : C₀ ∈ fsrCycles (csrFeedback n) := hns.periodicOrbit_mem_fsrCycles S₀
  have hS₀ : S₀ ∈ C₀ := Function.self_mem_periodicOrbit (hns.mem_periodicPts S₀)
  have hext₀ : extendedState (csrFeedback n) S₀ = canonicalWeightVec (n + 1) (2 * k + 1) :=
    extendedState_csr_canonicalWeightVec_odd hk
  have hrun₀ : IsRunCycle n C₀ := (isRunCycle_iff_exists hC₀).mpr
    ⟨_, mem_extendedReps_iff.mpr ⟨S₀, hS₀, rfl⟩,
      hext₀ ▸ isCyclicRunVec_canonicalWeightVec (n + 1) (2 * k + 1)⟩
  have hw₀ : cycleExtendedWeight (csrFeedback n) C₀ = 2 * k + 1 := by
    rw [(csr_hasConstExtendedWeight hC₀).cycleExtendedWeight_eq hS₀, stateExtendedWeight_def,
      hext₀, hammingWeight_canonicalWeightVec_of_le (by omega)]
  refine ⟨C₀, ⟨hC₀, hrun₀, hw₀⟩, fun C ⟨hC, hrun, hw⟩ ↦ ?_⟩
  obtain ⟨S, _, hOrb⟩ := mem_fsrCycles_iff.mp hC
  have hSC : S ∈ C := hOrb ▸ Function.self_mem_periodicOrbit (hns.mem_periodicPts S)
  have he_mem : extendedState (csrFeedback n) S ∈ extendedReps (csrFeedback n) C :=
    mem_extendedReps_iff.mpr ⟨S, hSC, rfl⟩
  obtain ⟨r, hr⟩ := hrun _ he_mem
  have hwe : hammingWeight (extendedState (csrFeedback n) S) = 2 * k + 1 := by
    rw [← stateExtendedWeight_def, ← (csr_hasConstExtendedWeight hC).cycleExtendedWeight_eq hSC,
      hw]
  rw [hwe, ← hext₀, ← extendedState_csr_iterate_fsrNext S r] at hr
  have hSr : (fsrNext (csrFeedback n))^[r] S = S₀ := extendedState_injective (csrFeedback n) hr
  have hS₀C : S₀ ∈ C := hSr ▸ iterate_fsrNext_mem_of_mem_fsrCycles hC hSC r
  exact (eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS₀C).2.1.symm

/-- Predicate asserting that `u : Fin m → ZMod 2` begins with `t` consecutive `1`s (`t ≤ m`). -/
def HasLeadingOnes {m : ℕ} (t : ℕ) (u : Fin m → ZMod 2) : Prop :=
  t ≤ m ∧ ∀ j : Fin m, (j : ℕ) < t → u j = 1

theorem hasLeadingOnes_def {m : ℕ} (t : ℕ) (u : Fin m → ZMod 2) :
    HasLeadingOnes t u ↔ t ≤ m ∧ ∀ j : Fin m, (j : ℕ) < t → u j = 1 := Iff.rfl

/-- Computable decidability instance for `HasLeadingOnes`. -/
instance instDecidableHasLeadingOnes {m : ℕ} (t : ℕ) (u : Fin m → ZMod 2) :
    Decidable (HasLeadingOnes t u) := by
  unfold HasLeadingOnes; infer_instance

/-- Predicate asserting that some cyclic shift of `v : Fin m → ZMod 2` begins with `t` consecutive
`1`s. -/
def HasCyclicOnesRun {m : ℕ} (t : ℕ) (v : Fin m → ZMod 2) : Prop :=
  ∃ r : ℕ, HasLeadingOnes t (cyclicShiftVec r v)

theorem hasCyclicOnesRun_def {m : ℕ} (t : ℕ) (v : Fin m → ZMod 2) :
    HasCyclicOnesRun t v ↔ ∃ r : ℕ, HasLeadingOnes t (cyclicShiftVec r v) := Iff.rfl

/-- Bounded shift-index characterization of `HasCyclicOnesRun` over `Fin m` (`0 < m`). -/
theorem hasCyclicOnesRun_iff_fin {m : ℕ} (hm : 0 < m) (t : ℕ) (v : Fin m → ZMod 2) :
    HasCyclicOnesRun t v ↔ ∃ r : Fin m, HasLeadingOnes t (cyclicShiftVec r.val v) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨⟨r % m, Nat.mod_lt r hm⟩, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r.val, hr⟩⟩
  simpa [cyclicShiftVec_mod] using hr

/-- Computable decidability instance for `HasCyclicOnesRun`. -/
instance instDecidableHasCyclicOnesRun {m : ℕ} (t : ℕ) (v : Fin m → ZMod 2) :
    Decidable (HasCyclicOnesRun t v) :=
  if hm : 0 < m then
    decidable_of_iff _ (hasCyclicOnesRun_iff_fin hm t v).symm
  else
    decidable_of_iff (t = 0)
      ⟨fun ht0 ↦ ⟨0, by subst ht0; exact ⟨Nat.zero_le _, by simp⟩⟩,
        fun ⟨_, hle, _⟩ ↦ by omega⟩

private lemma hasCyclicOnesRun_zero {m : ℕ} (v : Fin m → ZMod 2) : HasCyclicOnesRun 0 v :=
  ⟨0, Nat.zero_le m, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

private lemma hasCyclicOnesRun_cyclicShiftVec {m : ℕ} (t s : ℕ) (v : Fin m → ZMod 2) :
    HasCyclicOnesRun t (cyclicShiftVec s v) ↔ HasCyclicOnesRun t v := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r + s, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r + (m - s % m), ?_⟩⟩
  · simpa [cyclicShiftVec_cyclicShiftVec] using hr
  · rw [HasLeadingOnes] at hr ⊢
    refine ⟨hr.1, fun j hj ↦ ?_⟩
    have heq : cyclicShiftVec (r + (m - s % m)) (cyclicShiftVec s v) = cyclicShiftVec r v := by
      rw [← cyclicShiftVec_cyclicShiftVec r, cyclicShiftVec_sub_mod_cancel]
    rw [heq]; exact hr.2 j hj

/-- Length of the longest cyclic run of consecutive `1`s in an $m$-bit binary vector `v`. -/
def maxCyclicOnesRun {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  ((Finset.range (m + 1)).filter fun t ↦ HasCyclicOnesRun t v).sup id

theorem maxCyclicOnesRun_def {m : ℕ} (v : Fin m → ZMod 2) :
    maxCyclicOnesRun v = ((Finset.range (m + 1)).filter fun t ↦ HasCyclicOnesRun t v).sup id := rfl

/-- The longest cyclic run of `1`s in an $m$-bit vector has length at most `m`. -/
theorem maxCyclicOnesRun_le {m : ℕ} (v : Fin m → ZMod 2) : maxCyclicOnesRun v ≤ m := by
  refine Finset.sup_le fun t ht ↦ ?_
  have hlt : t < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  dsimp only [id]; omega

/-- Every binary vector `v` contains a cyclic run of `1`s of length `maxCyclicOnesRun v`. -/
theorem hasCyclicOnesRun_maxCyclicOnesRun {m : ℕ} (v : Fin m → ZMod 2) :
    HasCyclicOnesRun (maxCyclicOnesRun v) v := by
  let S := (Finset.range (m + 1)).filter fun t ↦ HasCyclicOnesRun t v
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos m),
    hasCyclicOnesRun_zero v⟩⟩
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup S hne id
  rw [maxCyclicOnesRun]
  change HasCyclicOnesRun (S.sup id) v
  rw [heq]
  exact (Finset.mem_filter.mp ht).2

/-- Every cyclic run of `1`s in `v` has length at most `maxCyclicOnesRun v`. -/
theorem le_maxCyclicOnesRun_of_hasCyclicOnesRun {m t : ℕ} {v : Fin m → ZMod 2}
    (ht : HasCyclicOnesRun t v) : t ≤ maxCyclicOnesRun v := by
  have ⟨_, htm, _⟩ := ht
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htm), ht⟩)

/-- Left cyclic shifts preserve `maxCyclicOnesRun`. -/
@[simp, grind =] theorem maxCyclicOnesRun_cyclicShiftVec {m : ℕ} (s : ℕ) (v : Fin m → ZMod 2) :
    maxCyclicOnesRun (cyclicShiftVec s v) = maxCyclicOnesRun v := by
  rw [maxCyclicOnesRun, maxCyclicOnesRun]
  congr 1; ext t; simp only [Finset.mem_filter, hasCyclicOnesRun_cyclicShiftVec]

/-- Length of the longest cyclic run of ones in the extended representations of a $\mathrm{CSR}_n$
cycle `C`. -/
noncomputable def cycleMaxOnesRun (n : ℕ) (C : Cycle (Fin n → ZMod 2)) : ℕ :=
  (extendedReps (csrFeedback n) C).sup maxCyclicOnesRun

theorem cycleMaxOnesRun_def (n : ℕ) (C : Cycle (Fin n → ZMod 2)) :
    cycleMaxOnesRun n C = (extendedReps (csrFeedback n) C).sup maxCyclicOnesRun := rfl

/-- On any cycle `C ∈ fsrCycles (csrFeedback n)`, `cycleMaxOnesRun n C` agrees with
`maxCyclicOnesRun e` for every `e ∈ extendedReps (csrFeedback n) C`. -/
theorem cycleMaxOnesRun_eq_of_mem_extendedReps {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n))
    {e : Fin (n + 1) → ZMod 2} (he : e ∈ extendedReps (csrFeedback n) C) :
    cycleMaxOnesRun n C = maxCyclicOnesRun e := by
  refine le_antisymm (Finset.sup_le fun e' he' ↦ ?_) (Finset.le_sup (f := maxCyclicOnesRun) he)
  obtain ⟨S, hS, rfl⟩ := mem_extendedReps_iff.mp he
  obtain ⟨r, rfl⟩ := (mem_csr_extendedReps_iff_exists_cyclicShift hC hS).mp he'
  simp

private lemma card_filter_val_lt {m t : ℕ} (ht : t ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < t).card = t := by
  have hbij : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < t).card =
      (Finset.range t).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact ⟨⟨k, lt_of_lt_of_le hk ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- If `u` begins with `t` consecutive `1`s, then `t ≤ hammingWeight u`. -/
theorem le_hammingWeight_of_hasLeadingOnes {m t : ℕ} {u : Fin m → ZMod 2}
    (hu : HasLeadingOnes t u) : t ≤ hammingWeight u := by
  rw [hammingWeight_eq_card_support]
  have hsub : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < t) ⊆
      Finset.univ.filter fun j : Fin m ↦ u j = 1 := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2 j (Finset.mem_filter.mp hj).2⟩
  simpa [card_filter_val_lt hu.1] using Finset.card_le_card hsub

/-- If `u : Fin m → ZMod 2` begins with `hammingWeight u` consecutive `1`s, then
`u = canonicalWeightVec m (hammingWeight u)`. -/
theorem eq_canonicalWeightVec_of_hasLeadingOnes_hammingWeight {m : ℕ} {u : Fin m → ZMod 2}
    (hu : HasLeadingOnes (hammingWeight u) u) :
    u = canonicalWeightVec m (hammingWeight u) := by
  ext j
  rw [canonicalWeightVec_apply]
  split_ifs with hj
  · exact hu.2 j hj
  · refine (zmod2_eq_zero_iff_ne_one _).mpr fun hj1 ↦ ?_
    let A := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < hammingWeight u
    let B := Finset.univ.filter fun i : Fin m ↦ u i = 1
    have hsub : insert j A ⊆ B := by
      intro i hi; rw [Finset.mem_insert] at hi
      rcases hi with rfl | hiA
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2 i (Finset.mem_filter.mp hiA).2⟩
    have hjnot : j ∉ A := by simp [A, hj]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hjnot, card_filter_val_lt hu.1,
      ← hammingWeight_eq_card_support] at hle
    omega

/-- For any cyclic run vector `v`, `maxCyclicOnesRun v` equals `hammingWeight v`. -/
theorem maxCyclicOnesRun_eq_hammingWeight_of_isCyclicRunVec {m : ℕ}
    {v : Fin m → ZMod 2} (hrun : IsCyclicRunVec v) :
    maxCyclicOnesRun v = hammingWeight v := by
  obtain ⟨r, hr⟩ := hrun
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := hasCyclicOnesRun_maxCyclicOnesRun v
    simpa using le_hammingWeight_of_hasLeadingOnes hs
  · rw [← maxCyclicOnesRun_cyclicShiftVec r v, hr]
    refine le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨0, hammingWeight_le v, fun j hj ↦ ?_⟩
    rw [cyclicShiftVec_zero, canonicalWeightVec_apply, ite_eq_left hj]

/-- Big-endian base-$2$ integer valuation $|v| = \sum_{i=0}^{m-1} v_i 2^{m-1-i}$ of an $m$-bit
binary vector. -/
def base2Val {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  ∑ i : Fin m, (v i).val * 2 ^ (m - 1 - (i : ℕ))

theorem base2Val_def {m : ℕ} (v : Fin m → ZMod 2) :
    base2Val v = ∑ i : Fin m, (v i).val * 2 ^ (m - 1 - (i : ℕ)) := rfl

/-- Left inverse of `base2Val` extracting the $m$-bit binary expansion of `x`. -/
def ofBase2Val (m : ℕ) (x : ℕ) : Fin m → ZMod 2 :=
  fun i ↦ if x.testBit (m - 1 - (i : ℕ)) then 1 else 0

theorem ofBase2Val_def (m : ℕ) (x : ℕ) :
    ofBase2Val m x = fun i : Fin m ↦ if x.testBit (m - 1 - (i : ℕ)) then 1 else 0 := rfl

@[simp, grind =] theorem ofBase2Val_apply (m : ℕ) (x : ℕ) (i : Fin m) :
    ofBase2Val m x i = if x.testBit (m - 1 - (i : ℕ)) then 1 else 0 := rfl

/-- Appending bit `b` multiplies `base2Val` by `2` and adds `b.val`. -/
@[simp, grind =] theorem base2Val_snoc {m : ℕ} (v : Fin m → ZMod 2) (b : ZMod 2) :
    base2Val (Fin.snoc v b) = 2 * base2Val v + b.val := by
  rw [base2Val_def, Fin.sum_univ_castSucc]
  simp only [Nat.add_sub_cancel, Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last,
    Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [base2Val_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : m - (i : ℕ) = (m - 1 - (i : ℕ)) + 1 := by have := i.isLt; omega
  rw [hexp, pow_succ']; ac_rfl

/-- Every $m$-bit vector has `base2Val v < 2 ^ m`. -/
theorem base2Val_lt_two_pow {m : ℕ} (v : Fin m → ZMod 2) : base2Val v < 2 ^ m := by
  induction m with
  | zero => simp [base2Val]
  | succ m ih =>
    rw [← Fin.snoc_init_self v, base2Val_snoc, pow_succ']
    have hlt := ih (Fin.init v)
    have hb : (v (Fin.last m)).val < 2 := ZMod.val_lt _
    omega

private lemma testBit_base2Val {m : ℕ} (v : Fin m → ZMod 2) (i : Fin m) :
    (base2Val v).testBit (m - 1 - (i : ℕ)) = decide (v i = 1) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [← Fin.snoc_init_self v, base2Val_snoc]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
      rcases zmod2_eq_zero_or_one (v (Fin.last m)) with h0 | h1
      · have h0v : (0 : ZMod 2).val = 0 := rfl
        rw [h0, h0v, add_zero, Nat.mul_mod_right]; rfl
      · have h1v : (1 : ZMod 2).val = 1 := rfl
        have hmod : (2 * base2Val (Fin.init v) + 1) % 2 = 1 := by omega
        rw [h1, h1v, hmod]; rfl
    · have hexp : m + 1 - 1 - (j.castSucc : ℕ) = (m - 1 - (j : ℕ)) + 1 := by
        have := j.isLt; simp [Fin.val_castSucc]; omega
      rw [hexp, Nat.testBit_succ]
      have hdiv : (2 * base2Val (Fin.init v) + (v (Fin.last m)).val) / 2 =
          base2Val (Fin.init v) := by
        have hb : (v (Fin.last m)).val < 2 := ZMod.val_lt _
        omega
      rw [hdiv, ih (Fin.init v) j, Fin.snoc_castSucc, Fin.init]

/-- Extracting the $m$-bit binary expansion via `ofBase2Val m` left-inverts `base2Val`. -/
@[simp, grind =] theorem ofBase2Val_base2Val {m : ℕ} (v : Fin m → ZMod 2) :
    ofBase2Val m (base2Val v) = v := by
  ext i
  simp only [ofBase2Val, testBit_base2Val]
  rcases zmod2_eq_zero_or_one (v i) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

/-- The big-endian base-$2$ valuation `base2Val` is injective on `Fin m → ZMod 2`. -/
theorem base2Val_injective {m : ℕ} : Function.Injective (@base2Val m) := fun v w h ↦ by
  rw [← ofBase2Val_base2Val v, ← ofBase2Val_base2Val w, h]

/-- First-differing-bit strict monotonicity of `base2Val`: if `v` and `w` agree before index `k`
and `(v k).val < (w k).val`, then `base2Val v < base2Val w`. -/
theorem base2Val_lt_of_lt_at_first_diff {m : ℕ} {v w : Fin m → ZMod 2} (k : Fin m)
    (hpre : ∀ i : Fin m, (i : ℕ) < (k : ℕ) → v i = w i)
    (hk : (v k).val < (w k).val) : base2Val v < base2Val w := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, base2Val_snoc, base2Val_snoc]
    revert hpre hk
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · intro hpre hk
      have hinit : Fin.init v = Fin.init w := by
        ext i; exact hpre i.castSucc (by simp [Fin.val_castSucc])
      rw [hinit]; omega
    · intro hpre hk
      have hlt : base2Val (Fin.init v) < base2Val (Fin.init w) :=
        ih j (fun i hi ↦ hpre i.castSucc (by simpa [Fin.val_castSucc] using hi)) hk
      have hbv : (v (Fin.last m)).val < 2 := ZMod.val_lt _
      have hbw : (w (Fin.last m)).val < 2 := ZMod.val_lt _
      omega

/-- Canonical extended-representation pattern $[0^r 1^t 0 a_1 \cdots a_{n-r-t-2} 1 0]$ ($r \ge 0$)
on `Fin (n + 1) → ZMod 2`. -/
def IsCanonicalExtForm {n : ℕ} (t : ℕ) (e : Fin (n + 1) → ZMod 2) : Prop :=
  ∃ (r : ℕ) (_ : r + t + 3 ≤ n + 1),
    (∀ i : Fin (n + 1), (i : ℕ) < r → e i = 0) ∧
    (∀ i : Fin (n + 1), r ≤ (i : ℕ) → (i : ℕ) < r + t → e i = 1) ∧
    e ⟨r + t, by omega⟩ = 0 ∧
    e ⟨n - 1, by omega⟩ = 1 ∧
    e ⟨n, by omega⟩ = 0

theorem isCanonicalExtForm_def {n : ℕ} (t : ℕ) (e : Fin (n + 1) → ZMod 2) :
    IsCanonicalExtForm t e ↔
      ∃ (r : ℕ) (_ : r + t + 3 ≤ n + 1),
        (∀ i : Fin (n + 1), (i : ℕ) < r → e i = 0) ∧
        (∀ i : Fin (n + 1), r ≤ (i : ℕ) → (i : ℕ) < r + t → e i = 1) ∧
        e ⟨r + t, by omega⟩ = 0 ∧
        e ⟨n - 1, by omega⟩ = 1 ∧
        e ⟨n, by omega⟩ = 0 := Iff.rfl

/-- Bounded run-offset characterization of `IsCanonicalExtForm` over `Fin (n + 1)`. -/
theorem isCanonicalExtForm_iff_fin {n : ℕ} (t : ℕ) (e : Fin (n + 1) → ZMod 2) :
    IsCanonicalExtForm t e ↔
      ∃ (r : Fin (n + 1)) (_ : r.val + t + 3 ≤ n + 1),
        (∀ i : Fin (n + 1), (i : ℕ) < r.val → e i = 0) ∧
        (∀ i : Fin (n + 1), r.val ≤ (i : ℕ) → (i : ℕ) < r.val + t → e i = 1) ∧
        e ⟨r.val + t, by omega⟩ = 0 ∧
        e ⟨n - 1, by omega⟩ = 1 ∧
        e ⟨n, by omega⟩ = 0 := by
  refine ⟨fun ⟨r, hle, h0, h1, hrt, hn1, hn0⟩ ↦
    ⟨⟨r, by omega⟩, hle, h0, h1, hrt, hn1, hn0⟩,
    fun ⟨r, hle, h0, h1, hrt, hn1, hn0⟩ ↦ ⟨r.val, hle, h0, h1, hrt, hn1, hn0⟩⟩

/-- Computable decidability instance for `IsCanonicalExtForm`. -/
instance instDecidablePredIsCanonicalExtForm {n : ℕ} (t : ℕ) :
    DecidablePred (@IsCanonicalExtForm n t) := fun e ↦
  decidable_of_iff _ (isCanonicalExtForm_iff_fin t e).symm

/-- Every non-cyclic-run vector `v : Fin (n + 1) → ZMod 2` of Hamming weight at least `2` (in
particular, every non-cyclic-run vector of odd Hamming weight) has `1 ≤ maxCyclicOnesRun v`,
`maxCyclicOnesRun v + 3 ≤ n + 1`, and at least one cyclic shift in
`IsCanonicalExtForm (maxCyclicOnesRun v)`. -/
theorem exists_cyclicShift_isCanonicalExtForm_of_two_le_weight {n : ℕ}
    {v : Fin (n + 1) → ZMod 2} (hw2 : 2 ≤ hammingWeight v) (hnrun : ¬IsCyclicRunVec v) :
    1 ≤ maxCyclicOnesRun v ∧ maxCyclicOnesRun v + 3 ≤ n + 1 ∧
      ∃ s : ℕ, IsCanonicalExtForm (maxCyclicOnesRun v) (cyclicShiftVec s v) := by
  let t := maxCyclicOnesRun v
  have ht_pos : 1 ≤ t := by
    have hsupp : (Finset.univ.filter fun i : Fin (n + 1) ↦ v i = 1).Nonempty := by
      rw [← Finset.card_pos, ← hammingWeight_eq_card_support]; omega
    obtain ⟨i₀, hi₀⟩ := hsupp
    have hv1 : v i₀ = 1 := (Finset.mem_filter.mp hi₀).2
    refine le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨i₀.val, by omega, fun j hj ↦ ?_⟩
    have hj0 : (j : ℕ) = 0 := by omega
    simp only [cyclicShiftVec_apply]
    convert hv1 using 2; apply Fin.ext; simp [hj0, Nat.mod_eq_of_lt i₀.isLt]
  obtain ⟨r₀, htle, hu_ones⟩ := hasCyclicOnesRun_maxCyclicOnesRun v
  let u := cyclicShiftVec r₀ v
  have hu_eq : ∀ i, u i = cyclicShiftVec r₀ v i := fun _ ↦ rfl
  have hunrun : ¬IsCyclicRunVec u := by simpa [u] using hnrun
  have hwu : hammingWeight u = hammingWeight v := hammingWeight_cyclicShiftVec r₀ v
  have ht_lt_w : t < hammingWeight u := by
    have hle := le_hammingWeight_of_hasLeadingOnes ⟨htle, hu_ones⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso; refine hunrun ⟨0, ?_⟩
      rw [cyclicShiftVec_zero]
      exact eq_canonicalWeightVec_of_hasLeadingOnes_hammingWeight ⟨heq ▸ htle, heq ▸ hu_ones⟩
    · exact hlt
  have ht_lt : t < n + 1 := lt_of_lt_of_le ht_lt_w (hammingWeight_le u)
  have hut0 : u ⟨t, ht_lt⟩ = 0 := by
    refine (zmod2_eq_zero_iff_ne_one _).mpr fun hut1 ↦ ?_
    have hmore : HasLeadingOnes (t + 1) u := ⟨by omega, fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · exact hu_ones j hlt
      · convert hut1 using 2; exact Fin.ext heq⟩
    have hle : t + 1 ≤ t := by
      have := le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨r₀, hmore⟩; omega
    omega
  have hun0 : u ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    refine (zmod2_eq_zero_iff_ne_one _).mpr fun hun1 ↦ ?_
    have hmore : HasLeadingOnes (t + 1) (cyclicShiftVec n u) := ⟨by omega, fun j hj ↦ by
      rw [cyclicShiftVec_apply]
      rcases eq_or_ne (j : ℕ) 0 with hj0 | hj0
      · convert hun1 using 2; apply Fin.ext; simp [hj0, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      · have hmod : ((j : ℕ) + n) % (n + 1) = (j : ℕ) - 1 := by
          rw [show (j : ℕ) + n = ((j : ℕ) - 1) + (n + 1) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hjlt : (j : ℕ) - 1 < t := by omega
        have hidx : (⟨((j : ℕ) + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
            ⟨(j : ℕ) - 1, by omega⟩ := Fin.ext hmod
        rw [hidx, hu_eq]
        exact hu_ones ⟨(j : ℕ) - 1, by omega⟩ hjlt⟩
    have hle : t + 1 ≤ t := by
      have := le_maxCyclicOnesRun_of_hasCyclicOnesRun ⟨n + r₀, by
        simpa [u, cyclicShiftVec_cyclicShiftVec] using hmore⟩
      omega
    omega
  let midOnes := Finset.univ.filter fun j : Fin (n + 1) ↦
    t + 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ n - 1 ∧ u j = 1
  have hmid_ne : midOnes.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : (Finset.univ.filter fun j : Fin (n + 1) ↦ u j = 1) ⊆
        Finset.univ.filter fun j : Fin (n + 1) ↦ (j : ℕ) < t := by
      intro j hj
      have huj1 : u j = 1 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hne_t : (j : ℕ) ≠ t := fun heq ↦ by
        have : u j = 0 := (congr_arg u (Fin.ext heq)).trans hut0; simp [this] at huj1
      have hne_n : (j : ℕ) ≠ n := fun heq ↦ by
        have : u j = 0 := (congr_arg u (Fin.ext heq)).trans hun0; simp [this] at huj1
      have hj_lt := j.isLt
      have hjmid : j ∈ midOnes := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by omega, by omega, huj1⟩
      rw [hemp] at hjmid; exact Finset.notMem_empty j hjmid
    have hcard_le : hammingWeight u ≤ t := by
      rw [hammingWeight_eq_card_support]
      exact (Finset.card_le_card hsub).trans (le_of_eq (card_filter_val_lt htle))
    omega
  let jmax := midOnes.max' hmid_ne
  have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem midOnes hmid_ne)
  have hjmax_lo : t + 1 ≤ (jmax : ℕ) := hjmax_mem.2.1
  have hjmax_hi : (jmax : ℕ) ≤ n - 1 := hjmax_mem.2.2.1
  have hjmax_one : u jmax = 1 := hjmax_mem.2.2.2
  have hu_after : ∀ k : Fin (n + 1), (jmax : ℕ) < (k : ℕ) → u k = 0 := by
    intro k hk
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ k.isLt) with hkn | hklt
    · exact (congr_arg u (Fin.ext hkn)).trans hun0
    · refine (zmod2_eq_zero_iff_ne_one _).mpr fun hk1 ↦ ?_
      have hk_mem : k ∈ midOnes := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by omega, by omega, hk1⟩
      have hle : k ≤ jmax := Finset.le_max' midOnes k hk_mem
      exact not_lt_of_ge hle hk
  let r := n - 1 - (jmax : ℕ)
  have hrt3 : r + t + 3 ≤ n + 1 := by omega
  refine ⟨ht_pos, by omega, (jmax : ℕ) + 2 + r₀, r, hrt3, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← cyclicShiftVec_cyclicShiftVec]
    change u ⟨((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1), _⟩ = 0
    have hmod : ((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1) = (i : ℕ) + (jmax : ℕ) + 2 :=
      Nat.mod_eq_of_lt (by omega)
    exact hu_after ⟨((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      (by change (jmax : ℕ) < ((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1); omega)
  · intro i hri hirt
    rw [← cyclicShiftVec_cyclicShiftVec]
    change u ⟨((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1), _⟩ = 1
    have hmod : ((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1) = (i : ℕ) - r := by
      rw [show (i : ℕ) + ((jmax : ℕ) + 2) = ((i : ℕ) - r) + (n + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hu_ones ⟨((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      (by change ((i : ℕ) + ((jmax : ℕ) + 2)) % (n + 1) < t; omega)
  · rw [← cyclicShiftVec_cyclicShiftVec]
    change u ⟨(r + t + ((jmax : ℕ) + 2)) % (n + 1), _⟩ = 0
    have hmod : (r + t + ((jmax : ℕ) + 2)) % (n + 1) = t := by
      rw [show r + t + ((jmax : ℕ) + 2) = t + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ht_lt]
    exact (congr_arg u (Fin.ext hmod)).trans hut0
  · rw [← cyclicShiftVec_cyclicShiftVec]
    change u ⟨(n - 1 + ((jmax : ℕ) + 2)) % (n + 1), _⟩ = 1
    have hmod : (n - 1 + ((jmax : ℕ) + 2)) % (n + 1) = (jmax : ℕ) := by
      rw [show n - 1 + ((jmax : ℕ) + 2) = (jmax : ℕ) + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt jmax.isLt]
    exact (congr_arg u (Fin.ext hmod)).trans hjmax_one
  · rw [← cyclicShiftVec_cyclicShiftVec]
    change u ⟨(n + ((jmax : ℕ) + 2)) % (n + 1), _⟩ = 0
    have hmod : (n + ((jmax : ℕ) + 2)) % (n + 1) = (jmax : ℕ) + 1 := by
      rw [show n + ((jmax : ℕ) + 2) = ((jmax : ℕ) + 1) + (n + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    exact hu_after ⟨(n + ((jmax : ℕ) + 2)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      (by change (jmax : ℕ) < (n + ((jmax : ℕ) + 2)) % (n + 1); omega)

/-- Any non-cyclic-run binary vector of odd Hamming weight has Hamming weight at least `3`. -/
theorem three_le_hammingWeight_of_odd_of_not_isCyclicRunVec {m : ℕ} {v : Fin m → ZMod 2}
    (hodd : Odd (hammingWeight v)) (hnrun : ¬IsCyclicRunVec v) :
    3 ≤ hammingWeight v := by
  have hw_ne1 : hammingWeight v ≠ 1 := by
    intro hw1
    have hsupp : (Finset.univ.filter fun i : Fin m ↦ v i = 1).Nonempty := by
      rw [← Finset.card_pos, ← hammingWeight_eq_card_support, hw1]; omega
    obtain ⟨i₀, hi₀⟩ := hsupp
    have hv1 : v i₀ = 1 := (Finset.mem_filter.mp hi₀).2
    have hlead : HasLeadingOnes (hammingWeight (cyclicShiftVec i₀.val v))
        (cyclicShiftVec i₀.val v) := by
      rw [hammingWeight_cyclicShiftVec, hw1]
      refine ⟨by have := i₀.pos; omega, fun j hj ↦ ?_⟩
      have hj0 : (j : ℕ) = 0 := by omega
      rw [cyclicShiftVec_apply]
      convert hv1 using 2; apply Fin.ext; simp [hj0, Nat.mod_eq_of_lt i₀.isLt]
    exact hnrun ⟨i₀.val, by
      have heq := eq_canonicalWeightVec_of_hasLeadingOnes_hammingWeight hlead
      rwa [hammingWeight_cyclicShiftVec] at heq⟩
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Every non-cyclic-run vector `v : Fin (n + 1) → ZMod 2` of odd Hamming weight admits a cyclic
shift in `IsCanonicalExtForm (maxCyclicOnesRun v)`, with `1 ≤ maxCyclicOnesRun v` and
`maxCyclicOnesRun v + 3 ≤ n + 1`. -/
theorem exists_cyclicShift_isCanonicalExtForm {n : ℕ} {v : Fin (n + 1) → ZMod 2}
    (hodd : Odd (hammingWeight v)) (hnrun : ¬IsCyclicRunVec v) :
    1 ≤ maxCyclicOnesRun v ∧ maxCyclicOnesRun v + 3 ≤ n + 1 ∧
      ∃ s : ℕ, IsCanonicalExtForm (maxCyclicOnesRun v) (cyclicShiftVec s v) := by
  have hw3 := three_le_hammingWeight_of_odd_of_not_isCyclicRunVec hodd hnrun
  exact exists_cyclicShift_isCanonicalExtForm_of_two_le_weight (by omega) hnrun

/-- Candidate canonical extended representations obtained by cyclically shifting `v`. -/
def canonicalShiftCandidates {n : ℕ} (v : Fin (n + 1) → ZMod 2) :
    Finset (Fin (n + 1) → ZMod 2) :=
  ((Finset.univ : Finset (Fin (n + 1))).image fun s ↦ cyclicShiftVec s.val v).filter
    (IsCanonicalExtForm (maxCyclicOnesRun v))

theorem canonicalShiftCandidates_def {n : ℕ} (v : Fin (n + 1) → ZMod 2) :
    canonicalShiftCandidates v =
      ((Finset.univ : Finset (Fin (n + 1))).image fun s ↦ cyclicShiftVec s.val v).filter
        (IsCanonicalExtForm (maxCyclicOnesRun v)) := rfl

/-- Membership in `canonicalShiftCandidates v` characterizes cyclic shifts of `v` in
`IsCanonicalExtForm (maxCyclicOnesRun v)`. -/
theorem mem_canonicalShiftCandidates_iff {n : ℕ} {v e : Fin (n + 1) → ZMod 2} :
    e ∈ canonicalShiftCandidates v ↔
      (∃ s : ℕ, cyclicShiftVec s v = e) ∧ IsCanonicalExtForm (maxCyclicOnesRun v) e := by
  simp only [canonicalShiftCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨⟨s, hs⟩, hc⟩ ↦ ⟨⟨s.val, hs⟩, hc⟩, fun ⟨⟨s, hs⟩, hc⟩ ↦ ?_⟩
  refine ⟨⟨⟨s % (n + 1), Nat.mod_lt s (Nat.succ_pos n)⟩, ?_⟩, hc⟩
  simpa [cyclicShiftVec_mod] using hs

private lemma canonicalShiftCandidates_cyclicShiftVec {n : ℕ} (r : ℕ) (v : Fin (n + 1) → ZMod 2) :
    canonicalShiftCandidates (cyclicShiftVec r v) = canonicalShiftCandidates v := by
  ext e
  rw [mem_canonicalShiftCandidates_iff, mem_canonicalShiftCandidates_iff,
    maxCyclicOnesRun_cyclicShiftVec]
  refine and_congr_left fun _ ↦
    ⟨fun ⟨s, hs⟩ ↦ ⟨s + r, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨s + (n + 1 - r % (n + 1)), ?_⟩⟩
  · simpa [cyclicShiftVec_cyclicShiftVec] using hs
  · rw [← cyclicShiftVec_cyclicShiftVec s, cyclicShiftVec_sub_mod_cancel, hs]

/-- Unique cyclic shift $E^*(v)$ of `v : Fin (n + 1) → ZMod 2` maximizing `base2Val` among all
cyclic shifts of `v` in `IsCanonicalExtForm (maxCyclicOnesRun v)`. -/
def canonicalExtFromVec {n : ℕ} (v : Fin (n + 1) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  ofBase2Val (n + 1) ((canonicalShiftCandidates v).sup base2Val)

theorem canonicalExtFromVec_def {n : ℕ} (v : Fin (n + 1) → ZMod 2) :
    canonicalExtFromVec v = ofBase2Val (n + 1) ((canonicalShiftCandidates v).sup base2Val) := rfl

@[simp, grind =] theorem canonicalExtFromVec_cyclicShiftVec {n : ℕ} (r : ℕ)
    (v : Fin (n + 1) → ZMod 2) :
    canonicalExtFromVec (cyclicShiftVec r v) = canonicalExtFromVec v := by
  rw [canonicalExtFromVec_def, canonicalExtFromVec_def, canonicalShiftCandidates_cyclicShiftVec]

/-- Characterization of `canonicalExtFromVec v` when `2 ≤ hammingWeight v` and `¬IsCyclicRunVec v`:
it is a cyclic shift of `v` satisfying `IsCanonicalExtForm (maxCyclicOnesRun v)` that strictly
maximizes `base2Val` among all such cyclic shifts. -/
theorem canonicalExtFromVec_spec {n : ℕ} {v : Fin (n + 1) → ZMod 2}
    (hw2 : 2 ≤ hammingWeight v) (hnrun : ¬IsCyclicRunVec v) :
    (∃ s : ℕ, cyclicShiftVec s v = canonicalExtFromVec v) ∧
      IsCanonicalExtForm (maxCyclicOnesRun v) (canonicalExtFromVec v) ∧
      ∀ e : Fin (n + 1) → ZMod 2,
        (∃ s : ℕ, cyclicShiftVec s v = e) →
        IsCanonicalExtForm (maxCyclicOnesRun v) e →
        base2Val e ≤ base2Val (canonicalExtFromVec v) := by
  obtain ⟨_, _, s₀, hs₀⟩ := exists_cyclicShift_isCanonicalExtForm_of_two_le_weight hw2 hnrun
  have hne : (canonicalShiftCandidates v).Nonempty :=
    ⟨cyclicShiftVec s₀ v, mem_canonicalShiftCandidates_iff.mpr ⟨⟨s₀, rfl⟩, hs₀⟩⟩
  obtain ⟨eStar, heStar_mem, heStar_sup⟩ :=
    Finset.exists_mem_eq_sup (canonicalShiftCandidates v) hne base2Val
  have heq : canonicalExtFromVec v = eStar := by
    rw [canonicalExtFromVec, heStar_sup, ofBase2Val_base2Val]
  rw [heq]
  obtain ⟨hshift, hcan⟩ := mem_canonicalShiftCandidates_iff.mp heStar_mem
  refine ⟨hshift, hcan, fun e he_shift he_can ↦ ?_⟩
  rw [← heStar_sup]
  exact Finset.le_sup (f := base2Val) (mem_canonicalShiftCandidates_iff.mpr ⟨he_shift, he_can⟩)

/-- Computable extraction of the preferred state $P(C)$ from any $(n + 1)$-bit extended
representation `v` of a $\mathrm{CSR}_n$ cycle `C`. -/
def preferredStateFromExtVec {n : ℕ} (v : Fin (n + 1) → ZMod 2) : Fin n → ZMod 2 :=
  if IsCyclicRunVec v then
    canonicalWeightVec n (hammingWeight v)
  else
    Fin.init (canonicalExtFromVec v)

theorem preferredStateFromExtVec_def {n : ℕ} (v : Fin (n + 1) → ZMod 2) :
    preferredStateFromExtVec v =
      if IsCyclicRunVec v then canonicalWeightVec n (hammingWeight v)
      else Fin.init (canonicalExtFromVec v) := rfl

/-- Cyclic shifts leave `preferredStateFromExtVec` invariant. -/
@[simp, grind =] theorem preferredStateFromExtVec_cyclicShiftVec {n : ℕ} (r : ℕ)
    (v : Fin (n + 1) → ZMod 2) :
    preferredStateFromExtVec (cyclicShiftVec r v) = preferredStateFromExtVec v := by
  simp [preferredStateFromExtVec]

/-- Preferred state $P(C)$ of a cycle `C` in $\mathrm{CSR}_n$. -/
noncomputable def preferredState (n : ℕ) (C : Cycle (Fin n → ZMod 2)) : Fin n → ZMod 2 :=
  if h : C.toFinset.Nonempty then
    preferredStateFromExtVec (extendedState (csrFeedback n) h.choose)
  else
    0

theorem preferredState_def (n : ℕ) (C : Cycle (Fin n → ZMod 2)) :
    preferredState n C =
      if h : C.toFinset.Nonempty then
        preferredStateFromExtVec (extendedState (csrFeedback n) h.choose)
      else 0 := rfl

/-- For every cycle `C ∈ fsrCycles (csrFeedback n)` and every state `S ∈ C`, `preferredState n C`
equals `preferredStateFromExtVec (extendedState (csrFeedback n) S)`. -/
theorem preferredState_eq_preferredStateFromExtVec {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n))
    {S : Fin n → ZMod 2} (hS : S ∈ C) :
    preferredState n C = preferredStateFromExtVec (extendedState (csrFeedback n) S) := by
  have hne : C.toFinset.Nonempty := ⟨S, mem_cycle_toFinset_iff.mpr hS⟩
  let S₀ := hne.choose
  have hchoose : S₀ ∈ C := mem_cycle_toFinset_iff.mp hne.choose_spec
  obtain ⟨hSp, hOrb, _⟩ := eq_periodicOrbit_of_mem_fsrCycles_of_mem hC hS
  have hmem : S₀ ∈ Function.periodicOrbit (fsrNext (csrFeedback n)) S :=
    hOrb.symm ▸ hchoose
  obtain ⟨r, hSr⟩ := (Function.mem_periodicOrbit_iff hSp).mp hmem
  rw [preferredState_def, dite_eq_left hne]
  change preferredStateFromExtVec (extendedState (csrFeedback n) S₀) = _
  rw [← hSr, extendedState_csr_iterate_fsrNext S r, preferredStateFromExtVec_cyclicShiftVec]

/-- For a run-cycle `C ∈ fsrCycles (csrFeedback n)`,
`preferredState n C = canonicalWeightVec n (cycleExtendedWeight (csrFeedback n) C)`. -/
theorem preferredState_of_isRunCycle {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n))
    (hrun : IsRunCycle n C) :
    preferredState n C = canonicalWeightVec n (cycleExtendedWeight (csrFeedback n) C) := by
  obtain ⟨S, _, hOrb⟩ := mem_fsrCycles_iff.mp hC
  have hS : S ∈ C := hOrb ▸ Function.self_mem_periodicOrbit
    ((isNonsingular_csrFeedback_all n).mem_periodicPts S)
  have he_mem : extendedState (csrFeedback n) S ∈ extendedReps (csrFeedback n) C :=
    mem_extendedReps_iff.mpr ⟨S, hS, rfl⟩
  have he_run : IsCyclicRunVec (extendedState (csrFeedback n) S) := hrun _ he_mem
  rw [preferredState_eq_preferredStateFromExtVec hC hS, preferredStateFromExtVec_def,
    ite_eq_left he_run, ← stateExtendedWeight_def,
    (csr_hasConstExtendedWeight hC).cycleExtendedWeight_eq hS]

/-- For a non-run-cycle `C ∈ fsrCycles (csrFeedback n)`, `preferredState n C ∈ C`, its extended
state $E^*(C)$ satisfies `IsCanonicalExtForm (cycleMaxOnesRun n C)` (in particular,
`csrFeedback n (preferredState n C) = 0`, so `preferredState n C` has odd Hamming weight
`cycleExtendedWeight (csrFeedback n) C` and last coordinate `1`), and $E^*(C)$ maximizes `base2Val`
over all canonical extended representations of `C`. -/
theorem extendedState_preferredState_of_not_isRunCycle {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n))
    (hnrun : ¬IsRunCycle n C) :
    preferredState n C ∈ C ∧
      IsCanonicalExtForm (cycleMaxOnesRun n C)
        (extendedState (csrFeedback n) (preferredState n C)) ∧
      (∀ e ∈ extendedReps (csrFeedback n) C,
        IsCanonicalExtForm (cycleMaxOnesRun n C) e →
        base2Val e ≤ base2Val (extendedState (csrFeedback n) (preferredState n C))) := by
  obtain ⟨S, _, hOrb⟩ := mem_fsrCycles_iff.mp hC
  have hS : S ∈ C := hOrb ▸ Function.self_mem_periodicOrbit
    ((isNonsingular_csrFeedback_all n).mem_periodicPts S)
  let v := extendedState (csrFeedback n) S
  have hv_mem : v ∈ extendedReps (csrFeedback n) C := mem_extendedReps_iff.mpr ⟨S, hS, rfl⟩
  have hvnrun : ¬IsCyclicRunVec v := fun hvrun ↦
    hnrun ((isRunCycle_iff_exists hC).mpr ⟨v, hv_mem, hvrun⟩)
  have hvodd : Odd (hammingWeight v) := odd_stateExtendedWeight_csr S
  have hw3 : 3 ≤ hammingWeight v :=
    three_le_hammingWeight_of_odd_of_not_isCyclicRunVec hvodd hvnrun
  obtain ⟨⟨s, hs⟩, hcan, hmax⟩ := canonicalExtFromVec_spec (by omega) hvnrun
  have hPref : preferredState n C = Fin.init (canonicalExtFromVec v) := by
    rw [preferredState_eq_preferredStateFromExtVec hC hS, preferredStateFromExtVec_def,
      ite_eq_right hvnrun]
  let T := (fsrNext (csrFeedback n))^[s] S
  have hTC : T ∈ C := iterate_fsrNext_mem_of_mem_fsrCycles hC hS s
  have hextT : extendedState (csrFeedback n) T = canonicalExtFromVec v := by
    rw [extendedState_csr_iterate_fsrNext S s, hs]
  have hPT : preferredState n C = T := by
    rw [hPref, ← hextT, init_extendedState]
  have ht_eq : cycleMaxOnesRun n C = maxCyclicOnesRun v :=
    cycleMaxOnesRun_eq_of_mem_extendedReps hC hv_mem
  rw [hPT, hextT, ht_eq]
  refine ⟨hTC, hcan, fun e he_mem he_can ↦ hmax e ?_ he_can⟩
  exact (mem_csr_extendedReps_iff_exists_cyclicShift hC hS).mp he_mem

/-- For every cycle `C ∈ fsrCycles (csrFeedback n)`, `preferredState n C ∈ C`. -/
theorem preferredState_mem {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n)) :
    preferredState n C ∈ C := by
  by_cases hrun : IsRunCycle n C
  · obtain ⟨_, ⟨k, hk, hwk⟩, _⟩ := csr_lemma1 hC
    obtain ⟨C₀, _, huniq⟩ := existsUnique_csrRunCycle hk
    have hCC₀ : C = C₀ := huniq C ⟨hC, hrun, hwk⟩
    rw [preferredState_of_isRunCycle hC hrun, hwk, hCC₀]
    have hns := isNonsingular_csrFeedback_all n
    let S₀ := canonicalWeightVec n (2 * k + 1)
    have hOrb₀ : Function.periodicOrbit (fsrNext (csrFeedback n)) S₀ = C₀ := by
      refine huniq _ ⟨hns.periodicOrbit_mem_fsrCycles S₀, ?_, ?_⟩
      · rw [isRunCycle_iff_exists (hns.periodicOrbit_mem_fsrCycles S₀)]
        refine ⟨_, mem_extendedReps_iff.mpr
          ⟨S₀, Function.self_mem_periodicOrbit (hns.mem_periodicPts S₀), rfl⟩, ?_⟩
        rw [extendedState_csr_canonicalWeightVec_odd hk]
        exact isCyclicRunVec_canonicalWeightVec (n + 1) (2 * k + 1)
      · rw [(csr_hasConstExtendedWeight
          (hns.periodicOrbit_mem_fsrCycles S₀)).cycleExtendedWeight_eq
            (Function.self_mem_periodicOrbit (hns.mem_periodicPts S₀)),
          stateExtendedWeight_def, extendedState_csr_canonicalWeightVec_odd hk,
          hammingWeight_canonicalWeightVec_of_le (by omega)]
    rw [← hOrb₀]
    exact Function.self_mem_periodicOrbit (hns.mem_periodicPts S₀)
  · exact (extendedState_preferredState_of_not_isRunCycle hC hrun).1

end Papers.arxiv_2011_09939
