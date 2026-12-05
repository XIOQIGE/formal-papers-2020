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

public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2011_09939.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sets
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cycle Structure of Pure and Complementary Summing Registers

This module formalizes the complete cycle-length distribution and Golomb cycle-count formulas for
$n$-stage pure summing registers ($\mathrm{PSR}_n$) and complementary summing registers
($\mathrm{CSR}_n$) over $\mathbb{F}_2^n$ (`Fin n → ZMod 2`), proved under standard Lean axioms:

1. **$(n + 1)$-periodicity and block-repetition characterization**:
   `psr_iterate_succ_eq_self`, `csr_iterate_succ_eq_self`, `length_dvd_succ_of_mem_psrCycles`,
   `length_dvd_succ_of_mem_csrCycles`, `psr_cycleCount_eq_zero_of_not_dvd`,
   `csr_cycleCount_eq_zero_of_not_dvd`, `psrPeriodicEquiv`, `csrPeriodicEquiv`,
   `odd_div_iff_two_pow_padicValNat_dvd`, and exact fixed-point counts for `(fsrNext f)^[d]`.
2. **Exact cycle-length counts for $\mathrm{PSR}_n$**:
   `psr_cycleCount_of_even_or_odd_div`, `psr_cycleCount_of_even_or_odd_div_int`,
   `psr_cycleCount_of_even`, `psr_cycleCount_of_odd_of_even_div`, and
   `psr_cycleCount_of_odd_of_even_div_int` via Möbius inversion on divisors of $n + 1$.
3. **Exact cycle-length counts for $\mathrm{CSR}_n$**:
   `csr_cycleCount_of_even`, `csr_cycleCount_of_even_int`, `csr_cycleCount_of_odd_two_pow_mul`,
   `csr_cycleCount_of_odd_two_pow_mul_int`, `csr_cycleCount_of_odd_of_odd_div`,
   `csr_cycleCount_of_odd_of_odd_div_int`, and `csr_cycleCount_of_odd_of_even_div`.
4. **Golomb's total cycle count formulas and intended-domain benchmarks**:
   `card_psrCycles_eq_sum_divisors`, `card_csrCycles_eq_sum_divisors`, `card_psrCycles_eq_golomb`,
   `card_csrCycles_eq_golomb`, `card_psrCycles_pred_eq_golomb`, `card_csrCycles_pred_eq_golomb`,
   and concrete cycle-structure evaluations on $\mathrm{PSR}_6$, $\mathrm{PSR}_7$, and
   $\mathrm{CSR}_7$.

## Main declarations

- `Papers.arxiv_2011_09939.psr_iterate_succ_eq_self`,
  `Papers.arxiv_2011_09939.csr_iterate_succ_eq_self`
- `Papers.arxiv_2011_09939.psr_cycleCount_eq_zero_of_not_dvd`,
  `Papers.arxiv_2011_09939.csr_cycleCount_eq_zero_of_not_dvd`
- `Papers.arxiv_2011_09939.psrPeriodicEquiv`,
  `Papers.arxiv_2011_09939.csrPeriodicEquiv`
- `Papers.arxiv_2011_09939.psr_cycleCount_of_even_or_odd_div`,
  `Papers.arxiv_2011_09939.psr_cycleCount_of_odd_of_even_div`
- `Papers.arxiv_2011_09939.csr_cycleCount_of_even`,
  `Papers.arxiv_2011_09939.csr_cycleCount_of_odd_two_pow_mul`,
  `Papers.arxiv_2011_09939.csr_cycleCount_of_odd_of_odd_div`,
  `Papers.arxiv_2011_09939.csr_cycleCount_of_odd_of_even_div`
- `Papers.arxiv_2011_09939.errata_lemma02_part2_literal_length_d_counterexample`
- `Papers.arxiv_2011_09939.card_psrCycles_pred_eq_golomb`,
  `Papers.arxiv_2011_09939.card_csrCycles_pred_eq_golomb`

## Source correspondence

- `20180512els.tex` (`arXiv:2011.09939v1`), Section 2 ("Cycle
  structure of PSR and CSR", lines 133–205): Golomb's total cycle counts $S(n - 1)$ and
  $S^*(n - 1)$, block-repetition characterization Equation (1), Lemma 1 ($\mathrm{PSR}_n$ cycle
  counts $M(d)$), and Lemma 2 ($\mathrm{CSR}_n$ cycle counts $M^*(d)$).

## Formalization Notes

- In `arXiv:2011.09939v1`, Lemma 2(2) (lines 177–178) writes "for odd $n$, let $n + 1 = 2^k m$,
  where $m$ is odd and $d \mid m$ holds, the number of cycles with length $d$ is
  $M^*(2^k d) = \frac{1}{2^{k+1} d} \sum_{d' \mid d} \mu(d') 2^{2^k d / d'}$." As indicated by the
  notation $M^*(2^k d)$ and proved in lines 191–203, this expression counts cycles of length
  $2^k d$ rather than literal length $d$ (for odd $n$ we have $k \ge 1$, so $(n + 1) / d$ is even
  whenever $d \mid m$, and `csr_cycleCount_of_odd_of_even_div` shows that the number of cycles of
  literal length $d$ is $0$). This phrasing discrepancy is witnessed on $n = 1$, $k = 1$, $m = 1$,
  $d = 1$ by `errata_lemma02_part2_literal_length_d_counterexample`, while the intended count for
  length $2^k d$ is formalized in `csr_cycleCount_of_odd_two_pow_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09939

/-! ### 1. $(n + 1)$-Periodicity and Block-Repetition Characterization -/

private lemma zmod2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
private lemma zmod2_char_cancel : ∀ x y : ZMod 2, y + (x + y) = x := by decide
private lemma zmod2_char_cancel_add_one : ∀ x y : ZMod 2, y + (x + y + 1) + 1 = x := by decide

/-- Evaluating `psrFeedback n` (`1 ≤ n`) after one shift step `fsrNext (psrFeedback n)` recovers
the leading coordinate `S ⟨0, hn⟩`. -/
theorem psrFeedback_fsrNext {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    psrFeedback n (fsrNext (psrFeedback n) S) = S ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [psrFeedback_apply, Fin.sum_univ_castSucc]
  have hinit : (∑ i : Fin m, fsrNext (psrFeedback (m + 1)) S i.castSucc) =
      ∑ i : Fin m, S i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_castSucc]; rfl
  have hlast : fsrNext (psrFeedback (m + 1)) S (Fin.last m) = S 0 + ∑ i : Fin m, S i.succ := by
    simp [psrFeedback_apply, Fin.sum_univ_succ]
  rw [hinit, hlast, zmod2_char_cancel]
  rfl

private lemma csrFeedback_fsrNext_aux {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ZMod 2) :
    csrFeedback n (fsrNext (csrFeedback n) S) = S ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [csrFeedback_apply, Fin.sum_univ_castSucc]
  have hinit : (∑ i : Fin m, fsrNext (csrFeedback (m + 1)) S i.castSucc) =
      ∑ i : Fin m, S i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_castSucc]; rfl
  have hlast : fsrNext (csrFeedback (m + 1)) S (Fin.last m) =
      S 0 + (∑ i : Fin m, S i.succ) + 1 := by
    simp [csrFeedback_apply, Fin.sum_univ_succ, add_assoc]
  rw [hinit, hlast, zmod2_char_cancel_add_one]
  rfl

private lemma iterate_succ_eq_self_of_apply_fsrNext {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : ∀ T : Fin n → ZMod 2, f (fsrNext f T) = T ⟨0, hn⟩)
    (S : Fin n → ZMod 2) :
    (fsrNext f)^[n + 1] S = S := by
  ext j
  have hidx : (⟨0, j.pos⟩ : Fin n) = ⟨0, hn⟩ := rfl
  rw [iterate_fsrNext_apply, hidx, show n + 1 + j.val = (j.val + 1) + n by omega,
    ← apply_iterate_fsrNext hn f S (j.val + 1), Function.iterate_succ_apply',
    hf ((fsrNext f)^[j.val] S)]
  simpa using (iterate_fsrNext_apply f S 0 j).symm

/-- Every state of the $n$-stage pure summing register has period dividing $n + 1$:
`(fsrNext (psrFeedback n))^[n + 1] S = S`. -/
theorem psr_iterate_succ_eq_self {n : ℕ} (S : Fin n → ZMod 2) :
    (fsrNext (psrFeedback n))^[n + 1] S = S := by
  rcases eq_or_ne n 0 with rfl | hn0
  · ext i; exact Fin.elim0 i
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    exact iterate_succ_eq_self_of_apply_fsrNext hn (psrFeedback_fsrNext hn) S

/-- Every state of the $n$-stage complementary summing register has period dividing $n + 1$:
`(fsrNext (csrFeedback n))^[n + 1] S = S`. -/
theorem csr_iterate_succ_eq_self {n : ℕ} (S : Fin n → ZMod 2) :
    (fsrNext (csrFeedback n))^[n + 1] S = S := by
  rcases eq_or_ne n 0 with rfl | hn0
  · ext i; exact Fin.elim0 i
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    exact iterate_succ_eq_self_of_apply_fsrNext hn (csrFeedback_fsrNext_aux hn) S

/-- Every cycle of the $n$-stage pure summing register has length dividing $n + 1$. -/
theorem length_dvd_succ_of_mem_psrCycles {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (psrFeedback n)) :
    C.length ∣ n + 1 := by
  obtain ⟨S, _, rfl⟩ := mem_fsrCycles_iff.mp hC
  rw [Function.periodicOrbit_length]
  exact Function.IsPeriodicPt.minimalPeriod_dvd (psr_iterate_succ_eq_self S)

/-- Every cycle of the $n$-stage complementary summing register has length dividing $n + 1$. -/
theorem length_dvd_succ_of_mem_csrCycles {n : ℕ}
    {C : Cycle (Fin n → ZMod 2)} (hC : C ∈ fsrCycles (csrFeedback n)) :
    C.length ∣ n + 1 := by
  obtain ⟨S, _, rfl⟩ := mem_fsrCycles_iff.mp hC
  rw [Function.periodicOrbit_length]
  exact Function.IsPeriodicPt.minimalPeriod_dvd (csr_iterate_succ_eq_self S)

/-- If $d \nmid (n + 1)$, $\mathrm{PSR}_n$ has no cycles of length $d$. -/
theorem psr_cycleCount_eq_zero_of_not_dvd {n d : ℕ} (hd : ¬(d ∣ n + 1)) :
    cycleCount (psrFeedback n) d = 0 := by
  rw [cycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ hC hlen ↦ hd (hlen ▸ length_dvd_succ_of_mem_psrCycles hC)

/-- If $d \nmid (n + 1)$, $\mathrm{CSR}_n$ has no cycles of length $d$. -/
theorem csr_cycleCount_eq_zero_of_not_dvd {n d : ℕ} (hd : ¬(d ∣ n + 1)) :
    cycleCount (csrFeedback n) d = 0 := by
  rw [cycleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ hC hlen ↦ hd (hlen ▸ length_dvd_succ_of_mem_csrCycles hC)

private def blockRepeatVec {d : ℕ} (hd : 0 < d) (m : ℕ) (u : Fin d → ZMod 2) : Fin m → ZMod 2 :=
  fun j ↦ u ⟨j.val % d, Nat.mod_lt j.val hd⟩

private lemma hammingWeight_blockRepeatVec {d m : ℕ} (hd : 0 < d) (hdm : d ∣ m)
    (u : Fin d → ZMod 2) :
    hammingWeight (blockRepeatVec hd m u) = (m / d) * hammingWeight u := by
  let q := m / d
  have hqd : q * d = m := Nat.div_mul_cancel hdm
  let e : Fin q × Fin d ≃ Fin m :=
    { toFun := fun p ↦ ⟨p.1.val * d + p.2.val, by
        have h1 := p.1.isLt; have h2 := p.2.isLt
        calc p.1.val * d + p.2.val < p.1.val * d + d := by omega
          _ = (p.1.val + 1) * d := by ring
          _ ≤ q * d := Nat.mul_le_mul_right d h1
          _ = m := hqd⟩
      invFun := fun j ↦
        (⟨j.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (j.isLt.trans_eq hqd.symm)⟩,
         ⟨j.val % d, Nat.mod_lt j.val hd⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have hb := b.isLt
        have hdiv : (a.val * d + b.val) / d = a.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hb, zero_add]
        have hmod : (a.val * d + b.val) % d = b.val := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
        exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
      right_inv := fun j ↦ Fin.ext (by
        change (j.val / d) * d + j.val % d = j.val
        rw [mul_comm, Nat.div_add_mod]) }
  rw [hammingWeight_def, ← Equiv.sum_comp e]
  have hval : ∀ p : Fin q × Fin d, (blockRepeatVec hd m u (e p)).val = (u p.2).val := by
    intro ⟨a, b⟩
    have hmod : (a.val * d + b.val) % d = b.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    change (u ⟨(a.val * d + b.val) % d, _⟩).val = (u b).val
    congr 2; exact Fin.ext hmod
  simp_rw [hval]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hammingWeight_def]

private def cyclicShiftVec {d : ℕ} (hd : 0 < d) (u : Fin d → ZMod 2) : Fin d → ZMod 2 :=
  fun k ↦ u ⟨(k.val + 1) % d, Nat.mod_lt _ hd⟩

private lemma hammingWeight_cyclicShiftVec {d : ℕ} (hd : 0 < d) (u : Fin d → ZMod 2) :
    hammingWeight (cyclicShiftVec hd u) = hammingWeight u := by
  let P : Equiv.Perm (Fin d) :=
    { toFun := fun k ↦ ⟨(k.val + 1) % d, Nat.mod_lt _ hd⟩
      invFun := fun k ↦ ⟨(k.val + (d - 1)) % d, Nat.mod_lt _ hd⟩
      left_inv := fun k ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.val + 1 + (d - 1) = k.val + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun k ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.val + (d - 1) + 1 = k.val + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]) }
  exact hammingWeight_comp_perm P u

private lemma iterate_cyclicShiftVec_self {d : ℕ} (hd : 0 < d) (u : Fin d → ZMod 2) :
    (cyclicShiftVec hd)^[d] u = u := by
  have happ : ∀ (m : ℕ) (v : Fin d → ZMod 2) (k : Fin d),
      ((cyclicShiftVec hd)^[m] v) k = v ⟨(k.val + m) % d, Nat.mod_lt _ hd⟩ := by
    intro m; induction m with
    | zero =>
      intro v k; simp only [Function.iterate_zero, id_eq, add_zero]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt k.isLt).symm
    | succ m ih =>
      intro v k; rw [Function.iterate_succ_apply, ih]
      change v ⟨(((k.val + m) % d) + 1) % d, _⟩ = _
      congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, add_assoc]
  ext k
  rw [happ d u k]
  congr 1; apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma sum_blockRepeatState_add_last {n d : ℕ} (hd : 0 < d) (hdn : d ∣ n + 1)
    (u : Fin d → ZMod 2) :
    (∑ i : Fin n, blockRepeatVec hd n u i) + u ⟨n % d, Nat.mod_lt n hd⟩ =
      ((((n + 1) / d) * hammingWeight u : ℕ) : ZMod 2) := by
  rw [← hammingWeight_blockRepeatVec hd hdn u, natCast_hammingWeight, Fin.sum_univ_castSucc]
  rfl

private lemma psrFeedback_blockRepeatVec_of_even {n d : ℕ} (hd : 0 < d) (hdn : d ∣ n + 1)
    {u : Fin d → ZMod 2} (hu : Even (((n + 1) / d) * hammingWeight u)) :
    psrFeedback n (blockRepeatVec hd n u) = u ⟨n % d, Nat.mod_lt n hd⟩ := by
  have hcast : ((((n + 1) / d) * hammingWeight u : ℕ) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp hu)
  have hsum := sum_blockRepeatState_add_last hd hdn u
  rw [hcast] at hsum
  rw [psrFeedback_apply]
  calc
    (∑ i : Fin n, blockRepeatVec hd n u i)
      = ((∑ i : Fin n, blockRepeatVec hd n u i) + u ⟨n % d, Nat.mod_lt n hd⟩) +
          u ⟨n % d, Nat.mod_lt n hd⟩ := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = u ⟨n % d, Nat.mod_lt n hd⟩ := by rw [hsum, zero_add]

private lemma csrFeedback_blockRepeatVec_of_odd {n d : ℕ} (hd : 0 < d) (hdn : d ∣ n + 1)
    {u : Fin d → ZMod 2} (hu : Odd (((n + 1) / d) * hammingWeight u)) :
    csrFeedback n (blockRepeatVec hd n u) = u ⟨n % d, Nat.mod_lt n hd⟩ := by
  obtain ⟨r, hr⟩ := hu
  have hcast : ((((n + 1) / d) * hammingWeight u : ℕ) : ZMod 2) = 1 := by
    rw [hr]; push_cast; ring_nf; rfl
  have hsum := sum_blockRepeatState_add_last hd hdn u
  rw [hcast] at hsum
  rw [csrFeedback_apply]
  calc
    (∑ i : Fin n, blockRepeatVec hd n u i) + 1
      = (((∑ i : Fin n, blockRepeatVec hd n u i) + u ⟨n % d, Nat.mod_lt n hd⟩) + 1) +
          u ⟨n % d, Nat.mod_lt n hd⟩ := by
        calc
          (∑ i : Fin n, blockRepeatVec hd n u i) + 1
            = (∑ i : Fin n, blockRepeatVec hd n u i) + 1 +
                (u ⟨n % d, Nat.mod_lt n hd⟩ + u ⟨n % d, Nat.mod_lt n hd⟩) := by
              rw [zmod2_add_self, add_zero]
          _ = _ := by ac_rfl
    _ = u ⟨n % d, Nat.mod_lt n hd⟩ := by rw [hsum, zmod2_add_self 1, zero_add]

private lemma iterate_blockRepeatVec_self {n d : ℕ} (hd : 0 < d)
    {f : (Fin n → ZMod 2) → ZMod 2} {P : ℕ → Prop}
    (hfb : ∀ v : Fin d → ZMod 2, P (hammingWeight v) →
      f (blockRepeatVec hd n v) = v ⟨n % d, Nat.mod_lt n hd⟩)
    {u : Fin d → ZMod 2} (hu : P (hammingWeight u)) :
    (fsrNext f)^[d] (blockRepeatVec hd n u) = blockRepeatVec hd n u := by
  have hstep : ∀ v : Fin d → ZMod 2, P (hammingWeight v) →
      fsrNext f (blockRepeatVec hd n v) = blockRepeatVec hd n (cyclicShiftVec hd v) := by
    intro v hv; ext i
    by_cases hi : i.val + 1 < n
    · simp only [fsrNext_apply, hi, ↓reduceDIte, blockRepeatVec, cyclicShiftVec]
      congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
    · have hlast : i.val + 1 = n := by have := i.isLt; omega
      simp only [fsrNext_apply, hi, ↓reduceDIte, hfb v hv, blockRepeatVec, cyclicShiftVec]
      congr 1; apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, hlast]
  have hit : ∀ (m : ℕ) (v : Fin d → ZMod 2), P (hammingWeight v) →
      (fsrNext f)^[m] (blockRepeatVec hd n v) =
        blockRepeatVec hd n ((cyclicShiftVec hd)^[m] v) := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro v hv
      have hv' : P (hammingWeight (cyclicShiftVec hd v)) := by
        rwa [hammingWeight_cyclicShiftVec]
      rw [Function.iterate_succ_apply, hstep v hv, ih _ hv', Function.iterate_succ_apply]
  rw [hit d u hu, iterate_cyclicShiftVec_self hd]

private lemma extendedState_eq_blockRepeatVec_of_iterate_eq {n d : ℕ} (hn : 1 ≤ n)
    (hd : 0 < d) (hd_le : d ≤ n + 1) {f : (Fin n → ZMod 2) → ZMod 2}
    {S : Fin n → ZMod 2} (hS : (fsrNext f)^[d] S = S) :
    extendedState f S =
      blockRepeatVec hd (n + 1)
        (fun k : Fin d ↦ extendedState f S ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd_le⟩) := by
  have hmul : ∀ q : ℕ, (fsrNext f)^[q * d] S = S := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hS]
  ext j
  have h0 := extendedState_iterate_fsrNext_apply hn f S 0 j
  simp only [Function.iterate_zero, id_eq, zero_add] at h0
  let r : Fin (n + 1) := ⟨j.val % d, Nat.lt_of_lt_of_le (Nat.mod_lt j.val hd) hd_le⟩
  have hr := extendedState_iterate_fsrNext_apply hn f S 0 r
  simp only [Function.iterate_zero, id_eq, zero_add, r] at hr
  have hdiv : j.val = j.val % d + (j.val / d) * d := by
    calc
      j.val = d * (j.val / d) + j.val % d := (Nat.div_add_mod j.val d).symm
      _ = j.val % d + (j.val / d) * d := by ring
  calc
    extendedState f S j = ((fsrNext f)^[j.val] S) ⟨0, hn⟩ := h0
    _ = ((fsrNext f)^[j.val % d + (j.val / d) * d] S) ⟨0, hn⟩ := by rw [← hdiv]
    _ = ((fsrNext f)^[j.val % d] S) ⟨0, hn⟩ := by
      rw [Function.iterate_add_apply, hmul (j.val / d)]
    _ = extendedState f S r := hr.symm

private lemma extendedState_blockRepeatVec_prefix {n d : ℕ} (hd : 0 < d) (hd_le : d ≤ n + 1)
    {f : (Fin n → ZMod 2) → ZMod 2} {u : Fin d → ZMod 2}
    (hfb : f (blockRepeatVec hd n u) = u ⟨n % d, Nat.mod_lt n hd⟩) (k : Fin d) :
    extendedState f (blockRepeatVec hd n u) ⟨k.val, Nat.lt_of_lt_of_le k.isLt hd_le⟩ = u k := by
  by_cases hk : k.val < n
  · have hcast : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hd_le⟩ : Fin (n + 1)) =
        (⟨k.val, hk⟩ : Fin n).castSucc := rfl
    rw [hcast, extendedState_castSucc]
    change u ⟨k.val % d, _⟩ = u k
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
  · have hkn : k.val = n := by have := k.isLt; omega
    have hlast : (⟨k.val, Nat.lt_of_lt_of_le k.isLt hd_le⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext hkn
    rw [hlast, extendedState_last, hfb]
    congr 1; apply Fin.ext; dsimp only; rw [← hkn, Nat.mod_eq_of_lt k.isLt]

/-- Block-repetition equivalence for $\mathrm{PSR}_n$ (`1 ≤ n`, `d ∣ n + 1`): states fixed by
`(fsrNext (psrFeedback n))^[d]` correspond bijectively to length-`d` blocks `u : Fin d → ZMod 2`
such that `((n + 1) / d) * hammingWeight u` is even. -/
def psrPeriodicEquiv {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1) :
    {S : Fin n → ZMod 2 // (fsrNext (psrFeedback n))^[d] S = S} ≃
      {u : Fin d → ZMod 2 // Even (((n + 1) / d) * hammingWeight u)} where
  toFun S :=
    ⟨fun k ↦ extendedState (psrFeedback n) S.1
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_dvd (Nat.succ_pos n) hd)⟩, by
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
      have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd
      have hext := extendedState_eq_blockRepeatVec_of_iterate_eq hn hd_pos hd_le S.2
      rw [← hammingWeight_blockRepeatVec hd_pos hd, ← hext,
        even_hammingWeight_iff_stateParity_eq_zero, stateParity_def, Fin.sum_univ_castSucc]
      simp [psrFeedback_apply, zmod2_add_self]⟩
  invFun u :=
    ⟨fun i ↦ u.1 ⟨i.val % d, Nat.mod_lt i.val (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n))⟩, by
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
      exact iterate_blockRepeatVec_self hd_pos
        (P := fun w ↦ Even (((n + 1) / d) * w))
        (fun _ hv ↦ psrFeedback_blockRepeatVec_of_even hd_pos hd hv) u.2⟩
  left_inv S := by
    apply Subtype.ext; ext i
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
    have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd
    simpa [blockRepeatVec] using (congr_fun
      (extendedState_eq_blockRepeatVec_of_iterate_eq hn hd_pos hd_le S.2) i.castSucc).symm
  right_inv u := by
    apply Subtype.ext; ext k
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
    have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd
    exact extendedState_blockRepeatVec_prefix hd_pos hd_le
      (psrFeedback_blockRepeatVec_of_even hd_pos hd u.2) k

@[simp, grind =] theorem psrPeriodicEquiv_apply_coe {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (S : {S : Fin n → ZMod 2 // (fsrNext (psrFeedback n))^[d] S = S}) (k : Fin d) :
    (psrPeriodicEquiv hn hd S).1 k =
      extendedState (psrFeedback n) S.1
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_dvd (Nat.succ_pos n) hd)⟩ :=
  rfl

@[simp, grind =] theorem psrPeriodicEquiv_symm_apply_coe {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (u : {u : Fin d → ZMod 2 // Even (((n + 1) / d) * hammingWeight u)}) (i : Fin n) :
    ((psrPeriodicEquiv hn hd).symm u).1 i =
      u.1 ⟨i.val % d, Nat.mod_lt i.val (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n))⟩ :=
  rfl

/-- Block-repetition equivalence for $\mathrm{CSR}_n$ (`1 ≤ n`, `d ∣ n + 1`): states fixed by
`(fsrNext (csrFeedback n))^[d]` correspond bijectively to length-`d` blocks `u : Fin d → ZMod 2`
such that `((n + 1) / d) * hammingWeight u` is odd. -/
def csrPeriodicEquiv {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1) :
    {S : Fin n → ZMod 2 // (fsrNext (csrFeedback n))^[d] S = S} ≃
      {u : Fin d → ZMod 2 // Odd (((n + 1) / d) * hammingWeight u)} where
  toFun S :=
    ⟨fun k ↦ extendedState (csrFeedback n) S.1
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_dvd (Nat.succ_pos n) hd)⟩, by
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
      have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd
      have hext := extendedState_eq_blockRepeatVec_of_iterate_eq hn hd_pos hd_le S.2
      rw [← hammingWeight_blockRepeatVec hd_pos hd, ← hext,
        odd_hammingWeight_iff_stateParity_eq_one, stateParity_def, Fin.sum_univ_castSucc]
      simp [csrFeedback_apply, ← add_assoc, zmod2_add_self]⟩
  invFun u :=
    ⟨fun i ↦ u.1 ⟨i.val % d, Nat.mod_lt i.val (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n))⟩, by
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
      exact iterate_blockRepeatVec_self hd_pos
        (P := fun w ↦ Odd (((n + 1) / d) * w))
        (fun _ hv ↦ csrFeedback_blockRepeatVec_of_odd hd_pos hd hv) u.2⟩
  left_inv S := by
    apply Subtype.ext; ext i
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
    have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd
    simpa [blockRepeatVec] using (congr_fun
      (extendedState_eq_blockRepeatVec_of_iterate_eq hn hd_pos hd_le S.2) i.castSucc).symm
  right_inv u := by
    apply Subtype.ext; ext k
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
    have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd
    exact extendedState_blockRepeatVec_prefix hd_pos hd_le
      (csrFeedback_blockRepeatVec_of_odd hd_pos hd u.2) k

@[simp, grind =] theorem csrPeriodicEquiv_apply_coe {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (S : {S : Fin n → ZMod 2 // (fsrNext (csrFeedback n))^[d] S = S}) (k : Fin d) :
    (csrPeriodicEquiv hn hd S).1 k =
      extendedState (csrFeedback n) S.1
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_dvd (Nat.succ_pos n) hd)⟩ :=
  rfl

@[simp, grind =] theorem csrPeriodicEquiv_symm_apply_coe {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (u : {u : Fin d → ZMod 2 // Odd (((n + 1) / d) * hammingWeight u)}) (i : Fin n) :
    ((csrPeriodicEquiv hn hd).symm u).1 i =
      u.1 ⟨i.val % d, Nat.mod_lt i.val (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n))⟩ :=
  rfl

private lemma card_filter_even_and_odd_hammingWeight {d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ.filter fun u : Fin d → ZMod 2 ↦ Even (hammingWeight u)).card = 2 ^ (d - 1) ∧
      (Finset.univ.filter fun u : Fin d → ZMod 2 ↦ Odd (hammingWeight u)).card = 2 ^ (d - 1) := by
  let E := Finset.univ.filter fun u : Fin d → ZMod 2 ↦ Even (hammingWeight u)
  let O := Finset.univ.filter fun u : Fin d → ZMod 2 ↦ Odd (hammingWeight u)
  have hbij : E.card = O.card := by
    refine Finset.card_bij (fun u _ ↦ conjugateState u) ?_ ?_ ?_
    · intro u hu
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and,
        even_hammingWeight_iff_stateParity_eq_zero, odd_hammingWeight_iff_stateParity_eq_one]
        at hu ⊢
      rw [stateParity_conjugateState hd u, hu, zero_add]
    · intro u₁ _ u₂ _ h
      simpa using congr_arg conjugateState h
    · intro v hv
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and,
        odd_hammingWeight_iff_stateParity_eq_one] at hv
      refine ⟨conjugateState v, ?_, conjugateState_conjugateState v⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and,
        even_hammingWeight_iff_stateParity_eq_zero, stateParity_conjugateState hd v, hv,
        zmod2_add_self]
  have hdisj : Disjoint E O :=
    Finset.disjoint_filter.mpr fun _ _ he ho ↦ (Nat.not_odd_iff_even.mpr he) ho
  have hunion : E ∪ O = Finset.univ := by
    ext u
    simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ← Nat.not_even_iff_odd]
    exact iff_of_true (em _) trivial
  have hsum : E.card + O.card = 2 * 2 ^ (d - 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_stateSpace d]
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hE : 2 * E.card = 2 * 2 ^ (d - 1) := by rw [two_mul, ← hsum, hbij]
  have hEc : E.card = 2 ^ (d - 1) := Nat.eq_of_mul_eq_mul_left (by omega) hE
  exact ⟨hEc, hbij.symm.trans hEc⟩

/-- When `Even n` and `d ∣ n + 1`, the quotient `(n + 1) / d` is odd. -/
theorem odd_div_of_even_of_dvd_succ {n d : ℕ} (heven : Even n) (hd : d ∣ n + 1) :
    Odd ((n + 1) / d) := by
  have hodd : Odd (n + 1) := heven.add_one
  rw [← Nat.div_mul_cancel hd, Nat.odd_mul] at hodd
  exact hodd.1

/-- For any divisor `d ∣ n + 1`, `(n + 1) / d` is odd if and only if
`2 ^ padicValNat 2 (n + 1) ∣ d`. -/
theorem odd_div_iff_two_pow_padicValNat_dvd {n d : ℕ} (hd : d ∣ n + 1) :
    Odd ((n + 1) / d) ↔ 2 ^ padicValNat 2 (n + 1) ∣ d := by
  let N := n + 1
  have hN : N ≠ 0 := Nat.succ_ne_zero n
  let k := padicValNat 2 N
  let m := N.divMaxPow 2
  have hdecomp : m * 2 ^ k = N := Nat.divMaxPow_mul_pow_padicValNat 2 N
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_divMaxPow (by decide) hN
  have hdq : ((n + 1) / d) * d = N := Nat.div_mul_cancel hd
  refine ⟨fun hq ↦ ?_, fun hpow ↦ ?_⟩
  · have hcop : Nat.Coprime (2 ^ k) ((n + 1) / d) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])).pow_left k
    have hdvd : 2 ^ k ∣ ((n + 1) / d) * d := hdq.symm ▸ ⟨m, by rw [mul_comm]; exact hdecomp.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  · obtain ⟨d₀, rfl⟩ := hpow
    have hcancel : ((n + 1) / (2 ^ k * d₀) * d₀) * 2 ^ k = m * 2 ^ k := by
      calc
        ((n + 1) / (2 ^ k * d₀) * d₀) * 2 ^ k = (n + 1) / (2 ^ k * d₀) * (2 ^ k * d₀) := by ring
        _ = N := hdq
        _ = m * 2 ^ k := hdecomp.symm
    have hm_eq : (n + 1) / (2 ^ k * d₀) * d₀ = m :=
      Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) hcancel
    rw [← hm_eq, Nat.odd_mul] at hm_odd
    exact hm_odd.1

/-- Fixed-point count for $\mathrm{PSR}_n$ (`1 ≤ n`, `d ∣ n + 1`) when `Even n` or
`Odd ((n + 1) / d)`: exactly $2^{d - 1}$ states satisfy `(fsrNext (psrFeedback n))^[d] S = S`. -/
theorem card_isPeriodicPt_psrFeedback_of_even_or_odd_div {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (hpar : Even n ∨ Odd ((n + 1) / d)) :
    (Finset.univ.filter fun S : Fin n → ZMod 2 ↦ (fsrNext (psrFeedback n))^[d] S = S).card =
      2 ^ (d - 1) := by
  have hq : Odd ((n + 1) / d) := hpar.elim (fun he ↦ odd_div_of_even_of_dvd_succ he hd) id
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
  rw [← Fintype.card_subtype, Fintype.card_congr (psrPeriodicEquiv hn hd), Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun u : Fin d → ZMod 2 ↦
      Even (((n + 1) / d) * hammingWeight u)) =
      Finset.univ.filter fun u : Fin d → ZMod 2 ↦ Even (hammingWeight u) := by
    ext u; simp [Nat.even_mul, Nat.not_even_iff_odd.mpr hq]
  rw [hfilt, (card_filter_even_and_odd_hammingWeight hd1).1]

/-- Fixed-point count for $\mathrm{PSR}_n$ when `Odd n`, `d ∣ n + 1`, and `Even ((n + 1) / d)`:
all $2^d$ block-repetition states satisfy `(fsrNext (psrFeedback n))^[d] S = S`. -/
theorem card_isPeriodicPt_psrFeedback_of_odd_of_even_div {n d : ℕ} (hn : Odd n) (hd : d ∣ n + 1)
    (hdiv : Even ((n + 1) / d)) :
    (Finset.univ.filter fun S : Fin n → ZMod 2 ↦ (fsrNext (psrFeedback n))^[d] S = S).card =
      2 ^ d := by
  have hn1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  rw [← Fintype.card_subtype, Fintype.card_congr (psrPeriodicEquiv hn1 hd), Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun u : Fin d → ZMod 2 ↦
      Even (((n + 1) / d) * hammingWeight u)) = Finset.univ := by
    ext u; simp [hdiv.mul_right]
  rw [hfilt, Finset.card_univ, card_stateSpace d]

/-- Fixed-point count for $\mathrm{CSR}_n$ (`1 ≤ n`, `d ∣ n + 1`) when `Odd ((n + 1) / d)`:
exactly $2^{d - 1}$ states satisfy `(fsrNext (csrFeedback n))^[d] S = S`. -/
theorem card_isPeriodicPt_csrFeedback_of_odd_div {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (hdiv : Odd ((n + 1) / d)) :
    (Finset.univ.filter fun S : Fin n → ZMod 2 ↦ (fsrNext (csrFeedback n))^[d] S = S).card =
      2 ^ (d - 1) := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
  rw [← Fintype.card_subtype, Fintype.card_congr (csrPeriodicEquiv hn hd), Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun u : Fin d → ZMod 2 ↦
      Odd (((n + 1) / d) * hammingWeight u)) =
      Finset.univ.filter fun u : Fin d → ZMod 2 ↦ Odd (hammingWeight u) := by
    ext u; simp [Nat.odd_mul, hdiv]
  rw [hfilt, (card_filter_even_and_odd_hammingWeight hd1).2]

/-- Fixed-point count for $\mathrm{CSR}_n$ (`1 ≤ n`, `Even n`, `d ∣ n + 1`): exactly $2^{d - 1}$
states satisfy `(fsrNext (csrFeedback n))^[d] S = S`. -/
theorem card_isPeriodicPt_csrFeedback_of_even {n d : ℕ} (hn : 1 ≤ n) (heven : Even n)
    (hd : d ∣ n + 1) :
    (Finset.univ.filter fun S : Fin n → ZMod 2 ↦ (fsrNext (csrFeedback n))^[d] S = S).card =
      2 ^ (d - 1) :=
  card_isPeriodicPt_csrFeedback_of_odd_div hn hd (odd_div_of_even_of_dvd_succ heven hd)

/-- Fixed-point count for $\mathrm{CSR}_n$ (`1 ≤ n`, `d ∣ n + 1`) when `Even ((n + 1) / d)`:
no state satisfies `(fsrNext (csrFeedback n))^[d] S = S`. -/
theorem card_isPeriodicPt_csrFeedback_of_even_div {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (hdiv : Even ((n + 1) / d)) :
    (Finset.univ.filter fun S : Fin n → ZMod 2 ↦
      (fsrNext (csrFeedback n))^[d] S = S).card = 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (csrPeriodicEquiv hn hd), Fintype.card_subtype,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun u _ ↦ Nat.not_odd_iff_even.mpr (hdiv.mul_right (hammingWeight u))

/-! ### 2. Exact Cycle-Length Counts for $\mathrm{PSR}_n$ -/

private lemma mul_cycleCount_eq_sum_moebius_fixed {n d : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (hd : d ∣ n + 1) :
    (d : ℤ) * (cycleCount f d : ℤ) =
      ∑ d' ∈ d.divisors,
        (ArithmeticFunction.moebius d' : ℤ) *
          ((Finset.univ.filter fun S : Fin n → ZMod 2 ↦
            (fsrNext f)^[d / d'] S = S).card : ℤ) := by
  let F : ℕ → ℤ := fun i ↦ (i : ℤ) * (cycleCount f i : ℤ)
  let G : ℕ → ℤ := fun t ↦
    ((Finset.univ.filter fun S : Fin n → ZMod 2 ↦ (fsrNext f)^[t] S = S).card : ℤ)
  have hsum : ∀ t > 0, t ∈ ({t : ℕ | t ∣ n + 1} : Set ℕ) →
      (∑ i ∈ t.divisors, F i) = G t := by
    intro t ht _
    simp only [F, G, ← Nat.cast_mul, ← Nat.cast_sum,
      sum_divisors_mul_cycleCount_eq_card_isPeriodicPt f ht]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    ({t : ℕ | t ∣ n + 1} : Set ℕ) (fun _ _ hab hb ↦ hab.trans hb)).mp hsum
    d (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)) hd
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal (fun x y ↦ ArithmeticFunction.moebius x * G y)] at hinv
  exact hinv.symm

private lemma div_succ_div_eq_mul {n d d' : ℕ} (hd : d ∣ n + 1) (hd' : d' ∣ d) :
    (n + 1) / (d / d') = ((n + 1) / d) * d' := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
  have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos hd' hd_pos
  have ht_pos : 0 < d / d' := Nat.div_pos (Nat.le_of_dvd hd_pos hd') hd'_pos
  have hmul : (((n + 1) / d) * d') * (d / d') = n + 1 := by
    rw [mul_assoc, Nat.mul_div_cancel' hd', Nat.div_mul_cancel hd]
  calc
    (n + 1) / (d / d') = (((n + 1) / d) * d') * (d / d') / (d / d') := by rw [hmul]
    _ = ((n + 1) / d) * d' := Nat.mul_div_cancel _ ht_pos

private lemma cycleCount_one_of_zero (f : (Fin 0 → ZMod 2) → ZMod 2) :
    cycleCount f 1 = 1 := by
  have h := mul_cycleCount_eq_card_minimalPeriod f le_rfl
  rw [one_mul] at h
  rw [h]
  have hfilt : (Finset.univ.filter fun S : Fin 0 → ZMod 2 ↦
      Function.minimalPeriod (fsrNext f) S = 1) = Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hper : Function.IsPeriodicPt (fsrNext f) 1 S := by ext i; exact Fin.elim0 i
    exact Nat.eq_one_of_dvd_one (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper)
  rw [hfilt, Finset.card_univ, card_stateSpace]
  rfl

/-- Cleared-denominator integer cycle-count formula for $\mathrm{PSR}_n$ (`d ∣ n + 1`) when
`Even n`, or when `Odd n` and `Odd ((n + 1) / d)`. -/
theorem psr_cycleCount_of_even_or_odd_div_int {n d : ℕ} (hd : d ∣ n + 1)
    (hpar : Even n ∨ (Odd n ∧ Odd ((n + 1) / d))) :
    2 * (d : ℤ) * (cycleCount (psrFeedback n) d : ℤ) =
      (∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d')) +
        ∑ d' ∈ d.divisors.filter Even,
          (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
    subst hd1
    have hev1 : ((1 : ℕ).divisors).filter Even = ∅ := by decide
    rw [cycleCount_one_of_zero, hev1, Nat.divisors_one, Finset.sum_singleton, Finset.sum_empty,
      ArithmeticFunction.moebius_apply_one]
    norm_num
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hq : Odd ((n + 1) / d) :=
      hpar.elim (fun he ↦ odd_div_of_even_of_dvd_succ he hd) And.right
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
    rw [mul_assoc, mul_cycleCount_eq_sum_moebius_fixed (psrFeedback n) hd, Finset.mul_sum]
    have hterm : ∀ d' ∈ d.divisors,
        2 * ((ArithmeticFunction.moebius d' : ℤ) *
            ((Finset.univ.filter fun S : Fin n → ZMod 2 ↦
              (fsrNext (psrFeedback n))^[d / d'] S = S).card : ℤ)) =
          (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') +
            if Even d' then (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') else 0 := by
      intro d' hd'_mem
      have hd'_dvd : d' ∣ d := Nat.dvd_of_mem_divisors hd'_mem
      have hd'_pos : 0 < d' := Nat.pos_of_mem_divisors hd'_mem
      have ht_pos : 1 ≤ d / d' := Nat.div_pos (Nat.le_of_dvd hd_pos hd'_dvd) hd'_pos
      have ht_dvd : d / d' ∣ n + 1 := (Nat.div_dvd_of_dvd hd'_dvd).trans hd
      have hquot := div_succ_div_eq_mul hd hd'_dvd
      by_cases hev : Even d'
      · have hev_q : Even ((n + 1) / (d / d')) := by
          rw [hquot]; exact hev.mul_left ((n + 1) / d)
        have hn_odd : Odd n := by
          have hev_succ : Even (n + 1) := by
            rw [← Nat.div_mul_cancel ht_dvd]
            exact hev_q.mul_right (d / d')
          rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hev_succ
        rw [card_isPeriodicPt_psrFeedback_of_odd_of_even_div hn_odd ht_dvd hev_q, ite_eq_left hev]
        push_cast; ring
      · have hodd_q : Odd ((n + 1) / (d / d')) := by
          rw [hquot]; exact hq.mul (Nat.not_even_iff_odd.mp hev)
        rw [card_isPeriodicPt_psrFeedback_of_even_or_odd_div hn ht_dvd (Or.inr hodd_q),
          ite_eq_right hev, add_zero]
        have hpow : (2 : ℤ) * (2 : ℤ) ^ (d / d' - 1) = (2 : ℤ) ^ (d / d') := by
          conv_rhs => rw [show d / d' = (d / d' - 1) + 1 by omega, pow_succ']
        push_cast
        calc
          2 * ((ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d' - 1)) =
              (ArithmeticFunction.moebius d' : ℤ) * ((2 : ℤ) * (2 : ℤ) ^ (d / d' - 1)) := by ring
          _ = (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_filter]

/-- Exact rational cycle-count formula for $\mathrm{PSR}_n$ (`d ∣ n + 1`) when `Even n`, or when
`Odd n` and `Odd ((n + 1) / d)`. -/
theorem psr_cycleCount_of_even_or_odd_div {n d : ℕ} (hd : d ∣ n + 1)
    (hpar : Even n ∨ (Odd n ∧ Odd ((n + 1) / d))) :
    (cycleCount (psrFeedback n) d : ℚ) =
      (1 / (2 * (d : ℚ))) *
        ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') +
      (1 / (2 * (d : ℚ))) *
        ∑ d' ∈ d.divisors.filter Even,
          (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
  have hd0 : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)).ne'
  have hint : (2 : ℚ) * (d : ℚ) * (cycleCount (psrFeedback n) d : ℚ) =
      (∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d')) +
        ∑ d' ∈ d.divisors.filter Even,
          (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
    exact_mod_cast psr_cycleCount_of_even_or_odd_div_int hd hpar
  field_simp [hd0]
  rw [← hint]; ring

/-- When `Even n` and `d ∣ n + 1`, every divisor of `d` is odd, so the $\mathrm{PSR}_n$ cycle count
simplifies to $(1 / (2d)) \sum_{d' \mid d} \mu(d') 2^{d / d'}$. -/
theorem psr_cycleCount_of_even {n d : ℕ} (heven : Even n) (hd : d ∣ n + 1) :
    (cycleCount (psrFeedback n) d : ℚ) =
      (1 / (2 * (d : ℚ))) *
        ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
  rw [psr_cycleCount_of_even_or_odd_div hd (Or.inl heven)]
  have hempty : d.divisors.filter Even = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d' hd' hev
    have hev_succ : Even (n + 1) := hev.trans_dvd ((Nat.dvd_of_mem_divisors hd').trans hd)
    exact (Nat.not_odd_iff_even.mpr hev_succ) heven.add_one
  simp [hempty]

/-- Cleared-denominator integer cycle-count formula for $\mathrm{PSR}_n$ when `Odd n`,
`d ∣ n + 1`, and `Even ((n + 1) / d)`. -/
theorem psr_cycleCount_of_odd_of_even_div_int {n d : ℕ} (hn : Odd n) (hd : d ∣ n + 1)
    (hdiv : Even ((n + 1) / d)) :
    (d : ℤ) * (cycleCount (psrFeedback n) d : ℤ) =
      ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') := by
  rw [mul_cycleCount_eq_sum_moebius_fixed (psrFeedback n) hd]
  refine Finset.sum_congr rfl fun d' hd'_mem ↦ ?_
  have hd'_dvd : d' ∣ d := Nat.dvd_of_mem_divisors hd'_mem
  have ht_dvd : d / d' ∣ n + 1 := (Nat.div_dvd_of_dvd hd'_dvd).trans hd
  have hev_q : Even ((n + 1) / (d / d')) := by
    rw [div_succ_div_eq_mul hd hd'_dvd]; exact hdiv.mul_right d'
  rw [card_isPeriodicPt_psrFeedback_of_odd_of_even_div hn ht_dvd hev_q]
  push_cast; rfl

/-- Exact rational cycle-count formula for $\mathrm{PSR}_n$ when `Odd n`, `d ∣ n + 1`, and
`Even ((n + 1) / d)`. -/
theorem psr_cycleCount_of_odd_of_even_div {n d : ℕ} (hn : Odd n) (hd : d ∣ n + 1)
    (hdiv : Even ((n + 1) / d)) :
    (cycleCount (psrFeedback n) d : ℚ) =
      (1 / (d : ℚ)) *
        ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
  have hd0 : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)).ne'
  have hint : (d : ℚ) * (cycleCount (psrFeedback n) d : ℚ) =
      ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
    exact_mod_cast psr_cycleCount_of_odd_of_even_div_int hn hd hdiv
  field_simp [hd0]
  rw [← hint]; ring

/-! ### 3. Exact Cycle-Length Counts for $\mathrm{CSR}_n$ and Literal-Length Counterexample -/

private lemma csr_cycleCount_of_odd_div_int_aux {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 1)
    (hdiv : Odd ((n + 1) / d)) :
    2 * (d : ℤ) * (cycleCount (csrFeedback n) d : ℤ) =
      ∑ d' ∈ d.divisors.filter Odd,
        (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
  rw [mul_assoc, mul_cycleCount_eq_sum_moebius_fixed (csrFeedback n) hd, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d' hd'_mem ↦ ?_
  have hd'_dvd : d' ∣ d := Nat.dvd_of_mem_divisors hd'_mem
  have hd'_pos : 0 < d' := Nat.pos_of_mem_divisors hd'_mem
  have ht_pos : 1 ≤ d / d' := Nat.div_pos (Nat.le_of_dvd hd_pos hd'_dvd) hd'_pos
  have ht_dvd : d / d' ∣ n + 1 := (Nat.div_dvd_of_dvd hd'_dvd).trans hd
  have hquot := div_succ_div_eq_mul hd hd'_dvd
  by_cases hodd : Odd d'
  · have hodd_q : Odd ((n + 1) / (d / d')) := by rw [hquot]; exact hdiv.mul hodd
    rw [card_isPeriodicPt_csrFeedback_of_odd_div hn ht_dvd hodd_q, ite_eq_left hodd]
    have hpow : (2 : ℤ) * (2 : ℤ) ^ (d / d' - 1) = (2 : ℤ) ^ (d / d') := by
      conv_rhs => rw [show d / d' = (d / d' - 1) + 1 by omega, pow_succ']
    push_cast
    calc
      2 * ((ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d' - 1)) =
          (ArithmeticFunction.moebius d' : ℤ) * ((2 : ℤ) * (2 : ℤ) ^ (d / d' - 1)) := by ring
      _ = (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') := by rw [hpow]
  · have hev_q : Even ((n + 1) / (d / d')) := by
      rw [hquot]; exact (Nat.not_odd_iff_even.mp hodd).mul_left ((n + 1) / d)
    rw [card_isPeriodicPt_csrFeedback_of_even_div hn ht_dvd hev_q, ite_eq_right hodd]
    simp

/-- Cleared-denominator integer cycle-count formula for $\mathrm{CSR}_n$ when `Even n` and
`d ∣ n + 1`. -/
theorem csr_cycleCount_of_even_int {n d : ℕ} (heven : Even n) (hd : d ∣ n + 1) :
    2 * (d : ℤ) * (cycleCount (csrFeedback n) d : ℤ) =
      ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd
    subst hd1
    rw [cycleCount_one_of_zero, Nat.divisors_one, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one]
    norm_num
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [csr_cycleCount_of_odd_div_int_aux hn hd (odd_div_of_even_of_dvd_succ heven hd)]
    have hfilt : d.divisors.filter Odd = d.divisors := by
      rw [Finset.filter_eq_self]
      intro d' hd'
      have hd'_dvd : d' ∣ n + 1 := (Nat.dvd_of_mem_divisors hd').trans hd
      have hodd_succ : Odd (n + 1) := heven.add_one
      rw [← Nat.div_mul_cancel hd'_dvd, Nat.odd_mul] at hodd_succ
      exact hodd_succ.2
    rw [hfilt]

/-- Exact rational cycle-count formula for $\mathrm{CSR}_n$ when `Even n` and `d ∣ n + 1`. -/
theorem csr_cycleCount_of_even {n d : ℕ} (heven : Even n) (hd : d ∣ n + 1) :
    (cycleCount (csrFeedback n) d : ℚ) =
      (1 / (2 * (d : ℚ))) *
        ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
  have hd0 : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)).ne'
  have hint : (2 : ℚ) * (d : ℚ) * (cycleCount (csrFeedback n) d : ℚ) =
      ∑ d' ∈ d.divisors, (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
    exact_mod_cast csr_cycleCount_of_even_int heven hd
  field_simp [hd0]
  rw [← hint]; ring

/-- Cleared-denominator integer cycle-count formula for $\mathrm{CSR}_n$ when `Odd n`,
`d ∣ n + 1`, and `Odd ((n + 1) / d)`. -/
theorem csr_cycleCount_of_odd_of_odd_div_int {n d : ℕ} (hn : Odd n) (hd : d ∣ n + 1)
    (hdiv : Odd ((n + 1) / d)) :
    2 * (d : ℤ) * (cycleCount (csrFeedback n) d : ℤ) =
      ∑ d' ∈ d.divisors.filter Odd,
        (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (d / d') := by
  have hn1 : 1 ≤ n := by obtain ⟨r, rfl⟩ := hn; omega
  exact csr_cycleCount_of_odd_div_int_aux hn1 hd hdiv

/-- Exact rational cycle-count formula for $\mathrm{CSR}_n$ when `Odd n`, `d ∣ n + 1`, and
`Odd ((n + 1) / d)`. -/
theorem csr_cycleCount_of_odd_of_odd_div {n d : ℕ} (hn : Odd n) (hd : d ∣ n + 1)
    (hdiv : Odd ((n + 1) / d)) :
    (cycleCount (csrFeedback n) d : ℚ) =
      (1 / (2 * (d : ℚ))) *
        ∑ d' ∈ d.divisors.filter Odd,
          (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
  have hd0 : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)).ne'
  have hint : (2 : ℚ) * (d : ℚ) * (cycleCount (csrFeedback n) d : ℚ) =
      ∑ d' ∈ d.divisors.filter Odd,
        (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (d / d') := by
    exact_mod_cast csr_cycleCount_of_odd_of_odd_div_int hn hd hdiv
  field_simp [hd0]
  rw [← hint]; ring

/-- Cleared-denominator integer cycle-count formula for cycles of length $2^k d$ in
$\mathrm{CSR}_n$ when `Odd n`, $n + 1 = 2^k m$ with `Odd m`, and `d ∣ m`. -/
theorem csr_cycleCount_of_odd_two_pow_mul_int {n k m d : ℕ} (hn : Odd n)
    (hdecomp : n + 1 = 2 ^ k * m) (hm : Odd m) (hd : d ∣ m) :
    (2 : ℤ) ^ (k + 1) * (d : ℤ) * (cycleCount (csrFeedback n) (2 ^ k * d) : ℤ) =
      ∑ d' ∈ d.divisors,
        (ArithmeticFunction.moebius d' : ℤ) * (2 : ℤ) ^ (2 ^ k * (d / d')) := by
  have hm_pos : 0 < m := by obtain ⟨r, rfl⟩ := hm; omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm_pos
  have hd_succ : 2 ^ k * d ∣ n + 1 := hdecomp ▸ Nat.mul_dvd_mul_left (2 ^ k) hd
  have hquot_eq : (n + 1) / (2 ^ k * d) = m / d := by
    rw [hdecomp, Nat.mul_div_mul_left m d (Nat.two_pow_pos k)]
  have hmd_odd : Odd (m / d) ∧ Odd d := by
    have hm_tmp := hm
    rwa [← Nat.div_mul_cancel hd, Nat.odd_mul] at hm_tmp
  have hdiv_odd : Odd ((n + 1) / (2 ^ k * d)) := by rw [hquot_eq]; exact hmd_odd.1
  have hbase := csr_cycleCount_of_odd_of_odd_div_int hn hd_succ hdiv_odd
  have hlhs : (2 : ℤ) ^ (k + 1) * (d : ℤ) = 2 * ((2 ^ k * d : ℕ) : ℤ) := by
    push_cast; rw [pow_succ']; ring
  rw [hlhs, hbase]
  have hfilt : (2 ^ k * d).divisors.filter Odd = d.divisors := by
    ext d'
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨⟨hdvd, _⟩, hodd⟩ ↦ ⟨?_, hd_pos.ne'⟩, fun ⟨hdvd, _⟩ ↦ ?_⟩
    · have hcop : Nat.Coprime (2 ^ k) d' :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])).pow_left k
      exact hcop.symm.dvd_of_dvd_mul_left hdvd
    · have hodd_d' : Odd d' := by
        have hd_tmp := hmd_odd.2
        rw [← Nat.div_mul_cancel hdvd, Nat.odd_mul] at hd_tmp
        exact hd_tmp.2
      exact ⟨⟨dvd_mul_of_dvd_right hdvd (2 ^ k), (Nat.mul_pos (Nat.two_pow_pos k) hd_pos).ne'⟩,
        hodd_d'⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun d' hd' ↦ ?_
  rw [Nat.mul_div_assoc (2 ^ k) (Nat.dvd_of_mem_divisors hd')]

/-- Exact rational cycle-count formula for cycles of length $2^k d$ in $\mathrm{CSR}_n$ when
`Odd n`, $n + 1 = 2^k m$ with `Odd m`, and `d ∣ m`. -/
theorem csr_cycleCount_of_odd_two_pow_mul {n k m d : ℕ} (hn : Odd n)
    (hdecomp : n + 1 = 2 ^ k * m) (hm : Odd m) (hd : d ∣ m) :
    (cycleCount (csrFeedback n) (2 ^ k * d) : ℚ) =
      (1 / ((2 : ℚ) ^ (k + 1) * (d : ℚ))) *
        ∑ d' ∈ d.divisors,
          (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (2 ^ k * (d / d')) := by
  have hm_pos : 0 < m := by obtain ⟨r, rfl⟩ := hm; omega
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd hm_pos).ne'
  have h20 : (2 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
  have hint : (2 : ℚ) ^ (k + 1) * (d : ℚ) * (cycleCount (csrFeedback n) (2 ^ k * d) : ℚ) =
      ∑ d' ∈ d.divisors,
        (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (2 ^ k * (d / d')) := by
    exact_mod_cast csr_cycleCount_of_odd_two_pow_mul_int hn hdecomp hm hd
  field_simp [hd0, h20]
  rw [← hint]; ring

/-- When `Odd n`, `d ∣ n + 1`, and `Even ((n + 1) / d)`, $\mathrm{CSR}_n$ has no cycles of length
`d`. -/
theorem csr_cycleCount_of_odd_of_even_div {n d : ℕ} (hn : Odd n) (hd : d ∣ n + 1)
    (hdiv : Even ((n + 1) / d)) :
    cycleCount (csrFeedback n) d = 0 := by
  have hn1 : 1 ≤ n := by obtain ⟨r, rfl⟩ := hn; omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos n)
  have hsum := sum_divisors_mul_cycleCount_eq_card_isPeriodicPt (csrFeedback n) hd_pos
  rw [card_isPeriodicPt_csrFeedback_of_even_div hn1 hd hdiv, Finset.sum_eq_zero_iff] at hsum
  exact (mul_eq_zero.mp (hsum d (Nat.mem_divisors_self d hd_pos.ne'))).resolve_left hd_pos.ne'

/-- Counterexample witnessing that for $n = 1$, $k = 1$, $m = 1$, $d = 1$ (where $1$ is odd,
$1 + 1 = 2^1 \cdot 1$, $1$ is odd, and $1 \mid 1$), the literal length-$d$ cycle count
`cycleCount (csrFeedback 1) 1` is `0`, whereas the right-hand side
$\frac{1}{2^{k+1} d} \sum_{d' \mid d} \mu(d') 2^{2^k (d / d')}$ equals `1`, matching
`cycleCount (csrFeedback 1) (2 ^ 1 * 1)`. -/
theorem errata_lemma02_part2_literal_length_d_counterexample :
    (Odd 1 ∧ 1 + 1 = 2 ^ 1 * 1 ∧ Odd 1 ∧ 1 ∣ 1) ∧
      (cycleCount (csrFeedback 1) 1 : ℚ) = 0 ∧
      (1 / ((2 : ℚ) ^ (1 + 1) * (1 : ℚ))) *
        (∑ d' ∈ (1 : ℕ).divisors,
          (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (2 ^ 1 * (1 / d'))) = 1 ∧
      (cycleCount (csrFeedback 1) (2 ^ 1 * 1) : ℚ) = 1 := by
  have hodd1 : Odd 1 := ⟨0, rfl⟩
  have hzero : cycleCount (csrFeedback 1) 1 = 0 :=
    csr_cycleCount_of_odd_of_even_div hodd1 ⟨2, rfl⟩ ⟨1, rfl⟩
  have hrhs : (1 / ((2 : ℚ) ^ (1 + 1) * (1 : ℚ))) *
      (∑ d' ∈ (1 : ℕ).divisors,
        (ArithmeticFunction.moebius d' : ℚ) * (2 : ℚ) ^ (2 ^ 1 * (1 / d'))) = 1 := by
    norm_num [Nat.divisors_one, ArithmeticFunction.moebius_apply_one]
  have htwo : (cycleCount (csrFeedback 1) (2 ^ 1 * 1) : ℚ) = 1 := by
    rw [csr_cycleCount_of_odd_two_pow_mul hodd1 rfl hodd1 dvd_rfl]
    norm_num [Nat.divisors_one, ArithmeticFunction.moebius_apply_one]
  exact ⟨⟨hodd1, rfl, hodd1, dvd_rfl⟩, by simp [hzero], hrhs, htwo⟩

/-! ### 4. Golomb's Total Cycle Count Formulas and Non-Vacuity Benchmarks -/

private lemma card_fsrCycles_eq_sum_divisors_of_dvd {m : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    (hdvd : ∀ C ∈ fsrCycles f, C.length ∣ m + 1) :
    (fsrCycles f).card = ∑ d ∈ (m + 1).divisors, cycleCount f d := by
  have hmaps : ∀ C ∈ fsrCycles f, C.length ∈ (m + 1).divisors := fun C hC ↦
    Nat.mem_divisors.mpr ⟨hdvd C hC, Nat.succ_ne_zero m⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun d _ ↦ (cycleCount_def f d).symm

/-- The total number of cycles of $\mathrm{PSR}_n$ is the sum of `cycleCount (psrFeedback n) d`
over `d ∈ (n + 1).divisors`. -/
theorem card_psrCycles_eq_sum_divisors {n : ℕ} :
    (fsrCycles (psrFeedback n)).card = ∑ d ∈ (n + 1).divisors, cycleCount (psrFeedback n) d :=
  card_fsrCycles_eq_sum_divisors_of_dvd fun _ hC ↦ length_dvd_succ_of_mem_psrCycles hC

/-- The total number of cycles of $\mathrm{CSR}_n$ is the sum of `cycleCount (csrFeedback n) d`
over `d ∈ (n + 1).divisors`. -/
theorem card_csrCycles_eq_sum_divisors {n : ℕ} :
    (fsrCycles (csrFeedback n)).card = ∑ d ∈ (n + 1).divisors, cycleCount (csrFeedback n) d :=
  card_fsrCycles_eq_sum_divisors_of_dvd fun _ hC ↦ length_dvd_succ_of_mem_csrCycles hC

private lemma dvd_and_dvd_div_iff_mul_dvd {N d t : ℕ} (hN : N ≠ 0) :
    (d ∈ N.divisors ∧ t ∈ (N / d).divisors) ↔ d * t ∣ N := by
  simp only [Nat.mem_divisors]
  refine ⟨fun ⟨⟨hd, _⟩, ⟨ht, _⟩⟩ ↦ ?_, fun hdt ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ht
    exact ⟨k, by rw [mul_assoc, ← hk, Nat.mul_div_cancel' hd]⟩
  · obtain ⟨k, hk⟩ := hdt
    have hd_ne : d ≠ 0 := by rintro rfl; rw [zero_mul, zero_mul] at hk; exact hN hk
    have hd : d ∣ N := ⟨t * k, by rw [← mul_assoc]; exact hk⟩
    have hdiv : N / d = t * k := by
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd_ne)]
    refine ⟨⟨hd, hN⟩, ⟨⟨k, hdiv⟩, ?_⟩⟩
    intro h0; rw [hdiv] at h0; rw [mul_assoc, h0, mul_zero] at hk; exact hN hk

private lemma mul_card_fsrCycles_eq_sum_totient_mul_fixed {m : ℕ}
    {f : (Fin m → ZMod 2) → ZMod 2} (hdvd : ∀ C ∈ fsrCycles f, C.length ∣ m + 1) :
    (m + 1) * (fsrCycles f).card =
      ∑ d ∈ (m + 1).divisors,
        Nat.totient d *
          (Finset.univ.filter fun S : Fin m → ZMod 2 ↦
            (fsrNext f)^[(m + 1) / d] S = S).card := by
  let N := m + 1
  have hN_pos : 0 < N := Nat.succ_pos m
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hexpand :
      (∑ d ∈ N.divisors,
          Nat.totient d *
            (Finset.univ.filter fun S : Fin m → ZMod 2 ↦ (fsrNext f)^[N / d] S = S).card) =
        ∑ d ∈ N.divisors, ∑ t ∈ (N / d).divisors, Nat.totient d * (t * cycleCount f t) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_pos : 1 ≤ N / d :=
      Nat.div_pos (Nat.le_of_dvd hN_pos (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
    rw [← sum_divisors_mul_cycleCount_eq_card_isPeriodicPt f hq_pos, Finset.mul_sum]
  have hswap :
      (∑ d ∈ N.divisors, ∑ t ∈ (N / d).divisors, Nat.totient d * (t * cycleCount f t)) =
        ∑ t ∈ N.divisors, ∑ d ∈ (N / t).divisors, Nat.totient d * (t * cycleCount f t) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨d, t⟩ hp
      rw [Finset.mem_sigma, dvd_and_dvd_div_iff_mul_dvd hN_ne, mul_comm] at hp
      exact Finset.mem_sigma.mpr ((dvd_and_dvd_div_iff_mul_dvd hN_ne).mpr hp)
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      cases h; rfl
    · intro ⟨t, d⟩ hp
      rw [Finset.mem_sigma, dvd_and_dvd_div_iff_mul_dvd hN_ne, mul_comm] at hp
      exact ⟨⟨d, t⟩, Finset.mem_sigma.mpr ((dvd_and_dvd_div_iff_mul_dvd hN_ne).mpr hp), rfl⟩
  have heval :
      (∑ t ∈ N.divisors, ∑ d ∈ (N / t).divisors, Nat.totient d * (t * cycleCount f t)) =
        N * (fsrCycles f).card := by
    calc
      (∑ t ∈ N.divisors, ∑ d ∈ (N / t).divisors, Nat.totient d * (t * cycleCount f t))
        = ∑ t ∈ N.divisors, (∑ d ∈ (N / t).divisors, Nat.totient d) * (t * cycleCount f t) := by
          refine Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ t ∈ N.divisors, N * cycleCount f t := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Nat.sum_totient, ← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors ht)]
      _ = N * ∑ t ∈ N.divisors, cycleCount f t := (Finset.mul_sum _ _ _).symm
      _ = N * (fsrCycles f).card := by rw [← card_fsrCycles_eq_sum_divisors_of_dvd hdvd]
  exact (hexpand.trans (hswap.trans heval)).symm

private lemma div_div_self_of_dvd_succ {m d : ℕ} (hd : d ∣ m + 1) :
    (m + 1) / ((m + 1) / d) = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos m)
  have ht_pos : 0 < (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd) hd_pos
  have hmul : d * ((m + 1) / d) = m + 1 := Nat.mul_div_cancel' hd
  calc
    (m + 1) / ((m + 1) / d) = (d * ((m + 1) / d)) / ((m + 1) / d) := by rw [hmul]
    _ = d := Nat.mul_div_cancel d ht_pos

/-- Cleared-denominator natural-number form of Golomb's total cycle count formula for
$\mathrm{PSR}_m$. -/
theorem card_psrCycles_eq_golomb_nat {m : ℕ} :
    2 * (m + 1) * (fsrCycles (psrFeedback m)).card =
      (∑ d ∈ (m + 1).divisors, Nat.totient d * 2 ^ ((m + 1) / d)) +
        ∑ d ∈ (m + 1).divisors.filter Even, Nat.totient d * 2 ^ ((m + 1) / d) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hev1 : ((1 : ℕ).divisors).filter Even = ∅ := by decide
    rw [card_psrCycles_eq_sum_divisors, show 0 + 1 = 1 from rfl, hev1, Nat.divisors_one,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty, cycleCount_one_of_zero,
      Nat.totient_one]
    rfl
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [mul_assoc,
      mul_card_fsrCycles_eq_sum_totient_mul_fixed
        (fun _ hC ↦ length_dvd_succ_of_mem_psrCycles hC),
      Finset.mul_sum]
    have hterm : ∀ d ∈ (m + 1).divisors,
        2 * (Nat.totient d *
            (Finset.univ.filter fun S : Fin m → ZMod 2 ↦
              (fsrNext (psrFeedback m))^[(m + 1) / d] S = S).card) =
          Nat.totient d * 2 ^ ((m + 1) / d) +
            if Even d then Nat.totient d * 2 ^ ((m + 1) / d) else 0 := by
      intro d hd_mem
      have hd_dvd : d ∣ m + 1 := Nat.dvd_of_mem_divisors hd_mem
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
      have ht_dvd : (m + 1) / d ∣ m + 1 := Nat.div_dvd_of_dvd hd_dvd
      have ht_one : 1 ≤ (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd_dvd) hd_pos
      have hquot : (m + 1) / ((m + 1) / d) = d := div_div_self_of_dvd_succ hd_dvd
      by_cases hev : Even d
      · have hev_q : Even ((m + 1) / ((m + 1) / d)) := by rwa [hquot]
        have hm_odd : Odd m := by
          have hev_succ : Even (m + 1) := hev.trans_dvd hd_dvd
          rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hev_succ
        rw [card_isPeriodicPt_psrFeedback_of_odd_of_even_div hm_odd ht_dvd hev_q, ite_eq_left hev]
        ring
      · have hodd_q : Odd ((m + 1) / ((m + 1) / d)) := by
          rw [hquot]; exact Nat.not_even_iff_odd.mp hev
        rw [card_isPeriodicPt_psrFeedback_of_even_or_odd_div hm ht_dvd (Or.inr hodd_q),
          ite_eq_right hev, add_zero]
        have hpow : 2 * 2 ^ ((m + 1) / d - 1) = 2 ^ ((m + 1) / d) := by
          conv_rhs => rw [show (m + 1) / d = ((m + 1) / d - 1) + 1 by omega, pow_succ']
        calc
          2 * (Nat.totient d * 2 ^ ((m + 1) / d - 1)) =
              Nat.totient d * (2 * 2 ^ ((m + 1) / d - 1)) := by ring
          _ = Nat.totient d * 2 ^ ((m + 1) / d) := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_filter]

/-- Golomb's total cycle count formula for an $m$-stage pure summing register $\mathrm{PSR}_m$. -/
theorem card_psrCycles_eq_golomb {m : ℕ} :
    ((fsrCycles (psrFeedback m)).card : ℚ) =
      (1 / (2 * ((m + 1 : ℕ) : ℚ))) *
        ∑ d ∈ (m + 1).divisors, (Nat.totient d : ℚ) * (2 : ℚ) ^ ((m + 1) / d) +
      (1 / (2 * ((m + 1 : ℕ) : ℚ))) *
        ∑ d ∈ (m + 1).divisors.filter Even, (Nat.totient d : ℚ) * (2 : ℚ) ^ ((m + 1) / d) := by
  have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hnat : (2 : ℚ) * ((m + 1 : ℕ) : ℚ) * ((fsrCycles (psrFeedback m)).card : ℚ) =
      (∑ d ∈ (m + 1).divisors, (Nat.totient d : ℚ) * (2 : ℚ) ^ ((m + 1) / d)) +
        ∑ d ∈ (m + 1).divisors.filter Even,
          (Nat.totient d : ℚ) * (2 : ℚ) ^ ((m + 1) / d) := by
    exact_mod_cast card_psrCycles_eq_golomb_nat (m := m)
  field_simp [hm0]
  rw [← hnat]; ring

/-- Golomb's total cycle count formula $S(n - 1)$ for $\mathrm{PSR}_{n-1}$ (`1 ≤ n`). -/
theorem card_psrCycles_pred_eq_golomb {n : ℕ} (hn : 1 ≤ n) :
    ((fsrCycles (psrFeedback (n - 1))).card : ℚ) =
      (1 / (2 * (n : ℚ))) * ∑ d ∈ n.divisors, (Nat.totient d : ℚ) * (2 : ℚ) ^ (n / d) +
      (1 / (2 * (n : ℚ))) *
        ∑ d ∈ n.divisors.filter Even, (Nat.totient d : ℚ) * (2 : ℚ) ^ (n / d) := by
  have hsucc : n - 1 + 1 = n := by omega
  simpa [hsucc] using card_psrCycles_eq_golomb (m := n - 1)

/-- Cleared-denominator natural-number form of Golomb's total cycle count formula for
$\mathrm{CSR}_m$. -/
theorem card_csrCycles_eq_golomb_nat {m : ℕ} :
    2 * (m + 1) * (fsrCycles (csrFeedback m)).card =
      ∑ d ∈ (m + 1).divisors.filter Odd, Nat.totient d * 2 ^ ((m + 1) / d) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hodd1 : ((1 : ℕ).divisors).filter Odd = {1} := by decide
    rw [card_csrCycles_eq_sum_divisors, show 0 + 1 = 1 from rfl, hodd1, Nat.divisors_one,
      Finset.sum_singleton, Finset.sum_singleton, cycleCount_one_of_zero, Nat.totient_one]
    rfl
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [mul_assoc,
      mul_card_fsrCycles_eq_sum_totient_mul_fixed
        (fun _ hC ↦ length_dvd_succ_of_mem_csrCycles hC),
      Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd_mem ↦ ?_
    have hd_dvd : d ∣ m + 1 := Nat.dvd_of_mem_divisors hd_mem
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have ht_dvd : (m + 1) / d ∣ m + 1 := Nat.div_dvd_of_dvd hd_dvd
    have ht_one : 1 ≤ (m + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd_dvd) hd_pos
    have hquot : (m + 1) / ((m + 1) / d) = d := div_div_self_of_dvd_succ hd_dvd
    by_cases hodd : Odd d
    · have hodd_q : Odd ((m + 1) / ((m + 1) / d)) := by rwa [hquot]
      rw [card_isPeriodicPt_csrFeedback_of_odd_div hm ht_dvd hodd_q, ite_eq_left hodd]
      have hpow : 2 * 2 ^ ((m + 1) / d - 1) = 2 ^ ((m + 1) / d) := by
        conv_rhs => rw [show (m + 1) / d = ((m + 1) / d - 1) + 1 by omega, pow_succ']
      calc
        2 * (Nat.totient d * 2 ^ ((m + 1) / d - 1)) =
            Nat.totient d * (2 * 2 ^ ((m + 1) / d - 1)) := by ring
        _ = Nat.totient d * 2 ^ ((m + 1) / d) := by rw [hpow]
    · have hev_q : Even ((m + 1) / ((m + 1) / d)) := by
        rw [hquot]; exact Nat.not_odd_iff_even.mp hodd
      rw [card_isPeriodicPt_csrFeedback_of_even_div hm ht_dvd hev_q, ite_eq_right hodd]
      simp

/-- Golomb's total cycle count formula for an $m$-stage complementary summing register
$\mathrm{CSR}_m$. -/
theorem card_csrCycles_eq_golomb {m : ℕ} :
    ((fsrCycles (csrFeedback m)).card : ℚ) =
      (1 / (2 * ((m + 1 : ℕ) : ℚ))) *
        ∑ d ∈ (m + 1).divisors.filter Odd, (Nat.totient d : ℚ) * (2 : ℚ) ^ ((m + 1) / d) := by
  have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hnat : (2 : ℚ) * ((m + 1 : ℕ) : ℚ) * ((fsrCycles (csrFeedback m)).card : ℚ) =
      ∑ d ∈ (m + 1).divisors.filter Odd,
        (Nat.totient d : ℚ) * (2 : ℚ) ^ ((m + 1) / d) := by
    exact_mod_cast card_csrCycles_eq_golomb_nat (m := m)
  field_simp [hm0]
  rw [← hnat]; ring

/-- Golomb's total cycle count formula $S^*(n - 1)$ for $\mathrm{CSR}_{n-1}$ (`1 ≤ n`). -/
theorem card_csrCycles_pred_eq_golomb {n : ℕ} (hn : 1 ≤ n) :
    ((fsrCycles (csrFeedback (n - 1))).card : ℚ) =
      (1 / (2 * (n : ℚ))) *
        ∑ d ∈ n.divisors.filter Odd, (Nat.totient d : ℚ) * (2 : ℚ) ^ (n / d) := by
  have hsucc : n - 1 + 1 = n := by omega
  simpa [hsucc] using card_csrCycles_eq_golomb (m := n - 1)

/-- Concrete intended-domain evaluation: $\mathrm{CSR}_7$ has exactly $16$ cycles of length $8$. -/
theorem cycleCount_csrFeedback_seven_eight : cycleCount (csrFeedback 7) 8 = 16 := by
  have h := csr_cycleCount_of_odd_two_pow_mul_int (n := 7) (k := 3) (m := 1) (d := 1)
    ⟨3, rfl⟩ rfl ⟨0, rfl⟩ dvd_rfl
  norm_num [Nat.divisors_one, ArithmeticFunction.moebius_apply_one] at h
  omega

/-- Concrete intended-domain evaluation: $\mathrm{CSR}_7$ has $16$ cycles in total. -/
theorem card_csrCycles_seven : (fsrCycles (csrFeedback 7)).card = 16 := by
  have h := card_csrCycles_eq_golomb_nat (m := 7)
  have hdiv8 : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  rw [show 7 + 1 = 8 from rfl, hdiv8] at h
  have hfilt : ({1, 2, 4, 8} : Finset ℕ).filter Odd = {1} := by decide
  rw [hfilt, Finset.sum_singleton, Nat.totient_one] at h
  omega

/-- Every cycle in $\mathrm{CSR}_7$ has length $8$. -/
theorem length_eq_eight_of_mem_csrCycles_seven {C : Cycle (Fin 7 → ZMod 2)}
    (hC : C ∈ fsrCycles (csrFeedback 7)) : C.length = 8 := by
  have hall : (fsrCycles (csrFeedback 7)).filter (fun C' ↦ C'.length = 8) =
      fsrCycles (csrFeedback 7) := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [← cycleCount_def, cycleCount_csrFeedback_seven_eight, card_csrCycles_seven]
  have hmem : C ∈ (fsrCycles (csrFeedback 7)).filter (fun C' ↦ C'.length = 8) := by rwa [hall]
  exact (Finset.mem_filter.mp hmem).2

/-- Concrete intended-domain evaluation on even stage count $n = 6$: $\mathrm{PSR}_6$ has $9$
cycles of length $7$. -/
theorem cycleCount_psrFeedback_six_seven : cycleCount (psrFeedback 6) 7 = 9 := by
  have h := psr_cycleCount_of_even_or_odd_div_int (n := 6) (d := 7)
    dvd_rfl (Or.inl ⟨3, rfl⟩)
  have hdiv7 : (7 : ℕ).divisors = {1, 7} := Nat.Prime.divisors (by decide)
  have hev7 : ({1, 7} : Finset ℕ).filter Even = ∅ := by decide
  rw [hdiv7, hev7, Finset.sum_empty, add_zero,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 7), ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)] at h
  norm_num at h
  omega

/-- Concrete intended-domain evaluation on even stage count $n = 6$: $\mathrm{PSR}_6$ has $10$
cycles in total ($1$ fixed point and $9$ cycles of length $7$). -/
theorem card_psrCycles_six : (fsrCycles (psrFeedback 6)).card = 10 := by
  have h := card_psrCycles_eq_golomb_nat (m := 6)
  have hdiv7 : (7 : ℕ).divisors = {1, 7} := Nat.Prime.divisors (by decide)
  have hev7 : ({1, 7} : Finset ℕ).filter Even = ∅ := by decide
  rw [show 6 + 1 = 7 from rfl, hdiv7, hev7, Finset.sum_empty, add_zero,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 7), Nat.totient_one,
    Nat.totient_prime (by decide : Nat.Prime 7)] at h
  norm_num at h
  omega

/-- Concrete intended-domain evaluation on odd stage count $n = 7$ with even quotient:
$\mathrm{PSR}_7$ has $3$ cycles of length $4$. -/
theorem cycleCount_psrFeedback_seven_four : cycleCount (psrFeedback 7) 4 = 3 := by
  have h := psr_cycleCount_of_odd_of_even_div_int (n := 7) (d := 4)
    ⟨3, rfl⟩ ⟨2, rfl⟩ ⟨1, rfl⟩
  have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hmu4 : ArithmeticFunction.moebius 4 = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide)
  rw [hdiv4] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, hmu4] at h
  norm_num at h
  omega

/-- Concrete intended-domain evaluation on odd stage count $n = 7$ with odd quotient:
$\mathrm{PSR}_7$ has $14$ cycles of length $8$. -/
theorem cycleCount_psrFeedback_seven_eight : cycleCount (psrFeedback 7) 8 = 14 := by
  have h := psr_cycleCount_of_even_or_odd_div_int (n := 7) (d := 8)
    dvd_rfl (Or.inr ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩)
  have hdiv8 : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  have hev8 : ({1, 2, 4, 8} : Finset ℕ).filter Even = {2, 4, 8} := by decide
  have hmu4 : ArithmeticFunction.moebius 4 = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide)
  have hmu8 : ArithmeticFunction.moebius 8 = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree (by decide)
  rw [hdiv8, hev8] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, hmu4, hmu8] at h
  norm_num at h
  omega

/-- Concrete intended-domain evaluation on odd stage count $n = 7$: $\mathrm{PSR}_7$ has $20$
cycles in total ($2$ of length $1$, $1$ of length $2$, $3$ of length $4$, and $14$ of length $8$).
-/
theorem card_psrCycles_seven : (fsrCycles (psrFeedback 7)).card = 20 := by
  have h := card_psrCycles_eq_golomb_nat (m := 7)
  have hdiv8 : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  have hev8 : ({1, 2, 4, 8} : Finset ℕ).filter Even = {2, 4, 8} := by decide
  have htot4 : Nat.totient 4 = 2 := by decide
  have htot8 : Nat.totient 8 = 4 := by decide
  rw [show 7 + 1 = 8 from rfl, hdiv8, hev8] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    Nat.totient_one, Nat.totient_two, htot4, htot8] at h
  norm_num at h
  omega

end Papers.arxiv_2011_09939
