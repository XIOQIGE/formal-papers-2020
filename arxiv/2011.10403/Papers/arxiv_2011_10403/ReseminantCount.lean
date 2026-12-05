module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2011_10403.Reseminant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Enumeration of Reseminant Graphs via Cauchy–Frobenius

This module formalizes Section 7 (Corollary 7.8 and the Kolenbrander–Stroud–Wu floor formula) of
Florez, Higgins, Huang, Keller, and Shen, *Minimal Prime Graphs of Solvable Groups*
(`arXiv:2011.10403`):

- Stars-and-bars count for `TupleSum (Fin 5) n` (`card_tupleSum_five`).
- Exact fixed-point counts for the identity, nontrivial rotations, and reflections of
  `cycleGraph 5 ≃g cycleGraph 5` acting on `TupleSum (Fin 5) n`, transported through
  `autCycleGraphFiveMulEquivDihedral : (cycleGraph 5 ≃g cycleGraph 5) ≃* DihedralGroup 5`.
- **Corollary 7.8 (`\label{enumerating reseminant graphs}`)**: the exact Cauchy–Frobenius formula
  for the number of isomorphism classes of reseminant graphs on `n + 5` vertices
  (`ten_mul_card_reseminantIsoClass`, the four parity / mod-`5` formulas in both exact `ℕ` division
  and exact `ℚ` form, and the Kolenbrander–Stroud–Wu floor formula
  `card_reseminantIsoClass_eq_floor`).

## Main declarations

- `card_tupleSum_five`
- `card_fixedBy_autCycleFive_one`, `card_fixedBy_autCycleFive_rot`,
  `card_fixedBy_autCycleFive_refl`, `eight_dvd_refl_even`, `eight_dvd_refl_odd`
- `ten_mul_card_reseminantIsoClass`
- `card_reseminantIsoClass_even_dvd_five`, `card_reseminantIsoClass_even_not_dvd_five`,
  `card_reseminantIsoClass_odd_dvd_five`, `card_reseminantIsoClass_odd_not_dvd_five`
- `card_reseminantIsoClass_rat_even_dvd_five`, `card_reseminantIsoClass_rat_even_not_dvd_five`,
  `card_reseminantIsoClass_rat_odd_dvd_five`, `card_reseminantIsoClass_rat_odd_not_dvd_five`
- `card_reseminantIsoClass_eq_floor`

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`):
  - Section 7 (`\label{enumerating reseminant graphs}`, L941–972): `card_tupleSum_five`,
    `ten_mul_card_reseminantIsoClass`, `card_reseminantIsoClass_*`.
  - Section 7 (L974–979, Kolenbrander–Stroud–Wu formula): `card_reseminantIsoClass_eq_floor`.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

/-! ### 1. Stars-and-bars cardinality of `TupleSum (Fin k) n` -/

section StarsAndBars

private def tupleSumOneEquiv (n : ℕ) : TupleSum (Fin 1) n ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ n, by simp⟩
  left_inv t := TupleSum.ext (funext fun i ↦ by
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    exact (by simpa using t.sum_eq : t.toFun 0 = n).symm)
  right_inv _ := rfl

private def tupleSumSuccEquiv (k n : ℕ) :
    TupleSum (Fin (k + 1)) n ≃ Σ i : Fin (n + 1), TupleSum (Fin k) (n - i.val) where
  toFun t :=
    have hle : t.toFun 0 ≤ n := by
      calc t.toFun 0 ≤ ∑ j : Fin (k + 1), t.toFun j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        _ = n := t.sum_eq
    ⟨⟨t.toFun 0, Nat.lt_succ_of_le hle⟩,
      ⟨fun j ↦ t.toFun j.succ, by
        have hsum := t.sum_eq
        rw [Fin.sum_univ_succ] at hsum
        dsimp only
        omega⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.val p.2.toFun, by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, p.2.sum_eq]
      have := p.1.isLt
      omega⟩
  left_inv t := TupleSum.ext (funext fun j ↦ by
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i; simp)
  right_inv p := by
    rcases p with ⟨i, t⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    refine heq_of_eq (TupleSum.ext (funext fun j ↦ ?_))
    simp

private lemma card_tupleSum_fin (k : ℕ) :
    ∀ n : ℕ, Fintype.card (TupleSum (Fin (k + 1)) n) = (n + k).choose k := by
  induction k with
  | zero =>
    intro n
    rw [Fintype.card_congr (tupleSumOneEquiv n)]
    simp
  | succ k ih =>
    intro n
    rw [Fintype.card_congr (tupleSumSuccEquiv (k + 1) n), Fintype.card_sigma]
    simp_rw [ih]
    clear ih
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rw [ihn]
      have h1 : n + 1 + (k + 1) = (n + k + 1) + 1 := by omega
      have h2 : n + 1 + k = n + k + 1 := by omega
      have h3 : n + (k + 1) = n + k + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ' (n + k + 1) k).symm

/-- Stars-and-bars count: the number of non-negative `5`-tuples summing to `n` is
$\binom{n + 4}{n}$. -/
theorem card_tupleSum_five (n : ℕ) :
    Fintype.card (TupleSum (Fin 5) n) = (n + 4).choose n := by
  rw [card_tupleSum_fin 4 n, ← Nat.choose_symm_add]

end StarsAndBars

/-! ### 2. Fixed-point counts under `cycleGraph 5 ≃g cycleGraph 5` -/

section FixedPoints

private lemma sum_fin5 (f : Fin 5 → ℕ) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]

private lemma choose_four_formula (n : ℕ) :
    24 * (n + 4).choose n = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  have hsym : (n + 4).choose n = (n + 4).choose 4 := by
    rw [← Nat.choose_symm_add]
  rw [hsym]
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 4 ≤ n + 4)
  rw [Nat.add_sub_cancel] at h1
  have h2 : (n + 4).factorial = (n + 4) * (n + 3) * (n + 2) * (n + 1) * n.factorial := by
    simp only [Nat.factorial_succ]
    ring
  rw [h2] at h1
  have hfac : 0 < n.factorial := Nat.factorial_pos n
  have h4 : (4 : ℕ).factorial = 24 := by decide
  rw [h4] at h1
  have h3 : (24 * (n + 4).choose 4) * n.factorial =
      ((n + 4) * (n + 3) * (n + 2) * (n + 1)) * n.factorial := by
    linarith
  exact Nat.eq_of_mul_eq_mul_right hfac h3

/-- The identity automorphism of `cycleGraph 5` fixes every tuple in `TupleSum (Fin 5) n`, so
there are $\binom{n + 4}{n}$ fixed points. -/
theorem card_fixedBy_autCycleFive_one (n : ℕ) :
    Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n) (1 : cycleGraph 5 ≃g cycleGraph 5)) =
      (n + 4).choose n := by
  let e : MulAction.fixedBy (TupleSum (Fin 5) n) (1 : cycleGraph 5 ≃g cycleGraph 5) ≃
      TupleSum (Fin 5) n :=
    { toFun := Subtype.val
      invFun := fun t ↦ ⟨t, one_smul _ t⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_tupleSum_five]

private lemma relIso_symm_eq_inv {V : Type*} {G : SimpleGraph V} (σ : G ≃g G) :
    σ.symm = σ⁻¹ :=
  rfl

private lemma zmod5_sub_neg_eq_add (a : ZMod 5) (y : Fin 5) :
    y - ⟨(-a).val, (-a).val_lt⟩ = y + ⟨a.val, a.val_lt⟩ := by
  revert a y; decide

private lemma fixedBy_rot_iff_const {n : ℕ} {k : ZMod 5} (hk : k ≠ 0) (t : TupleSum (Fin 5) n) :
    t ∈ MulAction.fixedBy (TupleSum (Fin 5) n)
      (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r k)) ↔
    ∀ x : Fin 5, t.toFun x = t.toFun 0 := by
  rw [MulAction.mem_fixedBy]
  constructor
  · intro hfix
    have hstep : ∀ x : Fin 5, t.toFun (x + ⟨k.val, k.val_lt⟩) = t.toFun x := fun x ↦ by
      have hx := congrArg (fun s : TupleSum (Fin 5) n ↦ s.toFun x) hfix
      rw [smul_tupleSum_toFun, relIso_symm_eq_inv, ← map_inv, DihedralGroup.inv_r,
        autCycleGraphFiveMulEquivDihedral_symm_r, zmod5_sub_neg_eq_add] at hx
      exact hx
    have hreach : ∀ a : Fin 5, a ≠ 0 →
        ∀ x : Fin 5, x = 0 ∨ x = a ∨ x = a + a ∨ x = a + a + a ∨ x = a + a + a + a := by decide
    have ha0 : (⟨k.val, k.val_lt⟩ : Fin 5) ≠ 0 :=
      fun h0 ↦ hk ((ZMod.val_eq_zero k).mp (congrArg Fin.val h0))
    set a : Fin 5 := ⟨k.val, k.val_lt⟩
    have h1 : t.toFun a = t.toFun 0 := by simpa using hstep 0
    have h2 : t.toFun (a + a) = t.toFun 0 := (hstep a).trans h1
    have h3 : t.toFun (a + a + a) = t.toFun 0 := (hstep (a + a)).trans h2
    have h4 : t.toFun (a + a + a + a) = t.toFun 0 := (hstep (a + a + a)).trans h3
    intro x
    rcases hreach a ha0 x with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro hconst
    refine TupleSum.ext (funext fun x ↦ ?_)
    rw [smul_tupleSum_toFun, hconst _, hconst x]

/-- Each nontrivial rotation `DihedralGroup.r k` (`k ≠ 0`) of `cycleGraph 5` fixes `1` tuple in
`TupleSum (Fin 5) n` if `5 ∣ n` and `0` otherwise. -/
theorem card_fixedBy_autCycleFive_rot (n : ℕ) {k : ZMod 5} (hk : k ≠ 0) :
    Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
      (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r k))) =
      if 5 ∣ n then 1 else 0 := by
  split_ifs with h5
  · rcases h5 with ⟨q, rfl⟩
    let t₀ : TupleSum (Fin 5) (5 * q) := ⟨fun _ ↦ q, by rw [sum_fin5]; ring⟩
    let e : MulAction.fixedBy (TupleSum (Fin 5) (5 * q))
        (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r k)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨t₀, (fixedBy_rot_iff_const hk t₀).mpr fun _ ↦ rfl⟩
        left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext (TupleSum.ext (funext fun x ↦ by
          have hconst := (fixedBy_rot_iff_const hk t).mp ht
          have hsum := t.sum_eq
          rw [sum_fin5, hconst 1, hconst 2, hconst 3, hconst 4] at hsum
          have h0 : t.toFun 0 = q := by omega
          exact ((hconst x).trans h0).symm))
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  · have : IsEmpty (MulAction.fixedBy (TupleSum (Fin 5) n)
        (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r k))) :=
      ⟨fun ⟨t, ht⟩ ↦ by
        have hconst := (fixedBy_rot_iff_const hk t).mp ht
        have hsum := t.sum_eq
        rw [sum_fin5, hconst 1, hconst 2, hconst 3, hconst 4] at hsum
        exact h5 ⟨t.toFun 0, by omega⟩⟩
    exact Nat.card_of_isEmpty

private lemma refl_pair_sum_aux (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (i + 1) = (m + 1) * (m + 2) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hd : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
    rcases hd with ⟨a, ha⟩
    have hb : (m + 2) * (m + 3) = 2 * (a + m + 2) := by nlinarith
    rw [ha, hb]
    omega

private lemma refl_count_even {n : ℕ} (h2 : 2 ∣ n) :
    (n / 2 + 1) * (n / 2 + 2) / 2 = (n ^ 2 + 6 * n + 8) / 8 := by
  rcases h2 with ⟨m, rfl⟩
  have h1 : 2 * m / 2 = m := Nat.mul_div_right m (by omega)
  rw [h1]
  have hd : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
  rcases hd with ⟨q, hq⟩
  have hnum : (2 * m) ^ 2 + 6 * (2 * m) + 8 = 8 * q := by nlinarith
  rw [hq, hnum]
  omega

private lemma refl_count_odd {n : ℕ} (h2 : ¬ 2 ∣ n) :
    (n / 2 + 1) * (n / 2 + 2) / 2 = (n ^ 2 + 4 * n + 3) / 8 := by
  have hm : n = 2 * (n / 2) + 1 := by omega
  set m := n / 2
  have hd : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
  rcases hd with ⟨q, hq⟩
  have hnum : n ^ 2 + 4 * n + 3 = 8 * q := by nlinarith
  rw [hq, hnum]
  omega

/-- Exact divisibility by `8` in the reflection fixed-point formula for even `n`. -/
theorem eight_dvd_refl_even {n : ℕ} (h2 : 2 ∣ n) : 8 ∣ n ^ 2 + 6 * n + 8 := by
  rcases h2 with ⟨m, rfl⟩
  have hd : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
  rcases hd with ⟨q, hq⟩
  exact ⟨q, by nlinarith⟩

/-- Exact divisibility by `8` in the reflection fixed-point formula for odd `n`. -/
theorem eight_dvd_refl_odd {n : ℕ} (h2 : ¬ 2 ∣ n) : 8 ∣ n ^ 2 + 4 * n + 3 := by
  have hm : n = 2 * (n / 2) + 1 := by omega
  set m := n / 2
  have hd : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
  rcases hd with ⟨q, hq⟩
  exact ⟨q, by nlinarith⟩

private lemma fixedBy_sr_zero_card (n : ℕ) :
    Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
      (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr 0))) =
      (n / 2 + 1) * (n / 2 + 2) / 2 := by
  let S := Σ j : Fin (n / 2 + 1), Fin (j.val + 1)
  have hcardS : Fintype.card S = (n / 2 + 1) * (n / 2 + 2) / 2 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_range (fun i ↦ i + 1)]
    exact refl_pair_sum_aux (n / 2)
  have hfix_iff : ∀ t : TupleSum (Fin 5) n,
      t ∈ MulAction.fixedBy (TupleSum (Fin 5) n)
        (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr 0)) ↔
      t.toFun 1 = t.toFun 4 ∧ t.toFun 2 = t.toFun 3 := by
    intro t
    rw [MulAction.mem_fixedBy]
    have hinv : (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr 0)).symm =
        autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr 0) := by
      rw [relIso_symm_eq_inv, ← map_inv, DihedralGroup.inv_sr]
    constructor
    · intro h
      have h1 := congrArg (fun s : TupleSum (Fin 5) n ↦ s.toFun 1) h
      have h2 := congrArg (fun s : TupleSum (Fin 5) n ↦ s.toFun 2) h
      rw [smul_tupleSum_toFun, hinv, autCycleGraphFiveMulEquivDihedral_symm_sr] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h14, h23⟩
      refine TupleSum.ext (funext fun x ↦ ?_)
      rw [smul_tupleSum_toFun, hinv, autCycleGraphFiveMulEquivDihedral_symm_sr]
      fin_cases x
      · rfl
      · exact h14.symm
      · exact h23.symm
      · exact h23
      · exact h14
  have hbound : ∀ t : TupleSum (Fin 5) n,
      t.toFun 1 = t.toFun 4 → t.toFun 2 = t.toFun 3 → t.toFun 1 + t.toFun 2 < n / 2 + 1 := by
    intro t h14 h23
    have hsum := t.sum_eq
    rw [sum_fin5, ← h14, ← h23] at hsum
    omega
  let e : MulAction.fixedBy (TupleSum (Fin 5) n)
      (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr 0)) ≃ S :=
    { toFun := fun ⟨t, ht⟩ ↦
        ⟨⟨t.toFun 1 + t.toFun 2, hbound t ((hfix_iff t).mp ht).1 ((hfix_iff t).mp ht).2⟩,
          ⟨t.toFun 1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun ⟨j, x⟩ ↦
        let f : Fin 5 → ℕ
          | 0 => n - 2 * j.val
          | 1 => x.val
          | 2 => j.val - x.val
          | 3 => j.val - x.val
          | 4 => x.val
        have hj : j.val ≤ n / 2 := Nat.lt_succ_iff.mp j.isLt
        have hx : x.val ≤ j.val := Nat.lt_succ_iff.mp x.isLt
        ⟨⟨f, by rw [sum_fin5]; dsimp [f]; omega⟩, (hfix_iff _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨t, ht⟩ ↦ by
        have hpair := (hfix_iff t).mp ht
        have hsum := t.sum_eq
        rw [sum_fin5, ← hpair.1, ← hpair.2] at hsum
        refine Subtype.ext (TupleSum.ext (funext fun i ↦ ?_))
        fin_cases i <;> dsimp <;> omega
      right_inv := fun ⟨j, x⟩ ↦ by
        have hx : x.val ≤ j.val := Nat.lt_succ_iff.mp x.isLt
        refine Sigma.ext (Fin.ext (by dsimp; omega)) ?_
        exact Fin.heq_ext_iff (by dsimp; omega) |>.mpr rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hcardS]

/-- Each reflection `DihedralGroup.sr k` of `cycleGraph 5` fixes
`(n ^ 2 + 6 * n + 8) / 8` tuples in `TupleSum (Fin 5) n` when `n` is even and
`(n ^ 2 + 4 * n + 3) / 8` when `n` is odd. -/
theorem card_fixedBy_autCycleFive_refl (n : ℕ) (k : ZMod 5) :
    Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
      (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr k))) =
      if 2 ∣ n then (n ^ 2 + 6 * n + 8) / 8 else (n ^ 2 + 4 * n + 3) / 8 := by
  have hconj : ∃ r : ZMod 5,
      DihedralGroup.r r * DihedralGroup.sr 0 * (DihedralGroup.r r)⁻¹ = DihedralGroup.sr k := by
    have hz : (0 - (-3 * k) + -(-3 * k) : ZMod 5) = k := by revert k; decide
    refine ⟨-3 * k, ?_⟩
    rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, hz]
  obtain ⟨r, hr⟩ := hconj
  let g := autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r r)
  let s0 := autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr 0)
  let sk := autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr k)
  have hsk : g * s0 * g⁻¹ = sk := by
    change autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r r) *
      autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr 0) *
      (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r r))⁻¹ = _
    rw [← map_inv, ← map_mul, ← map_mul, hr]
  let e : MulAction.fixedBy (TupleSum (Fin 5) n) sk ≃
      MulAction.fixedBy (TupleSum (Fin 5) n) s0 :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨g⁻¹ • t, by
        rw [MulAction.mem_fixedBy] at ht ⊢
        calc s0 • g⁻¹ • t = (g⁻¹ * (g * s0 * g⁻¹)) • t := by simp [mul_smul]
          _ = (g⁻¹ * sk) • t := by rw [hsk]
          _ = g⁻¹ • sk • t := mul_smul _ _ _
          _ = g⁻¹ • t := by rw [ht]⟩
      invFun := fun ⟨t, ht⟩ ↦ ⟨g • t, by
        rw [MulAction.mem_fixedBy] at ht ⊢
        calc sk • g • t = (g * s0 * g⁻¹) • g • t := by rw [hsk]
          _ = g • s0 • t := by simp [mul_smul]
          _ = g • t := by rw [ht]⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨t, _⟩ ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr e, fixedBy_sr_zero_card]
  split_ifs with h2
  · exact refl_count_even h2
  · exact refl_count_odd h2

end FixedPoints

/-! ### 3. Corollary 7.8 and the Kolenbrander–Stroud–Wu floor formula -/

section CorollarySevenEight

/-- Ten times the number of isomorphism classes of reseminant graphs on `n + 5` vertices equals
the sum of fixed-point counts over `cycleGraph 5 ≃g cycleGraph 5` ($\cong D_{10}$). -/
theorem ten_mul_card_reseminantIsoClass (n : ℕ) :
    10 * Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      (n + 4).choose n + (if 5 ∣ n then 4 else 0) +
        (if 2 ∣ n then (5 * n ^ 2 + 30 * n + 40) / 8 else (5 * n ^ 2 + 20 * n + 15) / 8) := by
  classical
  have : Fintype (cycleGraph 5 ≃g cycleGraph 5) :=
    Fintype.ofEquiv (DihedralGroup 5) autCycleGraphFiveMulEquivDihedral.symm.toEquiv
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (cycleGraph 5 ≃g cycleGraph 5) (TupleSum (Fin 5) n)
  have horb : Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      Fintype.card (MulAction.orbitRel.Quotient (cycleGraph 5 ≃g cycleGraph 5)
        (TupleSum (Fin 5) n)) := by
    rw [card_reseminantIsoClass_eq_card_orbits isBaseGraph_cycleGraph_five n,
      Nat.card_eq_fintype_card]
  have hGcard : Fintype.card (cycleGraph 5 ≃g cycleGraph 5) = 10 := by
    rw [← Nat.card_eq_fintype_card, natCard_aut_cycleGraph_five]
  rw [horb, mul_comm 10, ← hGcard, ← hburn]
  have hsum : (∑ σ : cycleGraph 5 ≃g cycleGraph 5,
        Fintype.card (MulAction.fixedBy (TupleSum (Fin 5) n) σ)) =
      ∑ g : DihedralGroup 5,
        Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
          (autCycleGraphFiveMulEquivDihedral.symm g)) := by
    refine (Fintype.sum_equiv autCycleGraphFiveMulEquivDihedral.symm.toEquiv _ _ fun g ↦ ?_).symm
    exact Nat.card_eq_fintype_card
  rw [hsum]
  have hsplit : ∑ g : DihedralGroup 5,
        Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
          (autCycleGraphFiveMulEquivDihedral.symm g)) =
      (∑ k : ZMod 5, Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
        (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r k)))) +
      (∑ k : ZMod 5, Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
        (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr k)))) := by
    let eD : ZMod 5 ⊕ ZMod 5 ≃ DihedralGroup 5 :=
      { toFun := Sum.elim DihedralGroup.r DihedralGroup.sr
        invFun := fun | .r k => .inl k | .sr k => .inr k
        left_inv := fun | .inl _ => rfl | .inr _ => rfl
        right_inv := fun | .r _ => rfl | .sr _ => rfl }
    rw [← Equiv.sum_comp eD, Fintype.sum_sum_type]
    rfl
  rw [hsplit]
  have hrot : ∑ k : ZMod 5, Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
        (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r k))) =
      (n + 4).choose n + (if 5 ∣ n then 4 else 0) := by
    have h0 : autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.r 0) = 1 := by
      rw [DihedralGroup.r_zero, map_one]
    have hfin : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [hfin]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
      show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
      show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
      show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
      show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
      or_self, not_false_eq_true]
    rw [h0, card_fixedBy_autCycleFive_one,
      card_fixedBy_autCycleFive_rot n (show (1 : ZMod 5) ≠ 0 by decide),
      card_fixedBy_autCycleFive_rot n (show (2 : ZMod 5) ≠ 0 by decide),
      card_fixedBy_autCycleFive_rot n (show (3 : ZMod 5) ≠ 0 by decide),
      card_fixedBy_autCycleFive_rot n (show (4 : ZMod 5) ≠ 0 by decide)]
    split_ifs <;> omega
  have hrefl : ∑ k : ZMod 5, Nat.card (MulAction.fixedBy (TupleSum (Fin 5) n)
        (autCycleGraphFiveMulEquivDihedral.symm (DihedralGroup.sr k))) =
      if 2 ∣ n then (5 * n ^ 2 + 30 * n + 40) / 8 else (5 * n ^ 2 + 20 * n + 15) / 8 := by
    simp_rw [card_fixedBy_autCycleFive_refl]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    split_ifs with h2
    · obtain ⟨q, hq⟩ := eight_dvd_refl_even h2
      have h5q : 5 * n ^ 2 + 30 * n + 40 = 8 * (5 * q) := by linarith
      rw [hq, h5q]; omega
    · obtain ⟨q, hq⟩ := eight_dvd_refl_odd h2
      have h5q : 5 * n ^ 2 + 20 * n + 15 = 8 * (5 * q) := by linarith
      rw [hq, h5q]; omega
  rw [hrot, hrefl]

/-- Exact `ℕ` formula for the number of isomorphism classes of reseminant graphs on `n + 5`
vertices when `2 ∣ n` and `5 ∣ n`. -/
theorem card_reseminantIsoClass_even_dvd_five {n : ℕ} (h2 : 2 ∣ n) (h5 : 5 ∣ n) :
    Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n + 4 + (5 * n ^ 2 + 30 * n + 40) / 8) / 10 := by
  have h := ten_mul_card_reseminantIsoClass n
  simp only [h2, h5, ↓reduceIte] at h
  omega

/-- Exact `ℕ` formula for the number of isomorphism classes of reseminant graphs on `n + 5`
vertices when `2 ∣ n` and `¬ 5 ∣ n`. -/
theorem card_reseminantIsoClass_even_not_dvd_five {n : ℕ} (h2 : 2 ∣ n) (h5 : ¬ 5 ∣ n) :
    Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n + (5 * n ^ 2 + 30 * n + 40) / 8) / 10 := by
  have h := ten_mul_card_reseminantIsoClass n
  simp only [h2, h5, ↓reduceIte, add_zero] at h
  omega

/-- Exact `ℕ` formula for the number of isomorphism classes of reseminant graphs on `n + 5`
vertices when `¬ 2 ∣ n` and `5 ∣ n`. -/
theorem card_reseminantIsoClass_odd_dvd_five {n : ℕ} (h2 : ¬ 2 ∣ n) (h5 : 5 ∣ n) :
    Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n + 4 + (5 * n ^ 2 + 20 * n + 15) / 8) / 10 := by
  have h := ten_mul_card_reseminantIsoClass n
  simp only [h2, h5, ↓reduceIte] at h
  omega

/-- Exact `ℕ` formula for the number of isomorphism classes of reseminant graphs on `n + 5`
vertices when `¬ 2 ∣ n` and `¬ 5 ∣ n`. -/
theorem card_reseminantIsoClass_odd_not_dvd_five {n : ℕ} (h2 : ¬ 2 ∣ n) (h5 : ¬ 5 ∣ n) :
    Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n + (5 * n ^ 2 + 20 * n + 15) / 8) / 10 := by
  have h := ten_mul_card_reseminantIsoClass n
  simp only [h2, h5, ↓reduceIte, add_zero] at h
  omega

private lemma card_reseminantIsoClass_rat_even_aux {n : ℕ} (h2 : 2 ∣ n) :
    (10 : ℚ) * Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n : ℚ) + (if 5 ∣ n then 4 else 0) +
        (5 * (n : ℚ) ^ 2 + 30 * n + 40) / 8 := by
  have h := ten_mul_card_reseminantIsoClass n
  simp only [h2, ↓reduceIte] at h
  obtain ⟨q, hq⟩ := eight_dvd_refl_even h2
  have h5q : 5 * n ^ 2 + 30 * n + 40 = 8 * (5 * q) := by linarith
  rw [show (5 * n ^ 2 + 30 * n + 40) / 8 = 5 * q by rw [h5q]; omega] at h
  have hq' : (10 : ℚ) * Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n : ℚ) + (if 5 ∣ n then 4 else 0) + 5 * q := by
    split_ifs at h ⊢ <;> exact_mod_cast h
  have h5q' : (5 : ℚ) * (n : ℚ) ^ 2 + 30 * n + 40 = 8 * (5 * (q : ℚ)) := by exact_mod_cast h5q
  linarith

private lemma card_reseminantIsoClass_rat_odd_aux {n : ℕ} (h2 : ¬ 2 ∣ n) :
    (10 : ℚ) * Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n : ℚ) + (if 5 ∣ n then 4 else 0) +
        (5 * (n : ℚ) ^ 2 + 20 * n + 15) / 8 := by
  have h := ten_mul_card_reseminantIsoClass n
  simp only [h2, ↓reduceIte] at h
  obtain ⟨q, hq⟩ := eight_dvd_refl_odd h2
  have h5q : 5 * n ^ 2 + 20 * n + 15 = 8 * (5 * q) := by linarith
  rw [show (5 * n ^ 2 + 20 * n + 15) / 8 = 5 * q by rw [h5q]; omega] at h
  have hq' : (10 : ℚ) * Nat.card (ReseminantIsoClass (cycleGraph 5) n) =
      ((n + 4).choose n : ℚ) + (if 5 ∣ n then 4 else 0) + 5 * q := by
    split_ifs at h ⊢ <;> exact_mod_cast h
  have h5q' : (5 : ℚ) * (n : ℚ) ^ 2 + 20 * n + 15 = 8 * (5 * (q : ℚ)) := by exact_mod_cast h5q
  linarith

/-- Exact rational formula for the number of reseminant graphs on `n + 5` vertices when `2 ∣ n`
and `5 ∣ n`. -/
theorem card_reseminantIsoClass_rat_even_dvd_five {n : ℕ} (h2 : 2 ∣ n) (h5 : 5 ∣ n) :
    (Nat.card (ReseminantIsoClass (cycleGraph 5) n) : ℚ) =
      (((n + 4).choose n : ℚ) + 4 + (5 * (n : ℚ) ^ 2 + 30 * n + 40) / 8) / 10 := by
  have h := card_reseminantIsoClass_rat_even_aux h2; simp only [h5, ↓reduceIte] at h; linarith

/-- Exact rational formula for the number of reseminant graphs on `n + 5` vertices when `2 ∣ n`
and `¬ 5 ∣ n`. -/
theorem card_reseminantIsoClass_rat_even_not_dvd_five {n : ℕ} (h2 : 2 ∣ n) (h5 : ¬ 5 ∣ n) :
    (Nat.card (ReseminantIsoClass (cycleGraph 5) n) : ℚ) =
      (((n + 4).choose n : ℚ) + (5 * (n : ℚ) ^ 2 + 30 * n + 40) / 8) / 10 := by
  have h := card_reseminantIsoClass_rat_even_aux h2; simp only [h5, ↓reduceIte] at h; linarith

/-- Exact rational formula for the number of reseminant graphs on `n + 5` vertices when `¬ 2 ∣ n`
and `5 ∣ n`. -/
theorem card_reseminantIsoClass_rat_odd_dvd_five {n : ℕ} (h2 : ¬ 2 ∣ n) (h5 : 5 ∣ n) :
    (Nat.card (ReseminantIsoClass (cycleGraph 5) n) : ℚ) =
      (((n + 4).choose n : ℚ) + 4 + (5 * (n : ℚ) ^ 2 + 20 * n + 15) / 8) / 10 := by
  have h := card_reseminantIsoClass_rat_odd_aux h2; simp only [h5, ↓reduceIte] at h; linarith

/-- Exact rational formula for the number of reseminant graphs on `n + 5` vertices when `¬ 2 ∣ n`
and `¬ 5 ∣ n`. -/
theorem card_reseminantIsoClass_rat_odd_not_dvd_five {n : ℕ} (h2 : ¬ 2 ∣ n) (h5 : ¬ 5 ∣ n) :
    (Nat.card (ReseminantIsoClass (cycleGraph 5) n) : ℚ) =
      (((n + 4).choose n : ℚ) + (5 * (n : ℚ) ^ 2 + 20 * n + 15) / 8) / 10 := by
  have h := card_reseminantIsoClass_rat_odd_aux h2; simp only [h5, ↓reduceIte] at h; linarith

/-- Floor formula for the number of isomorphism classes of reseminant graphs on `n + 5` vertices:
$\lfloor n^4 / 240 + n^3 / 24 + 5 n^2 / 24 + (n / 16) (-1)^n + 25 n / 48 \rfloor + 1$. -/
theorem card_reseminantIsoClass_eq_floor (n : ℕ) :
    (Nat.card (ReseminantIsoClass (cycleGraph 5) n) : ℤ) =
      ⌊(n : ℚ) ^ 4 / 240 + (n : ℚ) ^ 3 / 24 + 5 * (n : ℚ) ^ 2 / 24 +
        (n : ℚ) / 16 * (-1 : ℚ) ^ n + 25 * (n : ℚ) / 48⌋ + 1 := by
  set C : ℕ := Nat.card (ReseminantIsoClass (cycleGraph 5) n)
  set X : ℚ := (n : ℚ) ^ 4 / 240 + (n : ℚ) ^ 3 / 24 + 5 * (n : ℚ) ^ 2 / 24 +
      (n : ℚ) / 16 * (-1 : ℚ) ^ n + 25 * (n : ℚ) / 48
  have hchoose : ((n + 4).choose n : ℚ) =
      ((n : ℚ) + 4) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) / 24 := by
    have hc : (24 : ℚ) * ((n + 4).choose n : ℚ) =
        ((n : ℚ) + 4) * ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) := by
      exact_mod_cast choose_four_formula n
    linarith
  suffices hbounds : ((C : ℤ) - 1 : ℚ) ≤ X ∧ X < ((C : ℤ) : ℚ) by
    have hfl : ⌊X⌋ = (C : ℤ) - 1 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hbounds.1,
      by rw [show (((C : ℤ) - 1 : ℤ) : ℚ) + 1 = ((C : ℤ) : ℚ) by push_cast; ring]; exact hbounds.2⟩
    omega
  by_cases h2 : 2 ∣ n
  · have hpow : (-1 : ℚ) ^ n = 1 := by rcases h2 with ⟨m, rfl⟩; rw [pow_mul]; norm_num
    by_cases h5 : 5 ∣ n
    · have hC := card_reseminantIsoClass_rat_even_dvd_five h2 h5; change (C : ℚ) = _ at hC
      have hdiff : X = (C : ℚ) - 1 := by dsimp [X]; rw [hpow, hC, hchoose]; ring
      constructor <;> push_cast <;> linarith
    · have hC := card_reseminantIsoClass_rat_even_not_dvd_five h2 h5; change (C : ℚ) = _ at hC
      have hdiff : X = (C : ℚ) - 3 / 5 := by dsimp [X]; rw [hpow, hC, hchoose]; ring
      constructor <;> push_cast <;> linarith
  · have hpow : (-1 : ℚ) ^ n = -1 :=
      (Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])).neg_one_pow
    by_cases h5 : 5 ∣ n
    · have hC := card_reseminantIsoClass_rat_odd_dvd_five h2 h5; change (C : ℚ) = _ at hC
      have hdiff : X = (C : ℚ) - 11 / 16 := by dsimp [X]; rw [hpow, hC, hchoose]; ring
      constructor <;> push_cast <;> linarith
    · have hC := card_reseminantIsoClass_rat_odd_not_dvd_five h2 h5; change (C : ℚ) = _ at hC
      have hdiff : X = (C : ℚ) - 23 / 80 := by dsimp [X]; rw [hpow, hC, hchoose]; ring
      constructor <;> push_cast <;> linarith

end CorollarySevenEight

end Papers.arxiv_2011_10403
