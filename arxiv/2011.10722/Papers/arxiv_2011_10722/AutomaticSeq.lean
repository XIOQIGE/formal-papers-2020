module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coons and James Evans, "A sequential
   view of self--similar measures, or, What the ghosts of Mahler and Cantor can teach us about
   dimension", arXiv:2011.10722 (v1), https://arxiv.org/abs/2011.10722v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.Intervals
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Missing-Digit Automatic Sequences and Digit Generating Polynomials

For an integer base `q ≥ 2` and a finite digit set `A ⊆ {0, …, q - 1}` containing `0`, Michael
Coons and James Evans (`arXiv:2011.10722v1`,
`CoonsEvansIFSghostarXiv.tex`) associate to the missing-digit
attractor `F ⊆ [0, 1]` a `q`-uniform substitution `ϱ_f` (`digitMorphism`), its finite `0`–`1` word
iterates `ϱ_f^k(1)` (`digitIterWord`), the `q`-automatic binary fixed-point sequence `f = ϱ_f^∞(1)`
(`digitSeq`), and the digit polynomial `p_f(z) = ∑_{a ∈ A} z^a` (`digitPoly`).

All results in this module are proved under standard Lean axioms, including:

1. **Uniform substitution and run-length gap words**: `0 ↦ 0^q`, the indicator and gap-string
   representations of `ϱ_f(1)` along `A.sort (· ≤ ·)`, and prolongability of `ϱ_f` at `true` when
   `0 ∈ A`.
2. **Automaticity, self-similarity, prefix coherence, and `q`-ary digit characterization**:
   `q`-automaticity of `f`, the base-`q` recurrence `f(q m + r) = [r ∈ A] f(m)`, agreement of
   `ϱ_f^k(1)` with `f` on `{0, …, q^k - 1}`, and `f(n) = 1 ↔ ∀ d ∈ Nat.digits q n, d ∈ A`.
3. **Finite generating polynomial product identity**: for all `k : ℕ`,
   `∑_{j < q^k} f(j) X^j = ∏_{ℓ < k} p_f(X^{q^ℓ})` in `ℤ[X]`, scalar evaluation over arbitrary
   commutative rings, and the prefix-sum count `∑_{j < q^k} f(j) = |A|^k`.
4. **Middle-thirds Cantor sequence (`q = 3`, `A = {0, 2}`)**: `3`-automaticity, ternary missing-`1`
   characterization, `p_c(X) = 1 + X^2`, and the explicit prefix words `ϱ_c^k(1)` for `0 ≤ k ≤ 3`.

## Main declarations

- `digitMorphism`, `wordBlock_digitMorphism_false`, `getElem_wordBlock_digitMorphism_true`,
  `wordBlock_digitMorphism_true_eq_gaps`, `isProlongable_digitMorphism`.
- `digitIterWord`, `length_digitIterWord`, `digitIterWord_zero`, `digitIterWord_one_eq_gaps`.
- `digitSeq`, `digitSeq_eq_if_fixedPoint`, `digitSeq_zero`, `digitSeq_eq_zero_or_one`,
  `digitSeq_le_one`.
- `digitPoly`, `coeff_digitPoly`, `support_digitPoly`, `support_digitPoly_lt`,
  `eval_map_digitPoly`, `eval_zero_digitPoly`, `eval_one_digitPoly`, `one_le_eval_map_digitPoly`,
  `pos_eval_map_digitPoly`.
- `isAutomatic_digitSeq`, `digitSeq_mul_add`, `digitSeq_mul_add_eq_mul`, `getElem_digitIterWord`,
  `digitIterWord_isPrefix_succ`, `digitSeq_eq_one_iff_digits`, `digitSeq_eq_zero_iff_digits`.
- `sum_range_pow_digitSeq_poly`, `sum_range_pow_digitSeq_mul_pow`, `sum_range_pow_digitSeq`.
- `cantorMorphism`, `cantorSeq`, `cantorPoly`, `cantorPoly_eq`, `isAutomatic_cantorSeq`,
  `cantorSeq_eq_one_iff_notMem_digits`, `cantor_digitIterWord_zero`, `cantor_digitIterWord_one`,
  `cantor_digitIterWord_two`, `cantor_digitIterWord_three`.

## Source correspondence

- Section 1 (`CoonsEvansIFSghostarXiv.tex`, lines 129–155,
  , ): `cantorMorphism`, `cantorSeq`, `cantorPoly`,
  `cantorPoly_eq`, `isAutomatic_cantorSeq`, `cantorSeq_eq_one_iff_notMem_digits`,
  `cantor_digitIterWord_zero`, `cantor_digitIterWord_one`, `cantor_digitIterWord_two`,
  `cantor_digitIterWord_three`, `cantor_sum_range_pow_poly`.
- Section 2 (`CoonsEvansIFSghostarXiv.tex`, lines 176–186):
  `digitMorphism`, `wordBlock_digitMorphism_false`, `getElem_wordBlock_digitMorphism_true`,
  `wordBlock_digitMorphism_true_eq_gaps`, `isProlongable_digitMorphism`, `digitIterWord`,
  `digitIterWord_one_eq_gaps`, `digitSeq`, `isAutomatic_digitSeq`, `digitSeq_eq_one_iff_digits`,
  `digitPoly`, `eval_zero_digitPoly`, `eval_one_digitPoly`.
- Section 3 (`CoonsEvansIFSghostarXiv.tex`, lines 209–225):
  `sum_range_pow_digitSeq`, `sum_range_pow_digitSeq_poly`, `sum_range_pow_digitSeq_mul_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2011_10722

/-! ### 1. Uniform substitution `ϱ_f`, finite iterates `ϱ_f^k(1)`, sequence `f`, and `p_f` -/

section Definitions

/-- The `q`-uniform substitution `ϱ_f` on `Bool` associated to a base-`q` digit set `A`, mapping
`false` (`0`) to `false^q` (`0^q`) and sending `true` (`1`) at digit `d : Fin q` to
`decide ((d : ℕ) ∈ A)`. -/
def digitMorphism (q : ℕ) (A : Finset ℕ) : TauCeti.UniformMorphism q Bool where
  block b d := b && decide ((d : ℕ) ∈ A)

/-- Definitional unfolding of `digitMorphism`. -/
theorem digitMorphism_def (q : ℕ) (A : Finset ℕ) :
    digitMorphism q A = ⟨fun b d ↦ b && decide ((d : ℕ) ∈ A)⟩ := (rfl)

/-- Block-transition rule of `digitMorphism`. -/
@[simp, grind =]
theorem digitMorphism_block (q : ℕ) (A : Finset ℕ) (b : Bool) (d : Fin q) :
    (digitMorphism q A).block b d = (b && decide ((d : ℕ) ∈ A)) := (rfl)

/-- Under `digitMorphism q A`, the symbol `false` expands to the all-`false` block `false^q`
(`0 ↦ 0^q`). -/
@[simp, grind =]
theorem wordBlock_digitMorphism_false (q : ℕ) (A : Finset ℕ) :
    (digitMorphism q A).wordBlock false = List.replicate q false := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- For `r < q`, the `r`-th entry of `(digitMorphism q A).wordBlock true` is `decide (r ∈ A)`. -/
theorem getElem_wordBlock_digitMorphism_true {q : ℕ} (A : Finset ℕ) {r : ℕ} (hr : r < q) :
    ((digitMorphism q A).wordBlock true)[r]'
      (((digitMorphism q A).length_wordBlock true).symm ▸ hr) = decide (r ∈ A) := by
  simp

private lemma map_decide_mem_ico_eq_gaps (a : ℕ) (L : List ℕ) (q : ℕ)
    (hsort : List.Pairwise (· < ·) (a :: L)) (hlt : ∀ x ∈ a :: L, x < q) :
    (List.Ico a q).map (fun r ↦ decide (r ∈ a :: L)) =
      (true :: ((a :: L).zip L).flatMap
        fun p ↦ List.replicate (p.2 - (p.1 + 1)) false ++ [true]) ++
        List.replicate (q - 1 - (a :: L).getLast (List.cons_ne_nil a L)) false := by
  induction L generalizing a with
  | nil =>
    have haq : a < q := hlt a List.mem_cons_self
    have hico : List.Ico a q = a :: List.Ico (a + 1) q := List.Ico.eq_cons haq
    rw [hico, List.map_cons]
    simp only [List.mem_singleton, decide_true, List.zip_nil_right, List.flatMap_nil,
      List.singleton_append, List.getLast_singleton, List.cons.injEq, true_and]
    have hfalse :
        (List.Ico (a + 1) q).map (fun r ↦ decide (r = a)) =
          (List.Ico (a + 1) q).map (fun _ ↦ false) := by
      refine List.map_congr_left fun r hr ↦ ?_
      have har : a + 1 ≤ r := (List.Ico.mem.mp hr).1
      exact decide_eq_false (by omega)
    rw [hfalse, List.map_const', List.Ico.length]
    congr 1
    omega
  | cons b L' ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hab_all, hsort'⟩
    have hab : a < b := hab_all b List.mem_cons_self
    have hbq : b < q := hlt b (List.mem_cons_of_mem a List.mem_cons_self)
    have hlt' : ∀ x ∈ b :: L', x < q := fun x hx ↦ hlt x (List.mem_cons_of_mem a hx)
    have hsplit : List.Ico a q = List.Ico a b ++ List.Ico b q :=
      (List.Ico.append_consecutive (by omega) (by omega)).symm
    have hico_ab : List.Ico a b = a :: List.Ico (a + 1) b := List.Ico.eq_cons hab
    have hmid :
        (List.Ico (a + 1) b).map (fun r ↦ decide (r ∈ a :: b :: L')) =
          List.replicate (b - (a + 1)) false := by
      have hcongr :
          (List.Ico (a + 1) b).map (fun r ↦ decide (r ∈ a :: b :: L')) =
            (List.Ico (a + 1) b).map (fun _ ↦ false) := by
        refine List.map_congr_left fun r hr ↦ ?_
        rcases List.Ico.mem.mp hr with ⟨har, hrb⟩
        refine decide_eq_false fun hmem ↦ ?_
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · omega
        · rcases List.mem_cons.mp hmem' with rfl | hmem''
          · omega
          · have hbr : b < r := (List.pairwise_cons.mp hsort').1 r hmem''
            omega
      rw [hcongr, List.map_const', List.Ico.length]
    have hright :
        (List.Ico b q).map (fun r ↦ decide (r ∈ a :: b :: L')) =
          (List.Ico b q).map (fun r ↦ decide (r ∈ b :: L')) := by
      refine List.map_congr_left fun r hr ↦ ?_
      have hbr : b ≤ r := (List.Ico.mem.mp hr).1
      have hra : r ≠ a := by omega
      simp [hra]
    rw [hsplit, List.map_append, hico_ab, List.map_cons, hmid, hright, ih b hsort' hlt']
    simp only [List.mem_cons, true_or, decide_true, List.zip_cons_cons, List.flatMap_cons,
      List.getLast_cons (List.cons_ne_nil b L'), List.cons_append, List.nil_append,
      List.append_assoc]

private lemma sort_le_eq_zero_cons_and_getLast {A : Finset ℕ} (h0 : 0 ∈ A) :
    ∃ L : List ℕ,
      A.sort (· ≤ ·) = 0 :: L ∧
        List.Pairwise (· < ·) (0 :: L) ∧
        (0 :: L).getLast (List.cons_ne_nil 0 L) = A.max' ⟨0, h0⟩ := by
  have hne_list : A.sort (· ≤ ·) ≠ [] := by
    intro hnil
    have hmem : 0 ∈ A.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 h0
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  obtain ⟨a, L, haL⟩ := List.exists_cons_of_ne_nil hne_list
  have hpw_le : List.Pairwise (· ≤ ·) (a :: L) := haL ▸ A.pairwise_sort (· ≤ ·)
  have hnd : (a :: L).Nodup := haL ▸ A.sort_nodup (· ≤ ·)
  have hpw_lt : List.Pairwise (· < ·) (a :: L) :=
    hpw_le.imp₂ (fun x y hle hne ↦ lt_of_le_of_ne hle hne) hnd
  have h0_mem : 0 ∈ a :: L := haL ▸ (Finset.mem_sort (· ≤ ·)).2 h0
  obtain rfl : a = 0 := by
    rcases List.mem_cons.mp h0_mem with h | h
    · exact h.symm
    · exact absurd ((List.pairwise_cons.mp hpw_lt).1 0 h) (Nat.not_lt_zero _)
  refine ⟨L, haL, hpw_lt, ?_⟩
  have hg_mem_A : (0 :: L).getLast (List.cons_ne_nil 0 L) ∈ A :=
    (Finset.mem_sort (· ≤ ·)).1 (haL.symm ▸ List.getLast_mem (List.cons_ne_nil 0 L))
  refine le_antisymm (Finset.le_max' A _ hg_mem_A)
    (Finset.max'_le A ⟨0, h0⟩ _ fun x hx ↦ ?_)
  have hx_list : x ∈ 0 :: L := haL ▸ (Finset.mem_sort (· ≤ ·)).2 hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx_list
  rw [List.getLast_eq_getElem]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
  · simp [heq]
  · exact le_of_lt (List.pairwise_iff_getElem.mp hpw_lt i ((0 :: L).length - 1) hi (by simp) hlt)

/-- **Gap-string run-length representation of `ϱ_f(1)`**: enumerating `A.sort (· ≤ ·)` for
`0 ∈ A ⊆ {0, …, q - 1}` as `0 = a_1 < a_2 < ⋯ < a_m ≤ q - 1`, `(digitMorphism q A).wordBlock true`
equals `true 0^{a_2 - (a_1 + 1)} true ⋯ true 0^{q - 1 - a_m}` (with `0` represented by `false`). -/
theorem wordBlock_digitMorphism_true_eq_gaps {q : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    (digitMorphism q A).wordBlock true =
      (true :: ((A.sort (· ≤ ·)).zip (A.sort (· ≤ ·)).tail).flatMap
        fun p ↦ List.replicate (p.2 - (p.1 + 1)) false ++ [true]) ++
        List.replicate (q - 1 - A.max' ⟨0, h0⟩) false := by
  obtain ⟨L, haL, hpw_lt, hlast⟩ := sort_le_eq_zero_cons_and_getLast h0
  have hlt : ∀ x ∈ 0 :: L, x < q := fun x hx ↦
    Finset.mem_range.mp (hA ((Finset.mem_sort (· ≤ ·)).1 (haL.symm ▸ hx)))
  have hwb :
      (digitMorphism q A).wordBlock true =
        (List.Ico 0 q).map (fun r ↦ decide (r ∈ 0 :: L)) := by
    rw [List.Ico.zero_bot]
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ ↦ ?_
    rw [getElem_wordBlock_digitMorphism_true A (by simpa using hr₁), List.getElem_map,
      List.getElem_range]
    congr 1
    exact propext ((Finset.mem_sort (· ≤ ·)).symm.trans (by rw [haL]))
  rw [hwb, map_decide_mem_ico_eq_gaps 0 L q hpw_lt hlt, haL, List.tail_cons, hlast]

/-- When `0 ∈ A` and `q ≠ 0`, `digitMorphism q A` is prolongable at `true` (`1 ↦ 1⋯`). -/
theorem isProlongable_digitMorphism {q : ℕ} [NeZero q] {A : Finset ℕ} (h0 : 0 ∈ A) :
    (digitMorphism q A).IsProlongable true := by
  simp [h0]

/-- The `k`-th finite `0`–`1` word iterate `ϱ_f^k(1)` of length `q ^ k` associated to `(q, A)`. -/
def digitIterWord (q : ℕ) (A : Finset ℕ) (k : ℕ) : List ℕ :=
  ((digitMorphism q A).iterWord true k).map fun b ↦ if b then 1 else 0

/-- Definitional unfolding of `digitIterWord`. -/
theorem digitIterWord_def (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    digitIterWord q A k =
      ((digitMorphism q A).iterWord true k).map fun b ↦ if b then 1 else 0 := (rfl)

/-- Every `k`-th word iterate `digitIterWord q A k` has length `q ^ k`. -/
@[simp, grind =]
theorem length_digitIterWord (q : ℕ) (A : Finset ℕ) (k : ℕ) :
    (digitIterWord q A k).length = q ^ k := by
  simp [digitIterWord_def]

/-- The `0`-th word iterate `ϱ_f^0(1)` is `[1]`. -/
@[simp, grind =]
theorem digitIterWord_zero (q : ℕ) (A : Finset ℕ) :
    digitIterWord q A 0 = [1] := by
  simp [digitIterWord_def]

/-- Run-length gap-string representation of the first `0`–`1` iterate `ϱ_f^1(1)` along
`A.sort (· ≤ ·)` for `0 ∈ A ⊆ {0, …, q - 1}`:
`1 0^{a_2 - (a_1 + 1)} 1 ⋯ 1 0^{q - 1 - a_m}`. -/
theorem digitIterWord_one_eq_gaps {q : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) :
    digitIterWord q A 1 =
      (1 :: ((A.sort (· ≤ ·)).zip (A.sort (· ≤ ·)).tail).flatMap
        fun p ↦ List.replicate (p.2 - (p.1 + 1)) 0 ++ [1]) ++
        List.replicate (q - 1 - A.max' ⟨0, h0⟩) 0 := by
  rw [digitIterWord_def, TauCeti.UniformMorphism.iterWord_one,
    wordBlock_digitMorphism_true_eq_gaps hA h0]
  simp [List.map_flatMap]

/-- The binary sequence `f : ℕ → ℕ` taking values in `{0, 1}` defined for `q ≠ 0` by coding the
infinite fixed point `(digitMorphism q A).fixedPoint true` via `true ↦ 1` and `false ↦ 0` (and `0`
when `q = 0`). -/
def digitSeq (q : ℕ) (A : Finset ℕ) (n : ℕ) : ℕ :=
  if hq0 : q = 0 then 0
  else
    have _ : NeZero q := ⟨hq0⟩
    if (digitMorphism q A).fixedPoint true n then 1 else 0

/-- Definitional unfolding of `digitSeq`. -/
theorem digitSeq_def (q : ℕ) (A : Finset ℕ) (n : ℕ) :
    digitSeq q A n =
      if hq0 : q = 0 then 0
      else
        have _ : NeZero q := ⟨hq0⟩
        if (digitMorphism q A).fixedPoint true n then 1 else 0 := (rfl)

/-- For `[NeZero q]`, `digitSeq q A n` is the `0`–`1` coding of
`(digitMorphism q A).fixedPoint true n`. -/
theorem digitSeq_eq_if_fixedPoint (q : ℕ) [NeZero q] (A : Finset ℕ) (n : ℕ) :
    digitSeq q A n = if (digitMorphism q A).fixedPoint true n then 1 else 0 := by
  simp [digitSeq_def, NeZero.ne q]

/-- Degenerate base `q = 0` value of `digitSeq`. -/
@[simp, grind =]
theorem digitSeq_zero_left (A : Finset ℕ) (n : ℕ) : digitSeq 0 A n = 0 := (rfl)

/-- At `n = 0` with `[NeZero q]`, `digitSeq q A 0 = 1`. -/
@[simp, grind =]
theorem digitSeq_zero (q : ℕ) [NeZero q] (A : Finset ℕ) : digitSeq q A 0 = 1 := by
  simp [digitSeq_eq_if_fixedPoint]

/-- At `n = 0` for any nonzero base `q ≠ 0`, `digitSeq q A 0 = 1`. -/
theorem digitSeq_zero_of_ne_zero {q : ℕ} (hq : q ≠ 0) (A : Finset ℕ) :
    digitSeq q A 0 = 1 := by
  have _ : NeZero q := ⟨hq⟩
  exact digitSeq_zero q A

/-- Every value of `digitSeq q A` is `0` or `1`. -/
theorem digitSeq_eq_zero_or_one (q : ℕ) (A : Finset ℕ) (n : ℕ) :
    digitSeq q A n = 0 ∨ digitSeq q A n = 1 := by
  rw [digitSeq_def]
  split_ifs <;> simp

/-- Every value of `digitSeq q A` is bounded above by `1`. -/
theorem digitSeq_le_one (q : ℕ) (A : Finset ℕ) (n : ℕ) : digitSeq q A n ≤ 1 := by
  rcases digitSeq_eq_zero_or_one q A n with h | h <;> omega

/-- The digit polynomial `p_f(X) = ∑_{a ∈ A} X^a ∈ ℤ[X]` associated to a finite digit set `A`. -/
noncomputable def digitPoly (A : Finset ℕ) : ℤ[X] :=
  ∑ a ∈ A, Polynomial.X ^ a

/-- Definitional unfolding of `digitPoly`. -/
theorem digitPoly_def (A : Finset ℕ) :
    digitPoly A = ∑ a ∈ A, Polynomial.X ^ a := (rfl)

/-- The `n`-th coefficient of `digitPoly A` is the indicator of `n ∈ A`. -/
@[simp, grind =]
theorem coeff_digitPoly (A : Finset ℕ) (n : ℕ) :
    (digitPoly A).coeff n = if n ∈ A then 1 else 0 := by
  rw [digitPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  by_cases hn : n ∈ A
  · rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro b _ hbn
      simp [Ne.symm hbn]
    · intro hnot
      exact absurd hn hnot
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hnb : n ≠ b := fun h ↦ hn (h ▸ hb)
    simp [hnb]

/-- The support of `digitPoly A` is `A`. -/
@[simp, grind =]
theorem support_digitPoly (A : Finset ℕ) : (digitPoly A).support = A := by
  ext n
  simp [Polynomial.mem_support_iff]

/-- Every exponent in `(digitPoly A).support` is strictly less than `q` when
`A ⊆ Finset.range q`. -/
theorem support_digitPoly_lt {q : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range q) {n : ℕ}
    (hn : n ∈ (digitPoly A).support) : n < q := by
  rw [support_digitPoly] at hn
  exact Finset.mem_range.mp (hA hn)

/-- Evaluating `digitPoly A` at `x : ℤ` yields `∑ a ∈ A, x ^ a`. -/
theorem eval_digitPoly (A : Finset ℕ) (x : ℤ) :
    (digitPoly A).eval x = ∑ a ∈ A, x ^ a := by
  rw [digitPoly_def]
  change Polynomial.evalRingHom x (∑ a ∈ A, Polynomial.X ^ a) = _
  rw [map_sum]
  simp

/-- Evaluating `digitPoly A` mapped into any ring `R` at `x : R` yields `∑ a ∈ A, x ^ a`. -/
@[simp, grind =]
theorem eval_map_digitPoly {R : Type*} [Ring R] (A : Finset ℕ) (x : R) :
    ((digitPoly A).map (Int.castRingHom R)).eval x = ∑ a ∈ A, x ^ a := by
  rw [digitPoly_def, Polynomial.eval_map]
  change Polynomial.eval₂AddMonoidHom (Int.castRingHom R) x (∑ a ∈ A, Polynomial.X ^ a) = _
  rw [map_sum]
  simp

/-- When `0 ∈ A`, `(digitPoly A).eval 0 = 1`. -/
theorem eval_zero_digitPoly {A : Finset ℕ} (h0 : 0 ∈ A) :
    (digitPoly A).eval 0 = 1 := by
  rw [eval_digitPoly, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb0
    exact zero_pow hb0
  · intro hnot
    exact absurd h0 hnot

/-- Evaluating `digitPoly A` at `1` gives `(A.card : ℤ)` (`p_f(1) = m`). -/
@[simp, grind =]
theorem eval_one_digitPoly (A : Finset ℕ) :
    (digitPoly A).eval 1 = (A.card : ℤ) := by
  simp [eval_digitPoly]

/-- For `0 ∈ A` and `x ∈ [0, 1]`, `1 ≤ p_f(x)` over `ℝ`. -/
theorem one_le_eval_map_digitPoly {A : Finset ℕ} (h0 : 0 ∈ A) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ((digitPoly A).map (Int.castRingHom ℝ)).eval x := by
  rw [eval_map_digitPoly]
  calc
    (1 : ℝ) = x ^ 0 := (pow_zero x).symm
    _ ≤ ∑ a ∈ A, x ^ a := Finset.single_le_sum (fun a _ ↦ pow_nonneg hx.1 a) h0

/-- For `0 ∈ A` and `x ∈ [0, 1]`, `0 < p_f(x)` over `ℝ`. -/
theorem pos_eval_map_digitPoly {A : Finset ℕ} (h0 : 0 ∈ A) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < ((digitPoly A).map (Int.castRingHom ℝ)).eval x :=
  lt_of_lt_of_le zero_lt_one (one_le_eval_map_digitPoly h0 hx)

end Definitions

/-! ### 2. Automaticity, prefix iterates, recurrence, and `q`-ary digit characterization -/

section AutomaticityAndDigits

/-- For `2 ≤ q`, the binary sequence `digitSeq q A` is `q`-automatic. -/
theorem isAutomatic_digitSeq {q : ℕ} (hq : 2 ≤ q) (A : Finset ℕ) :
    @TauCeti.IsAutomatic q ⟨by omega⟩ ℕ (digitSeq q A) := by
  have _ : NeZero q := ⟨by omega⟩
  have heq :
      digitSeq q A =
        fun n ↦ (fun b ↦ if b then 1 else 0) ((digitMorphism q A).fixedPoint true n) := by
    ext n
    exact digitSeq_eq_if_fixedPoint q A n
  rw [heq]
  exact (digitMorphism q A).isAutomatic_map_fixedPoint true (fun b ↦ if b then 1 else 0)

/-- **Base-`q` self-similarity recurrence** of `digitSeq`: for `2 ≤ q`, `0 ∈ A`, `m : ℕ`, and
`r < q`, `digitSeq q A (q * m + r) = if r ∈ A then digitSeq q A m else 0`. -/
theorem digitSeq_mul_add {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (m : ℕ) {r : ℕ}
    (hr : r < q) :
    digitSeq q A (q * m + r) = if r ∈ A then digitSeq q A m else 0 := by
  have _ : NeZero q := ⟨by omega⟩
  let d : Fin q := ⟨r, hr⟩
  have hstep := (isProlongable_digitMorphism h0).fixedPoint_mul_add hq d m
  rw [digitSeq_eq_if_fixedPoint, digitSeq_eq_if_fixedPoint]
  change (if (digitMorphism q A).fixedPoint true (q * m + d) then 1 else 0) = _
  rw [hstep, digitMorphism_block]
  by_cases hrA : r ∈ A <;> simp [d, hrA]

/-- Multiplicative indicator form of `digitSeq_mul_add`: for `2 ≤ q`, `0 ∈ A`, `m : ℕ`, and
`r < q`, `digitSeq q A (q * m + r) = digitSeq q A m * (if r ∈ A then 1 else 0)`. -/
theorem digitSeq_mul_add_eq_mul {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (m : ℕ)
    {r : ℕ} (hr : r < q) :
    digitSeq q A (q * m + r) = digitSeq q A m * (if r ∈ A then 1 else 0) := by
  rw [digitSeq_mul_add hq h0 m hr]
  split_ifs <;> simp

/-- Multiplying the index by `q` preserves `digitSeq q A` when `2 ≤ q` and `0 ∈ A`. -/
theorem digitSeq_mul {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (m : ℕ) :
    digitSeq q A (q * m) = digitSeq q A m := by
  simpa [h0] using digitSeq_mul_add hq h0 m (show 0 < q by omega)

/-- Every entry `(digitIterWord q A k)[n]` (`n < q ^ k`) of the `k`-th word iterate `ϱ_f^k(1)`
agrees with the infinite sequence `digitSeq q A n` when `2 ≤ q` and `0 ∈ A`. -/
theorem getElem_digitIterWord {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (k : ℕ) {n : ℕ}
    (hn : n < q ^ k) :
    (digitIterWord q A k)[n]'((length_digitIterWord q A k).symm ▸ hn) = digitSeq q A n := by
  have _ : NeZero q := ⟨by omega⟩
  have hn_iter : n < ((digitMorphism q A).iterWord true k).length := by simpa using hn
  simp only [digitIterWord_def, List.getElem_map]
  rw [(isProlongable_digitMorphism h0).getElem_iterWord hq k hn_iter, digitSeq_eq_if_fixedPoint]

/-- For `2 ≤ q` and `0 ∈ A`, `digitIterWord q A k` is `(List.range (q ^ k)).map (digitSeq q A)`. -/
theorem digitIterWord_eq_map_range {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (k : ℕ) :
    digitIterWord q A k = (List.range (q ^ k)).map (digitSeq q A) := by
  refine List.ext_getElem (by simp) fun n hn₁ _ ↦ ?_
  rw [getElem_digitIterWord hq h0 k (by simpa using hn₁), List.getElem_map, List.getElem_range]

/-- Prefix monotonicity of `digitIterWord`: for `2 ≤ q`, `0 ∈ A`, and `k₁ ≤ k₂`,
`digitIterWord q A k₁` is a prefix of `digitIterWord q A k₂`. -/
theorem digitIterWord_isPrefix_of_le {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    digitIterWord q A k₁ <+: digitIterWord q A k₂ := by
  have _ : NeZero q := ⟨by omega⟩
  exact ((isProlongable_digitMorphism h0).iterWord_isPrefix_of_le hq hk).map
    (fun b ↦ if b then 1 else 0)

/-- Consecutive word iterates `ϱ_f^k(1)` form a prefix chain:
`digitIterWord q A k <+: digitIterWord q A (k + 1)` for `2 ≤ q` and `0 ∈ A`. -/
theorem digitIterWord_isPrefix_succ {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (k : ℕ) :
    digitIterWord q A k <+: digitIterWord q A (k + 1) :=
  digitIterWord_isPrefix_of_le hq h0 (Nat.le_succ k)

/-- **Base-`q` missing-digit characterization of `digitSeq`**: for `2 ≤ q` and `0 ∈ A`,
`digitSeq q A n = 1` if and only if every canonical base-`q` digit of `n` belongs to `A`. -/
theorem digitSeq_eq_one_iff_digits {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (n : ℕ) :
    digitSeq q A n = 1 ↔ ∀ d ∈ Nat.digits q n, d ∈ A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [digitSeq_zero_of_ne_zero (show q ≠ 0 by omega)]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hdiv_lt : n / q < n := Nat.div_lt_self hn_pos hq
      have hmod_lt : n % q < q := Nat.mod_lt n (by omega)
      have hrec : digitSeq q A n = if n % q ∈ A then digitSeq q A (n / q) else 0 := by
        conv_lhs => rw [← Nat.div_add_mod n q]
        exact digitSeq_mul_add hq h0 (n / q) hmod_lt
      rw [Nat.digits_def' hq hn_pos, hrec]
      by_cases hrem : n % q ∈ A
      · simp [hrem, ih (n / q) hdiv_lt]
      · simp [hrem]

/-- Complementary characterization: for `2 ≤ q` and `0 ∈ A`, `digitSeq q A n = 0` if and only if
some canonical base-`q` digit of `n` lies outside `A`. -/
theorem digitSeq_eq_zero_iff_digits {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q) (h0 : 0 ∈ A) (n : ℕ) :
    digitSeq q A n = 0 ↔ ∃ d ∈ Nat.digits q n, d ∉ A := by
  rcases digitSeq_eq_zero_or_one q A n with h | h
  · simp only [h, true_iff]
    have hne : digitSeq q A n ≠ 1 := by omega
    have hnot := (digitSeq_eq_one_iff_digits hq h0 n).not.mp hne
    push Not at hnot
    exact hnot
  · simp only [h, one_ne_zero, false_iff]
    push Not
    exact (digitSeq_eq_one_iff_digits hq h0 n).mp h

end AutomaticityAndDigits

/-! ### 3. Finite sum and partial generating polynomial product identity -/

section GeneratingProduct

private lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (q m : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.range (q * m), g j =
      ∑ i ∈ Finset.range m, ∑ r ∈ Finset.range q, g (q * i + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Partial generating polynomial product identity**: for `2 ≤ q`, `A ⊆ Finset.range q`,
`0 ∈ A`, and `k : ℕ`,
`∑_{j < q^k} f(j) X^j = ∏_{ℓ < k} p_f(X^{q^ℓ})` in `ℤ[X]`. -/
theorem sum_range_pow_digitSeq_poly {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    ∑ j ∈ Finset.range (q ^ k), Polynomial.C (digitSeq q A j : ℤ) * Polynomial.X ^ j =
      ∏ ℓ ∈ Finset.range k, (digitPoly A).comp (Polynomial.X ^ (q ^ ℓ)) := by
  induction k with
  | zero =>
    simp [digitSeq_zero_of_ne_zero (show q ≠ 0 by omega)]
  | succ k ih =>
    have hpow : q ^ (k + 1) = q * q ^ k := by rw [pow_succ, mul_comm]
    have hfilter : (Finset.range q).filter (· ∈ A) = A := by
      ext r
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hr ↦ ⟨hA hr, hr⟩⟩
    have hinner_poly :
        ∑ r ∈ Finset.range q, (if r ∈ A then (Polynomial.X : ℤ[X]) ^ r else 0) = digitPoly A := by
      rw [← Finset.sum_filter, hfilter, digitPoly_def]
    rw [hpow, sum_range_mul_eq q (q ^ k)]
    have hsplit :
        (∑ m ∈ Finset.range (q ^ k), ∑ r ∈ Finset.range q,
            Polynomial.C (digitSeq q A (q * m + r) : ℤ) * Polynomial.X ^ (q * m + r)) =
          (∑ m ∈ Finset.range (q ^ k),
              Polynomial.C (digitSeq q A m : ℤ) * (Polynomial.X ^ q) ^ m) *
            digitPoly A := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← hinner_poly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < q := Finset.mem_range.mp hr
      rw [digitSeq_mul_add hq h0 m hr_lt, pow_add, pow_mul]
      split_ifs <;> simp [mul_assoc]
    have hcomp_sum :
        ∑ m ∈ Finset.range (q ^ k),
            Polynomial.C (digitSeq q A m : ℤ) * (Polynomial.X ^ q) ^ m =
          (∑ m ∈ Finset.range (q ^ k),
              Polynomial.C (digitSeq q A m : ℤ) * Polynomial.X ^ m).comp
            (Polynomial.X ^ q) := by
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Polynomial.mul_comp]
    have hcomp_prod :
        (∏ ℓ ∈ Finset.range k, (digitPoly A).comp (Polynomial.X ^ (q ^ ℓ))).comp
            (Polynomial.X ^ q) =
          ∏ ℓ ∈ Finset.range k, (digitPoly A).comp (Polynomial.X ^ (q ^ (ℓ + 1))) := by
      change Polynomial.compRingHom (Polynomial.X ^ q) _ = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      change ((digitPoly A).comp (Polynomial.X ^ (q ^ ℓ))).comp (Polynomial.X ^ q) = _
      rw [Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul, ← pow_succ']
    rw [hsplit, hcomp_sum, ih, hcomp_prod, Finset.prod_range_succ']
    simp

/-- **Scalar generating-polynomial evaluation identity**: over any commutative ring `R` and at any
`z : R`, for `2 ≤ q`, `A ⊆ Finset.range q`, `0 ∈ A`, and `k : ℕ`,
`∑_{j < q^k} f(j) z^j = ∏_{ℓ < k} p_f(z^{q^ℓ})`. -/
theorem sum_range_pow_digitSeq_mul_pow {R : Type*} [CommRing R] {q : ℕ} {A : Finset ℕ}
    (hq : 2 ≤ q) (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) (z : R) :
    ∑ j ∈ Finset.range (q ^ k), (digitSeq q A j : R) * z ^ j =
      ∏ ℓ ∈ Finset.range k,
        ((digitPoly A).map (Int.castRingHom R)).eval (z ^ (q ^ ℓ)) := by
  let φ : ℤ[X] →+* R :=
    (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (Int.castRingHom R))
  have hpoly := congrArg φ (sum_range_pow_digitSeq_poly hq hA h0 k)
  rw [map_sum, map_prod] at hpoly
  have hlhs :
      (∑ j ∈ Finset.range (q ^ k),
          φ (Polynomial.C (digitSeq q A j : ℤ) * Polynomial.X ^ j)) =
        ∑ j ∈ Finset.range (q ^ k), (digitSeq q A j : R) * z ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [φ]
  have hrhs :
      (∏ ℓ ∈ Finset.range k, φ ((digitPoly A).comp (Polynomial.X ^ (q ^ ℓ)))) =
        ∏ ℓ ∈ Finset.range k,
          ((digitPoly A).map (Int.castRingHom R)).eval (z ^ (q ^ ℓ)) := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp [φ, Polynomial.map_comp, Polynomial.eval_comp]
  rw [← hlhs, ← hrhs]
  exact hpoly

/-- **Prefix sum of `digitSeq` up to `q ^ k`**: for `2 ≤ q`, `A ⊆ Finset.range q`, `0 ∈ A`, and
`k : ℕ`, there are `|A|^k` ones among the first `q ^ k` entries of `digitSeq q A`. -/
theorem sum_range_pow_digitSeq {q : ℕ} {A : Finset ℕ} (hq : 2 ≤ q)
    (hA : A ⊆ Finset.range q) (h0 : 0 ∈ A) (k : ℕ) :
    ∑ j ∈ Finset.range (q ^ k), digitSeq q A j = A.card ^ k := by
  have hZ := sum_range_pow_digitSeq_mul_pow hq hA h0 k (1 : ℤ)
  simp only [one_pow, mul_one, eval_map_digitPoly, Finset.sum_const, nsmul_eq_mul,
    Finset.prod_const, Finset.card_range] at hZ
  exact_mod_cast hZ

end GeneratingProduct

/-! ### 4. Middle-thirds Cantor sequence specialization (`q = 3`, `A = {0, 2}`) -/

section CantorSequence

/-- The `3`-uniform Cantor substitution `ϱ_c` (`1 ↦ 101`, `0 ↦ 000`). -/
def cantorMorphism : TauCeti.UniformMorphism 3 Bool :=
  digitMorphism 3 {0, 2}

/-- Definitional unfolding of `cantorMorphism`. -/
theorem cantorMorphism_def : cantorMorphism = digitMorphism 3 {0, 2} := (rfl)

/-- Under `cantorMorphism`, `true` expands to `[true, false, true]` (`1 ↦ 101`). -/
@[simp, grind =]
theorem wordBlock_cantorMorphism_true :
    cantorMorphism.wordBlock true = [true, false, true] := by
  rw [cantorMorphism_def, TauCeti.UniformMorphism.wordBlock_def]
  decide

/-- Under `cantorMorphism`, `false` expands to `[false, false, false]` (`0 ↦ 000`). -/
@[simp, grind =]
theorem wordBlock_cantorMorphism_false :
    cantorMorphism.wordBlock false = [false, false, false] := by
  simp [cantorMorphism_def]

/-- The **Cantor sequence** `c(n) = digitSeq 3 {0, 2} n`, the `3`-automatic `{0, 1}`-valued fixed
point `ϱ_c^∞(1)`. -/
def cantorSeq (n : ℕ) : ℕ :=
  digitSeq 3 {0, 2} n

/-- Definitional unfolding of `cantorSeq`. -/
theorem cantorSeq_def (n : ℕ) : cantorSeq n = digitSeq 3 {0, 2} n := (rfl)

/-- Value of `cantorSeq` at `0`. -/
@[simp, grind =]
theorem cantorSeq_zero : cantorSeq 0 = 1 := by
  simp [cantorSeq_def]

/-- Every entry of `cantorSeq` is `0` or `1`. -/
theorem cantorSeq_eq_zero_or_one (n : ℕ) : cantorSeq n = 0 ∨ cantorSeq n = 1 :=
  digitSeq_eq_zero_or_one 3 {0, 2} n

/-- The digit polynomial `p_c(X) = digitPoly {0, 2} ∈ ℤ[X]` of the Cantor sequence. -/
noncomputable def cantorPoly : ℤ[X] :=
  digitPoly {0, 2}

/-- Definitional unfolding of `cantorPoly`. -/
theorem cantorPoly_def : cantorPoly = digitPoly {0, 2} := (rfl)

/-- Explicit formula `cantorPoly = 1 + X ^ 2`. -/
theorem cantorPoly_eq : cantorPoly = 1 + Polynomial.X ^ 2 := by
  rw [cantorPoly_def, digitPoly_def, Finset.sum_pair (by decide)]
  simp

/-- Evaluating `cantorPoly` at `1` gives the Mahler eigenvalue `λ_c = 2`. -/
@[simp, grind =]
theorem eval_one_cantorPoly : cantorPoly.eval 1 = 2 := by
  simp [cantorPoly_def]

/-- The Cantor sequence `cantorSeq` is `3`-automatic. -/
theorem isAutomatic_cantorSeq : TauCeti.IsAutomatic 3 cantorSeq :=
  isAutomatic_digitSeq (by decide) {0, 2}

/-- **Ternary characterization of the Cantor sequence**: `cantorSeq n = 1` if and only if the
canonical base-`3` expansion `Nat.digits 3 n` contains no `1`. -/
theorem cantorSeq_eq_one_iff_notMem_digits (n : ℕ) :
    cantorSeq n = 1 ↔ 1 ∉ Nat.digits 3 n := by
  rw [cantorSeq_def, digitSeq_eq_one_iff_digits (by decide) (by simp) n]
  constructor
  · intro hall h1
    have hmem := hall 1 h1
    simp at hmem
  · intro hnot d hd
    have hd_lt : d < 3 := Nat.digits_lt_base (by decide) hd
    have hd_ne : d ≠ 1 := fun h ↦ hnot (h ▸ hd)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Complementary ternary characterization: `cantorSeq n = 0` if and only if
`1 ∈ Nat.digits 3 n`. -/
theorem cantorSeq_eq_zero_iff_mem_digits (n : ℕ) :
    cantorSeq n = 0 ↔ 1 ∈ Nat.digits 3 n := by
  rcases cantorSeq_eq_zero_or_one n with h | h
  · simp only [h, true_iff]
    have hne : cantorSeq n ≠ 1 := by omega
    have hnot := (cantorSeq_eq_one_iff_notMem_digits n).not.mp hne
    push Not at hnot
    exact hnot
  · simp only [h, one_ne_zero, false_iff]
    exact (cantorSeq_eq_one_iff_notMem_digits n).mp h

/-- Zeroth Cantor word iterate `ϱ_c^0(1) = [1]`. -/
theorem cantor_digitIterWord_zero : digitIterWord 3 {0, 2} 0 = [1] :=
  digitIterWord_zero 3 {0, 2}

/-- First Cantor word iterate `ϱ_c^1(1) = [1, 0, 1]`. -/
theorem cantor_digitIterWord_one : digitIterWord 3 {0, 2} 1 = [1, 0, 1] := by
  rw [digitIterWord_def, TauCeti.UniformMorphism.iterWord_one, ← cantorMorphism_def,
    wordBlock_cantorMorphism_true]
  rfl

/-- Second Cantor word iterate `ϱ_c^2(1) = [1, 0, 1, 0, 0, 0, 1, 0, 1]`. -/
theorem cantor_digitIterWord_two :
    digitIterWord 3 {0, 2} 2 = [1, 0, 1, 0, 0, 0, 1, 0, 1] := by
  rw [digitIterWord_def, TauCeti.UniformMorphism.iterWord_succ,
    TauCeti.UniformMorphism.iterWord_one, ← cantorMorphism_def]
  simp

/-- Third Cantor word iterate `ϱ_c^3(1)` of length `27`. -/
theorem cantor_digitIterWord_three :
    digitIterWord 3 {0, 2} 3 =
      [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       1, 0, 1, 0, 0, 0, 1, 0, 1] := by
  rw [digitIterWord_def, TauCeti.UniformMorphism.iterWord_succ,
    TauCeti.UniformMorphism.iterWord_succ, TauCeti.UniformMorphism.iterWord_one,
    ← cantorMorphism_def]
  simp

/-- Partial generating polynomial product identity for the Cantor sequence:
`∑_{j < 3^k} c(j) X^j = ∏_{ℓ < k} (1 + X^{2 · 3^ℓ})` in `ℤ[X]`. -/
theorem cantor_sum_range_pow_poly (k : ℕ) :
    ∑ j ∈ Finset.range (3 ^ k), Polynomial.C (cantorSeq j : ℤ) * Polynomial.X ^ j =
      ∏ ℓ ∈ Finset.range k, (1 + (Polynomial.X : ℤ[X]) ^ (2 * 3 ^ ℓ)) := by
  have hsub : ({0, 2} : Finset ℕ) ⊆ Finset.range 3 := by decide
  have h0 : 0 ∈ ({0, 2} : Finset ℕ) := by simp
  simp only [cantorSeq_def]
  rw [sum_range_pow_digitSeq_poly (by decide) hsub h0 k]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [← cantorPoly_def, cantorPoly_eq]
  simp [Polynomial.add_comp, ← pow_mul, mul_comm]

end CantorSequence

end Papers.arxiv_2011_10722
