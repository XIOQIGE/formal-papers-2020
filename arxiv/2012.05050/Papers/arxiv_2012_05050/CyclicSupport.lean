module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Ma, Jinquan Luo, "MDS Symbol-Pair
   Codes from Repeated-Root Cyclic Codes", arXiv:2012.05050 (v1),
   https://arxiv.org/abs/2012.05050. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05050.SymbolPairPreliminaries

/-!
# Coordinate Supports, Shift Invariance, and 1-Block / 2-Block Cyclic Classifications

This module establishes the coordinate-support transition formulas, constacyclic and cyclic shift
invariance of Hamming and symbol-pair weights, and the 1-block and 2-block support classifications
for codewords of symbol-pair weight `w_H + 1` or `w_H + 2` used in Section 3 of Ma and Luo
(`arXiv:2012.05050v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2012.05050».wordSupport`,
  `Papers.«arxiv-2012.05050».symbolPairWeight_eq_hammingNorm_add_card_zero_succ`,
  `Papers.«arxiv-2012.05050».symbolPairWeight_eq_hammingNorm_add_card_ne_zero_succ`.
* `Papers.«arxiv-2012.05050».hammingNorm_constacyclicShiftEquiv_pow`
  (along with specializations `hammingNorm_constacyclicShiftEquiv`,
  `hammingNorm_cyclicShiftEquiv_pow`, and `hammingNorm_cyclicShift`),
  `Papers.«arxiv-2012.05050».symbolPairWeight_constacyclicShiftEquiv_pow`,
  `Papers.«arxiv-2012.05050».wordSupport_smul_of_ne_zero`.
* `Papers.«arxiv-2012.05050».exists_one_block_constacyclicShift_of_symbolPairWeight_eq_add_one`,
  `Papers.«arxiv-2012.05050».not_exists_mem_cyclicCodeOfGenPoly_symbolPairWeight_eq_add_one`,
  `Papers.«arxiv-2012.05050».exists_two_block_cyclicShift_of_symbolPairWeight_eq_add_two`.

## Source correspondence

* `main.tex`: Section 3 (lines 347–385, 535–742).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2012_05050

/-! ### Coordinate supports, boundary transitions, and shift/scalar invariance -/

section SupportAndTransitions

/-- The coordinate support finset `{i : Fin n | x i ≠ 0}` of a word `x : Fin n → α`. -/
def wordSupport {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional expansion of `wordSupport`. -/
theorem wordSupport_def {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) :
    wordSupport x = Finset.univ.filter fun i ↦ x i ≠ 0 := by rfl

/-- Membership in `wordSupport x`. -/
@[simp, grind =] theorem mem_wordSupport {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin n → α} {i : Fin n} : i ∈ wordSupport x ↔ x i ≠ 0 := by simp [wordSupport_def]

/-- The cardinality of `wordSupport x` equals `hammingNorm x`. -/
@[simp] theorem card_wordSupport_eq_hammingNorm {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) : (wordSupport x).card = hammingNorm x := by rfl

/-- Transition-count formula at `0 → nonzero` boundaries:
`w_p(x) = w_H(x) + |{i : Fin n | x_i = 0 ∧ x_{i+1} ≠ 0}|`. -/
theorem symbolPairWeight_eq_hammingNorm_add_card_zero_succ {n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (x : Fin n → α) :
    symbolPairWeight x =
      hammingNorm x +
        (Finset.univ.filter fun i : Fin n ↦
          x i = 0 ∧ x (TauCeti.cyclicShiftPerm n i) ≠ 0).card := by
  rw [symbolPairWeight_eq_card_filter, hammingNorm]
  have hunion :
      (Finset.univ.filter fun i : Fin n ↦
        (x i, x (TauCeti.cyclicShiftPerm n i)) ≠ (0, 0)) =
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin n ↦
          x i = 0 ∧ x (TauCeti.cyclicShiftPerm n i) ≠ 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq,
      Prod.mk.injEq]
    by_cases hxi : x i = 0 <;> simp [hxi]
  rw [hunion, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2.1)]

/-- Transition-count formula at `nonzero → 0` boundaries:
`w_p(x) = w_H(x) + |{i : Fin n | x_i ≠ 0 ∧ x_{i+1} = 0}|`. -/
theorem symbolPairWeight_eq_hammingNorm_add_card_ne_zero_succ {n : ℕ} {α : Type*} [Zero α]
    [DecidableEq α] (x : Fin n → α) :
    symbolPairWeight x =
      hammingNorm x +
        (Finset.univ.filter fun i : Fin n ↦
          x i ≠ 0 ∧ x (TauCeti.cyclicShiftPerm n i) = 0).card := by
  rw [symbolPairWeight_eq_card_filter, ← Equiv.hammingNorm_comp (TauCeti.cyclicShiftPerm n) x]
  have hunion :
      (Finset.univ.filter fun i : Fin n ↦
        (x i, x (TauCeti.cyclicShiftPerm n i)) ≠ (0, 0)) =
      (Finset.univ.filter fun i : Fin n ↦ x (TauCeti.cyclicShiftPerm n i) ≠ 0) ∪
        (Finset.univ.filter fun i : Fin n ↦
          x i ≠ 0 ∧ x (TauCeti.cyclicShiftPerm n i) = 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq,
      Prod.mk.injEq]
    by_cases hxi : x (TauCeti.cyclicShiftPerm n i) = 0 <;> simp [hxi]
  rw [hunion, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2.2)]; rfl

private lemma constacyclicShiftEquiv_ne_zero_iff {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (x : Fin n → R) (i : Fin n) :
    TauCeti.constacyclicShiftEquiv R n η x i ≠ 0 ↔
      x ((TauCeti.cyclicShiftPerm n).symm i) ≠ 0 := by
  rw [TauCeti.constacyclicShiftEquiv_apply]; split_ifs
  · exact not_congr (Units.mul_left_eq_zero η)
  · rfl

private lemma constacyclicShiftEquiv_pow_ne_zero_iff {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (m : ℕ) (x : Fin n → R) (i : Fin n) :
    (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x) i ≠ 0 ↔
      x (((TauCeti.cyclicShiftPerm n) ^ m).symm i) ≠ 0 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, constacyclicShiftEquiv_ne_zero_iff, ih]; rfl

private lemma constacyclicShiftEquiv_pow_eq_zero_iff {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (m : ℕ) (x : Fin n → R) (i : Fin n) :
    (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x) i = 0 ↔
      x (((TauCeti.cyclicShiftPerm n) ^ m).symm i) = 0 := by
  rw [← not_iff_not]; exact constacyclicShiftEquiv_pow_ne_zero_iff η m x i

/-- Support characterization under `m` iterations of `constacyclicShiftEquiv R n η`. -/
theorem mem_wordSupport_constacyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (η : Rˣ) (m : ℕ) (x : Fin n → R) (i : Fin n) :
    i ∈ wordSupport (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x) ↔
      ((TauCeti.cyclicShiftPerm n) ^ m).symm i ∈ wordSupport x := by
  rw [mem_wordSupport, mem_wordSupport]; exact constacyclicShiftEquiv_pow_ne_zero_iff η m x i

/-- `hammingNorm` is invariant under `((TauCeti.constacyclicShiftEquiv R n η) ^ m)`. -/
theorem hammingNorm_constacyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (η : Rˣ) (m : ℕ) (x : Fin n → R) :
    hammingNorm (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x) = hammingNorm x := by
  rw [← card_wordSupport_eq_hammingNorm, ← card_wordSupport_eq_hammingNorm]
  refine Finset.card_bij (fun i _ ↦ ((TauCeti.cyclicShiftPerm n) ^ m).symm i)
    (fun i hi ↦ (mem_wordSupport_constacyclicShiftEquiv_pow η m x i).mp hi)
    (fun _ _ _ _ h ↦ ((TauCeti.cyclicShiftPerm n) ^ m).symm.injective h)
    (fun j hj ↦ ⟨((TauCeti.cyclicShiftPerm n) ^ m) j, ?_, Equiv.symm_apply_apply _ j⟩)
  rwa [mem_wordSupport_constacyclicShiftEquiv_pow, Equiv.symm_apply_apply]

/-- `hammingNorm` is invariant under `TauCeti.constacyclicShiftEquiv R n η`. -/
theorem hammingNorm_constacyclicShiftEquiv {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (η : Rˣ) (x : Fin n → R) :
    hammingNorm (TauCeti.constacyclicShiftEquiv R n η x) = hammingNorm x := by
  simpa only [pow_one] using hammingNorm_constacyclicShiftEquiv_pow η 1 x

/-- `hammingNorm` is invariant under `TauCeti.constacyclicShift R n η`. -/
theorem hammingNorm_constacyclicShift {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (η : Rˣ) (x : Fin n → R) :
    hammingNorm (TauCeti.constacyclicShift R n η x) = hammingNorm x :=
  hammingNorm_constacyclicShiftEquiv η x

/-- `hammingNorm` is invariant under `((TauCeti.cyclicShiftEquiv R n) ^ m)`. -/
theorem hammingNorm_cyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (m : ℕ) (x : Fin n → R) :
    hammingNorm (((TauCeti.cyclicShiftEquiv R n) ^ m) x) = hammingNorm x := by
  rw [← TauCeti.constacyclicShiftEquiv_one]; exact hammingNorm_constacyclicShiftEquiv_pow 1 m x

/-- `hammingNorm` is invariant under `TauCeti.cyclicShift R n`. -/
theorem hammingNorm_cyclicShift {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (x : Fin n → R) : hammingNorm (TauCeti.cyclicShift R n x) = hammingNorm x := by
  rw [← TauCeti.constacyclicShift_one]; exact hammingNorm_constacyclicShift 1 x

private lemma symm_pow_cyclicShiftPerm_comm (n m : ℕ) (i : Fin n) :
    ((TauCeti.cyclicShiftPerm n) ^ m).symm (TauCeti.cyclicShiftPerm n i) =
      TauCeti.cyclicShiftPerm n (((TauCeti.cyclicShiftPerm n) ^ m).symm i) := by
  apply ((TauCeti.cyclicShiftPerm n) ^ m).injective; rw [Equiv.apply_symm_apply]
  change TauCeti.cyclicShiftPerm n i =
    (((TauCeti.cyclicShiftPerm n) ^ m) * (TauCeti.cyclicShiftPerm n) ^ 1)
      (((TauCeti.cyclicShiftPerm n) ^ m).symm i)
  rw [← pow_add, add_comm, pow_add, pow_one, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

private lemma pair_ne_zero_iff {α : Type*} [Zero α] (a b : α) :
    (a, b) ≠ (0, 0) ↔ a ≠ 0 ∨ b ≠ 0 := by rw [ne_eq, Prod.mk.injEq, not_and_or]

/-- `symbolPairWeight` is invariant under `((TauCeti.constacyclicShiftEquiv R n η) ^ m)`. -/
theorem symbolPairWeight_constacyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (η : Rˣ) (m : ℕ) (x : Fin n → R) :
    symbolPairWeight (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x) = symbolPairWeight x := by
  rw [symbolPairWeight_eq_card_filter, symbolPairWeight_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ ((TauCeti.cyclicShiftPerm n) ^ m).symm i)
    (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ ((TauCeti.cyclicShiftPerm n) ^ m).symm.injective h)
    (fun j hj ↦ ⟨((TauCeti.cyclicShiftPerm n) ^ m) j, ?_, Equiv.symm_apply_apply _ j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pair_ne_zero_iff] at hi ⊢
    rwa [constacyclicShiftEquiv_pow_ne_zero_iff, constacyclicShiftEquiv_pow_ne_zero_iff,
      symm_pow_cyclicShiftPerm_comm] at hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, pair_ne_zero_iff] at hj ⊢
    rwa [constacyclicShiftEquiv_pow_ne_zero_iff, constacyclicShiftEquiv_pow_ne_zero_iff,
      symm_pow_cyclicShiftPerm_comm, Equiv.symm_apply_apply]

/-- `symbolPairWeight` is invariant under `TauCeti.constacyclicShiftEquiv R n η`. -/
theorem symbolPairWeight_constacyclicShiftEquiv {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (η : Rˣ) (x : Fin n → R) :
    symbolPairWeight (TauCeti.constacyclicShiftEquiv R n η x) = symbolPairWeight x := by
  simpa only [pow_one] using symbolPairWeight_constacyclicShiftEquiv_pow η 1 x

/-- `symbolPairWeight` is invariant under `TauCeti.constacyclicShift R n η`. -/
theorem symbolPairWeight_constacyclicShift {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (η : Rˣ) (x : Fin n → R) :
    symbolPairWeight (TauCeti.constacyclicShift R n η x) = symbolPairWeight x :=
  symbolPairWeight_constacyclicShiftEquiv η x

/-- `symbolPairWeight` is invariant under `((TauCeti.cyclicShiftEquiv R n) ^ m)`. -/
theorem symbolPairWeight_cyclicShiftEquiv_pow {R : Type*} [Semiring R] [DecidableEq R]
    {n : ℕ} (m : ℕ) (x : Fin n → R) :
    symbolPairWeight (((TauCeti.cyclicShiftEquiv R n) ^ m) x) = symbolPairWeight x := by
  rw [← TauCeti.constacyclicShiftEquiv_one]; exact symbolPairWeight_constacyclicShiftEquiv_pow 1 m x

/-- `symbolPairWeight` is invariant under `TauCeti.cyclicShift R n`. -/
theorem symbolPairWeight_cyclicShift {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ}
    (x : Fin n → R) : symbolPairWeight (TauCeti.cyclicShift R n x) = symbolPairWeight x := by
  rw [← TauCeti.constacyclicShift_one]; exact symbolPairWeight_constacyclicShift 1 x

/-- Scaling by a nonzero scalar preserves `wordSupport`. -/
@[simp] theorem wordSupport_smul_of_ne_zero {F : Type*} [DivisionRing F] [DecidableEq F] {n : ℕ}
    {a : F} (ha : a ≠ 0) (x : Fin n → F) : wordSupport (a • x) = wordSupport x := by
  ext i; simp [mem_wordSupport, ha]

/-- Scaling by a nonzero scalar preserves `hammingNorm`. -/
theorem hammingNorm_smul_of_ne_zero {F : Type*} [DivisionRing F] [DecidableEq F] {n : ℕ}
    {a : F} (ha : a ≠ 0) (x : Fin n → F) : hammingNorm (a • x) = hammingNorm x := by
  rw [← card_wordSupport_eq_hammingNorm, ← card_wordSupport_eq_hammingNorm,
    wordSupport_smul_of_ne_zero ha]

/-- Scaling by a nonzero scalar preserves `symbolPairWeight`. -/
theorem symbolPairWeight_smul_of_ne_zero {F : Type*} [DivisionRing F] [DecidableEq F]
    {n : ℕ} {a : F} (ha : a ≠ 0) (x : Fin n → F) :
    symbolPairWeight (a • x) = symbolPairWeight x := by
  rw [symbolPairWeight_eq_card_filter, symbolPairWeight_eq_card_filter]
  congr 1; ext i; simp [Prod.mk.injEq, mul_eq_zero, ha]

end SupportAndTransitions

/-! ### 1-block and 2-block cyclic support classifications -/

section CyclicBlockClassifications

private lemma symm_pow_sub_apply_val {n : ℕ} [NeZero n] (j₀ i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ (n - j₀.1)).symm i : ℕ) = (j₀.1 + i.1) % n := by
  have hpos : 0 < n := NeZero.pos n
  let k : Fin n := ⟨(j₀.1 + i.1) % n, Nat.mod_lt _ hpos⟩
  have h : ((TauCeti.cyclicShiftPerm n) ^ (n - j₀.1)) k = i := by
    refine Fin.ext ?_
    have hpow : ∀ m (a : Fin n), (((TauCeti.cyclicShiftPerm n) ^ m) a : ℕ) = (a.1 + m) % n := by
      intro m; induction m with
      | zero => intro a; simp [Nat.mod_eq_of_lt a.2]
      | succ m ih =>
        intro a; rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih,
          Nat.mod_add_mod, Nat.add_assoc]
    rw [hpow, Nat.mod_add_mod, show j₀.1 + i.1 + (n - j₀.1) = i.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  exact congrArg (fun x ↦ (((TauCeti.cyclicShiftPerm n) ^ (n - j₀.1)).symm x : ℕ)) h.symm |>.trans
    (by rw [Equiv.symm_apply_apply])

private lemma card_filter_Ico_fin {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  refine Finset.card_bij
    (fun (i : Fin n) (hi : i ∈ Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < b) ↦
      (⟨i.1 - a, by have h := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (b - a)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
    (fun j _ ↦ ⟨⟨a + j.1, by have := j.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := j.2; omega⟩,
      Fin.ext (by dsimp; omega)⟩) |>.trans ?_
  simp

private lemma filter_downClosed_eq_filter_lt {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    {P : Fin n → Prop} [DecidablePred P]
    (hstep : ∀ t : ℕ, (hat : a ≤ t) → (htb : t + 1 < b) →
      ¬ P ⟨t, by omega⟩ → ¬ P ⟨t + 1, by omega⟩) :
    (Finset.univ.filter fun i : Fin n ↦ (a ≤ i.1 ∧ i.1 < b) ∧ P i) =
      Finset.univ.filter fun i : Fin n ↦
        a ≤ i.1 ∧
          i.1 < a + (Finset.univ.filter fun j : Fin n ↦ (a ≤ j.1 ∧ j.1 < b) ∧ P j).card := by
  set S := Finset.univ.filter fun j : Fin n ↦ (a ≤ j.1 ∧ j.1 < b) ∧ P j
  have hprop : ∀ t d : ℕ, (hat : a ≤ t) → (htd : t + d < b) →
      ¬ P ⟨t, by omega⟩ → ¬ P ⟨t + d, by omega⟩ := by
    intro t d hat; induction d with
    | zero => intro _ h0; simpa using h0
    | succ d ih =>
      intro hlt h0
      simpa [Nat.add_assoc] using hstep (t + d) (by omega) (by omega) (ih (by omega) h0)
  have hS_le : S.card ≤ b - a :=
    (Finset.card_le_card (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩)).trans_eq (card_filter_Ico_fin hab hbn)
  set T := Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < a + S.card
  have hT_card : T.card = S.card := by rw [card_filter_Ico_fin (by omega) (by omega)]; omega
  have hT_sub_S : T ⊆ S := by
    intro i hi; have hiT := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨hiT.1, by omega⟩, ?_⟩
    by_contra hnotP
    have hS_sub : S ⊆ Finset.univ.filter fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < i.1 := by
      intro j hj; have hjS := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjS.1.1, ?_⟩
      by_contra hge; push Not at hge
      have hno := hprop i.1 (j.1 - i.1) hiT.1 (by omega) hnotP
      have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rw [heq] at hno; exact hno hjS.2
    have hcard_lt : S.card ≤ i.1 - a :=
      (Finset.card_le_card hS_sub).trans_eq (card_filter_Ico_fin hiT.1 (by omega))
    omega
  exact (Finset.eq_of_subset_of_card_le hT_sub_S (hT_card ▸ le_rfl)).symm

private lemma exists_constacyclicShift_zero_ne_and_last_eq_zero
    {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ} [NeZero n] (η : Rˣ) {x : Fin n → R}
    (hpos : 0 < hammingNorm x) (hlt : hammingNorm x < n) :
    ∃ m : ℕ,
      (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x) ⟨0, NeZero.pos n⟩ ≠ 0 ∧
        (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x)
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = 0 := by
  have hge := hammingNorm_add_one_le_symbolPairWeight hpos hlt
  have htr := symbolPairWeight_eq_hammingNorm_add_card_zero_succ x
  obtain ⟨i₀, hi₀_mem⟩ :
      (Finset.univ.filter fun i : Fin n ↦
        x i = 0 ∧ x (TauCeti.cyclicShiftPerm n i) ≠ 0).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hi₀_prop := (Finset.mem_filter.mp hi₀_mem).2
  let j₀ : Fin n := TauCeti.cyclicShiftPerm n i₀; let m : ℕ := n - j₀.1
  refine ⟨m, ?_, ?_⟩
  · rw [constacyclicShiftEquiv_pow_ne_zero_iff]
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ m).symm ⟨0, NeZero.pos n⟩ = j₀ :=
      Fin.ext (by rw [symm_pow_sub_apply_val, add_zero, Nat.mod_eq_of_lt j₀.2])
    rw [hidx]; exact hi₀_prop.2
  · rw [constacyclicShiftEquiv_pow_eq_zero_iff]
    have hidx : ((TauCeti.cyclicShiftPerm n) ^ m).symm
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ = i₀ := by
      apply (TauCeti.cyclicShiftPerm n).injective; refine Fin.ext ?_
      rw [TauCeti.cyclicShiftPerm_apply_val, symm_pow_sub_apply_val]
      change (((j₀.1 + (n - 1)) % n + 1) % n) = j₀.1; have hpos_n := NeZero.pos n
      rw [Nat.mod_add_mod, show j₀.1 + (n - 1) + 1 = j₀.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
    rw [hidx]; exact hi₀_prop.1

/-- **1-block constacyclic support classification**: if `x : Fin n → R` over a semiring `R` with
unit `η : Rˣ` satisfies `0 < hammingNorm x < n` and `symbolPairWeight x = hammingNorm x + 1`, then
some constacyclic shift `x' = ((constacyclicShiftEquiv R n η) ^ m) x` has contiguous initial
support `wordSupport x' = {i : Fin n | i.1 < hammingNorm x}`. -/
theorem exists_one_block_constacyclicShift_of_symbolPairWeight_eq_add_one
    {R : Type*} [Semiring R] [DecidableEq R] {n : ℕ} (η : Rˣ) {x : Fin n → R}
    (hpos : 0 < hammingNorm x) (hlt : hammingNorm x < n)
    (hwt : symbolPairWeight x = hammingNorm x + 1) :
    ∃ m : ℕ,
      wordSupport (((TauCeti.constacyclicShiftEquiv R n η) ^ m) x) =
        Finset.univ.filter fun i : Fin n ↦ i.1 < hammingNorm x := by
  have hne_zero : NeZero n := ⟨by omega⟩
  obtain ⟨m, hy0_ne, hylast_zero⟩ := exists_constacyclicShift_zero_ne_and_last_eq_zero η hpos hlt
  let y : Fin n → R := ((TauCeti.constacyclicShiftEquiv R n η) ^ m) x
  refine ⟨m, ?_⟩
  have hy_norm : hammingNorm y = hammingNorm x := hammingNorm_constacyclicShiftEquiv_pow η m x
  have hy_S_card :
      (Finset.univ.filter fun i : Fin n ↦
        y i = 0 ∧ y (TauCeti.cyclicShiftPerm n i) ≠ 0).card = 1 := by
    have h := symbolPairWeight_eq_hammingNorm_add_card_zero_succ y
    have h2 : symbolPairWeight y = symbolPairWeight x :=
      symbolPairWeight_constacyclicShiftEquiv_pow η m x
    omega
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast_mem : lastIdx ∈ Finset.univ.filter fun i : Fin n ↦
      y i = 0 ∧ y (TauCeti.cyclicShiftPerm n i) ≠ 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hylast_zero, ?_⟩
    have hshift : TauCeti.cyclicShiftPerm n lastIdx = ⟨0, NeZero.pos n⟩ := by
      refine Fin.ext ?_; rw [TauCeti.cyclicShiftPerm_apply_val]
      change (n - 1 + 1) % n = 0; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [hshift]; exact hy0_ne
  have hstep : ∀ t : ℕ, (hat : 0 ≤ t) → (ht : t + 1 < n) →
      ¬ (y ⟨t, by omega⟩ ≠ 0) → ¬ (y ⟨t + 1, ht⟩ ≠ 0) := by
    intro t _ ht hyt0 hyt1; rw [not_not] at hyt0
    have ht_mem : (⟨t, by omega⟩ : Fin n) ∈ Finset.univ.filter fun i : Fin n ↦
        y i = 0 ∧ y (TauCeti.cyclicShiftPerm n i) ≠ 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt0, ?_⟩
      have hshift : TauCeti.cyclicShiftPerm n ⟨t, by omega⟩ = ⟨t + 1, ht⟩ :=
        Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt ht])
      rwa [hshift]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hy_S_card
    rw [hw, Finset.mem_singleton] at ht_mem hlast_mem
    have hval := congrArg Fin.val (ht_mem.trans hlast_mem.symm)
    dsimp only [lastIdx] at hval; omega
  have hfilter := filter_downClosed_eq_filter_lt (n := n) (a := 0) (b := n) (by omega) le_rfl
    (P := fun i ↦ y i ≠ 0) hstep
  have hS_eq : (Finset.univ.filter fun j : Fin n ↦ (0 ≤ j.1 ∧ j.1 < n) ∧ y j ≠ 0) =
      wordSupport y := by ext j; simp [mem_wordSupport]
  rw [hS_eq, card_wordSupport_eq_hammingNorm, hy_norm, zero_add] at hfilter
  simpa only [Nat.zero_le, true_and] using hfilter

/-- In a `η`-constacyclic code `cyclicCodeOfGenPoly n g` over a field `F` (`g ∣ X ^ n - C η`),
there is no codeword `x` with `0 < hammingNorm x ≤ g.natDegree`, `hammingNorm x < n`, and
`symbolPairWeight x = hammingNorm x + 1`. -/
theorem not_exists_mem_cyclicCodeOfGenPoly_symbolPairWeight_eq_add_one
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} [NeZero n] {η : Fˣ} {g : F[X]}
    (hg : g ∣ X ^ n - C (η : F)) :
    ¬ ∃ x ∈ TauCeti.cyclicCodeOfGenPoly n g,
        0 < hammingNorm x ∧ hammingNorm x ≤ g.natDegree ∧ hammingNorm x < n ∧
          symbolPairWeight x = hammingNorm x + 1 := by
  rintro ⟨x, hxC, hpos, hdeg_le, hlt, hwt⟩
  obtain ⟨m, hm⟩ :=
    exists_one_block_constacyclicShift_of_symbolPairWeight_eq_add_one η hpos hlt hwt
  set x' : Fin n → F := ((TauCeti.constacyclicShiftEquiv F n η) ^ m) x
  have hconst : TauCeti.IsConstacyclicCode η (TauCeti.cyclicCodeOfGenPoly n g) :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly hg
  have hx'C : x' ∈ TauCeti.cyclicCodeOfGenPoly n g := (hconst.isQuasiTwistedCode m) x hxC
  have hx'0 : x' ≠ 0 := by
    intro h0
    have hnorm : hammingNorm x' = hammingNorm x := hammingNorm_constacyclicShiftEquiv_pow η m x
    rw [h0, hammingNorm_zero] at hnorm; omega
  have hpoly0 : TauCeti.codewordToPoly x' ≠ 0 := fun h ↦
    hx'0 (TauCeti.codewordToPoly_injective (h.trans (map_zero _).symm))
  have hdeg_lt : (TauCeti.codewordToPoly x').natDegree < hammingNorm x := by
    rw [Polynomial.natDegree_lt_iff_degree_lt hpoly0, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk; by_cases hkn : k < n
    · have hk_not : (⟨k, hkn⟩ : Fin n) ∉ wordSupport x' := by rw [hm]; simp [Nat.not_lt.mpr hk]
      rw [mem_wordSupport, not_not] at hk_not
      rw [← Fin.val_mk hkn, TauCeti.coeff_codewordToPoly]; exact hk_not
    · exact TauCeti.coeff_codewordToPoly_of_ge x' (Nat.not_lt.mp hkn)
  have hg_le : g.natDegree ≤ (TauCeti.codewordToPoly x').natDegree :=
    Polynomial.natDegree_le_of_dvd (TauCeti.mem_cyclicCodeOfGenPoly.mp hx'C) hpoly0
  omega

private lemma cyclicShiftEquiv_pow_mem_of_isCyclicCode {R : Type*} [Semiring R] {n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} (hC : TauCeti.IsCyclicCode C) (m : ℕ)
    {x : Fin n → R} (hx : x ∈ C) : ((TauCeti.cyclicShiftEquiv R n) ^ m) x ∈ C := by
  rw [← TauCeti.isConstacyclicCode_one_iff_isCyclicCode] at hC
  have hqt := hC.isQuasiTwistedCode m x hx; rwa [TauCeti.constacyclicShiftEquiv_one] at hqt

private lemma two_block_swap_cyclicShift {F : Type*} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {y : Fin n → F} {k₁ r₁ l₁ : ℕ}
    (hk₁ : 1 ≤ k₁) (hr₁ : 1 ≤ r₁) (hkl₁ : k₁ + 1 ≤ l₁) (hlr₁ : l₁ + r₁ ≤ n - 1)
    (hsupp : wordSupport y =
      Finset.univ.filter fun i : Fin n ↦ i.1 < k₁ ∨ (l₁ ≤ i.1 ∧ i.1 < l₁ + r₁)) :
    wordSupport (((TauCeti.cyclicShiftEquiv F n) ^ (n - l₁)) y) =
      Finset.univ.filter fun i : Fin n ↦
        i.1 < r₁ ∨ (n - l₁ ≤ i.1 ∧ i.1 < (n - l₁) + k₁) := by
  let l₀ : Fin n := ⟨l₁, by omega⟩; ext i; have hi_lt : i.1 < n := i.2
  rw [← TauCeti.constacyclicShiftEquiv_one, mem_wordSupport_constacyclicShiftEquiv_pow,
    hsupp, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]; rw [symm_pow_sub_apply_val l₀ i]; dsimp only [l₀]
  by_cases hi : i.1 < n - l₁
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hmod : (l₁ + i.1) % n = l₁ + i.1 - n := by
      have heq : (l₁ + i.1 - n) + 1 * n = l₁ + i.1 := by omega
      have hlt_sub : l₁ + i.1 - n < n := by omega
      calc
        (l₁ + i.1) % n = ((l₁ + i.1 - n) + 1 * n) % n := by rw [heq]
        _ = l₁ + i.1 - n := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_sub]
    rw [hmod]; omega

/-- **2-block cyclic support classification**: for a cyclic code `C : TauCeti.LinearCode F (Fin n)`
over a field `F` and any codeword `x ∈ C` with `2 ≤ hammingNorm x`, `hammingNorm x + 2 ≤ n`, and
`symbolPairWeight x = hammingNorm x + 2`, there exist `x' ∈ C` and `k r l : ℕ` such that
`1 ≤ r ≤ k`, `k + r = hammingNorm x`, `k + 1 ≤ l`, `l + r ≤ n - 1`, `x' 0 = 1`,
`hammingNorm x' = hammingNorm x`, `symbolPairWeight x' = symbolPairWeight x`, and
`wordSupport x' = {i : Fin n | i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r)}`. -/
theorem exists_two_block_cyclicShift_of_symbolPairWeight_eq_add_two
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) {x : Fin n → F} (hxC : x ∈ C)
    (hge2 : 2 ≤ hammingNorm x) (hle : hammingNorm x + 2 ≤ n)
    (hwt : symbolPairWeight x = hammingNorm x + 2) :
    ∃ (x' : Fin n → F) (k r l : ℕ),
      x' ∈ C ∧ 1 ≤ r ∧ r ≤ k ∧ k + r = hammingNorm x ∧ k + 1 ≤ l ∧ l + r ≤ n - 1 ∧
        x' ⟨0, by omega⟩ = 1 ∧ hammingNorm x' = hammingNorm x ∧
        symbolPairWeight x' = symbolPairWeight x ∧
        wordSupport x' =
          Finset.univ.filter fun i : Fin n ↦ i.1 < k ∨ (l ≤ i.1 ∧ i.1 < l + r) := by
  have hne_zero : NeZero n := ⟨by omega⟩
  obtain ⟨m, hy0_ne', hylast_zero'⟩ :=
    exists_constacyclicShift_zero_ne_and_last_eq_zero (1 : Fˣ) (x := x) (by omega) (by omega)
  rw [TauCeti.constacyclicShiftEquiv_one] at hy0_ne' hylast_zero'
  let y : Fin n → F := ((TauCeti.cyclicShiftEquiv F n) ^ m) x
  have hy0_ne : y ⟨0, by omega⟩ ≠ 0 := hy0_ne'
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hylast_zero : y lastIdx = 0 := hylast_zero'
  have hyC : y ∈ C := cyclicShiftEquiv_pow_mem_of_isCyclicCode hC m hxC
  have hy_norm : hammingNorm y = hammingNorm x := hammingNorm_cyclicShiftEquiv_pow m x
  have hy_wt : symbolPairWeight y = symbolPairWeight x := symbolPairWeight_cyclicShiftEquiv_pow m x
  let Sy : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ y i = 0 ∧ y (TauCeti.cyclicShiftPerm n i) ≠ 0
  have hSy_card : Sy.card = 2 := by
    have h := symbolPairWeight_eq_hammingNorm_add_card_zero_succ y
    change symbolPairWeight y = hammingNorm y + Sy.card at h; omega
  have hlast_mem : lastIdx ∈ Sy := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hylast_zero, ?_⟩
    have hshift : TauCeti.cyclicShiftPerm n lastIdx = ⟨0, by omega⟩ := by
      refine Fin.ext ?_; rw [TauCeti.cyclicShiftPerm_apply_val]
      change (n - 1 + 1) % n = 0; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    rw [hshift]; exact hy0_ne
  have hSy_sdiff_card : (Sy \ {lastIdx}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hlast_mem),
      hSy_card, Finset.card_singleton]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hSy_sdiff_card
  have hu_mem_sdiff : u ∈ Sy \ {lastIdx} := hu_eq ▸ Finset.mem_singleton_self u
  have hu_mem : u ∈ Sy := (Finset.mem_sdiff.mp hu_mem_sdiff).1
  have hu_ne_last : u ≠ lastIdx := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hu_mem_sdiff).2
  have hu_lt_last : u.1 < n - 1 := by
    have := u.2; have : u.1 ≠ n - 1 := fun h ↦ hu_ne_last (Fin.ext h); omega
  have hu_prop := (Finset.mem_filter.mp hu_mem).2
  have hu_pos : 1 ≤ u.1 := by
    by_contra hu0; have h0 : u = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hy0_ne (h0 ▸ hu_prop.1)
  set l₁ : ℕ := u.1 + 1 with hl₁_def; have hl₁_lt_n : l₁ < n := by omega
  have hshift_u : TauCeti.cyclicShiftPerm n u = ⟨l₁, hl₁_lt_n⟩ :=
    Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hl₁_lt_n])
  have hyl₁_ne : y ⟨l₁, hl₁_lt_n⟩ ≠ 0 := hshift_u ▸ hu_prop.2
  have hstep_of_ne : ∀ t : ℕ, (ht : t + 1 < n) → t ≠ u.1 →
      ¬ (y ⟨t, by omega⟩ ≠ 0) → ¬ (y ⟨t + 1, ht⟩ ≠ 0) := by
    intro t ht htu hyt0 hyt1; rw [not_not] at hyt0
    have ht_mem : (⟨t, by omega⟩ : Fin n) ∈ Sy := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt0, ?_⟩
      have hshift : TauCeti.cyclicShiftPerm n ⟨t, by omega⟩ = ⟨t + 1, ht⟩ :=
        Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt ht])
      rwa [hshift]
    have ht_ne_last : (⟨t, by omega⟩ : Fin n) ≠ lastIdx := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [lastIdx] at hv; omega
    have ht_sdiff : (⟨t, by omega⟩ : Fin n) ∈ Sy \ {lastIdx} :=
      Finset.mem_sdiff.mpr ⟨ht_mem, Finset.notMem_singleton.mpr ht_ne_last⟩
    rw [hu_eq, Finset.mem_singleton] at ht_sdiff; exact htu (congrArg Fin.val ht_sdiff)
  let S₁ := Finset.univ.filter fun j : Fin n ↦ (0 ≤ j.1 ∧ j.1 < l₁) ∧ y j ≠ 0
  let S₂ := Finset.univ.filter fun j : Fin n ↦ (l₁ ≤ j.1 ∧ j.1 < n) ∧ y j ≠ 0
  set k₁ : ℕ := S₁.card; set r₁ : ℕ := S₂.card
  have hS₁_eq : S₁ = Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.1 ∧ i.1 < 0 + k₁ :=
    filter_downClosed_eq_filter_lt (by omega) (by omega) (fun t _ ht ↦
      hstep_of_ne t (by omega) (by omega))
  have hS₂_eq : S₂ = Finset.univ.filter fun i : Fin n ↦ l₁ ≤ i.1 ∧ i.1 < l₁ + r₁ :=
    filter_downClosed_eq_filter_lt (by omega) le_rfl (fun t hat ht ↦
      hstep_of_ne t ht (by omega))
  have hk₁_pos : 1 ≤ k₁ := by
    have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ S₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨le_rfl, Nat.succ_pos u.1⟩, hy0_ne⟩
    rw [hS₁_eq, Finset.mem_filter] at h0_mem; have hlt0 := h0_mem.2.2; dsimp only at hlt0; omega
  have hk₁_lt_l₁ : k₁ + 1 ≤ l₁ := by
    have hu_notMem : u ∉ S₁ := fun h ↦ (Finset.mem_filter.mp h).2.2 hu_prop.1
    rw [hS₁_eq, Finset.mem_filter] at hu_notMem
    simp only [Finset.mem_univ, Nat.zero_le, zero_add, true_and, not_lt] at hu_notMem; omega
  have hr₁_pos : 1 ≤ r₁ := by
    have hl₁_mem : (⟨l₁, hl₁_lt_n⟩ : Fin n) ∈ S₂ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨le_rfl, hl₁_lt_n⟩, hyl₁_ne⟩
    rw [hS₂_eq, Finset.mem_filter] at hl₁_mem
    have hlt_l₁ := hl₁_mem.2.2; dsimp only at hlt_l₁; omega
  have hlr₁_le : l₁ + r₁ ≤ n - 1 := by
    have hlast_notMem : lastIdx ∉ S₂ := fun h ↦ (Finset.mem_filter.mp h).2.2 hylast_zero
    rw [hS₂_eq, Finset.mem_filter] at hlast_notMem
    simp only [Finset.mem_univ, true_and, not_and, not_lt] at hlast_notMem
    exact hlast_notMem (by dsimp [lastIdx]; omega)
  have hsupp_union : wordSupport y = S₁ ∪ S₂ := by
    ext i; simp only [mem_wordSupport, S₁, S₂, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have := i.2; by_cases hi : i.1 < l₁ <;> simp [hi, Nat.not_lt.mp]
  have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hsum_kr : k₁ + r₁ = hammingNorm x := by
    rw [← hy_norm, ← card_wordSupport_eq_hammingNorm, hsupp_union,
      Finset.card_union_of_disjoint hdisj_S]
  have hy_supp :
      wordSupport y =
        Finset.univ.filter fun i : Fin n ↦ i.1 < k₁ ∨ (l₁ ≤ i.1 ∧ i.1 < l₁ + r₁) := by
    rw [hsupp_union, hS₁_eq, hS₂_eq]; ext i; simp [Finset.mem_union, Finset.mem_filter]
  by_cases hrk : r₁ ≤ k₁
  · let x' : Fin n → F := (y ⟨0, by omega⟩)⁻¹ • y
    refine ⟨x', k₁, r₁, l₁, C.smul_mem _ hyC, hr₁_pos, hrk, hsum_kr, hk₁_lt_l₁, hlr₁_le,
      inv_mul_cancel₀ hy0_ne, ?_, ?_, ?_⟩
    · rw [hammingNorm_smul_of_ne_zero (inv_ne_zero hy0_ne), hy_norm]
    · rw [symbolPairWeight_smul_of_ne_zero (inv_ne_zero hy0_ne), hy_wt]
    · rw [wordSupport_smul_of_ne_zero (inv_ne_zero hy0_ne), hy_supp]
  · let y₂ : Fin n → F := ((TauCeti.cyclicShiftEquiv F n) ^ (n - l₁)) y
    have hy₂C : y₂ ∈ C := cyclicShiftEquiv_pow_mem_of_isCyclicCode hC (n - l₁) hyC
    have hy₂_supp :
        wordSupport y₂ =
          Finset.univ.filter fun i : Fin n ↦
            i.1 < r₁ ∨ (n - l₁ ≤ i.1 ∧ i.1 < (n - l₁) + k₁) :=
      two_block_swap_cyclicShift hk₁_pos hr₁_pos hk₁_lt_l₁ hlr₁_le hy_supp
    have hy₂0_ne : y₂ ⟨0, by omega⟩ ≠ 0 := by
      rw [← mem_wordSupport, hy₂_supp, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl hr₁_pos⟩
    let x' : Fin n → F := (y₂ ⟨0, by omega⟩)⁻¹ • y₂
    refine ⟨x', r₁, k₁, n - l₁, C.smul_mem _ hy₂C, hk₁_pos, by omega, by omega, by omega,
      by omega, inv_mul_cancel₀ hy₂0_ne, ?_, ?_, ?_⟩
    · rw [hammingNorm_smul_of_ne_zero (inv_ne_zero hy₂0_ne),
        hammingNorm_cyclicShiftEquiv_pow, hy_norm]
    · rw [symbolPairWeight_smul_of_ne_zero (inv_ne_zero hy₂0_ne),
        symbolPairWeight_cyclicShiftEquiv_pow, hy_wt]
    · rw [wordSupport_smul_of_ne_zero (inv_ne_zero hy₂0_ne), hy₂_supp]

end CyclicBlockClassifications

end Papers.arxiv_2012_05050
