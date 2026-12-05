module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.CoordinateTriTensor
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Diagonalizing Arbitrary Tensors with Zeroing Outs

This module formalizes Section 3 of Alman and Vassilevska Williams (arXiv:2010.05846),
"A Refined Laser Method and Faster Matrix Multiplication", using standard Lean axioms:

- `diagonalize_subtensors` (and `diagonalize_subtensors_of_map`): probabilistic zeroing-out
  diagonalization of a block-partitioned 3-tensor whose off-diagonal nonzero blocks have pairwise
  distinct indices (`thm:newidea`), yielding at least `2n / (3 √(3m))` surviving diagonal blocks.
- `general_diagonalization_optimality`: greedy hitting-set construction showing the `1 / √m`
  dependence is optimal up to a `log n` factor for general off-diagonal supports (`thm:opt1`).
- `free_diagonalization_optimality` and `free_tensor_diagonalization_optimality`: probabilistic
  hypergraph construction with pairwise intersections of size at most `1`, yielding a free
  3-tensor for which the `1 / √m` dependence remains optimal up to `log n` (`thm:opt2`).
-/

public section

namespace Papers.arxiv_2010_05846

open PaperLib PaperLib.PiTensorProduct
open scoped BigOperators

/-! ### Deterministic Bernoulli weighted-sum toolkit -/

section Bernoulli

private def bernoulliWeight {α : Type*} (p : ℝ) (U S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

private lemma bernoulliWeight_nonneg {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U S : Finset α) : 0 ≤ bernoulliWeight p U S := by
  unfold bernoulliWeight
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma sum_powerset_bernoulliWeight {α : Type*} (p : ℝ) (U : Finset α) :
    ∑ S ∈ U.powerset, bernoulliWeight p U S = 1 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ U.powerset, bernoulliWeight p (insert a U) S =
          (1 - p) * ∑ S ∈ U.powerset, bernoulliWeight p U S := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hScard : S.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        simp only [bernoulliWeight, Finset.card_insert_of_notMem ha]
        rw [Nat.succ_sub hScard, pow_succ]; ring
      have h2 : ∑ S ∈ U.powerset.image (insert a), bernoulliWeight p (insert a U) S =
          p * ∑ S ∈ U.powerset, bernoulliWeight p U S := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
          have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
          simp only [bernoulliWeight, Finset.card_insert_of_notMem ha,
            Finset.card_insert_of_notMem haS, Nat.add_sub_add_right]
          rw [pow_succ]; ring
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha₁ : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
            congrArg (fun T ↦ T.erase a) hEq
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]; intro S hS₁ hS₂
      rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a T))

private lemma sum_powerset_filter_subset_bernoulliWeight {α : Type*} [DecidableEq α]
    (p : ℝ) {U A : Finset α} (hAU : A ⊆ U) :
    ∑ S ∈ U.powerset.filter (fun S ↦ A ⊆ S), bernoulliWeight p U S = p ^ A.card := by
  have hdisj_sdiff : ∀ {T : Finset α}, T ⊆ U \ A → Disjoint T A := fun hT ↦
    Finset.disjoint_left.mpr fun x hxT hxA ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hxA
  have hbij : ∑ S ∈ U.powerset.filter (fun S ↦ A ⊆ S), bernoulliWeight p U S =
      ∑ T ∈ (U \ A).powerset, bernoulliWeight p U (T ∪ A) := by
    symm; refine Finset.sum_bij (fun T _ ↦ T ∪ A) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro T hT; rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset) hAU,
        Finset.subset_union_right⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hd₁ := hdisj_sdiff (Finset.mem_powerset.mp hT₁)
      have hd₂ := hdisj_sdiff (Finset.mem_powerset.mp hT₂)
      simpa [Finset.union_sdiff_cancel_right hd₁, Finset.union_sdiff_cancel_right hd₂] using
        congrArg (fun S ↦ S \ A) hEq
    · intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact ⟨S \ A, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 le_rfl),
        Finset.sdiff_union_of_subset hS.2⟩
  rw [hbij]
  have hterm : ∀ T ∈ (U \ A).powerset,
      bernoulliWeight p U (T ∪ A) = p ^ A.card * bernoulliWeight p (U \ A) T := by
    intro T hT
    have hcard_u : (T ∪ A).card = T.card + A.card :=
      Finset.card_union_of_disjoint (hdisj_sdiff (Finset.mem_powerset.mp hT))
    have hsub : U.card - (T.card + A.card) = (U \ A).card - T.card := by
      rw [Finset.card_sdiff_of_subset hAU, Nat.sub_sub, add_comm]
    simp only [bernoulliWeight, hcard_u, hsub, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_bernoulliWeight, mul_one]

private lemma sum_powerset_filter_disjoint_bernoulliWeight {α : Type*} [DecidableEq α]
    (p : ℝ) {U A : Finset α} (hAU : A ⊆ U) :
    ∑ S ∈ U.powerset.filter (fun S ↦ Disjoint S A), bernoulliWeight p U S =
      (1 - p) ^ A.card := by
  have hfilt : U.powerset.filter (fun S ↦ Disjoint S A) = (U \ A).powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
  rw [hfilt]
  have hterm : ∀ S ∈ (U \ A).powerset,
      bernoulliWeight p U S = (1 - p) ^ A.card * bernoulliWeight p (U \ A) S := by
    intro S hS
    have hS_le : S.card ≤ (U \ A).card := Finset.card_le_card (Finset.mem_powerset.mp hS)
    have hcard_sdiff : (U \ A).card = U.card - A.card := Finset.card_sdiff_of_subset hAU
    have hA_le : A.card ≤ U.card := Finset.card_le_card hAU
    have hsub : U.card - S.card = (U \ A).card - S.card + A.card := by omega
    simp only [bernoulliWeight, hsub, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_bernoulliWeight, mul_one]

private lemma sum_powerset_bernoulliWeight_card {α : Type*} (p : ℝ) (U : Finset α) :
    ∑ S ∈ U.powerset, bernoulliWeight p U S * (S.card : ℝ) = p * (U.card : ℝ) := by
  classical
  have hcard : ∀ S ∈ U.powerset,
      bernoulliWeight p U S * (S.card : ℝ) =
        ∑ a ∈ U, if a ∈ S then bernoulliWeight p U S else 0 := by
    intro S hS
    have : (∑ a ∈ U, if a ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]; simp
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> simp
  rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
  have hinner : ∀ a ∈ U,
      ∑ S ∈ U.powerset, (if a ∈ S then bernoulliWeight p U S else 0) = p := by
    intro a ha; rw [← Finset.sum_filter]
    have hf : U.powerset.filter (fun S ↦ a ∈ S) = U.powerset.filter (fun S ↦ {a} ⊆ S) := by
      ext S; simp
    rw [hf, sum_powerset_filter_subset_bernoulliWeight p (Finset.singleton_subset_iff.mpr ha)]
    simp
  rw [Finset.sum_congr rfl hinner]; simp [mul_comm]

private lemma exists_ge_of_sum_bernoulliWeight {α : Type*}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset α) (f : Finset α → ℝ) {c : ℝ}
    (hc : c ≤ ∑ S ∈ U.powerset, bernoulliWeight p U S * f S) :
    ∃ S ∈ U.powerset, c ≤ f S := by
  by_contra h; push Not at h
  have hpos : ∃ S ∈ U.powerset, 0 < bernoulliWeight p U S := by
    by_contra hzero; push Not at hzero
    have h0 : ∑ S ∈ U.powerset, bernoulliWeight p U S = 0 :=
      Finset.sum_eq_zero fun S hS ↦ le_antisymm (hzero S hS) (bernoulliWeight_nonneg hp0 hp1 U S)
    linarith [sum_powerset_bernoulliWeight p U]
  rcases hpos with ⟨S₀, hS₀, hS₀pos⟩
  have hlt : ∑ S ∈ U.powerset, bernoulliWeight p U S * f S <
      ∑ S ∈ U.powerset, bernoulliWeight p U S * c :=
    Finset.sum_lt_sum
      (fun S hS ↦ mul_le_mul_of_nonneg_left (le_of_lt (h S hS))
        (bernoulliWeight_nonneg hp0 hp1 U S))
      ⟨S₀, hS₀, mul_lt_mul_of_pos_left (h S₀ hS₀) hS₀pos⟩
  rw [← Finset.sum_mul, sum_powerset_bernoulliWeight, one_mul] at hlt; linarith

private lemma markov_bernoulliWeight {α : Type*}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (U : Finset α) (f : Finset α → ℝ)
    (hf : ∀ S ∈ U.powerset, 0 ≤ f S) {t : ℝ} (ht : 0 < t) :
    ∑ S ∈ U.powerset.filter (fun S ↦ t < f S), bernoulliWeight p U S ≤
      (∑ S ∈ U.powerset, bernoulliWeight p U S * f S) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  calc
    ∑ S ∈ U.powerset.filter (fun S ↦ t < f S), bernoulliWeight p U S * t
      ≤ ∑ S ∈ U.powerset.filter (fun S ↦ t < f S), bernoulliWeight p U S * f S :=
        Finset.sum_le_sum fun S hS ↦
          mul_le_mul_of_nonneg_left (le_of_lt (Finset.mem_filter.mp hS).2)
            (bernoulliWeight_nonneg hp0 hp1 U S)
    _ ≤ ∑ S ∈ U.powerset, bernoulliWeight p U S * f S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ ↦
          mul_nonneg (bernoulliWeight_nonneg hp0 hp1 U S) (hf S hS)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ (∑ a ∈ s₁, f a) + ∑ a ∈ s₂, f a := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  linarith [Finset.sum_nonneg (s := s₁ ∩ s₂) fun a _ ↦ hf a]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (t a) (s.biUnion t) f hf]

end Bernoulli

/-! ### Shared arithmetic helpers -/

section Helpers

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  calc
    n.choose k ≤ n.descFactorial k := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact Nat.div_le_self _ _
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  have hfac : Nat.factorial 3 = 6 := by norm_num
  rw [hfac, Nat.mul_div_cancel' (by simpa [hfac] using Nat.factorial_dvd_descFactorial n 3)]
  simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring

private lemma ratio_ge_ten {n m : ℕ} (hn243 : 243 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hlog : (5 : ℝ) < Real.log (n : ℝ)) :
    (10 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
  have hsqrtn : (15 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (225 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by norm_num : 225 ≤ 243) hn243
    linarith
  have hdiv : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) := by
    rw [le_div_iff₀ hsqrtm_pos]
    have hmul : Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ) ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
        (le_of_eq (Real.mul_self_sqrt (by positivity)))
    calc
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.sqrt (m : ℝ)
        = (Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hmul (le_of_lt hlog_pos)
  nlinarith

private lemma ceil_sub_two_cube_ge {x : ℝ} (hx : 10 ≤ x) :
    (1 / 2 : ℝ) * x ^ 3 ≤ (((Nat.ceil x - 2 : ℕ) : ℝ)) ^ 3 := by
  have hx0 : 0 ≤ x := by linarith
  have hk_ge : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
  have hk10 : 10 ≤ Nat.ceil x := by exact_mod_cast le_trans hx hk_ge
  have hk_sub : (4 / 5 : ℝ) * x ≤ ((Nat.ceil x - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
    have hk10R : (10 : ℝ) ≤ (Nat.ceil x : ℝ) := by exact_mod_cast hk10
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hk_sub 3
  have heq : ((4 / 5 : ℝ) * x) ^ 3 = (64 / 125 : ℝ) * x ^ 3 := by ring
  rw [heq] at hpow
  nlinarith [pow_nonneg hx0 3]

end Helpers

/-! ### Part 1: Diagonalizing Block-Partitioned Tensors (`thm:newidea`) -/

/-- The support of a block-partitioned coordinate 3-tensor: the set of block index triples
`(i, j, k)` whose corresponding subtensor `T|_{X_i, Y_j, Z_k}` is nonzero. -/
noncomputable def blockSupport {R X Y Z : Type*} [Zero R] {n : ℕ}
    (T : X × Y × Z → R) (PX : Fin n → Set X) (PY : Fin n → Set Y) (PZ : Fin n → Set Z) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun t ↦ triZeroOut T (PX t.1) (PY t.2.1) (PZ t.2.2) ≠ 0

@[simp]
theorem mem_blockSupport {R X Y Z : Type*} [Zero R] {n : ℕ}
    {T : X × Y × Z → R} {PX : Fin n → Set X} {PY : Fin n → Set Y} {PZ : Fin n → Set Z}
    {t : Fin n × Fin n × Fin n} :
    t ∈ blockSupport T PX PY PZ ↔ triZeroOut T (PX t.1) (PY t.2.1) (PZ t.2.2) ≠ 0 := by
  classical
  simp [blockSupport]

/-- Purely combinatorial core of the probabilistic diagonalization argument: given a set `S` of
index triples in `(Fin n)^3` containing all diagonal triples and only pairwise-distinct
off-diagonal triples, with average off-diagonal multiplicity `m = (|S| - n) / n ≥ 1`, there exists
a subset `I ⊆ Fin n` of size at least `2n / (3 √(3m))` containing no off-diagonal triple of
`S`. -/
theorem exists_diagonal_subset {n : ℕ} (hn : 0 < n) (S : Finset (Fin n × Fin n × Fin n))
    (hdiag : ∀ i : Fin n, (i, i, i) ∈ S)
    (hoff : ∀ i j k : Fin n, (i, j, k) ∈ S →
      (i = j ∧ j = k) ∨ (i ≠ j ∧ j ≠ k ∧ k ≠ i))
    (hm : 1 ≤ ((S.card : ℝ) - (n : ℝ)) / (n : ℝ)) :
    ∃ I : Finset (Fin n),
      (2 * (n : ℝ)) / (3 * Real.sqrt (3 * (((S.card : ℝ) - (n : ℝ)) / (n : ℝ)))) ≤
        (I.card : ℝ) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, (i, j, k) ∈ S → i = j ∧ j = k := by
  set m : ℝ := ((S.card : ℝ) - (n : ℝ)) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hsqrt_pos : 0 < Real.sqrt (3 * m) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (3 * m) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  set p : ℝ := 1 / Real.sqrt (3 * m)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hsqrt_pos).mpr hsqrt_ge1
  let U : Finset (Fin n) := Finset.univ
  let S_diag : Finset (Fin n × Fin n × Fin n) := U.image (fun i ↦ (i, i, i))
  let S_off : Finset (Fin n × Fin n × Fin n) :=
    S.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1
  have hS_split : S_diag ∪ S_off = S := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, S_diag, S_off, U,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨a, rfl, rfl, rfl⟩ | ⟨hmem, _⟩)
      · exact hdiag a
      · exact hmem
    · intro hmem
      rcases hoff i j k hmem with ⟨rfl, rfl⟩ | hdist
      · exact Or.inl ⟨i, rfl, rfl, rfl⟩
      · exact Or.inr ⟨hmem, hdist⟩
  have hS_disj : Disjoint S_diag S_off := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_image.mp ht₁ with ⟨a, _, rfl⟩
    exact (Finset.mem_filter.mp ht₂).2.1 rfl
  have hS_off_card : (S_off.card : ℝ) = m * (n : ℝ) := by
    have hdiag_card : S_diag.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]; simp [U]
    have hnat : S_diag.card + S_off.card = S.card := by
      rw [← Finset.card_union_of_disjoint hS_disj, hS_split]
    rw [hdiag_card] at hnat
    have hreal : (n : ℝ) + (S_off.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hnat
    dsimp only [m]; field_simp [hn_pos.ne']; linarith
  let badTriples (R : Finset (Fin n)) := S_off.filter fun t ↦ t.1 ∈ R ∧ t.2.1 ∈ R ∧ t.2.2 ∈ R
  let A (R : Finset (Fin n)) := (badTriples R).image Prod.fst
  let I_of (R : Finset (Fin n)) := R \ A R
  have hI_lower : ∀ R : Finset (Fin n),
      (R.card : ℝ) - ((badTriples R).card : ℝ) ≤ ((I_of R).card : ℝ) := by
    intro R
    have h1 : R.card ≤ (I_of R).card + (A R).card :=
      le_trans (Finset.card_le_card fun x hx ↦ by
        by_cases hxA : x ∈ A R
        · exact Finset.mem_union_right _ hxA
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))
        (Finset.card_union_le _ _)
    have h3 : (R.card : ℝ) ≤ ((I_of R).card : ℝ) + ((badTriples R).card : ℝ) := by
      exact_mod_cast le_trans h1 (Nat.add_le_add_left Finset.card_image_le _)
    linarith
  have hsum_R : ∑ R ∈ U.powerset, bernoulliWeight p U R * (R.card : ℝ) = p * (n : ℝ) := by
    simpa [U] using sum_powerset_bernoulliWeight_card p U
  have hsum_bad :
      ∑ R ∈ U.powerset, bernoulliWeight p U R * ((badTriples R).card : ℝ) =
        m * (n : ℝ) * p ^ 3 := by
    have hrew : ∀ R ∈ U.powerset,
        bernoulliWeight p U R * ((badTriples R).card : ℝ) =
          ∑ t ∈ S_off, if t.1 ∈ R ∧ t.2.1 ∈ R ∧ t.2.2 ∈ R then bernoulliWeight p U R else 0 := by
      intro R _
      have : ((badTriples R).card : ℝ) =
          ∑ t ∈ S_off, if t.1 ∈ R ∧ t.2.1 ∈ R ∧ t.2.2 ∈ R then (1 : ℝ) else 0 := by
        simp [badTriples]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hinner : ∀ t ∈ S_off,
        ∑ R ∈ U.powerset,
          (if t.1 ∈ R ∧ t.2.1 ∈ R ∧ t.2.2 ∈ R then bernoulliWeight p U R else 0) = p ^ 3 := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h23, h31⟩
      rw [← Finset.sum_filter]
      let Tset : Finset (Fin n) := {t.1, t.2.1, t.2.2}
      have hf : U.powerset.filter (fun R ↦ t.1 ∈ R ∧ t.2.1 ∈ R ∧ t.2.2 ∈ R) =
          U.powerset.filter (fun R ↦ Tset ⊆ R) := by
        ext R; simp [Tset, Finset.insert_subset_iff]
      have hTcard : Tset.card = 3 := by simp [Tset, h12, h23, h31.symm]
      rw [hf, sum_powerset_filter_subset_bernoulliWeight p (Finset.subset_univ Tset), hTcard]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hS_off_card]
  have hsum_I :
      (2 * (n : ℝ)) / (3 * Real.sqrt (3 * m)) ≤
        ∑ R ∈ U.powerset, bernoulliWeight p U R * ((I_of R).card : ℝ) := by
    have hge : ∑ R ∈ U.powerset,
          bernoulliWeight p U R * ((R.card : ℝ) - ((badTriples R).card : ℝ)) ≤
        ∑ R ∈ U.powerset, bernoulliWeight p U R * ((I_of R).card : ℝ) :=
      Finset.sum_le_sum fun R _ ↦
        mul_le_mul_of_nonneg_left (hI_lower R) (bernoulliWeight_nonneg hp0 hp1 U R)
    have hcalc : ∑ R ∈ U.powerset,
          bernoulliWeight p U R * ((R.card : ℝ) - ((badTriples R).card : ℝ)) =
        p * (n : ℝ) - m * (n : ℝ) * p ^ 3 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_R, hsum_bad]
    have halg : p * (n : ℝ) - m * (n : ℝ) * p ^ 3 = (2 * (n : ℝ)) / (3 * Real.sqrt (3 * m)) := by
      have hsq : (Real.sqrt (3 * m)) ^ 2 = 3 * m := Real.sq_sqrt (by linarith)
      have hpow3 : (1 / Real.sqrt (3 * m)) ^ 3 = 1 / (3 * m * Real.sqrt (3 * m)) := by
        calc
          (1 / Real.sqrt (3 * m)) ^ 3 = 1 / ((Real.sqrt (3 * m)) ^ 2 * Real.sqrt (3 * m)) := by
            ring
          _ = 1 / (3 * m * Real.sqrt (3 * m)) := by rw [hsq]
      dsimp only [p]; rw [hpow3]; field_simp [hsqrt_pos.ne', hm_pos.ne']; ring
    linarith
  rcases exists_ge_of_sum_bernoulliWeight hp0 hp1 U (fun R ↦ ((I_of R).card : ℝ)) hsum_I with
    ⟨R, _, hR⟩
  refine ⟨I_of R, hR, fun i hi j hj k hk hijk ↦ ?_⟩
  rcases hoff i j k hijk with hEq | hdist
  · exact hEq
  · exfalso
    have hmem : (i, j, k) ∈ badTriples R :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hijk, hdist⟩,
        (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hk).1⟩
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨(i, j, k), hmem, rfl⟩)

private noncomputable def sigmaPartitionEquiv {W : Type*} {n : ℕ} (I : Finset (Fin n))
    (PW : Fin n → Set W) (hdisj : Pairwise fun i j ↦ Disjoint (PW i) (PW j)) :
    (Σ i : I, {w : W // w ∈ PW i.1}) ≃ {w : W // w ∈ ⋃ i ∈ I, PW i} where
  toFun := fun ⟨i, ⟨w, hw⟩⟩ ↦ ⟨w, Set.mem_biUnion i.2 hw⟩
  invFun := fun ⟨w, hw⟩ ↦
    let h := Set.mem_iUnion₂.mp hw
    ⟨⟨h.choose, h.choose_spec.choose⟩, ⟨w, h.choose_spec.choose_spec⟩⟩
  left_inv := fun ⟨⟨i, hi⟩, ⟨w, hw⟩⟩ ↦ by
    dsimp only
    have h := Set.mem_iUnion₂.mp (Set.mem_biUnion hi hw)
    have hi' : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) h.choose_spec.choose_spec hw
    refine Sigma.ext (Subtype.ext hi') ?_
    subst hi'; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private lemma pairwise_disjoint_fiber {W : Type*} {n : ℕ} (f : W → Fin n) :
    Pairwise fun i j : Fin n ↦ Disjoint {w : W | f w = i} {w : W | f w = j} :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hij (hw₁.symm.trans hw₂)

private lemma biUnion_fiber_eq {W : Type*} {n : ℕ} (I : Finset (Fin n)) (f : W → Fin n) :
    (⋃ i ∈ I, {w : W | f w = i}) = {w : W | f w ∈ I} := by
  ext w; simp

/-- A block-partitioned 3-tensor whose diagonal blocks are nonzero and whose off-diagonal nonzero
blocks have pairwise distinct indices can be zeroed out into a direct sum of at least
`2n / (3 √(3m))` of its diagonal subtensors, where `m = (|S| - n) / n ≥ 1`. -/
theorem diagonalize_subtensors {R X Y Z : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (hn : 0 < n)
    (T : X × Y × Z → R) (PX : Fin n → Set X) (PY : Fin n → Set Y) (PZ : Fin n → Set Z)
    (hPX_disj : Pairwise fun i j ↦ Disjoint (PX i) (PX j))
    (hPY_disj : Pairwise fun i j ↦ Disjoint (PY i) (PY j))
    (hPZ_disj : Pairwise fun i j ↦ Disjoint (PZ i) (PZ j))
    (hdiag : ∀ i : Fin n, (i, i, i) ∈ blockSupport T PX PY PZ)
    (hoff : ∀ i j k : Fin n, (i, j, k) ∈ blockSupport T PX PY PZ →
      (i = j ∧ j = k) ∨ (i ≠ j ∧ j ≠ k ∧ k ≠ i))
    (hm : 1 ≤ (((blockSupport T PX PY PZ).card : ℝ) - (n : ℝ)) / (n : ℝ)) :
    ∃ I : Finset (Fin n),
      (2 * (n : ℝ)) /
          (3 * Real.sqrt (3 * ((((blockSupport T PX PY PZ).card : ℝ) - (n : ℝ)) / (n : ℝ)))) ≤
        (I.card : ℝ) ∧
      triZeroOut T (⋃ i ∈ I, PX i) (⋃ i ∈ I, PY i) (⋃ i ∈ I, PZ i) =
        ∑ i ∈ I, triZeroOut T (PX i) (PY i) (PZ i) ∧
      TriRestrictsTo R
        (triSigmaDirectSum fun i : I ↦ triRestrictSub T (PX i.1) (PY i.1) (PZ i.1)) T := by
  classical
  rcases exists_diagonal_subset hn (blockSupport T PX PY PZ) hdiag hoff hm with ⟨I, hcard, hclean⟩
  have hzero_off : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ¬(i = j ∧ j = k) →
      ∀ x ∈ PX i, ∀ y ∈ PY j, ∀ z ∈ PZ k, T (x, y, z) = 0 := by
    intro i hi j hj k hk hne x hx y hy z hz
    have hnot : (i, j, k) ∉ blockSupport T PX PY PZ := fun hmem ↦ hne (hclean i hi j hj k hk hmem)
    rw [mem_blockSupport, not_not] at hnot
    simpa [triZeroOut_apply_of_mem T hx hy hz] using congrFun hnot (x, y, z)
  have hsum_eq : triZeroOut T (⋃ i ∈ I, PX i) (⋃ i ∈ I, PY i) (⋃ i ∈ I, PZ i) =
      ∑ i ∈ I, triZeroOut T (PX i) (PY i) (PZ i) := by
    funext ⟨x, y, z⟩
    rw [Finset.sum_apply]
    by_cases hmem : x ∈ (⋃ i ∈ I, PX i) ∧ y ∈ (⋃ i ∈ I, PY i) ∧ z ∈ (⋃ i ∈ I, PZ i)
    · rcases hmem with ⟨hxU, hyU, hzU⟩
      rw [triZeroOut_apply_of_mem T hxU hyU hzU]
      rcases Set.mem_iUnion₂.mp hxU with ⟨i, hiI, hxi⟩
      rcases Set.mem_iUnion₂.mp hyU with ⟨j, hjI, hyj⟩
      rcases Set.mem_iUnion₂.mp hzU with ⟨k, hkI, hzk⟩
      by_cases hijk : i = j ∧ j = k
      · rcases hijk with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single i]
        · exact (triZeroOut_apply_of_mem T hxi hyj hzk).symm
        · intro a _ ha
          exact triZeroOut_apply_of_not_mem T fun h ↦ Set.disjoint_left.mp (hPX_disj ha) h.1 hxi
        · intro hiNot; exact absurd hiI hiNot
      · rw [hzero_off i hiI j hjI k hkI hijk x hxi y hyj z hzk]
        symm
        refine Finset.sum_eq_zero fun a _ ↦ triZeroOut_apply_of_not_mem T fun h ↦ ?_
        have hai : a = i := by
          by_contra hne; exact Set.disjoint_left.mp (hPX_disj hne) h.1 hxi
        have haj : a = j := by
          by_contra hne; exact Set.disjoint_left.mp (hPY_disj hne) h.2.1 hyj
        have hak : a = k := by
          by_contra hne; exact Set.disjoint_left.mp (hPZ_disj hne) h.2.2 hzk
        exact hijk ⟨hai.symm.trans haj, haj.symm.trans hak⟩
    · rw [triZeroOut_apply_of_not_mem T hmem]
      symm
      refine Finset.sum_eq_zero fun a haI ↦ triZeroOut_apply_of_not_mem T fun h ↦ hmem ?_
      exact ⟨Set.mem_biUnion haI h.1, Set.mem_biUnion haI h.2.1, Set.mem_biUnion haI h.2.2⟩
  have hrestrict : TriRestrictsTo R
      (triSigmaDirectSum fun i : I ↦ triRestrictSub T (PX i.1) (PY i.1) (PZ i.1)) T := by
    have hiso : TriIso
        (triSigmaDirectSum fun i : I ↦ triRestrictSub T (PX i.1) (PY i.1) (PZ i.1))
        (triRestrictSub T (⋃ i ∈ I, PX i) (⋃ i ∈ I, PY i) (⋃ i ∈ I, PZ i)) := by
      rw [triIso_iff]
      refine ⟨sigmaPartitionEquiv I PX hPX_disj, sigmaPartitionEquiv I PY hPY_disj,
        sigmaPartitionEquiv I PZ hPZ_disj, ?_⟩
      rintro ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨y, hy⟩⟩ ⟨k, ⟨z, hz⟩⟩
      simp only [sigmaPartitionEquiv, Equiv.coe_fn_mk, triRestrictSub_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hjk : i = k
        · subst hjk; rw [triSigmaDirectSum_same, triRestrictSub_apply]
        · have hne : ¬(i.1 = i.1 ∧ i.1 = k.1) := fun h ↦ hjk (Subtype.ext h.2)
          have hne' : ¬(i = i ∧ i = k) := fun h ↦ hjk h.2
          rw [hzero_off i.1 i.2 i.1 i.2 k.1 k.2 hne x hx y hy z hz,
            triSigmaDirectSum_of_ne _ _ _ _ hne']
      · have hne : ¬(i.1 = j.1 ∧ j.1 = k.1) := fun h ↦ hij (Subtype.ext h.1)
        have hne' : ¬(i = j ∧ i = k) := fun h ↦ hij h.1
        rw [hzero_off i.1 i.2 j.1 j.2 k.1 k.2 hne x hx y hy z hz,
          triSigmaDirectSum_of_ne _ _ _ _ hne']
    exact hiso.triRestrictsTo.trans (triRestrictsTo_triRestrictSub R T _ _ _)
  exact ⟨I, hcard, hsum_eq, hrestrict⟩

/-- Partition-map corollary of `diagonalize_subtensors`, where the three variable sets are
partitioned by explicit maps `partX : X → Fin n`, `partY : Y → Fin n`, `partZ : Z → Fin n`. -/
theorem diagonalize_subtensors_of_map {R X Y Z : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (hn : 0 < n)
    (T : X × Y × Z → R) (partX : X → Fin n) (partY : Y → Fin n) (partZ : Z → Fin n)
    (hdiag : ∀ i : Fin n,
      (i, i, i) ∈ blockSupport T (fun a ↦ {x | partX x = a})
        (fun b ↦ {y | partY y = b}) (fun c ↦ {z | partZ z = c}))
    (hoff : ∀ i j k : Fin n,
      (i, j, k) ∈ blockSupport T (fun a ↦ {x | partX x = a})
        (fun b ↦ {y | partY y = b}) (fun c ↦ {z | partZ z = c}) →
      (i = j ∧ j = k) ∨ (i ≠ j ∧ j ≠ k ∧ k ≠ i))
    (hm : 1 ≤ (((blockSupport T (fun a ↦ {x | partX x = a})
      (fun b ↦ {y | partY y = b}) (fun c ↦ {z | partZ z = c})).card : ℝ) - (n : ℝ)) /
      (n : ℝ)) :
    ∃ I : Finset (Fin n),
      (2 * (n : ℝ)) /
          (3 * Real.sqrt (3 * ((((blockSupport T (fun a ↦ {x | partX x = a})
            (fun b ↦ {y | partY y = b}) (fun c ↦ {z | partZ z = c})).card : ℝ) -
            (n : ℝ)) / (n : ℝ)))) ≤ (I.card : ℝ) ∧
      triZeroOut T {x | partX x ∈ I} {y | partY y ∈ I} {z | partZ z ∈ I} =
        ∑ i ∈ I, triZeroOut T {x | partX x = i} {y | partY y = i} {z | partZ z = i} ∧
      TriRestrictsTo R
        (triSigmaDirectSum fun i : I ↦
          triRestrictSub T {x | partX x = i.1} {y | partY y = i.1} {z | partZ z = i.1}) T := by
  rcases diagonalize_subtensors hn T _ _ _ (pairwise_disjoint_fiber partX)
      (pairwise_disjoint_fiber partY) (pairwise_disjoint_fiber partZ)
      hdiag hoff hm with ⟨I, hcard, hsum, hrest⟩
  rw [biUnion_fiber_eq I partX, biUnion_fiber_eq I partY, biUnion_fiber_eq I partZ] at hsum
  exact ⟨I, hcard, hsum, hrest⟩

/-! ### Part 2: First Optimality Construction (`thm:opt1`) -/

section OptimalityOne

private def distinctTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1

private lemma card_distinctTriples_in (n : ℕ) (I : Finset (Fin n)) :
    ((distinctTriples n).filter fun t ↦ t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I).card =
      I.card * (I.card - 1) * (I.card - 2) := by
  let P (x : Fin n) := I.erase x
  let Q (x y : Fin n) := (I.erase x).erase y
  let S := I.biUnion fun x ↦ (P x).biUnion fun y ↦ (Q x y).image fun z ↦ (x, y, z)
  have hEq : ((distinctTriples n).filter fun t ↦ t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I) = S := by
    ext ⟨x, y, z⟩
    simp only [distinctTriples, Finset.mem_filter, Finset.mem_univ, true_and, S, P, Q,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxy, hyz, hzx⟩, hx, hy, hz⟩
      exact ⟨x, hx, y, ⟨hxy.symm, hy⟩, z, ⟨hyz.symm, hzx, hz⟩, rfl, rfl, rfl⟩
    · rintro ⟨x', hx', y', ⟨hyx', hy'⟩, z', ⟨hzy', hzx', hz'⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hyx'.symm, hzy'.symm, hzx'⟩, hx', hy', hz'⟩
  rw [hEq, Finset.card_biUnion]
  · have hstep : ∀ x ∈ I,
        ((P x).biUnion fun y ↦ (Q x y).image fun z ↦ (x, y, z)).card =
          (I.card - 1) * (I.card - 2) := by
      intro x hx
      rw [Finset.card_biUnion]
      · have hinner : ∀ y ∈ P x, ((Q x y).image fun z ↦ (x, y, z)).card = I.card - 2 := by
          intro y hy
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
            Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, Nat.sub_sub]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hx]
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rcases Finset.mem_image.mp ht₁ with ⟨z₁, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨z₂, _, hEq'⟩
        exact hne (Prod.mk.inj (Prod.mk.inj hEq').2).1.symm
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul, mul_assoc]
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    rcases Finset.mem_biUnion.mp ht₁ with ⟨y₁, _, ht₁'⟩
    rcases Finset.mem_image.mp ht₁' with ⟨z₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp ht₂ with ⟨y₂, _, ht₂'⟩
    rcases Finset.mem_image.mp ht₂' with ⟨z₂, _, hEq'⟩
    exact hne (Prod.mk.inj hEq').1.symm

private lemma card_distinctTriples (n : ℕ) :
    (distinctTriples n).card = n * (n - 1) * (n - 2) := by
  simpa using card_distinctTriples_in n (Finset.univ : Finset (Fin n))

private lemma greedy_hitting_set {α β : Type*}
    (D : Finset α) (C₀ : Finset β) (hits : α → β → Prop) [DecidableRel hits]
    (hD : D.Nonempty) {q : ℝ} (hq1 : q ≤ 1)
    (hcov : ∀ b ∈ C₀, q * (D.card : ℝ) ≤ ((D.filter fun a ↦ hits a b).card : ℝ)) :
    ∀ steps : ℕ, ∃ S ⊆ D, S.card ≤ steps ∧
      ((C₀.filter fun b ↦ ∀ a ∈ S, ¬hits a b).card : ℝ) ≤ (C₀.card : ℝ) * (1 - q) ^ steps := by
  classical
  intro steps
  induction steps with
  | zero => exact ⟨∅, Finset.empty_subset D, by simp, by simp⟩
  | succ s ih =>
    rcases ih with ⟨S, hSD, hScard, hCcard⟩
    let Crem := C₀.filter fun b ↦ ∀ a ∈ S, ¬hits a b
    by_cases hne : Crem.Nonempty
    · have hdouble :
          ∑ a ∈ D, ((Crem.filter fun b ↦ hits a b).card : ℝ) =
            ∑ b ∈ Crem, ((D.filter fun a ↦ hits a b).card : ℝ) := by
        have hL : ∀ a ∈ D, ((Crem.filter fun b ↦ hits a b).card : ℝ) =
            ∑ b ∈ Crem, if hits a b then (1 : ℝ) else 0 := fun _ _ ↦ by simp
        have hR : ∀ b ∈ Crem, ((D.filter fun a ↦ hits a b).card : ℝ) =
            ∑ a ∈ D, if hits a b then (1 : ℝ) else 0 := fun _ _ ↦ by simp
        rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
      have hsum_ge : q * (D.card : ℝ) * (Crem.card : ℝ) ≤
          ∑ a ∈ D, ((Crem.filter fun b ↦ hits a b).card : ℝ) := by
        rw [hdouble]
        calc
          q * (D.card : ℝ) * (Crem.card : ℝ) = ∑ _b ∈ Crem, q * (D.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ b ∈ Crem, ((D.filter fun a ↦ hits a b).card : ℝ) :=
            Finset.sum_le_sum fun b hb ↦ hcov b (Finset.mem_filter.mp hb).1
      have hex : ∃ a₀ ∈ D, q * (Crem.card : ℝ) ≤ ((Crem.filter fun b ↦ hits a₀ b).card : ℝ) := by
        by_contra hno; push Not at hno
        have hlt := Finset.sum_lt_sum_of_nonempty hD hno
        rw [Finset.sum_const, nsmul_eq_mul] at hlt; linarith
      rcases hex with ⟨a₀, ha₀D, ha₀cov⟩
      refine ⟨insert a₀ S, Finset.insert_subset ha₀D hSD,
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ hScard), ?_⟩
      have hfilt : (C₀.filter fun b ↦ ∀ a ∈ insert a₀ S, ¬hits a b) =
          Crem.filter fun b ↦ ¬hits a₀ b := by
        ext b; simp only [Crem, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
      rw [hfilt]
      have hpart : (Crem.filter fun b ↦ hits a₀ b).card +
          (Crem.filter fun b ↦ ¬hits a₀ b).card = Crem.card :=
        Finset.card_filter_add_card_filter_not (fun b ↦ hits a₀ b)
      have hpartR : ((Crem.filter fun b ↦ hits a₀ b).card : ℝ) +
          ((Crem.filter fun b ↦ ¬hits a₀ b).card : ℝ) = (Crem.card : ℝ) := by exact_mod_cast hpart
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      calc
        ((Crem.filter fun b ↦ ¬hits a₀ b).card : ℝ) ≤ (1 - q) * (Crem.card : ℝ) := by linarith
        _ ≤ (1 - q) * ((C₀.card : ℝ) * (1 - q) ^ s) := mul_le_mul_of_nonneg_left hCcard h1q
        _ = (C₀.card : ℝ) * (1 - q) ^ (s + 1) := by rw [pow_succ]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨S, hSD, le_trans hScard (Nat.le_succ s), ?_⟩
      have h0 : (C₀.filter fun b ↦ ∀ a ∈ S, ¬hits a b).card = 0 := by simp [Crem, hne]
      rw [h0, Nat.cast_zero]
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      positivity

end OptimalityOne

/-- First optimality theorem: for all sufficiently large `n` and every `1 ≤ m ≤ n`, there exists
a set `S` of `m * n` pairwise-distinct index triples in `(Fin n)^3` that hits every subset
`I ⊆ Fin n` of size at least `n log n / √m`. -/
theorem general_diagonalization_optimality :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → m ≤ n →
      ∃ S : Finset (Fin n × Fin n × Fin n),
        (∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) ∧
        S.card = m * n ∧
        ∀ I : Finset (Fin n), n * Real.log n / Real.sqrt m ≤ (I.card : ℝ) →
          ∃ t ∈ S, t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I := by
  refine ⟨3 ^ 5, fun n m hn hm hmn ↦ ?_⟩
  have hn243 : 243 ≤ n := le_trans (by norm_num) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hD_ge : m * n ≤ (distinctTriples n).card := by
    rw [card_distinctTriples]
    have h1 : n ≤ (n - 1) * (n - 2) := by
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; nlinarith
    calc
      m * n ≤ n * n := Nat.mul_le_mul_right n hmn
      _ ≤ n * ((n - 1) * (n - 2)) := Nat.mul_le_mul_left n h1
      _ = n * (n - 1) * (n - 2) := by ring
  set k : ℕ := Nat.ceil ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ))
  by_cases hkn : n < k
  · rcases Finset.exists_subset_card_eq hD_ge with ⟨S, hSD, hScard⟩
    refine ⟨S, fun t ht ↦ (Finset.mem_filter.mp (hSD ht)).2, hScard, fun I hI ↦ ?_⟩
    exfalso
    have hkI : k ≤ I.card := Nat.ceil_le.mpr hI
    have hIn : I.card ≤ n := by simpa using Finset.card_le_univ I
    omega
  · push Not at hkn
    have hlog_gt5 : (5 : ℝ) < Real.log (n : ℝ) := by
      rw [Real.lt_log_iff_exp_lt hn_pos]
      calc
        Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ 5 := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
          (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hratio_ge : (10 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) :=
      ratio_ge_ten hn243 hm hmn hlog_gt5
    have hratio_le1 : Real.log (n : ℝ) / Real.sqrt (m : ℝ) ≤ 1 := by
      have h1 : (n : ℝ) * (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ≤ (n : ℝ) := by
        rw [← mul_div_assoc]; exact le_trans (Nat.le_ceil _) (by exact_mod_cast hkn)
      exact (mul_le_iff_le_one_right hn_pos).mp h1
    set q : ℝ := (1 / 2 : ℝ) * (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ^ 3
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      have hnn : 0 ≤ Real.log (n : ℝ) / Real.sqrt (m : ℝ) := by positivity
      have hcub : (Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ^ 3 ≤ 1 := by
        nlinarith [sq_nonneg (Real.log (n : ℝ) / Real.sqrt (m : ℝ))]
      dsimp only [q]; linarith
    let D := distinctTriples n
    let C₀ := (Finset.univ : Finset (Fin n)).powersetCard k
    have hD_nonempty : D.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Nat.mul_pos hm (by omega)) hD_ge)
    have hcov : ∀ I ∈ C₀,
        q * (D.card : ℝ) ≤
          ((D.filter fun t ↦ t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I).card : ℝ) := by
      intro I hI
      rw [card_distinctTriples_in, (Finset.mem_powersetCard.mp hI).2, card_distinctTriples]
      have hD_le : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
        have hnat : n * (n - 1) * (n - 2) ≤ n ^ 3 :=
          calc
            n * (n - 1) * (n - 2) ≤ n * n * n :=
              Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le _ _)) (Nat.sub_le _ _)
            _ = n ^ 3 := by ring
        exact_mod_cast hnat
      have hprod_ge : ((k - 2 : ℕ) : ℝ) ^ 3 ≤ ((k * (k - 1) * (k - 2) : ℕ) : ℝ) := by
        have hnat : (k - 2) ^ 3 ≤ k * (k - 1) * (k - 2) :=
          calc
            (k - 2) ^ 3 = (k - 2) * (k - 2) * (k - 2) := by ring
            _ ≤ k * (k - 1) * (k - 2) :=
              Nat.mul_le_mul_right _
                (Nat.mul_le_mul (Nat.sub_le k 2) (Nat.sub_le_sub_left (by norm_num) k))
        exact_mod_cast hnat
      have hcub : q * (n : ℝ) ^ 3 ≤ ((k - 2 : ℕ) : ℝ) ^ 3 := by
        have heq : q * (n : ℝ) ^ 3 =
            (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ^ 3 := by
          dsimp only [q]; ring
        rw [heq]; exact ceil_sub_two_cube_ge hratio_ge
      calc
        q * ((n * (n - 1) * (n - 2) : ℕ) : ℝ) ≤ q * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hD_le hq0
        _ ≤ ((k - 2 : ℕ) : ℝ) ^ 3 := hcub
        _ ≤ ((k * (k - 1) * (k - 2) : ℕ) : ℝ) := hprod_ge
    rcases greedy_hitting_set D C₀ (fun t I ↦ t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I)
        hD_nonempty hq1 hcov (m * n) with ⟨S₀, hS₀D, hS₀card, hCrem⟩
    have hCrem_lt1 : ((C₀.filter fun I ↦ ∀ t ∈ S₀, ¬(t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I)).card : ℝ) <
        1 := by
      have hC0_le : (C₀.card : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
        have hch : (C₀.card : ℝ) ≤ (n : ℝ) ^ k := by
          exact_mod_cast (by simpa [C₀] using nat_choose_le_pow n k : C₀.card ≤ n ^ k)
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]; exact hch
      have h1q_le : (1 - q) ^ (m * n) ≤ Real.exp (-((m * n : ℕ) : ℝ) * q) := by
        calc
          (1 - q) ^ (m * n) ≤ (Real.exp (-q)) ^ (m * n) :=
            pow_le_pow_left₀ (sub_nonneg.mpr hq1) (by linarith [Real.add_one_le_exp (-q)]) _
          _ = Real.exp (-((m * n : ℕ) : ℝ) * q) := by rw [← Real.exp_nat_mul]; ring_nf
      have hk_le : (k : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) := by
        linarith [Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) by
          positivity)]
      have hmq_eq : ((m * n : ℕ) : ℝ) * q =
          (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / Real.sqrt (m : ℝ) := by
        have hpow3 : (Real.sqrt (m : ℝ)) ^ 3 = (m : ℝ) * Real.sqrt (m : ℝ) := by
          calc
            (Real.sqrt (m : ℝ)) ^ 3 = (Real.sqrt (m : ℝ)) ^ 2 * Real.sqrt (m : ℝ) := by ring
            _ = (m : ℝ) * Real.sqrt (m : ℝ) := by rw [Real.sq_sqrt (by positivity)]
        dsimp only [q]; push_cast; rw [div_pow, hpow3]
        field_simp [hsqrtm_pos.ne', hm_pos.ne']
      have hexp_neg : (k : ℝ) * Real.log (n : ℝ) - ((m * n : ℕ) : ℝ) * q < 0 := by
        rw [hmq_eq]
        have h1 : (k : ℝ) * Real.log (n : ℝ) ≤
            2 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) := by
          calc
            (k : ℝ) * Real.log (n : ℝ)
              ≤ 2 * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_right hk_le (le_of_lt hlog_pos)
            _ = 2 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) := by ring
        have hpos_fac : 0 < (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ) := by positivity
        have heq2 : (1 / 2 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / Real.sqrt (m : ℝ) =
            ((1 / 2 : ℝ) * Real.log (n : ℝ)) *
              ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) := by ring
        rw [heq2]
        have h2 := mul_lt_mul_of_pos_right (show (2 : ℝ) < (1 / 2 : ℝ) * Real.log (n : ℝ) by
          linarith) hpos_fac
        linarith
      calc
        ((C₀.filter fun I ↦ ∀ t ∈ S₀, ¬(t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I)).card : ℝ)
          ≤ (C₀.card : ℝ) * (1 - q) ^ (m * n) := by simpa [C₀] using hCrem
        _ ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) * Real.exp (-((m * n : ℕ) : ℝ) * q) :=
          mul_le_mul hC0_le h1q_le (pow_nonneg (sub_nonneg.mpr hq1) _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp ((k : ℝ) * Real.log (n : ℝ) - ((m * n : ℕ) : ℝ) * q) := by
          rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
        _ = 1 := Real.exp_zero
    have hCrem_empty : (C₀.filter fun I ↦ ∀ t ∈ S₀, ¬(t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I)) = ∅ := by
      rw [← Finset.card_eq_zero]
      have hlt : (C₀.filter fun I ↦ ∀ t ∈ S₀, ¬(t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I)).card < 1 := by
        exact_mod_cast hCrem_lt1
      omega
    have hpad_le : m * n - S₀.card ≤ (D \ S₀).card := by
      rw [Finset.card_sdiff_of_subset hS₀D]; change m * n ≤ D.card at hD_ge; omega
    rcases Finset.exists_subset_card_eq hpad_le with ⟨P, hPsub, hPcard⟩
    refine ⟨S₀ ∪ P, ?_, ?_, ?_⟩
    · intro t ht
      exact (Finset.mem_filter.mp
        ((Finset.union_subset hS₀D (hPsub.trans Finset.sdiff_subset)) ht)).2
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hPsub), hPcard]; omega
    · intro I hI
      rcases Finset.exists_subset_card_eq (Nat.ceil_le.mpr hI) with ⟨I', hI'sub, hI'card⟩
      have hI'C₀ : I' ∈ C₀ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I', hI'card⟩
      have hnot : I' ∉ C₀.filter (fun J ↦ ∀ t ∈ S₀, ¬(t.1 ∈ J ∧ t.2.1 ∈ J ∧ t.2.2 ∈ J)) := by
        rw [hCrem_empty]; simp
      simp only [Finset.mem_filter, hI'C₀, true_and, not_forall, not_not] at hnot
      rcases hnot with ⟨t, htS₀, h1, h2, h3⟩
      exact ⟨t, Finset.mem_union_left P htS₀, hI'sub h1, hI'sub h2, hI'sub h3⟩

/-! ### Part 3: Second Optimality Construction and Free Tensors (`thm:opt2`) -/

section OptimalityTwo

private def overlappingPairs {α : Type*} [DecidableEq α] (S : Finset (Finset α)) :
    Finset (Finset α × Finset α) :=
  (S ×ˢ S).filter fun q ↦ q.1 ≠ q.2 ∧ 2 ≤ (q.1 ∩ q.2).card

private lemma card_overlappingPairs_powersetCard_three (N : ℕ) :
    (overlappingPairs ((Finset.univ : Finset (Fin N)).powersetCard 3)).card ≤
      3 * N * ((Finset.univ : Finset (Fin N)).powersetCard 3).card := by
  let T := (Finset.univ : Finset (Fin N)).powersetCard 3
  have hbound : overlappingPairs T ⊆
      T.biUnion fun t₁ ↦
        ((t₁.powersetCard 2).biUnion fun s ↦
          (Finset.univ : Finset (Fin N)).image fun y ↦ (t₁, insert y s)) := by
    intro ⟨t₁, t₂⟩ hq
    simp only [overlappingPairs, Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨ht₁, ht₂⟩, _, hinter⟩
    have hcard₂ : t₂.card = 3 := (Finset.mem_powersetCard.mp ht₂).2
    rcases Finset.exists_subset_card_eq hinter with ⟨s, hs_sub, hs_card⟩
    have hs_t₁ : s ⊆ t₁ := hs_sub.trans Finset.inter_subset_left
    have hs_t₂ : s ⊆ t₂ := hs_sub.trans Finset.inter_subset_right
    have hsdiff_pos : 0 < (t₂ \ s).card := by
      rw [Finset.card_sdiff_of_subset hs_t₂, hcard₂, hs_card]; omega
    rcases Finset.card_pos.mp hsdiff_pos with ⟨y, hy⟩
    have ht₂_eq : insert y s = t₂ := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.insert_subset (Finset.mem_sdiff.mp hy).1 hs_t₂) ?_
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hy).2, hs_card, hcard₂]
    exact Finset.mem_biUnion.mpr ⟨t₁, ht₁, Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_powersetCard.mpr ⟨hs_t₁, hs_card⟩,
        Finset.mem_image.mpr ⟨y, Finset.mem_univ y, by rw [ht₂_eq]⟩⟩⟩
  calc
    (overlappingPairs T).card ≤ _ := Finset.card_le_card hbound
    _ ≤ ∑ t₁ ∈ T,
          ((t₁.powersetCard 2).biUnion fun s ↦
            (Finset.univ : Finset (Fin N)).image fun y ↦ (t₁, insert y s)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t₁ ∈ T, 3 * N := by
        refine Finset.sum_le_sum fun t₁ ht₁ ↦ ?_
        have hcard₁ : t₁.card = 3 := (Finset.mem_powersetCard.mp ht₁).2
        calc
          _ ≤ ∑ s ∈ t₁.powersetCard 2,
                ((Finset.univ : Finset (Fin N)).image fun y ↦ (t₁, insert y s)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ t₁.powersetCard 2, N :=
              Finset.sum_le_sum fun _ _ ↦ le_trans Finset.card_image_le (by simp)
          _ = 3 * N := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hcard₁]; norm_num
    _ = 3 * N * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma prune_overlappingPairs {α : Type*} [DecidableEq α] :
    ∀ k : ℕ, ∀ (U : Finset α) (S : Finset (Finset α)),
      (∀ t ∈ S, t ⊆ U) → (overlappingPairs S).card ≤ k →
      ∃ U' ⊆ U, 2 * (U.card - U'.card) ≤ (overlappingPairs S).card ∧
        ∀ t₁ ∈ S.filter (· ⊆ U'), ∀ t₂ ∈ S.filter (· ⊆ U'), t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro U S _ hk
    refine ⟨U, Finset.Subset.rfl, by simp, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hmem : (t₁, t₂) ∈ overlappingPairs S := by
      simp only [overlappingPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(Finset.mem_filter.mp ht₁).1, (Finset.mem_filter.mp ht₂).1⟩, hne, hgt⟩
    have := Finset.card_pos.mpr ⟨_, hmem⟩; omega
  | succ k ih =>
    intro U S hSU hk
    by_cases hclean : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1
    · exact ⟨U, Finset.Subset.rfl, by simp, fun t₁ ht₁ t₂ ht₂ hne ↦
        hclean t₁ (Finset.mem_filter.mp ht₁).1 t₂ (Finset.mem_filter.mp ht₂).1 hne⟩
    · push Not at hclean
      rcases hclean with ⟨t₁, ht₁S, t₂, ht₂S, hne, hinter⟩
      rcases Finset.card_pos.mp (by omega : 0 < (t₁ ∩ t₂).card) with ⟨v, hv⟩
      have hv₁ : v ∈ t₁ := (Finset.mem_inter.mp hv).1
      have hv₂ : v ∈ t₂ := (Finset.mem_inter.mp hv).2
      have hvU : v ∈ U := hSU t₁ ht₁S hv₁
      let U₁ := U.erase v
      let S₁ := S.filter (· ⊆ U₁)
      have hO_sub : overlappingPairs S₁ ⊆ overlappingPairs S := by
        intro q hq
        simp only [overlappingPairs, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨(Finset.filter_subset _ _) hq.1.1, (Finset.filter_subset _ _) hq.1.2⟩, hq.2⟩
      have hmem12 : (t₁, t₂) ∈ overlappingPairs S := by
        simp only [overlappingPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ht₁S, ht₂S⟩, hne, hinter⟩
      have hmem21 : (t₂, t₁) ∈ overlappingPairs S := by
        simp only [overlappingPairs, Finset.mem_filter, Finset.mem_product]
        rw [Finset.inter_comm]; exact ⟨⟨ht₂S, ht₁S⟩, hne.symm, hinter⟩
      have hnot12 : (t₁, t₂) ∉ overlappingPairs S₁ := fun h ↦
        (Finset.notMem_erase v U)
          ((Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).2 hv₁)
      have hnot21 : (t₂, t₁) ∉ overlappingPairs S₁ := fun h ↦
        (Finset.notMem_erase v U)
          ((Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).2 hv₂)
      have hdrop : (overlappingPairs S₁).card + 2 ≤ (overlappingPairs S).card := by
        have hdisj : Disjoint (overlappingPairs S₁) {(t₁, t₂), (t₂, t₁)} := by
          rw [Finset.disjoint_right]
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        have hpair : ({(t₁, t₂), (t₂, t₁)} : Finset (Finset α × Finset α)).card = 2 := by
          simp [show (t₁, t₂) ≠ (t₂, t₁) from fun h ↦ hne (Prod.mk.inj h).1]
        calc
          (overlappingPairs S₁).card + 2
            = (overlappingPairs S₁ ∪ {(t₁, t₂), (t₂, t₁)}).card := by
              rw [Finset.card_union_of_disjoint hdisj, hpair]
          _ ≤ (overlappingPairs S).card := Finset.card_le_card (Finset.union_subset hO_sub
              (Finset.insert_subset hmem12 (Finset.singleton_subset_iff.mpr hmem21)))
      rcases ih U₁ S₁ (fun t ht ↦ (Finset.mem_filter.mp ht).2) (by omega) with
        ⟨U', hU'U₁, hU'card, hU'clean⟩
      refine ⟨U', hU'U₁.trans (Finset.erase_subset v U), ?_, ?_⟩
      · have hU₁card : U₁.card = U.card - 1 := Finset.card_erase_of_mem hvU
        have hle1 : U'.card ≤ U₁.card := Finset.card_le_card hU'U₁
        have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨v, hvU⟩
        omega
      · have hfilt : S.filter (· ⊆ U') = S₁.filter (· ⊆ U') := by
          ext t; simp only [S₁, Finset.mem_filter]
          exact ⟨fun ⟨ht, htU'⟩ ↦ ⟨⟨ht, htU'.trans hU'U₁⟩, htU'⟩,
            fun ⟨⟨ht, _⟩, htU'⟩ ↦ ⟨ht, htU'⟩⟩
        rw [hfilt]; exact hU'clean

private lemma free_opt_event2_le {N m : ℕ} (hN20 : 20 ≤ N) (hm : 1 ≤ m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_def : p = ((N * m : ℕ) : ℝ) /
      (3 * (((Finset.univ : Finset (Fin N)).powersetCard 3).card : ℝ))) :
    let T := (Finset.univ : Finset (Fin N)).powersetCard 3
    ∑ S ∈ T.powerset.filter (fun S ↦ 12 * m ^ 2 < (overlappingPairs S).card),
      bernoulliWeight p T S ≤ 1 / 4 := by
  intro T
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hTcard_eq : 6 * T.card = N * (N - 1) * (N - 2) := by
    have : T.card = N.choose 3 := by simp [T]
    rw [this, six_mul_choose_three]
  have hTcard_pos : 0 < T.card := by
    have : 0 < 6 * T.card := by
      rw [hTcard_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hTcard_posR : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTcard_pos
  have hfilt : T.powerset.filter (fun S ↦ 12 * m ^ 2 < (overlappingPairs S).card) =
      T.powerset.filter (fun S ↦ ((12 * m ^ 2 : ℕ) : ℝ) < ((overlappingPairs S).card : ℝ)) := by
    ext S; simp only [Finset.mem_filter, Nat.cast_lt]
  rw [hfilt]
  have hmark := markov_bernoulliWeight hp0 hp1 T (fun S ↦ ((overlappingPairs S).card : ℝ))
    (fun _ _ ↦ by positivity) (t := ((12 * m ^ 2 : ℕ) : ℝ)) (by positivity)
  have hexp_bad :
      ∑ S ∈ T.powerset, bernoulliWeight p T S * ((overlappingPairs S).card : ℝ) =
        ((overlappingPairs T).card : ℝ) * p ^ 2 := by
    have hrew : ∀ S ∈ T.powerset,
        bernoulliWeight p T S * ((overlappingPairs S).card : ℝ) =
          ∑ q ∈ overlappingPairs T,
            if q.1 ∈ S ∧ q.2 ∈ S then bernoulliWeight p T S else 0 := by
      intro S hS
      have hST : S ⊆ T := Finset.mem_powerset.mp hS
      have hsub : overlappingPairs S =
          (overlappingPairs T).filter fun q ↦ q.1 ∈ S ∧ q.2 ∈ S := by
        ext ⟨t₁, t₂⟩
        simp only [overlappingPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨hST h1, hST h2⟩, h3⟩, h1, h2⟩,
          fun ⟨⟨_, h3⟩, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
      have hcard : ((overlappingPairs S).card : ℝ) =
          ∑ q ∈ overlappingPairs T, if q.1 ∈ S ∧ q.2 ∈ S then (1 : ℝ) else 0 := by
        rw [hsub]; simp
      rw [hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hinner : ∀ q ∈ overlappingPairs T,
        ∑ S ∈ T.powerset, (if q.1 ∈ S ∧ q.2 ∈ S then bernoulliWeight p T S else 0) = p ^ 2 := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      rw [← Finset.sum_filter]
      have hf : T.powerset.filter (fun S ↦ q.1 ∈ S ∧ q.2 ∈ S) =
          T.powerset.filter (fun S ↦ ({q.1, q.2} : Finset (Finset (Fin N))) ⊆ S) := by
        ext S; simp [Finset.insert_subset_iff]
      have hpair : ({q.1, q.2} : Finset (Finset (Fin N))) ⊆ T :=
        Finset.insert_subset (Finset.mem_product.mp hq'.1).1
          (Finset.singleton_subset_iff.mpr (Finset.mem_product.mp hq'.1).2)
      rw [hf, sum_powerset_filter_subset_bernoulliWeight p hpair]
      simp [hq'.2.1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hbad_le : ((overlappingPairs T).card : ℝ) * p ^ 2 ≤ 3 * (m : ℝ) ^ 2 := by
    have hB : ((overlappingPairs T).card : ℝ) ≤ 3 * (N : ℝ) * (T.card : ℝ) := by
      exact_mod_cast card_overlappingPairs_powersetCard_three N
    have hT_ge : (N : ℝ) ^ 3 ≤ 9 * (T.card : ℝ) := by
      have h1 : 2 * N ^ 2 ≤ 3 * ((N - 1) * (N - 2)) := by
        zify [show 1 ≤ N by omega, show 2 ≤ N by omega]; nlinarith
      have hnat : 2 * N ^ 3 ≤ 3 * (6 * T.card) := by
        rw [hTcard_eq]
        calc
          2 * N ^ 3 = N * (2 * N ^ 2) := by ring
          _ ≤ N * (3 * ((N - 1) * (N - 2))) := Nat.mul_le_mul_left N h1
          _ = 3 * (N * (N - 1) * (N - 2)) := by ring
      have hnatR : 2 * (N : ℝ) ^ 3 ≤ 3 * (6 * (T.card : ℝ)) := by exact_mod_cast hnat
      linarith
    calc
      ((overlappingPairs T).card : ℝ) * p ^ 2
        ≤ (3 * (N : ℝ) * (T.card : ℝ)) * (((N * m : ℕ) : ℝ) / (3 * (T.card : ℝ))) ^ 2 := by
          rw [← hp_def]; exact mul_le_mul_of_nonneg_right hB (sq_nonneg p)
      _ = (N : ℝ) ^ 3 * (m : ℝ) ^ 2 / (3 * (T.card : ℝ)) := by
          push_cast; field_simp [hTcard_posR.ne']
      _ ≤ (9 * (T.card : ℝ)) * (m : ℝ) ^ 2 / (3 * (T.card : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT_ge (sq_nonneg _))
            (by positivity)
      _ = 3 * (m : ℝ) ^ 2 := by field_simp [hTcard_posR.ne']; ring
  rw [hexp_bad] at hmark
  have hdiv : 3 * (m : ℝ) ^ 2 / ((12 * m ^ 2 : ℕ) : ℝ) = 1 / 4 := by
    push_cast; field_simp [hm_pos.ne']; norm_num
  calc
    _ ≤ ((overlappingPairs T).card : ℝ) * p ^ 2 / ((12 * m ^ 2 : ℕ) : ℝ) := hmark
    _ ≤ 3 * (m : ℝ) ^ 2 / ((12 * m ^ 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hbad_le (by positivity)
    _ = 1 / 4 := hdiv

private lemma free_opt_event3_lt {n m : ℕ} (hn243 : 243 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hlog : (120 : ℝ) < Real.log (n : ℝ))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_ge : (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤ p) :
    let N := 2 * n
    let T := (Finset.univ : Finset (Fin N)).powersetCard 3
    let k := Nat.ceil ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ))
    let C_N := (Finset.univ : Finset (Fin N)).powersetCard k
    ∑ S ∈ T.powerset.filter (fun S ↦ ∃ I ∈ C_N, Disjoint S (I.powersetCard 3)),
      bernoulliWeight p T S < 1 / 3 := by
  intro N T k C_N
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hratio_ge : (10 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) :=
    ratio_ge_ten hn243 hm hmn (by linarith)
  let E₃ := T.powerset.filter fun S ↦ ∃ I ∈ C_N, Disjoint S (I.powersetCard 3)
  have hsub : E₃ ⊆
      C_N.biUnion fun I ↦ T.powerset.filter (fun S ↦ Disjoint S (I.powersetCard 3)) :=
    fun S hS ↦ by
      rcases Finset.mem_filter.mp hS with ⟨hST, I, hIC, hd⟩
      exact Finset.mem_biUnion.mpr ⟨I, hIC, Finset.mem_filter.mpr ⟨hST, hd⟩⟩
  have hunion : ∑ S ∈ E₃, bernoulliWeight p T S ≤ (C_N.card : ℝ) * (1 - p) ^ (k.choose 3) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦
      bernoulliWeight_nonneg hp0 hp1 T S
    have h2 := sum_biUnion_le_of_nonneg C_N
      (fun I ↦ T.powerset.filter (fun S ↦ Disjoint S (I.powersetCard 3)))
      (bernoulliWeight p T) (bernoulliWeight_nonneg hp0 hp1 T)
    have hinner : ∀ I ∈ C_N,
        ∑ S ∈ T.powerset.filter (fun S ↦ Disjoint S (I.powersetCard 3)), bernoulliWeight p T S =
          (1 - p) ^ (k.choose 3) := by
      intro I hI
      have hIsubT : I.powersetCard 3 ⊆ T := fun t ht ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, (Finset.mem_powersetCard.mp ht).2⟩
      rw [sum_powerset_filter_disjoint_bernoulliWeight p hIsubT, Finset.card_powersetCard,
        (Finset.mem_powersetCard.mp hI).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul] at h2
    exact le_trans h1 h2
  have hCN_le : (C_N.card : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (N : ℝ)) := by
    have hch : (C_N.card : ℝ) ≤ (N : ℝ) ^ k := by
      exact_mod_cast (by simpa [C_N] using nat_choose_le_pow N k : C_N.card ≤ N ^ k)
    rw [Real.exp_nat_mul, Real.exp_log hN_pos]; exact hch
  have h1p_le : (1 - p) ^ (k.choose 3) ≤ Real.exp (-p * (k.choose 3 : ℝ)) := by
    calc
      (1 - p) ^ (k.choose 3) ≤ (Real.exp (-p)) ^ (k.choose 3) :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) _
      _ = Real.exp (-p * (k.choose 3 : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hk_ch_ge : (1 / 12 : ℝ) * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ^ 3 ≤
      (k.choose 3 : ℝ) := by
    have hprod_ge : ((k - 2 : ℕ) : ℝ) ^ 3 ≤ 6 * (k.choose 3 : ℝ) := by
      have hnat : (k - 2) ^ 3 ≤ 6 * k.choose 3 := by
        rw [six_mul_choose_three]
        calc
          (k - 2) ^ 3 = (k - 2) * (k - 2) * (k - 2) := by ring
          _ ≤ k * (k - 1) * (k - 2) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.sub_le k 2) (Nat.sub_le_sub_left (by norm_num) k))
      exact_mod_cast hnat
    have hcub : (1 / 2 : ℝ) * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ^ 3 ≤
        ((k - 2 : ℕ) : ℝ) ^ 3 := ceil_sub_two_cube_ge hratio_ge
    linarith
  have hpch_ge : (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (24 * Real.sqrt (m : ℝ)) ≤
      p * (k.choose 3 : ℝ) := by
    have hpow3 : (Real.sqrt (m : ℝ)) ^ 3 = (m : ℝ) * Real.sqrt (m : ℝ) := by
      calc
        (Real.sqrt (m : ℝ)) ^ 3 = (Real.sqrt (m : ℝ)) ^ 2 * Real.sqrt (m : ℝ) := by ring
        _ = (m : ℝ) * Real.sqrt (m : ℝ) := by rw [Real.sq_sqrt (by positivity)]
    calc
      (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (24 * Real.sqrt (m : ℝ))
        = ((m : ℝ) / (2 * (n : ℝ) ^ 2)) *
            ((1 / 12 : ℝ) * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) ^ 3) := by
          rw [div_pow, hpow3]; field_simp [hn_pos.ne', hm_pos.ne', hsqrtm_pos.ne']; ring
      _ ≤ p * (k.choose 3 : ℝ) := mul_le_mul hp_ge hk_ch_ge (by positivity) hp0
  have hk_logN_le : (k : ℝ) * Real.log (N : ℝ) ≤
      4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ) := by
    have hk_le : (k : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) by
        positivity)]
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hN_eq : (N : ℝ) = 2 * (n : ℝ) := by simp [N]
      rw [hN_eq, Real.log_mul (by norm_num) hn_pos.ne']
      linarith [Real.log_le_log (by norm_num)
        (show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast le_trans (by norm_num : 2 ≤ 243) hn243)]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    calc
      (k : ℝ) * Real.log (N : ℝ)
        ≤ (2 * ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ))) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul hk_le hlogN_le hlogN_nn (by positivity)
      _ = 4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ) := by ring
  have hexp_lt : (k : ℝ) * Real.log (N : ℝ) - p * (k.choose 3 : ℝ) < -2 := by
    have hfac_ge : (10 : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ) := by
      have heq : (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ) =
          ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ)) * Real.log (n : ℝ) := by ring
      rw [heq]; nlinarith
    have hdiff : 4 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ) -
        (n : ℝ) * (Real.log (n : ℝ)) ^ 3 / (24 * Real.sqrt (m : ℝ)) =
        ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (m : ℝ)) *
          (4 - Real.log (n : ℝ) / 24) := by ring
    nlinarith
  have hexp_m2 : Real.exp (-2 : ℝ) < 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 2) (by norm_num)]
    have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  calc
    ∑ S ∈ E₃, bernoulliWeight p T S ≤ (C_N.card : ℝ) * (1 - p) ^ (k.choose 3) := hunion
    _ ≤ Real.exp ((k : ℝ) * Real.log (N : ℝ)) * Real.exp (-p * (k.choose 3 : ℝ)) :=
      mul_le_mul hCN_le h1p_le (pow_nonneg (sub_nonneg.mpr hp1) _) (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((k : ℝ) * Real.log (N : ℝ) - p * (k.choose 3 : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    _ < Real.exp (-2 : ℝ) := Real.exp_lt_exp.mpr hexp_lt
    _ < 1 / 3 := hexp_m2

end OptimalityTwo

/-- Second optimality theorem: for all sufficiently large `n` and every `m` with
`(log n)^2 ≤ m ≤ √(n / 6)`, there exists a 3-uniform hypergraph `S` on `Fin n` of size at most
`2 m n` whose distinct edges intersect in at most one vertex and that hits every subset
`I ⊆ Fin n` of size at least `n log n / √m`. -/
theorem free_diagonalization_optimality :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n →
      (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) → (m : ℝ) ≤ Real.sqrt ((n : ℝ) / 6) →
      ∃ S : Finset (Finset (Fin n)),
        (∀ t ∈ S, t.card = 3) ∧
        S.card ≤ 2 * m * n ∧
        (∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1) ∧
        ∀ I : Finset (Fin n), (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) ≤ (I.card : ℝ) →
          ∃ t ∈ S, t ⊆ I := by
  refine ⟨3 ^ 120, fun n m hn hm_lo hm_hi ↦ ?_⟩
  have hn243 : 243 ≤ n := le_trans (calc
    243 = 3 ^ 5 := by norm_num
    _ ≤ 3 ^ 120 := Nat.pow_le_pow_right (by norm_num) (by norm_num)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_gt120 : (120 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    calc
      Real.exp 120 = (Real.exp 1) ^ 120 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (3 : ℝ) ^ 120 := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
        (le_of_lt (Real.exp_pos 1)) (by norm_num)
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_nat : 1 ≤ m := by exact_mod_cast hm_ge1
  have h6m2_le_n : 6 * m ^ 2 ≤ n := by
    have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) / 6 :=
      le_trans (pow_le_pow_left₀ (by positivity) hm_hi 2)
        (le_of_eq (Real.sq_sqrt (by positivity)))
    exact_mod_cast (show (6 * m ^ 2 : ℝ) ≤ (n : ℝ) by linarith)
  have hmn : m ≤ n := by nlinarith
  let N : ℕ := 2 * n
  have hN20 : 20 ≤ N := by omega
  let T : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 3
  have hTcard_eq : 6 * T.card = N * (N - 1) * (N - 2) := by
    have : T.card = N.choose 3 := by simp [T]
    rw [this, six_mul_choose_three]
  have hTcard_pos : 0 < T.card := by
    have : 0 < 6 * T.card := by
      rw [hTcard_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hTcard_posR : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTcard_pos
  set p : ℝ := ((N * m : ℕ) : ℝ) / (3 * (T.card : ℝ))
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : 2 * m ≤ (N - 1) * (N - 2) := by
      have h2mN : 2 * m ≤ N := by omega
      zify [show 1 ≤ N by omega, show 2 ≤ N by omega]; nlinarith
    have h6 : 2 * (N * m) ≤ 6 * T.card := by
      rw [hTcard_eq]
      calc
        2 * (N * m) = N * (2 * m) := by ring
        _ ≤ N * ((N - 1) * (N - 2)) := Nat.mul_le_mul_left N h1
        _ = N * (N - 1) * (N - 2) := by ring
    have h6R : (2 * (N * m : ℕ) : ℝ) ≤ 6 * (T.card : ℝ) := by exact_mod_cast h6
    linarith
  have hp_ge : (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤ p := by
    have hT_le : 6 * (T.card : ℝ) ≤ (N : ℝ) ^ 3 := by
      have hnat : 6 * T.card ≤ N ^ 3 := by
        rw [hTcard_eq]
        calc
          N * (N - 1) * (N - 2) ≤ N * N * N :=
            Nat.mul_le_mul (Nat.mul_le_mul_left N (Nat.sub_le _ _)) (Nat.sub_le _ _)
          _ = N ^ 3 := by ring
      exact_mod_cast hnat
    have h3T : 3 * (T.card : ℝ) ≤ (N : ℝ) ^ 3 / 2 := by linarith
    have hN_eq : (N : ℝ) = 2 * (n : ℝ) := by simp [N]
    calc
      (m : ℝ) / (2 * (n : ℝ) ^ 2) = (N : ℝ) * (m : ℝ) / ((N : ℝ) ^ 3 / 2) := by
        rw [hN_eq]; field_simp [hn_pos.ne']
      _ ≤ ((N * m : ℕ) : ℝ) / (3 * (T.card : ℝ)) := by
        push_cast; exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3T
  let k := Nat.ceil ((n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ))
  let C_N := (Finset.univ : Finset (Fin N)).powersetCard k
  let E₁ := T.powerset.filter fun S ↦ 2 * m * n < S.card
  let E₂ := T.powerset.filter fun S ↦ 12 * m ^ 2 < (overlappingPairs S).card
  let E₃ := T.powerset.filter fun S ↦ ∃ I ∈ C_N, Disjoint S (I.powersetCard 3)
  have hE₁ : ∑ S ∈ E₁, bernoulliWeight p T S ≤ 1 / 3 := by
    have hfilt : E₁ = T.powerset.filter fun S ↦ ((2 * m * n : ℕ) : ℝ) < (S.card : ℝ) := by
      ext S; simp only [E₁, Finset.mem_filter, Nat.cast_lt]
    rw [hfilt]
    have hmark := markov_bernoulliWeight hp0 hp1 T (fun S ↦ (S.card : ℝ))
      (fun _ _ ↦ by positivity) (t := ((2 * m * n : ℕ) : ℝ)) (by positivity)
    rw [sum_powerset_bernoulliWeight_card] at hmark
    have hexp : p * (T.card : ℝ) / ((2 * m * n : ℕ) : ℝ) = 1 / 3 := by
      dsimp only [p, N]; push_cast; field_simp [hTcard_posR.ne', hm_pos.ne', hn_pos.ne']
    linarith
  have hE₂ : ∑ S ∈ E₂, bernoulliWeight p T S ≤ 1 / 4 :=
    free_opt_event2_le hN20 hm_nat hp0 hp1 rfl
  have hE₃ : ∑ S ∈ E₃, bernoulliWeight p T S < 1 / 3 :=
    free_opt_event3_lt hn243 hm_nat hmn hlog_gt120 hp0 hp1 hp_ge
  have hex_good : ∃ S₀ ∈ T.powerset, S₀ ∉ E₁ ∧ S₀ ∉ E₂ ∧ S₀ ∉ E₃ := by
    by_contra hno; push Not at hno
    have hcov : T.powerset ⊆ E₁ ∪ E₂ ∪ E₃ := fun S hS ↦ by
      by_cases h1 : S ∈ E₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : S ∈ E₂
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact Finset.mem_union_right _ (hno S hS h1 h2)
    have h1 : (1 : ℝ) ≤ ∑ S ∈ E₁ ∪ E₂ ∪ E₃, bernoulliWeight p T S := by
      rw [← sum_powerset_bernoulliWeight p T]
      exact Finset.sum_le_sum_of_subset_of_nonneg hcov fun S _ _ ↦
        bernoulliWeight_nonneg hp0 hp1 T S
    have hA := sum_union_le_of_nonneg (E₁ ∪ E₂) E₃ (bernoulliWeight p T)
      (bernoulliWeight_nonneg hp0 hp1 T)
    have hB := sum_union_le_of_nonneg E₁ E₂ (bernoulliWeight p T)
      (bernoulliWeight_nonneg hp0 hp1 T)
    linarith
  rcases hex_good with ⟨S₀, hS₀T, hnotE₁, hnotE₂, hnotE₃⟩
  have hS₀_sub : S₀ ⊆ T := Finset.mem_powerset.mp hS₀T
  have hS₀_card : S₀.card ≤ 2 * m * n := by
    simp only [E₁, Finset.mem_filter, hS₀T, true_and, not_lt] at hnotE₁; exact hnotE₁
  have hS₀_bad : (overlappingPairs S₀).card ≤ 12 * m ^ 2 := by
    simp only [E₂, Finset.mem_filter, hS₀T, true_and, not_lt] at hnotE₂; exact hnotE₂
  have hS₀_cov : ∀ I ∈ C_N, ∃ t ∈ S₀, t ⊆ I := by
    intro I hI
    simp only [E₃, Finset.mem_filter, hS₀T, true_and, not_exists, not_and] at hnotE₃
    rcases Finset.not_disjoint_iff.mp (hnotE₃ I hI) with ⟨t, htS₀, htI⟩
    exact ⟨t, htS₀, (Finset.mem_powersetCard.mp htI).1⟩
  rcases prune_overlappingPairs (12 * m ^ 2) (Finset.univ : Finset (Fin N)) S₀
      (fun t _ ↦ Finset.subset_univ t) hS₀_bad with ⟨U', _, hU'card, hU'clean⟩
  have hU'_ge_n : n ≤ U'.card := by
    have : (Finset.univ : Finset (Fin N)).card = 2 * n := by simp [N]
    rw [this] at hU'card; omega
  rcases Finset.exists_subset_card_eq hU'_ge_n with ⟨U'', hU''U', hU''card⟩
  let e : Fin n ≃ {x : Fin N // x ∈ U''} :=
    (Fintype.equivFinOfCardEq (by simp [hU''card])).symm
  let f : Fin n ↪ Fin N := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  let S_final : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter fun t ↦ t.map f ∈ S₀
  refine ⟨S_final, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
  · have hsub : S_final.image (fun t ↦ t.map f) ⊆ S₀ := fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩; exact (Finset.mem_filter.mp ht).2
    have hinj : Set.InjOn (fun t : Finset (Fin n) ↦ t.map f) (S_final : Set (Finset (Fin n))) :=
      fun _ _ _ _ h ↦ Finset.map_injective f h
    rw [← Finset.card_image_of_injOn hinj]; exact le_trans (Finset.card_le_card hsub) hS₀_card
  · intro t₁ ht₁ t₂ ht₂ hne
    have hmemU' : ∀ {t}, t ∈ S_final → t.map f ∈ S₀.filter (· ⊆ U') := fun ht ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact hU''U' (e a).2⟩
    have hle := hU'clean _ (hmemU' ht₁) _ (hmemU' ht₂) (fun h ↦ hne (Finset.map_injective f h))
    rw [← Finset.map_inter, Finset.card_map] at hle; exact hle
  · intro I hI
    rcases Finset.exists_subset_card_eq (Nat.ceil_le.mpr hI) with ⟨I₀, hI₀I, hI₀card⟩
    have hI₀_CN : I₀.map f ∈ C_N :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, hI₀card]⟩
    rcases hS₀_cov (I₀.map f) hI₀_CN with ⟨s, hsS₀, hsI₀⟩
    let t := I₀.filter fun a ↦ f a ∈ s
    have hmap : t.map f = s := by
      ext x; simp only [t, Finset.mem_map, Finset.mem_filter]
      exact ⟨fun ⟨a, ⟨_, hfa⟩, hEq⟩ ↦ hEq ▸ hfa, fun hx ↦ by
        rcases Finset.mem_map.mp (hsI₀ hx) with ⟨a, haI₀, rfl⟩; exact ⟨a, ⟨haI₀, hx⟩, rfl⟩⟩
    have ht_card : t.card = 3 := by
      rw [← Finset.card_map f, hmap, (Finset.mem_powersetCard.mp (hS₀_sub hsS₀)).2]
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht_card⟩,
      by rw [hmap]; exact hsS₀⟩, (Finset.filter_subset _ _).trans hI₀I⟩

/-- A coordinate 3-tensor `T` is *free* if any two distinct triples in its support agree in at
most one coordinate. -/
def IsFreeTensor {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R) : Prop :=
  ∀ p q : X × Y × Z, T p ≠ 0 → T q ≠ 0 →
    ((p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) ∨
      (p.2.2 = q.2.2 ∧ p.1 = q.1)) → p = q

/-- Logical characterization of `IsFreeTensor`. -/
theorem isFreeTensor_iff {R X Y Z : Type*} [Zero R] {T : X × Y × Z → R} :
    IsFreeTensor T ↔
      ∀ p q : X × Y × Z, T p ≠ 0 → T q ≠ 0 →
        ((p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) ∨
          (p.2.2 = q.2.2 ∧ p.1 = q.1)) → p = q := by
  rfl

private lemma exists_ordered_triple_of_card_three {n : ℕ} {t : Finset (Fin n)}
    (ht : t.card = 3) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧ ({a, b, c} : Finset (Fin n)) = t := by
  have hlen : (t.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, ht]
  have hsort : (t.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort t (· ≤ ·)
  have hnodup : (t.sort (· ≤ ·)).Nodup := Finset.sort_nodup t (· ≤ ·)
  rcases List.length_eq_three.mp hlen with ⟨a, b, c, hl⟩
  rw [hl] at hsort hnodup
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  refine ⟨a, b, c, lt_of_le_of_ne hsort.1.1 hnodup.1.1, lt_of_le_of_ne hsort.2.1 hnodup.2.1, ?_⟩
  ext x; rw [← Finset.mem_sort (r := (· ≤ ·)) (s := t), hl]; simp

/-- Tensor-level consequence of `free_diagonalization_optimality`: for sufficiently large `n` and
`(log n)^2 ≤ m ≤ √(n / 6)`, there exists a free 3-tensor `T` over `Fin n` containing the full
diagonal plus an off-diagonal support `S_off` of size at most `2 m n` such that any subset
`I ⊆ Fin n` whose zeroing-out leaves only the diagonal must satisfy `|I| < n log n / √m`. -/
theorem free_tensor_diagonalization_optimality (R : Type*) [Semiring R] [Nontrivial R] :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n →
      (Real.log (n : ℝ)) ^ 2 ≤ (m : ℝ) → (m : ℝ) ≤ Real.sqrt ((n : ℝ) / 6) →
      ∃ (T : Fin n × Fin n × Fin n → R) (S_off : Finset (Fin n × Fin n × Fin n)),
        IsFreeTensor T ∧
        S_off.card ≤ 2 * m * n ∧
        (∀ p ∈ S_off, p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.2.2 ≠ p.1) ∧
        (∀ i : Fin n, T (i, i, i) = 1) ∧
        (∀ p : Fin n × Fin n × Fin n, T p ≠ 0 ↔ (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ p ∈ S_off) ∧
        ∀ I : Finset (Fin n),
          (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, T (i, j, k) ≠ 0 → i = j ∧ j = k) →
          (I.card : ℝ) < (n : ℝ) * Real.log (n : ℝ) / Real.sqrt (m : ℝ) := by
  classical
  rcases free_diagonalization_optimality with ⟨n₀, hopt⟩
  refine ⟨n₀, fun n m hn hm_lo hm_hi ↦ ?_⟩
  rcases hopt n m hn hm_lo hm_hi with ⟨S, hScard3, hScard, hSinter, hScov⟩
  let pick : {t : Finset (Fin n) // t ∈ S} → Fin n × Fin n × Fin n := fun ⟨t, ht⟩ ↦
    let h := exists_ordered_triple_of_card_three (hScard3 t ht)
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  have hpick_spec : ∀ x : {t : Finset (Fin n) // t ∈ S},
      (pick x).1 < (pick x).2.1 ∧ (pick x).2.1 < (pick x).2.2 ∧
      ({(pick x).1, (pick x).2.1, (pick x).2.2} : Finset (Fin n)) = x.1 := fun ⟨t, ht⟩ ↦
    (exists_ordered_triple_of_card_three (hScard3 t ht)).choose_spec.choose_spec.choose_spec
  let S_off : Finset (Fin n × Fin n × Fin n) := S.attach.image pick
  have hoff_spec : ∀ p ∈ S_off,
      ∃ t ∈ S, p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = t := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    exact ⟨x.1, x.2, hpick_spec x⟩
  let T : Fin n × Fin n × Fin n → R := fun p ↦
    if (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ p ∈ S_off then 1 else 0
  have hT_ne : ∀ p, T p ≠ 0 ↔ (p.1 = p.2.1 ∧ p.2.1 = p.2.2) ∨ p ∈ S_off := by
    intro p; simp only [T]; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ one_ne_zero⟩
    · exact ⟨fun h0 ↦ absurd rfl h0, fun h' ↦ absurd h' h⟩
  refine ⟨T, S_off, ?_, ?_, ?_, fun i ↦ by simp [T], hT_ne, ?_⟩
  · rw [isFreeTensor_iff]
    intro p q hp hq hagree
    rw [hT_ne] at hp hq
    rcases hp with ⟨hp12, hp23⟩ | hpOff
    · rcases hq with ⟨hq12, hq23⟩ | hqOff
      · rcases hagree with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · exact Prod.ext h1 (Prod.ext (hp12.symm.trans (h1.trans hq12))
            (hp23.symm.trans (hp12.symm.trans (h1.trans (hq12.trans hq23)))))
        · exact Prod.ext (hp12.trans (h2.trans hq12.symm)) (Prod.ext h2
            (hp23.symm.trans (h2.trans hq23)))
        · exact Prod.ext (hp12.trans (hp23.trans (h3.trans (hq23.symm.trans hq12.symm))))
            (Prod.ext (hp23.trans (h3.trans hq23.symm)) h3)
      · exfalso; rcases hoff_spec q hqOff with ⟨_, _, hq12, hq23, _⟩
        rcases hagree with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩
        · exact ne_of_lt hq12 (h1.symm.trans (hp12.trans h2))
        · exact ne_of_lt hq23 (h2.symm.trans (hp23.trans h3))
        · exact ne_of_lt (lt_trans hq12 hq23) (h1.symm.trans (hp12.trans (hp23.trans h3)))
    · rcases hq with ⟨hq12, hq23⟩ | hqOff
      · exfalso; rcases hoff_spec p hpOff with ⟨_, _, hp12, hp23, _⟩
        rcases hagree with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩
        · exact ne_of_lt hp12 (h1.trans (hq12.trans h2.symm))
        · exact ne_of_lt hp23 (h2.trans (hq23.trans h3.symm))
        · exact ne_of_lt (lt_trans hp12 hp23) (h1.trans (hq12.trans (hq23.trans h3.symm)))
      · rcases hoff_spec p hpOff with ⟨tp, htpS, hp12, hp23, htp_eq⟩
        rcases hoff_spec q hqOff with ⟨tq, htqS, hq12, hq23, htq_eq⟩
        have htp_eq_tq : tp = tq := by
          by_contra hne
          have hle := hSinter tp htpS tq htqS hne
          have hge2 : 2 ≤ (tp ∩ tq).card := by
            rw [← htp_eq, ← htq_eq]
            rcases hagree with ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h1⟩
            · have hsub : ({p.1, p.2.1} : Finset (Fin n)) ⊆
                  {p.1, p.2.1, p.2.2} ∩ {q.1, q.2.1, q.2.2} := fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp [h1, h2]
              exact le_trans (by simp [ne_of_lt hp12]) (Finset.card_le_card hsub)
            · have hsub : ({p.2.1, p.2.2} : Finset (Fin n)) ⊆
                  {p.1, p.2.1, p.2.2} ∩ {q.1, q.2.1, q.2.2} := fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp [h2, h3]
              exact le_trans (by simp [ne_of_lt hp23]) (Finset.card_le_card hsub)
            · have hsub : ({p.1, p.2.2} : Finset (Fin n)) ⊆
                  {p.1, p.2.1, p.2.2} ∩ {q.1, q.2.1, q.2.2} := fun x hx ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> simp [h1, h3]
              exact le_trans (by simp [ne_of_lt (lt_trans hp12 hp23)]) (Finset.card_le_card hsub)
          omega
        have hset : ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {q.1, q.2.1, q.2.2} :=
          htp_eq.trans (htp_eq_tq.trans htq_eq.symm)
        have h1 : p.1 = q.1 := by
          have hpmin : p.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n)) := by rw [← hset]; simp
          have hqmin : q.1 ∈ ({p.1, p.2.1, p.2.2} : Finset (Fin n)) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpmin hqmin
          exact le_antisymm
            (by rcases hqmin with h | h | h <;>
              [exact le_of_eq h.symm; exact le_of_lt (h ▸ hp12);
               exact le_of_lt (h ▸ lt_trans hp12 hp23)])
            (by rcases hpmin with h | h | h <;>
              [exact le_of_eq h.symm; exact le_of_lt (h ▸ hq12);
               exact le_of_lt (h ▸ lt_trans hq12 hq23)])
        have h3 : p.2.2 = q.2.2 := by
          have hpmax : p.2.2 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n)) := by rw [← hset]; simp
          have hqmax : q.2.2 ∈ ({p.1, p.2.1, p.2.2} : Finset (Fin n)) := by rw [hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpmax hqmax
          exact le_antisymm
            (by rcases hpmax with h | h | h <;>
              [exact le_of_lt (h ▸ lt_trans hq12 hq23); exact le_of_lt (h ▸ hq23);
               exact le_of_eq h])
            (by rcases hqmax with h | h | h <;>
              [exact le_of_lt (h ▸ lt_trans hp12 hp23); exact le_of_lt (h ▸ hp23);
               exact le_of_eq h])
        have h2 : p.2.1 = q.2.1 := by
          have hp2 : p.2.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin n)) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp2
          rcases hp2 with h | h | h
          · exact absurd (h1.trans h.symm) (ne_of_lt hp12)
          · exact h
          · exact absurd (h.trans h3.symm) (ne_of_lt hp23)
        exact Prod.ext h1 (Prod.ext h2 h3)
  · exact le_trans Finset.card_image_le (by rw [Finset.card_attach]; exact hScard)
  · intro p hp
    rcases hoff_spec p hp with ⟨_, _, h12, h23, _⟩
    exact ⟨ne_of_lt h12, ne_of_lt h23, ne_of_gt (lt_trans h12 h23)⟩
  · intro I hI
    by_contra hge; push Not at hge
    rcases hScov I hge with ⟨t, htS, htI⟩
    set p := pick ⟨t, htS⟩
    have hpOff : p ∈ S_off := Finset.mem_image.mpr ⟨⟨t, htS⟩, Finset.mem_attach _ _, rfl⟩
    rcases hpick_spec ⟨t, htS⟩ with ⟨h12, _, hpt⟩
    dsimp only at hpt
    have hp1 : p.1 ∈ I := htI (by rw [← hpt]; simp [p])
    have hp2 : p.2.1 ∈ I := htI (by rw [← hpt]; simp [p])
    have hp3 : p.2.2 ∈ I := htI (by rw [← hpt]; simp [p])
    exact ne_of_lt h12 (hI p.1 hp1 p.2.1 hp2 p.2.2 hp3 ((hT_ne p).mpr (Or.inr hpOff))).1

end Papers.arxiv_2010_05846
