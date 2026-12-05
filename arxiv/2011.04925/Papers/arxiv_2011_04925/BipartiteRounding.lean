module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar El Housni, Vineet Goyal, David Shmoys,
   "On the Power of Static Assignment Policies for Robust Facility Location Problems",
   arXiv:2011.04925v1, https://arxiv.org/abs/2011.04925v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

import PaperLib.Optimization.Combinatorial.AssignmentPolytope
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrality of Minimum-Cost Bipartite Transportation

This module proves that any fractional left-covering, right-capacitated bipartite assignment
`f : A → B → ℝ` (`0 ≤ f a b`, `∑ b, f a b = 1`, `∑ a, f a b ≤ 1`) can be rounded to an
injective integral assignment `m : A → B` of no greater linear cost `∑ a, w a (m a)`, by
reducing to binary LP attainment over the Birkhoff–von Neumann sub-stochastic assignment polytope
(`PaperLib.Optimization.exists_binary_isMinOn_subStochasticSet`).

## Main declarations

- `IsFracBipartiteMatching`: feasibility predicate for fractional left-covering,
  right-capacitated bipartite assignments.
- `exists_integral_bipartite_matching_le`: existence of an injective map `m : A → B` with
  linear cost bounded by the fractional assignment cost.

## Source correspondence

- `samplepaper.tex` (`arXiv:2011.04925v1`):
  - Section 3.2 (line 894) and Appendix B (lines 1041–1050): integrality of second-stage
    transportation after rounding first-stage capacities.
-/

public section

namespace Papers.arxiv_2011_04925

open scoped BigOperators

section BipartiteMatching

/-- A fractional assignment `f : A → B → ℝ` is a fractional left-covering, right-capacitated
bipartite matching if every `f a b ≥ 0`, every left vertex `a : A` has total outgoing flow `1`,
and every right vertex `b : B` has total incoming flow at most `1`. -/
def IsFracBipartiteMatching {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) : Prop :=
  (∀ a : A, ∀ b : B, 0 ≤ f a b) ∧
  (∀ a : A, ∑ b : B, f a b = 1) ∧
  (∀ b : B, ∑ a : A, f a b ≤ 1)

lemma isFracBipartiteMatching_iff {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    IsFracBipartiteMatching f ↔
      (∀ a : A, ∀ b : B, 0 ≤ f a b) ∧
      (∀ a : A, ∑ b : B, f a b = 1) ∧
      (∀ b : B, ∑ a : A, f a b ≤ 1) := by
  unfold IsFracBipartiteMatching; rfl

private lemma fracBipartiteMatching_le_one {A B : Type*} [Fintype A] [Fintype B]
    {f : A → B → ℝ} (hf : IsFracBipartiteMatching f) (a : A) (b : B) :
    f a b ≤ 1 := by
  calc f a b ≤ ∑ b' : B, f a b' :=
        Finset.single_le_sum (fun b' _ => hf.1 a b') (Finset.mem_univ b)
    _ = 1 := hf.2.1 a

private lemma abs_bound_unit_mul {v x : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    -|x| ≤ v * x ∧ v * x ≤ |x| := by
  refine ⟨?_, ?_⟩
  · calc -|x| = 1 * (-|x|) := by ring
      _ ≤ v * (-|x|) := mul_le_mul_of_nonpos_right hv1 (neg_nonpos.2 (abs_nonneg x))
      _ ≤ v * x := mul_le_mul_of_nonneg_left (neg_abs_le x) hv0
  · calc v * x ≤ v * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) hv0
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hv1 (abs_nonneg x)
      _ = |x| := one_mul _

/-- Any fractional left-covering, right-capacitated bipartite assignment `f : A → B → ℝ`
admits an injective integral assignment `m : A → B` of linear cost at most the fractional
assignment cost `∑ a, ∑ b, w a b * f a b`. -/
theorem exists_integral_bipartite_matching_le {A B : Type*} [Fintype A] [Fintype B]
    (w : A → B → ℝ) {f : A → B → ℝ} (hf : IsFracBipartiteMatching f) :
    ∃ m : A → B, Function.Injective m ∧
      ∑ a : A, w a (m a) ≤ ∑ a : A, ∑ b : B, w a b * f a b := by
  classical
  let K : ℕ := Fintype.card A
  let N : ℕ := Fintype.card B
  let eA : A ≃ Fin K := Fintype.equivFin A
  let eB : B ≃ Fin N := Fintype.equivFin B
  let wf : Fin N → Fin K → ℝ := fun n k => f (eA.symm k) (eB.symm n)
  have hwf_mem : wf ∈ Optimization.subStochasticSet N K 1 := by
    rw [Optimization.mem_subStochasticSet_iff]
    refine ⟨fun n k => ⟨hf.1 _ _, fracBipartiteMatching_le_one hf _ _⟩, ?_, ?_⟩
    · intro k
      dsimp only [wf]
      rw [Equiv.sum_comp eB.symm (fun b => f (eA.symm k) b), hf.2.1]
    · intro n
      dsimp only [wf]
      rw [Nat.cast_one, Equiv.sum_comp eA.symm (fun a => f a (eB.symm n))]
      exact hf.2.2 _
  let M : ℝ := 1 + 2 * ∑ a : A, ∑ b : B, |w a b|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ a : A, ∑ b : B, |w a b| :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    linarith
  let c : Fin N → Fin K → ℝ := fun n k => w (eA.symm k) (eB.symm n) - M
  obtain ⟨wb, hwb_bin, hwb_min⟩ :=
    Optimization.exists_binary_isMinOn_subStochasticSet N K 1 c
  have hwb_mem := (Optimization.mem_binaryAssignmentSet_iff).1 hwb_bin
  have hobj_le :
      ∑ n : Fin N, ∑ k : Fin K, wb n k * c n k ≤
        ∑ n : Fin N, ∑ k : Fin K, wf n k * c n k := hwb_min hwf_mem
  have hwf_obj :
      ∑ n : Fin N, ∑ k : Fin K, wf n k * c n k =
        (∑ a : A, ∑ b : B, w a b * f a b) - M * (K : ℝ) := by
    calc ∑ n : Fin N, ∑ k : Fin K, wf n k * c n k
        = ∑ n : Fin N, ∑ k : Fin K,
            (w (eA.symm k) (eB.symm n) * wf n k - M * wf n k) := by
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c]; ring
      _ = (∑ n : Fin N, ∑ k : Fin K, w (eA.symm k) (eB.symm n) * wf n k) -
            M * ∑ k : Fin K, ∑ n : Fin N, wf n k := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun n k => wf n k)]
      _ = (∑ a : A, ∑ b : B, w a b * f a b) - M * (K : ℝ) := by
          congr 1
          · rw [Finset.sum_comm]
            rw [Equiv.sum_comp eA.symm (fun a => ∑ n : Fin N, w a (eB.symm n) * f a (eB.symm n))]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact Equiv.sum_comp eB.symm (fun b => w a b * f a b)
          · congr 1
            have hcol : ∀ k : Fin K, ∑ n : Fin N, wf n k = 1 := fun k => by
              dsimp only [wf]
              rw [Equiv.sum_comp eB.symm (fun b => f (eA.symm k) b), hf.2.1]
            simp [hcol]
  have hwb_nn_le1 : ∀ n k, 0 ≤ wb n k ∧ wb n k ≤ 1 := fun n k => by
    rcases hwb_mem.1 n k with h0 | h1 <;> constructor <;> linarith
  have hwb_col_01 : ∀ k : Fin K,
      (∑ n : Fin N, wb n k = 0) ∨ (∑ n : Fin N, wb n k = 1) := by
    intro k
    by_cases hex : ∃ n₀ : Fin N, wb n₀ k = 1
    · obtain ⟨n₀, hn₀⟩ := hex
      right
      rw [Finset.sum_eq_single n₀]
      · exact hn₀
      · intro n _ hne
        refine (hwb_mem.1 n k).resolve_right fun h1 => ?_
        have hpair : wb n₀ k + wb n k ≤ ∑ n' : Fin N, wb n' k := by
          have hsub : ({n₀, n} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n' _ _ => (hwb_nn_le1 n' k).1)
          rwa [Finset.sum_pair hne.symm] at hle
        linarith [hwb_mem.2.1 k]
      · intro hm; exact absurd (Finset.mem_univ n₀) hm
    · left
      push Not at hex
      exact Finset.sum_eq_zero fun n _ => (hwb_mem.1 n k).resolve_right (hex n)
  have hwb_col_one : ∀ k : Fin K, ∑ n : Fin N, wb n k = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀_ne⟩ := hnot
    have hk₀_zero : ∑ n : Fin N, wb n k₀ = 0 := (hwb_col_01 k₀).resolve_right hk₀_ne
    have hsum_wb_le : ∑ k : Fin K, ∑ n : Fin N, wb n k ≤ (K : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀_zero, zero_add]
      calc ∑ k ∈ Finset.univ.erase k₀, ∑ n : Fin N, wb n k
          ≤ ∑ _k ∈ Finset.univ.erase k₀, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => hwb_mem.2.1 k
        _ = ((Finset.univ.erase k₀ : Finset (Fin K)).card : ℝ) := by simp
        _ = (K : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
            have hk_pos : 1 ≤ K := Nat.pos_of_ne_zero fun hk0 => by
              have : IsEmpty (Fin K) := hk0 ▸ Fin.isEmpty
              exact IsEmpty.false k₀
            rw [Nat.cast_sub hk_pos, Nat.cast_one]
    have hwf_cost_ub : ∑ a : A, ∑ b : B, w a b * f a b ≤ ∑ a : A, ∑ b : B, |w a b| :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
        rw [mul_comm]
        exact (abs_bound_unit_mul (hf.1 a b) (fracBipartiteMatching_le_one hf a b)).2
    have hwb_cost_lb :
        -(∑ a : A, ∑ b : B, |w a b|) ≤
          ∑ n : Fin N, ∑ k : Fin K, wb n k * w (eA.symm k) (eB.symm n) := by
      rw [Finset.sum_comm (f := fun n k => wb n k * w (eA.symm k) (eB.symm n)),
        ← Equiv.sum_comp eA (fun k => ∑ n : Fin N, wb n k * w (eA.symm k) (eB.symm n))]
      simp only [Equiv.symm_apply_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Equiv.sum_comp eB.symm (fun b => -|w a b|)]
      refine Finset.sum_le_sum fun n _ => ?_
      exact (abs_bound_unit_mul (hwb_nn_le1 n (eA a)).1 (hwb_nn_le1 n (eA a)).2).1
    have hwb_obj_eq :
        ∑ n : Fin N, ∑ k : Fin K, wb n k * c n k =
          (∑ n : Fin N, ∑ k : Fin K, wb n k * w (eA.symm k) (eB.symm n)) -
            M * ∑ k : Fin K, ∑ n : Fin N, wb n k := by
      calc ∑ n : Fin N, ∑ k : Fin K, wb n k * c n k
          = ∑ n : Fin N, ∑ k : Fin K,
              (wb n k * w (eA.symm k) (eB.symm n) - M * wb n k) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
            dsimp only [c]; ring
        _ = (∑ n : Fin N, ∑ k : Fin K, wb n k * w (eA.symm k) (eB.symm n)) -
              M * ∑ k : Fin K, ∑ n : Fin N, wb n k := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
            rw [Finset.sum_comm (f := fun n k => wb n k)]
    have hmul_le : M * ∑ k : Fin K, ∑ n : Fin N, wb n k ≤ M * ((K : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hsum_wb_le (le_of_lt hM_pos)
    linarith
  have hex_match : ∀ k : Fin K, ∃ n : Fin N, wb n k = 1 := by
    intro k
    by_contra hnone
    push Not at hnone
    have h0 : ∑ n : Fin N, wb n k = 0 :=
      Finset.sum_eq_zero fun n _ => (hwb_mem.1 n k).resolve_right (hnone n)
    linarith [hwb_col_one k]
  choose nOf hnOf using hex_match
  let m : A → B := fun a => eB.symm (nOf (eA a))
  have hm_wb : ∀ a : A, wb (eB (m a)) (eA a) = 1 := fun a => by
    dsimp only [m]
    rw [Equiv.apply_symm_apply]
    exact hnOf (eA a)
  have hm_inj : Function.Injective m := by
    intro a₁ a₂ heq
    by_contra hne
    let n : Fin N := eB (m a₁)
    have h1 : wb n (eA a₁) = 1 := hm_wb a₁
    have h2 : wb n (eA a₂) = 1 := by dsimp only [n]; rw [heq]; exact hm_wb a₂
    have hne_k : eA a₁ ≠ eA a₂ := fun hk => hne (eA.injective hk)
    have hpair : wb n (eA a₁) + wb n (eA a₂) ≤ ∑ k : Fin K, wb n k := by
      have hsub : ({eA a₁, eA a₂} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => (hwb_nn_le1 n k).1)
      rwa [Finset.sum_pair hne_k] at hle
    have hrow := hwb_mem.2.2 n
    rw [Nat.cast_one] at hrow
    linarith
  have hwb_single : ∀ a : A,
      ∑ n : Fin N, wb n (eA a) * w a (eB.symm n) = w a (m a) := by
    intro a
    rw [Finset.sum_eq_single (eB (m a))]
    · rw [hm_wb a, one_mul, Equiv.symm_apply_apply]
    · intro n _ hne
      have hn0 : wb n (eA a) = 0 := (hwb_mem.1 n (eA a)).resolve_right fun h1 => by
        have hpair : wb (eB (m a)) (eA a) + wb n (eA a) ≤ ∑ n' : Fin N, wb n' (eA a) := by
          have hsub : ({eB (m a), n} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n' _ _ => (hwb_nn_le1 n' (eA a)).1)
          rwa [Finset.sum_pair hne.symm] at hle
        linarith [hm_wb a, hwb_mem.2.1 (eA a)]
      rw [hn0, zero_mul]
    · intro hm_mem; exact absurd (Finset.mem_univ _) hm_mem
  have hwb_obj :
      ∑ n : Fin N, ∑ k : Fin K, wb n k * c n k =
        (∑ a : A, w a (m a)) - M * (K : ℝ) := by
    calc ∑ n : Fin N, ∑ k : Fin K, wb n k * c n k
        = ∑ n : Fin N, ∑ k : Fin K,
            (wb n k * w (eA.symm k) (eB.symm n) - M * wb n k) := by
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c]; ring
      _ = (∑ k : Fin K, ∑ n : Fin N, wb n k * w (eA.symm k) (eB.symm n)) -
            M * ∑ k : Fin K, ∑ n : Fin N, wb n k := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun n k => wb n k * w (eA.symm k) (eB.symm n)),
            Finset.sum_comm (f := fun n k => wb n k)]
      _ = (∑ a : A, w a (m a)) - M * (K : ℝ) := by
          congr 1
          · rw [← Equiv.sum_comp eA
              (fun k => ∑ n : Fin N, wb n k * w (eA.symm k) (eB.symm n))]
            simp only [Equiv.symm_apply_apply]
            exact Finset.sum_congr rfl fun a _ => hwb_single a
          · simp [hwb_col_one]
  refine ⟨m, hm_inj, ?_⟩
  linarith

end BipartiteMatching

end Papers.arxiv_2011_04925
end
