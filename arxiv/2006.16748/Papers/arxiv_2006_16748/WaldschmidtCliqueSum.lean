module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Symbolic powers in weighted oriented graphs", arXiv:2006.16748v1,
   https://arxiv.org/abs/2006.16748. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2006_16748.WaldschmidtUnicyclicComplete

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel

/-!
# Distinguishing 5-Cycle Orientations and Symbolic Powers on 1-Clique Sums of Odd Cycles

This module formalizes the two weighted 5-cycle orientations $D_1, D_2$ and the symbolic power
decompositions, initial degrees $\alpha(I(D)^{(s)})$, and Waldschmidt constants
$\widehat{\alpha}(I(D))$ for weighted oriented 1-clique sums of two odd cycles of equal length from
Section 3 of `main.tex` (`arXiv:2006.16748v1`) under standard Lean
axioms:

1. **Distinguishing 5-cycle orientations**: $D_1$ with $I(D_1)^{(s)} = I(D_1)^s$ for all $s$, vs.
   $D_2$ with equality for $s \le 2$ and strict inclusion $I(D_2)^{(s)} \neq I(D_2)^s$ ($s \ge 3$).
2. **1-clique sums of two odd cycles**: symbolic power decomposition, initial degrees, and
   Waldschmidt constants $(2n+1)/(n+1)$ and $2$ when elements of $V^+$ are sinks.
3. **Domain-authentic witnesses**: concrete `ℚ`-polynomial witnesses for odd-cycle intersection and
   both 1-clique-sum regimes.

## Main declarations

- 5-cycle separation: `fig1Digraph1`, `fig1Weight1`, `fig1Digraph2`, `fig1Weight2`,
  `weightedEdgeIdeal_fig1Digraph1`, `symbolicPower_weightedEdgeIdeal_fig1Digraph1`,
  `weightedEdgeIdeal_fig1Digraph2`, `symbolicPower_weightedEdgeIdeal_fig1Digraph2_le`,
  `symbolicPower_weightedEdgeIdeal_fig1Digraph2_ne_pow`.
- 1-clique sums of two odd cycles:
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycleCliqueSum_le`,
  `symbolicPower_weightedEdgeIdeal_succ_of_oddCycleCliqueSum`,
  `symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum`,
  `symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum_add`,
  `initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_disjoint`,
  `initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint`,
  `waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint`,
  `initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter`,
  `waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter`.
- Concrete witnesses: `witness_unicyclic_inter_initialDegree_and_waldschmidt`,
  `witnessCliqueSumDigraph`, `witnessCliqueSumWeight1`, `witnessCliqueSumWeight2`,
  `witness_oddCycleCliqueSum_one_disjoint`, `witness_oddCycleCliqueSum_both_inter`.

## Source correspondence

Corresponds to Section 3 (lines 468–581) of `main.tex`
(`arXiv:2006.16748v1`): `\label{oddcycle.figure}` (lines 468–541) and `\label{clique-sym}`
(lines 544–581).
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

section LocalHelpers

private lemma finsupp_degree_mono {V : Type*} {a b : V →₀ ℕ} (hab : a ≤ b) :
    a.degree ≤ b.degree := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hab; rw [map_add]; exact Nat.le_add_right _ _

private lemma monomial_pow_eq {V R : Type*} [CommSemiring R] (a : V →₀ ℕ) (k : ℕ) :
    (MvPolynomial.monomial a (1 : R)) ^ k = MvPolynomial.monomial (k • a) (1 : R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, MvPolynomial.monomial_mul_monomial, mul_one, succ_nsmul]

private lemma exists_mem_finset_of_monomial_mem_iSup {V K ι : Type*} [Field K]
    (S : Finset ι) (f : ι → Ideal (MvPolynomial V K))
    (hf : ∀ i ∈ S, MvPolynomial.IsMonomialIdeal (f i)) {β : V →₀ ℕ}
    (hmem : MvPolynomial.monomial β (1 : K) ∈ ⨆ i ∈ S, f i) :
    ∃ i ∈ S, MvPolynomial.monomial β (1 : K) ∈ f i := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot] at hmem
    exfalso; have hc := congrArg (fun p : MvPolynomial V K ↦ p.coeff β) (Ideal.mem_bot.mp hmem)
    simp at hc
  | cons a S _ ih =>
    rw [Finset.cons_eq_insert, show (⨆ i ∈ insert a S, f i) = f a ⊔ ⨆ i ∈ S, f i by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq]; congr 1; simp] at hmem
    have hS_mon := MvPolynomial.isMonomialIdeal_iSup fun i ↦ MvPolynomial.isMonomialIdeal_iSup
      fun hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rcases ((hf a (Finset.mem_cons_self a S)).monomial_mem_sup_iff hS_mon).mp hmem with ha | hS
    · exact ⟨a, Finset.mem_cons_self a S, ha⟩
    · obtain ⟨i, hiS, hi⟩ := ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) hS
      exact ⟨i, Finset.mem_cons_of_mem hiS, hi⟩

private lemma le_degree_of_mem_monomialUpperSet_pow {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) {d₀ : ℕ}
    (hd₀ : ∀ α ∈ MvPolynomial.monomialUpperSet I, d₀ ≤ α.degree) (k : ℕ) {β : V →₀ ℕ}
    (hβ : β ∈ MvPolynomial.monomialUpperSet (I ^ k)) : k * d₀ ≤ β.degree := by
  obtain ⟨f, hf, hfle⟩ := (hI.mem_monomialUpperSet_pow_iff).mp hβ
  exact (show k * d₀ ≤ (∑ j : Fin k, f j).degree by
    rw [map_sum]; calc k * d₀ = ∑ _ : Fin k, d₀ := by simp
      _ ≤ ∑ j : Fin k, (f j).degree := Finset.sum_le_sum fun j _ ↦ hd₀ (f j) (hf j)).trans
    (finsupp_degree_mono hfle)

private lemma two_le_degree_of_mem_monomialUpperSet_edgeIdeal {V R : Type*}
    [CommSemiring R] [Nontrivial R] {G : SimpleGraph V} {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.monomialUpperSet (G.edgeIdeal R)) : 2 ≤ α.degree := by
  rw [MvPolynomial.mem_monomialUpperSet_iff, SimpleGraph.mem_edgeIdeal_iff] at hα
  have hnot := hα α (by
    classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
  rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot; push Not at hnot
  obtain ⟨u, hu, v, hv, hne, _⟩ := hnot
  have hpu := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hu))
  have hpv := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hv))
  exact (by rw [map_add, Finsupp.degree_single, Finsupp.degree_single] :
    (Finsupp.single u 1 + Finsupp.single v 1).degree = 2) ▸ finsupp_degree_mono fun x ↦ by
      classical rw [Finsupp.add_apply]
      by_cases hxu : x = u; · subst hxu; simp [hne, hpu]
      · by_cases hxv : x = v; · subst hxv; simp [hne.symm, hpv]
        · simp [hxu, hxv]

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    (SimpleGraph.cycleGraph (2 * n + 1)).Adj i (i + 1) :=
  SimpleGraph.cycleGraph_adj'.mpr (Or.inr (by
    rw [add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)))

private lemma degree_edge_pow_witness {V K : Type*} [Field K] (u v : V) (s : ℕ) :
    ∃ β : V →₀ ℕ, MvPolynomial.monomial β (1 : K) =
      ((MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V K)) ^ s ∧ β.degree = 2 * s := by
  let e : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  refine ⟨s • e, ?_, ?_⟩
  · rw [show (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V K) = MvPolynomial.monomial e 1
        by rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one],
      monomial_pow_eq]
  · rw [map_nsmul, show e.degree = 2 by
      dsimp only [e]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single], smul_eq_mul]; ring

private lemma sub_mul_add_mul_odd {s t n : ℕ} (ht : t * (n + 1) ≤ s) :
    (s - t * (n + 1)) * 2 + t * (2 * n + 1) = 2 * s - t := by
  have hm1 : 2 * (t * (n + 1)) = 2 * t * n + 2 * t := by ring
  have hm2 : t * (2 * n + 1) = 2 * t * n + t := by ring
  omega

private lemma sub_mul_add_mul_even {s t n : ℕ} (ht : t * (n + 1) ≤ s) :
    (s - t * (n + 1)) * 2 + t * (2 * (n + 1)) = 2 * s := by
  have hm : t * (2 * (n + 1)) = 2 * (t * (n + 1)) := by ring
  omega

private lemma tendsto_two_mul_sub_div_atTop {n : ℕ} :
    Filter.Tendsto (fun s : ℕ ↦ ((2 * s - s / (n + 1) : ℕ) : ℝ) / (s : ℝ))
      Filter.atTop (nhds ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_ne : (n : ℝ) + 1 ≠ 0 := hn_pos.ne'
  have hcast (s : ℕ) : ((2 * s - s / (n + 1) : ℕ) : ℝ) =
      2 * (s : ℝ) - ((s / (n + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub ((Nat.div_le_self s (n + 1)).trans (by omega))]; push_cast; rfl
  have h_upper : Filter.Tendsto (fun s : ℕ ↦ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) + 1 / (s : ℝ))
      Filter.atTop (nhds ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1))) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_le : ((s / (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ≤ (s : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s (n + 1)
    rw [hcast, le_div_iff₀ hs_pos, div_mul_eq_mul_div, div_le_iff₀ hn_pos]; nlinarith
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_lt : (s : ℝ) < (((s / (n + 1) + 1 : ℕ)) : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast (by
        have hdiv := Nat.div_add_mod s (n + 1); have hmod := Nat.mod_lt s (Nat.succ_pos n)
        rw [Nat.add_one_mul, mul_comm (s / (n + 1))]
        change (n + 1) * (s / (n + 1)) + s % (n + 1) = s at hdiv
        change s % (n + 1) < n + 1 at hmod; omega : s < (s / (n + 1) + 1) * (n + 1))
    rw [div_le_iff₀ hs_pos, hcast]
    have h1 : (((2 * (n : ℝ) + 1) / ((n : ℝ) + 1) + 1 / (s : ℝ)) * (s : ℝ)) =
        ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1)) * (s : ℝ) + 1 := by field_simp [hs_pos.ne']
    have h2 : (s : ℝ) / ((n : ℝ) + 1) - 1 < ((s / (n + 1) : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]; push_cast at hdiv_lt; linarith
    have h3 : (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * (s : ℝ) =
        2 * (s : ℝ) - (s : ℝ) / ((n : ℝ) + 1) := by field_simp [hn_ne]; ring
    linarith

private lemma tendsto_two_mul_div_atTop :
    Filter.Tendsto (fun s : ℕ ↦ ((2 * s : ℕ) : ℝ) / (s : ℝ)) Filter.atTop (nhds (2 : ℝ)) := by
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hs_ne]

end LocalHelpers

/-! ### 1. Distinguishing weighted 5-cycle orientations -/

section FigureOne

/-- The first weighted 5-cycle orientation `D₁`: directed cycle `0 → 1 → 2 → 3 → 4 → 0`. -/
def fig1Digraph1 : Digraph (Fin 5) where Adj i j := j = i + 1

/-- Definitional unfolding of `fig1Digraph1`. -/
lemma fig1Digraph1_def : fig1Digraph1 = ⟨fun i j : Fin 5 ↦ j = i + 1⟩ := rfl

/-- Adjacency characterization of `fig1Digraph1`. -/
@[simp, grind =]
theorem fig1Digraph1_adj (i j : Fin 5) : fig1Digraph1.Adj i j ↔ j = i + 1 := Iff.rfl

/-- The uniform weight profile `w(x) = 2` on `Fin 5` for `D₁`. -/
def fig1Weight1 : Fin 5 → ℕ := fun _ ↦ 2

/-- Definitional unfolding of `fig1Weight1`. -/
lemma fig1Weight1_def : fig1Weight1 = fun _ : Fin 5 ↦ 2 := rfl

/-- The second weighted 5-cycle orientation `D₂` with arcs
`(0, 1), (2, 1), (2, 3), (4, 3), (0, 4)`. -/
def fig1Digraph2 : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 3) ∨ (i = 0 ∧ j = 4)

/-- Definitional unfolding of `fig1Digraph2`. -/
lemma fig1Digraph2_def :
    fig1Digraph2 =
      ⟨fun i j : Fin 5 ↦
        (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 3) ∨
          (i = 0 ∧ j = 4)⟩ := rfl

/-- Adjacency characterization of `fig1Digraph2`. -/
@[simp, grind =]
theorem fig1Digraph2_adj (i j : Fin 5) :
    fig1Digraph2.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 3) ∨
        (i = 0 ∧ j = 4) := Iff.rfl

/-- The weight profile `![1, 2, 1, 2, 1]` on `Fin 5` for `D₂`. -/
def fig1Weight2 : Fin 5 → ℕ := ![1, 2, 1, 2, 1]

/-- Definitional unfolding of `fig1Weight2`. -/
lemma fig1Weight2_def : fig1Weight2 = ![1, 2, 1, 2, 1] := rfl

/-- `fig1Digraph1` is an orientation of `SimpleGraph.cycleGraph 5`. -/
theorem fig1Digraph1_isOrientationOf :
    fig1Digraph1.IsOrientationOf (SimpleGraph.cycleGraph 5) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun i j hij hji ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
  ext i j
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.cycleGraph_adj',
    fig1Digraph1_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- Over any commutative semiring `K`, `weightedEdgeIdeal K fig1Digraph1 fig1Weight1` is spanned by
`{X 0 * X 1 ^ 2, X 1 * X 2 ^ 2, X 2 * X 3 ^ 2, X 3 * X 4 ^ 2, X 4 * X 0 ^ 2}`. -/
theorem weightedEdgeIdeal_fig1Digraph1 (K : Type*) [CommSemiring K] :
    MvPolynomial.weightedEdgeIdeal K fig1Digraph1 fig1Weight1 =
      Ideal.span
        ({MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2,
          MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2, MvPolynomial.X 3 * MvPolynomial.X 4 ^ 2,
          MvPolynomial.X 4 * MvPolynomial.X 0 ^ 2} : Set (MvPolynomial (Fin 5) K)) := by
  rw [MvPolynomial.weightedEdgeIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    MvPolynomial.weightedEdgeMonomial_def, fig1Digraph1_adj, fig1Weight1_def]
  constructor
  · rintro ⟨u, v, rfl, rfl⟩; fin_cases u <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, 1, rfl, rfl⟩, ⟨1, 2, rfl, rfl⟩, ⟨2, 3, rfl, rfl⟩,
      ⟨3, 4, rfl, rfl⟩, ⟨4, 0, rfl, rfl⟩]

/-- Over any field `K`, every symbolic power of `weightedEdgeIdeal K fig1Digraph1 fig1Weight1`
coincides with its ordinary power. -/
theorem symbolicPower_weightedEdgeIdeal_fig1Digraph1 {K : Type*} [Field K] (s : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K fig1Digraph1 fig1Weight1) s =
      (MvPolynomial.weightedEdgeIdeal K fig1Digraph1 fig1Weight1) ^ s := by
  let V_part : Unit → Set (Fin 5) := fun _ ↦ Set.univ
  let c : ZMod 5 ≃ V_part () :=
    { toFun := fun z ↦ ⟨⟨z.val, z.val_lt⟩, Set.mem_univ _⟩
      invFun := fun x ↦ (x.1.val : ZMod 5)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun x ↦ Subtype.ext (Fin.ext (ZMod.val_natCast_of_lt x.1.isLt)) }
  let D₁ : Digraph (V_part ()) := ⟨fun x y ↦ c.symm y = c.symm x + 1⟩
  have hD₁_or : D₁.IsOriented := fun x y hxy hyx ↦ absurd (by
    have hsum : c.symm x = c.symm x + 2 := by nth_rw 1 [hyx]; rw [hxy]; ring
    have hsub := congrArg (· - c.symm x) hsum; ring_nf at hsub
    exact hsub.symm : (2 : ZMod 5) = 0) (by decide)
  have hD₁_le : D₁ ≤ fig1Digraph1.induce (V_part ()) := fun x y hxy ↦ by
    rw [Digraph.induce_adj, fig1Digraph1_adj]
    have hval : (c.symm y).val = ((c.symm x).val + 1) % 5 := by rw [hxy, ZMod.val_add]; rfl
    change ((y.1.val : ZMod 5)).val = (((x.1.val : ZMod 5)).val + 1) % 5 at hval
    rw [ZMod.val_natCast_of_lt y.1.isLt, ZMod.val_natCast_of_lt x.1.isLt] at hval
    exact Fin.ext (by simpa [Fin.val_add] using hval)
  have hD₁_uni := isNaturallyOrientedUnicyclic_of_directedCycle hD₁_or (by decide : 3 ≤ 5) c
    (by ext x y; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D₁]; tauto)
    (fun i ↦ by simp [D₁])
  exact symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition
    fig1Digraph1_isOrientationOf.isLoopless (fun _ ↦ by simp [fig1Weight1_def])
    ⟨Finset.coe_singleton () ▸ Set.pairwiseDisjoint_singleton () V_part, by ext v; simp [V_part]⟩
    (D_part := fun _ ↦ D₁) (by simp [hD₁_le])
    (fun _ _ ↦ hD₁_uni) (by simp [fig1Weight1_def]) s

/-- `fig1Digraph2` is an orientation of `SimpleGraph.cycleGraph 5`. -/
theorem fig1Digraph2_isOrientationOf :
    fig1Digraph2.IsOrientationOf (SimpleGraph.cycleGraph 5) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun i j hij hji ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
  ext i j
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.cycleGraph_adj',
    fig1Digraph2_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- `nonTrivialVertices fig1Weight2 = {1, 3}`. -/
theorem nonTrivialVertices_fig1Weight2 :
    nonTrivialVertices fig1Weight2 = ({1, 3} : Set (Fin 5)) := by
  ext x; rw [mem_nonTrivialVertices_iff, fig1Weight2_def]; fin_cases x <;> decide

/-- Every vertex in `nonTrivialVertices fig1Weight2` is a sink of `fig1Digraph2`. -/
theorem isSink_fig1Digraph2_of_mem :
    ∀ x ∈ nonTrivialVertices fig1Weight2, fig1Digraph2.IsSink x := by
  intro x hx w; rw [nonTrivialVertices_fig1Weight2] at hx
  rcases hx with rfl | rfl <;> fin_cases w <;> simp [fig1Digraph2_adj]

/-- Over any commutative semiring `K`, `weightedEdgeIdeal K fig1Digraph2 fig1Weight2` is spanned by
`{X 0 * X 1 ^ 2, X 1 ^ 2 * X 2, X 2 * X 3 ^ 2, X 3 ^ 2 * X 4, X 0 * X 4}`. -/
theorem weightedEdgeIdeal_fig1Digraph2 (K : Type*) [CommSemiring K] :
    MvPolynomial.weightedEdgeIdeal K fig1Digraph2 fig1Weight2 =
      Ideal.span
        ({MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2,
          MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2, MvPolynomial.X 3 ^ 2 * MvPolynomial.X 4,
          MvPolynomial.X 0 * MvPolynomial.X 4} : Set (MvPolynomial (Fin 5) K)) := by
  rw [MvPolynomial.weightedEdgeIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    MvPolynomial.weightedEdgeMonomial_def, fig1Digraph2_adj, fig1Weight2_def]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [mul_comm]))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [mul_comm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, 1, by simp, rfl⟩, ⟨2, 1, by simp, by simp [mul_comm]⟩, ⟨2, 3, by simp, rfl⟩,
      ⟨4, 3, by simp, by simp [mul_comm]⟩, ⟨0, 4, by simp, by simp⟩]

/-- Over any field `K`, `symbolicPower (weightedEdgeIdeal K fig1Digraph2 fig1Weight2) s` equals the
ordinary power for `s ≤ 2`. -/
theorem symbolicPower_weightedEdgeIdeal_fig1Digraph2_le {K : Type*} [Field K] {s : ℕ}
    (hs : s ≤ 2) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K fig1Digraph2 fig1Weight2) s =
      (MvPolynomial.weightedEdgeIdeal K fig1Digraph2 fig1Weight2) ^ s :=
  symbolicPower_weightedEdgeIdeal_eq_pow_of_unicyclic_le fig1Digraph2_isOrientationOf
    (isUnicyclicWithOddCycle_cycleGraph (by decide : 1 ≤ 2)) (fun x ↦ by fin_cases x <;> decide)
    isSink_fig1Digraph2_of_mem hs

/-- Over any field `K`, `symbolicPower (weightedEdgeIdeal K fig1Digraph2 fig1Weight2) s` strictly
contains `(weightedEdgeIdeal K fig1Digraph2 fig1Weight2) ^ s` for every `s ≥ 3`. -/
theorem symbolicPower_weightedEdgeIdeal_fig1Digraph2_ne_pow {K : Type*} [Field K] {s : ℕ}
    (hs : 3 ≤ s) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K fig1Digraph2 fig1Weight2) s ≠
      (MvPolynomial.weightedEdgeIdeal K fig1Digraph2 fig1Weight2) ^ s := by
  intro heq
  have hw : ∀ x : Fin 5, 1 ≤ fig1Weight2 x := fun x ↦ by fin_cases x <;> decide
  have hC5 := isUnicyclicWithOddCycle_cycleGraph (by decide : 1 ≤ 2)
  have h_edge_mon : MvPolynomial.IsMonomialIdeal ((SimpleGraph.cycleGraph 5).edgeIdeal K) := by
    rw [SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet]
    exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal K _
  have hC5_eq : symbolicPower ((SimpleGraph.cycleGraph 5).edgeIdeal K) s =
      ((SimpleGraph.cycleGraph 5).edgeIdeal K) ^ s := by
    rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal fig1Digraph2_isOrientationOf hw
        isSink_fig1Digraph2_of_mem s, ← map_weightSubstitutionAlgHom_edgeIdeal_pow K
        fig1Digraph2_isOrientationOf isSink_fig1Digraph2_of_mem s] at heq
    exact (map_weightSubstitutionAlgHom_injOn_isMonomialIdeal hw
      (isMonomialIdeal_symbolicPower h_edge_mon s) (h_edge_mon.pow s)).mp heq
  let γ : Fin 5 →₀ ℕ := weightedCycleExponent (fun _ ↦ 1) (Function.Embedding.refl _)
  let e : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 4 1
  let β : Fin 5 →₀ ℕ := (s - 3) • e + γ
  have hγ_mem : MvPolynomial.monomial γ (1 : K) ∈
      symbolicPower ((SimpleGraph.cycleGraph 5).edgeIdeal K) 3 := by
    have hprod_eq : (∏ i : Fin 5, (MvPolynomial.X i : MvPolynomial (Fin 5) K)) =
        MvPolynomial.monomial γ (1 : K) := by
      simpa [weightedCycleMonomial_def] using
        weightedCycleMonomial_eq_monomial K (fun _ : Fin 5 ↦ 1) (Function.Embedding.refl _)
    have hsucc := symbolicPower_edgeIdeal_succ_of_unicyclic (K := K) hC5
    change _ = ((SimpleGraph.cycleGraph 5).edgeIdeal K) ^ 3 ⊔
      Ideal.span {∏ i : Fin 5, MvPolynomial.X i} at hsucc
    rw [← hprod_eq, hsucc]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  have he_mem : MvPolynomial.monomial e (1 : K) ∈ (SimpleGraph.cycleGraph 5).edgeIdeal K := by
    rw [show MvPolynomial.monomial e (1 : K) = MvPolynomial.X 0 * MvPolynomial.X 4 by
      dsimp only [e]
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]]
    exact SimpleGraph.mul_X_mem_edgeIdeal_of_adj K (by decide)
  have hβ_sym : MvPolynomial.monomial β (1 : K) ∈ ((SimpleGraph.cycleGraph 5).edgeIdeal K) ^ s := by
    rw [← hC5_eq, show MvPolynomial.monomial β (1 : K) =
        MvPolynomial.monomial ((s - 3) • e) (1 : K) * MvPolynomial.monomial γ (1 : K) by
      rw [MvPolynomial.monomial_mul_monomial, mul_one], ← show (s - 3) + 3 = s by omega]
    exact symbolicPower_mul_le _ (s - 3) 3 (Ideal.mul_mem_mul (pow_le_symbolicPower _ (s - 3)
      ((monomial_pow_eq (R := K) e (s - 3)).symm ▸ Ideal.pow_mem_pow he_mem (s - 3))) hγ_mem)
  have hdeg_ge := le_degree_of_mem_monomialUpperSet_pow h_edge_mon
    (fun _ hα ↦ two_le_degree_of_mem_monomialUpperSet_edgeIdeal hα) s
    (MvPolynomial.mem_monomialUpperSet_iff.mpr hβ_sym)
  have hβ_deg : β.degree = 2 * s - 1 := by
    have he_deg : e.degree = 2 := by
      dsimp only [e]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    rw [show β = (s - 3) • e + γ from rfl, map_add, map_nsmul, he_deg,
      show γ.degree = 5 by simp [γ], smul_eq_mul]; omega
  omega

end FigureOne

/-! ### 2. 1-clique sums of two odd cycles -/

section OddCycleCliqueSum

/-- For a weighted orientation `D` of a 1-clique sum `G` of two odd cycles `C_{2n+1}` (`1 ≤ n`),
positive weights `1 ≤ w x`, and sinks in `V^+`, $I(D)^{(k)} = I(D)^k$ for all $k \le n$. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycleCliqueSum_le {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {k : ℕ}
    (hk : k ≤ n) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ k := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink k,
    ← map_weightSubstitutionAlgHom_edgeIdeal_pow K hDG hsink k,
    symbolicPower_edgeIdeal_eq_pow_of_oddCycleCliqueSum_le hG hk]

/-- For a weighted orientation `D` of a 1-clique sum `G` of two odd cycles `c₁, c₂`, positive
weights `1 ≤ w x`, and sinks in `V^+`,
$I(D)^{(n + 1)} = I(D)^{n + 1} + (c_{1,w}) + (c_{2,w})$. -/
theorem symbolicPower_weightedEdgeIdeal_succ_of_oddCycleCliqueSum {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) (n + 1) =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ (n + 1) ⊔
        Ideal.span {weightedCycleMonomial K w c₁} ⊔
        Ideal.span {weightedCycleMonomial K w c₂} := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink (n + 1),
    symbolicPower_edgeIdeal_succ_of_oddCycleCliqueSum hG, Ideal.map_sup, Ideal.map_sup,
    map_weightSubstitutionAlgHom_edgeIdeal_pow K hDG hsink (n + 1),
    map_weightSubstitutionAlgHom_span_prod_X, map_weightSubstitutionAlgHom_span_prod_X]

/-- **Symbolic power decomposition for weighted oriented 1-clique sums of two odd cycles.** -/
theorem symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (s : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s =
      ⨆ pq ∈ {pq : ℕ × ℕ | pq.1 + pq.2 ≤ s / (n + 1)},
        (MvPolynomial.weightedEdgeIdeal K D w) ^ (s - (pq.1 + pq.2) * (n + 1)) *
          (Ideal.span {weightedCycleMonomial K w c₁}) ^ pq.1 *
          (Ideal.span {weightedCycleMonomial K w c₂}) ^ pq.2 := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink s,
    symbolicPower_edgeIdeal_eq_iSup_of_oddCycleCliqueSum hG s, Ideal.map_iSup]
  refine iSup_congr fun pq ↦ ?_; rw [Ideal.map_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, Ideal.map_pow,
    map_weightSubstitutionAlgHom_edgeIdeal K hDG hsink, map_weightSubstitutionAlgHom_span_prod_X,
    map_weightSubstitutionAlgHom_span_prod_X]

/-- Euclidean-division form of `symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum` for
$s = k(n + 1) + r$ ($r \le n$). -/
theorem symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum_add {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {s k r : ℕ}
    (hr : r ≤ n) (hs : s = k * (n + 1) + r) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s =
      ⨆ pq ∈ {pq : ℕ × ℕ | pq.1 + pq.2 ≤ k},
        (MvPolynomial.weightedEdgeIdeal K D w) ^ (s - (pq.1 + pq.2) * (n + 1)) *
          (Ideal.span {weightedCycleMonomial K w c₁}) ^ pq.1 *
          (Ideal.span {weightedCycleMonomial K w c₂}) ^ pq.2 := by
  have hk_div : s / (n + 1) = k := by
    rw [hs, add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hr), zero_add]
  simpa only [hk_div] using
    symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum hDG hG hw hsink s

private lemma cliqueSum_iSup_eq_finset {V K : Type*} [Field K]
    (I J₁ J₂ : Ideal (MvPolynomial V K)) (n s k : ℕ) :
    (⨆ pq ∈ {pq : ℕ × ℕ | pq.1 + pq.2 ≤ k},
        I ^ (s - (pq.1 + pq.2) * (n + 1)) * J₁ ^ pq.1 * J₂ ^ pq.2) =
      ⨆ pq ∈ (Finset.Iic k ×ˢ Finset.Iic k).filter (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 ≤ k),
        I ^ (s - (pq.1 + pq.2) * (n + 1)) * J₁ ^ pq.1 * J₂ ^ pq.2 := by
  refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (iSup₂_le fun pq hpq ↦ ?_)
  · exact le_iSup₂_of_le pq (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (by have : pq.1 + pq.2 ≤ k := hpq; omega),
        Finset.mem_Iic.mpr (by have : pq.1 + pq.2 ≤ k := hpq; omega)⟩, hpq⟩) le_rfl
  · exact le_iSup₂_of_le pq (Finset.mem_filter.mp hpq).2 le_rfl

private lemma cliqueSum_degree_lower_bound {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    {d₁ d₂ : ℕ} (hd₁ : d₁ ≤ (weightedCycleExponent w c₁).degree)
    (hd₂ : d₂ ≤ (weightedCycleExponent w c₂).degree) (s : ℕ) {β : V →₀ ℕ}
    (hβ : β ∈ MvPolynomial.monomialUpperSet
      (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s)) :
    ∃ p q : ℕ, p + q ≤ s / (n + 1) ∧
      (s - (p + q) * (n + 1)) * 2 + p * d₁ + q * d₂ ≤ β.degree := by
  let I := MvPolynomial.weightedEdgeIdeal K D w
  let J₁ := Ideal.span {weightedCycleMonomial K w c₁}
  let J₂ := Ideal.span {weightedCycleMonomial K w c₂}
  have hI_mon := MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w
  have hJ₁_mon := isMonomialIdeal_weightedCycleSpan K w c₁
  have hJ₂_mon := isMonomialIdeal_weightedCycleSpan K w c₂
  rw [MvPolynomial.mem_monomialUpperSet_iff,
    symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum hDG hG hw hsink s,
    cliqueSum_iSup_eq_finset] at hβ
  obtain ⟨⟨p, q⟩, hpq_mem, hβ_term⟩ := exists_mem_finset_of_monomial_mem_iSup
    ((Finset.Iic (s / (n + 1)) ×ˢ Finset.Iic (s / (n + 1))).filter
      (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 ≤ s / (n + 1)))
    (fun pq ↦ I ^ (s - (pq.1 + pq.2) * (n + 1)) * J₁ ^ pq.1 * J₂ ^ pq.2)
    (fun _ _ ↦ ((hI_mon.pow _).mul (hJ₁_mon.pow _)).mul (hJ₂_mon.pow _)) hβ
  rw [← MvPolynomial.mem_monomialUpperSet_iff,
    ((hI_mon.pow _).mul (hJ₁_mon.pow _)).mem_monomialUpperSet_mul_iff (hJ₂_mon.pow _)] at hβ_term
  obtain ⟨α₁₂, hα₁₂, α₃, hα₃, hle₁⟩ := hβ_term
  rw [(hI_mon.pow _).mem_monomialUpperSet_mul_iff (hJ₁_mon.pow _)] at hα₁₂
  obtain ⟨α₁, hα₁, α₂, hα₂, hle₂⟩ := hα₁₂
  have hdeg1 := le_degree_of_mem_monomialUpperSet_pow hI_mon
    (fun _ hα ↦ two_le_degree_of_mem_monomialUpperSet_weightedEdgeIdeal hw hα)
    (s - (p + q) * (n + 1)) hα₁
  have hdeg2 := (Nat.mul_le_mul_left p hd₁).trans
    (le_degree_of_mem_monomialUpperSet_span_weightedCycle w c₁ p hα₂)
  have hdeg3 := (Nat.mul_le_mul_left q hd₂).trans
    (le_degree_of_mem_monomialUpperSet_span_weightedCycle w c₂ q hα₃)
  have h12 := (map_add Finsupp.degree α₁ α₂) ▸ finsupp_degree_mono hle₂
  have h123 := (map_add Finsupp.degree α₁₂ α₃) ▸ finsupp_degree_mono hle₁
  exact ⟨p, q, (Finset.mem_filter.mp hpq_mem).2, by omega⟩

private lemma cliqueSum_disjoint_witness {V K : Type*} [Field K] {D : Digraph V}
    {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ} (c : Fin (2 * n + 1) ↪ V)
    {w : V → ℕ} (hdisj : Disjoint (Set.range c) (nonTrivialVertices w))
    (hadj : G.Adj (c 0) (c 1)) {s : ℕ}
    (hle : (MvPolynomial.weightedEdgeIdeal K D w) ^ (s - s / (n + 1) * (n + 1)) *
      (Ideal.span {weightedCycleMonomial K w c}) ^ (s / (n + 1)) ≤
        symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s) :
    ∃ α ∈ MvPolynomial.monomialUpperSet (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s),
      α.degree = 2 * s - s / (n + 1) := by
  let q := s / (n + 1); let r := s - q * (n + 1)
  have hedge := mem_weightedEdgeIdeal_of_adj_notMem (R := K) hDG hadj
    (Set.disjoint_left.mp hdisj (Set.mem_range_self 0))
    (Set.disjoint_left.mp hdisj (Set.mem_range_self 1))
  obtain ⟨β, hβ_eq, hβ_deg⟩ :=
    degree_weightedCycleMonomial_mul_edge_pow K w (c 0) (c 1) c hdisj r q
  exact ⟨β, MvPolynomial.mem_monomialUpperSet_iff.mpr (hle (hβ_eq ▸ Ideal.mul_mem_mul
    (Ideal.pow_mem_pow hedge r) (Ideal.pow_mem_pow (Ideal.subset_span rfl) q))), by
    rw [hβ_deg, mul_comm 2 r, mul_comm (2 * n + 1) q]
    exact sub_mul_add_mul_odd (Nat.div_mul_le_self s (n + 1))⟩

/-- General form of the initial degree formula on a weighted oriented 1-clique sum of two odd
cycles when at least one cycle is disjoint from `nonTrivialVertices w`:
$\alpha(I(D)^{(s)}) = 2s - \lfloor s / (n + 1) \rfloor$. -/
theorem initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_disjoint {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G)
    {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hdisj : Disjoint (Set.range c₁) (nonTrivialVertices w) ∨
      Disjoint (Set.range c₂) (nonTrivialVertices w)) (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s) =
      2 * s - s / (n + 1) := by
  have hsym_mon :=
    isMonomialIdeal_symbolicPower (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w) s
  refine initialDegree_eq_iff hsym_mon ?_ ?_
  · have hadj01 := cycleGraph_adj_add_one hG.1 0
    rcases hdisj with hc₁ | hc₂
    · refine cliqueSum_disjoint_witness hDG c₁ hc₁
        ((hG.2.2.2.2 _ _).mpr (Or.inl ⟨0, 1, by simpa using hadj01, rfl, rfl⟩)) ?_
      rw [symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum hDG hG hw hsink s]
      exact le_iSup₂_of_le (s / (n + 1), 0) (show s / (n + 1) + 0 ≤ s / (n + 1) by omega)
        (by rw [add_zero, pow_zero, mul_one])
    · refine cliqueSum_disjoint_witness hDG c₂ hc₂
        ((hG.2.2.2.2 _ _).mpr (Or.inr ⟨0, 1, by simpa using hadj01, rfl, rfl⟩)) ?_
      rw [symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycleCliqueSum hDG hG hw hsink s]
      exact le_iSup₂_of_le (0, s / (n + 1)) (show 0 + s / (n + 1) ≤ s / (n + 1) by omega)
        (by rw [zero_add, pow_zero, mul_one])
  · intro β hβ
    obtain ⟨p, q, hpq_le, hdeg_le⟩ := cliqueSum_degree_lower_bound hDG hG hw hsink
      (le_weightedCycleExponent_degree hw c₁) (le_weightedCycleExponent_degree hw c₂) s hβ
    rw [add_assoc, ← Nat.add_mul p q (2 * n + 1),
      sub_mul_add_mul_odd ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp hpq_le)] at hdeg_le
    have hle : p + q ≤ s / (n + 1) := hpq_le; omega

/-- **Initial degree of `symbolicPower (weightedEdgeIdeal K D w) s` on a 1-clique sum when
precisely one odd cycle misses `V^+`**:
$\alpha(I(D)^{(s)}) = 2s - \lfloor s / (n + 1) \rfloor$ for all $s \in \mathbb{N}$. -/
theorem initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint
    {V K : Type*} [Field K] [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V}
    (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hdisj : (Disjoint (Set.range c₁) (nonTrivialVertices w) ∧
        (Set.range c₂ ∩ nonTrivialVertices w).Nonempty) ∨
      (Disjoint (Set.range c₂) (nonTrivialVertices w) ∧
        (Set.range c₁ ∩ nonTrivialVertices w).Nonempty)) (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s) =
      2 * s - s / (n + 1) :=
  initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_disjoint hDG hG hw hsink
    (hdisj.imp And.left And.left) s

/-- **Waldschmidt constant of a weighted oriented 1-clique sum when one cycle misses `V^+`**:
$\widehat{\alpha}(I(D)) = (2n + 1) / (n + 1)$. -/
theorem waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G)
    {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hdisj : (Disjoint (Set.range c₁) (nonTrivialVertices w) ∧
        (Set.range c₂ ∩ nonTrivialVertices w).Nonempty) ∨
      (Disjoint (Set.range c₂) (nonTrivialVertices w) ∧
        (Set.range c₁ ∩ nonTrivialVertices w).Nonempty)) :
    waldschmidtConstant (MvPolynomial.weightedEdgeIdeal K D w) =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
  refine waldschmidtConstant_eq_of_tendsto ?_
  have hinit := initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint
    (K := K) hDG hG hw hsink hdisj
  simp_rw [hinit]; exact tendsto_two_mul_sub_div_atTop

/-- **Initial degree of `symbolicPower (weightedEdgeIdeal K D w) s` on a 1-clique sum when both
odd cycles meet `V^+`**: $\alpha(I(D)^{(s)}) = 2s$ for all $s \in \mathbb{N}$. -/
theorem initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter
    {V K : Type*} [Field K] [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V}
    (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (h₁ : (Set.range c₁ ∩ nonTrivialVertices w).Nonempty)
    (h₂ : (Set.range c₂ ∩ nonTrivialVertices w).Nonempty) (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s) = 2 * s := by
  let I := MvPolynomial.weightedEdgeIdeal K D w
  have hsym_mon :=
    isMonomialIdeal_symbolicPower (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w) s
  refine initialDegree_eq_iff hsym_mon ?_ ?_
  · have hc₁_adj : ∀ i j : Fin (2 * n + 1),
        (SimpleGraph.cycleGraph (2 * n + 1)).Adj i j → G.Adj (c₁ i) (c₁ j) :=
      fun i j hij ↦ (hG.2.2.2.2 _ _).mpr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
    obtain ⟨i₀, hi₀_not, hi₀1_not⟩ := exists_non_nonTrivial_adj_cycle hDG hsink hG.1 c₁ hc₁_adj
    have hedge_mem := mem_weightedEdgeIdeal_of_adj_notMem (R := K) hDG
      (hc₁_adj i₀ (i₀ + 1) (cycleGraph_adj_add_one hG.1 i₀)) hi₀_not hi₀1_not
    obtain ⟨β, hβ_eq, hβ_deg⟩ := degree_edge_pow_witness (K := K) (c₁ i₀) (c₁ (i₀ + 1)) s
    exact ⟨β, MvPolynomial.mem_monomialUpperSet_iff.mpr
      (pow_le_symbolicPower I s (hβ_eq ▸ Ideal.pow_mem_pow hedge_mem s)), hβ_deg⟩
  · intro β hβ
    obtain ⟨p, q, hpq_le, hdeg_le⟩ := cliqueSum_degree_lower_bound hDG hG hw hsink
      (two_mul_succ_le_weightedCycleExponent_degree_of_inter hw h₁)
      (two_mul_succ_le_weightedCycleExponent_degree_of_inter hw h₂) s hβ
    rwa [add_assoc, ← Nat.add_mul p q (2 * (n + 1)),
      sub_mul_add_mul_even ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp hpq_le)] at hdeg_le

/-- **Waldschmidt constant of a weighted oriented 1-clique sum when both odd cycles meet `V^+`**:
$\widehat{\alpha}(I(D)) = 2$. -/
theorem waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G)
    {n : ℕ} {c₁ c₂ : Fin (2 * n + 1) ↪ V} (hG : IsOddCycleCliqueSum G n c₁ c₂) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (h₁ : (Set.range c₁ ∩ nonTrivialVertices w).Nonempty)
    (h₂ : (Set.range c₂ ∩ nonTrivialVertices w).Nonempty) :
    waldschmidtConstant (MvPolynomial.weightedEdgeIdeal K D w) = 2 := by
  refine waldschmidtConstant_eq_of_tendsto ?_
  have hinit := initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter
    (K := K) hDG hG hw hsink h₁ h₂
  simp_rw [hinit]; exact tendsto_two_mul_div_atTop

end OddCycleCliqueSum

/-! ### 3. Joint non-vacuity benchmarks over `ℚ` -/

section Witnesses

/-- Joint non-vacuity benchmark over `ℚ` on `fig1Digraph2` / `fig1Weight2`. -/
theorem witness_unicyclic_inter_initialDegree_and_waldschmidt (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ fig1Digraph2 fig1Weight2) s) =
        2 * s ∧
      waldschmidtConstant (MvPolynomial.weightedEdgeIdeal ℚ fig1Digraph2 fig1Weight2) = 2 := by
  have hC5 := isUnicyclicWithOddCycle_cycleGraph (by decide : 1 ≤ 2)
  have hw : ∀ x : Fin 5, 1 ≤ fig1Weight2 x := fun x ↦ by fin_cases x <;> decide
  have hinter : (Set.range (Function.Embedding.refl (Fin 5)) ∩
      nonTrivialVertices fig1Weight2).Nonempty :=
    ⟨1, Set.mem_range_self 1, by simp [nonTrivialVertices_fig1Weight2]⟩
  exact ⟨initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_inter
      fig1Digraph2_isOrientationOf hC5 hw isSink_fig1Digraph2_of_mem hinter s,
    waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_inter
      fig1Digraph2_isOrientationOf hC5 hw isSink_fig1Digraph2_of_mem hinter⟩

/-- Orientation of the 1-clique sum of two triangles `{0,1,2}` and `{0,3,4}` on `Fin 5` with
sinks `2` and `4`. -/
def witnessCliqueSumDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

/-- Definitional unfolding of `witnessCliqueSumDigraph`. -/
lemma witnessCliqueSumDigraph_def :
    witnessCliqueSumDigraph = ⟨fun u v : Fin 5 ↦
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
      (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 3 ∧ v = 4)⟩ := rfl

/-- Adjacency characterization of `witnessCliqueSumDigraph`. -/
@[simp, grind =]
theorem witnessCliqueSumDigraph_adj (u v : Fin 5) :
    witnessCliqueSumDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
      (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 3 ∧ v = 4) := Iff.rfl

private def witnessCliqueSumC₁ : Fin 3 ↪ Fin 5 :=
  ⟨![0, 1, 2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private def witnessCliqueSumC₂ : Fin 3 ↪ Fin 5 :=
  ⟨![0, 3, 4], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma witnessCliqueSum_isOrientation :
    witnessCliqueSumDigraph.IsOrientationOf witnessCliqueSumDigraph.toSimpleGraphInclusive := by
  rw [Digraph.isOrientationOf_iff]
  exact ⟨fun u v _ _ ↦ by fin_cases u <;> fin_cases v <;> simp_all, rfl⟩

private lemma witnessCliqueSum_isOddCycleCliqueSum :
    IsOddCycleCliqueSum witnessCliqueSumDigraph.toSimpleGraphInclusive 1
      witnessCliqueSumC₁ witnessCliqueSumC₂ := by
  refine ⟨le_rfl, rfl, fun i j h ↦ ?_, ?_, fun u v ↦ ?_⟩
  · change ![0, 1, 2] i = ![0, 3, 4] j at h; fin_cases i <;> fin_cases j <;> simp_all
  · ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    fin_cases x
    exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inl ⟨2, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inr ⟨2, rfl⟩]
  · simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, witnessCliqueSumDigraph_adj,
      witnessCliqueSumC₁, witnessCliqueSumC₂, SimpleGraph.cycleGraph_adj']
    fin_cases u <;> fin_cases v <;> decide

private lemma witnessCliqueSum_sink {w : Fin 5 → ℕ}
    (h24 : ∀ x ∈ nonTrivialVertices w, x = 2 ∨ x = 4) :
    ∀ x ∈ nonTrivialVertices w, witnessCliqueSumDigraph.IsSink x := fun x hx v ↦ by
  rcases h24 x hx with rfl | rfl <;> fin_cases v <;> simp [witnessCliqueSumDigraph_adj]

/-- Weight profile on `Fin 5` assigning nontrivial weight `2` only to sink `4`. -/
def witnessCliqueSumWeight1 : Fin 5 → ℕ := ![1, 1, 1, 1, 2]

/-- Definitional unfolding of `witnessCliqueSumWeight1`. -/
lemma witnessCliqueSumWeight1_def : witnessCliqueSumWeight1 = ![1, 1, 1, 1, 2] := rfl

/-- Weight profile on `Fin 5` assigning nontrivial weight `2` to both sinks `2` and `4`. -/
def witnessCliqueSumWeight2 : Fin 5 → ℕ := ![1, 1, 2, 1, 2]

/-- Definitional unfolding of `witnessCliqueSumWeight2`. -/
lemma witnessCliqueSumWeight2_def : witnessCliqueSumWeight2 = ![1, 1, 2, 1, 2] := rfl

/-- Joint non-vacuity benchmark over `ℚ` on a 5-vertex 1-clique sum of two triangles where only
the second triangle meets `V^+ = {4}`. -/
theorem witness_oddCycleCliqueSum_one_disjoint (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ witnessCliqueSumDigraph
        witnessCliqueSumWeight1) s) = 2 * s - s / 2 ∧
      waldschmidtConstant (MvPolynomial.weightedEdgeIdeal ℚ witnessCliqueSumDigraph
        witnessCliqueSumWeight1) = 3 / 2 := by
  have hw : ∀ x : Fin 5, 1 ≤ witnessCliqueSumWeight1 x := fun x ↦ by
    rw [witnessCliqueSumWeight1_def]; fin_cases x <;> decide
  have hsink := witnessCliqueSum_sink (w := witnessCliqueSumWeight1) fun x hx ↦ by
    rw [mem_nonTrivialVertices_iff, witnessCliqueSumWeight1_def] at hx; fin_cases x <;> simp_all
  have hdisj : (Disjoint (Set.range witnessCliqueSumC₁)
        (nonTrivialVertices witnessCliqueSumWeight1) ∧
      (Set.range witnessCliqueSumC₂ ∩ nonTrivialVertices witnessCliqueSumWeight1).Nonempty) ∨
      (Disjoint (Set.range witnessCliqueSumC₂)
        (nonTrivialVertices witnessCliqueSumWeight1) ∧
      (Set.range witnessCliqueSumC₁ ∩ nonTrivialVertices witnessCliqueSumWeight1).Nonempty) :=
    Or.inl ⟨by
      rw [Set.disjoint_left]
      rintro x ⟨i, rfl⟩ hx
      rw [mem_nonTrivialVertices_iff, witnessCliqueSumWeight1_def] at hx
      change ¬![1, 1, 1, 1, 2] (![0, 1, 2] i) = 1 at hx
      fin_cases i <;> simp_all,
      ⟨4, ⟨2, rfl⟩, mem_nonTrivialVertices_iff.mpr (by rw [witnessCliqueSumWeight1_def]; decide)⟩⟩
  have hwald := waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint
    (K := ℚ) witnessCliqueSum_isOrientation witnessCliqueSum_isOddCycleCliqueSum hw hsink hdisj
  norm_num at hwald
  exact ⟨initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_one_disjoint
    witnessCliqueSum_isOrientation witnessCliqueSum_isOddCycleCliqueSum hw hsink hdisj s, hwald⟩

/-- Joint non-vacuity benchmark over `ℚ` on a 5-vertex 1-clique sum of two triangles where both
triangles meet `V^+ = {2, 4}`. -/
theorem witness_oddCycleCliqueSum_both_inter (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ witnessCliqueSumDigraph
        witnessCliqueSumWeight2) s) = 2 * s ∧
      waldschmidtConstant (MvPolynomial.weightedEdgeIdeal ℚ witnessCliqueSumDigraph
        witnessCliqueSumWeight2) = 2 := by
  have hw : ∀ x : Fin 5, 1 ≤ witnessCliqueSumWeight2 x := fun x ↦ by
    rw [witnessCliqueSumWeight2_def]; fin_cases x <;> decide
  have hsink := witnessCliqueSum_sink (w := witnessCliqueSumWeight2) fun x hx ↦ by
    rw [mem_nonTrivialVertices_iff, witnessCliqueSumWeight2_def] at hx; fin_cases x <;> simp_all
  have h₁ : (Set.range witnessCliqueSumC₁ ∩ nonTrivialVertices witnessCliqueSumWeight2).Nonempty :=
    ⟨2, ⟨2, rfl⟩, mem_nonTrivialVertices_iff.mpr (by rw [witnessCliqueSumWeight2_def]; decide)⟩
  have h₂ : (Set.range witnessCliqueSumC₂ ∩ nonTrivialVertices witnessCliqueSumWeight2).Nonempty :=
    ⟨4, ⟨2, rfl⟩, mem_nonTrivialVertices_iff.mpr (by rw [witnessCliqueSumWeight2_def]; decide)⟩
  exact ⟨initialDegree_symbolicPower_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter
      witnessCliqueSum_isOrientation witnessCliqueSum_isOddCycleCliqueSum hw hsink h₁ h₂ s,
    waldschmidtConstant_weightedEdgeIdeal_of_oddCycleCliqueSum_both_inter
      witnessCliqueSum_isOrientation witnessCliqueSum_isOddCycleCliqueSum hw hsink h₁ h₂⟩

end Witnesses

end Papers.arxiv_2006_16748
