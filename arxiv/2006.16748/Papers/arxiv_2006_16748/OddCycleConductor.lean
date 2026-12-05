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

public import Papers.arxiv_2006_16748.UndirectedGraphSymbolic
public import Papers.arxiv_2006_16748.WeightedSymbolicPowers

import Mathlib.Tactic.Ring

/-!
# Odd-Cycle Weight Invariants, Symbolic Power Decompositions, and Irrelevant-Ideal Annihilation

This module formalizes the odd-cycle weight invariants, weighted cycle monomials, non-containment
sharpness, and irrelevant-maximal-power annihilation theorems from the first half of Section 4 of
`main.tex` (`arXiv:2006.16748v1`) under standard Lean axioms, for a
weighted oriented odd cycle $D$ on $C_{2n+1}$ ($n \ge 1$) whose nontrivial-weight vertices
$V^+ = \{x \mid w(x) \neq 1\}$ are sinks and $V^+ \neq \emptyset$.

Setting $w_v = \max \{w(x) \mid x \in V^+\}$, $w = \sum_{x \in V^+} (w(x) - 1)$, and
$c = \bigl(\prod_{x \notin V^+} x\bigr)\bigl(\prod_{x \in V^+} x^{w(x)}\bigr)$, we establish:
1. Weight-sum bounds $w_v \le w + 1$ and $w \le n (w_v - 1)$, together with the odd-cycle symbolic
   power decomposition $\tilde{I}^{(s)} = \sum_{t=0}^{\lfloor s/(n+1) \rfloor}
   \tilde{I}^{s - t(n+1)} (c)^t$.
2. Non-containment $\mathfrak{m}^{(t - 1) w_v + w} (c)^t \nsubseteq \tilde{I}^{t(n + 1)}$ for all
   $t \ge 1$.
3. Annihilation $\mathfrak{m}^{\lfloor s/(n+1) \rfloor w_v + w + 1 - w_v} \tilde{I}^{(s)}
   \subseteq \tilde{I}^s$ for all $s \in \mathbb{N}$ and
   $\mathfrak{m}^{(\lfloor s/(n+1) \rfloor - 1) w_v + w + 1} \tilde{I}^{(s)} \subseteq \tilde{I}^s$
   for $s \ge n + 1$.

## Main declarations

- Odd-cycle weight invariants & monomial: `maxNonTrivialWeight`, `excessWeightSum`,
  `maxNonTrivialWeight_le_excessWeightSum_add_one`,
  `excessWeightSum_le_n_mul_maxNonTrivialWeight_sub_one`, `oddCycleWeightedMonomial`,
  `symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycle`,
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycle_le`.
- Non-containment & annihilation:
  `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le`,
  `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le_of_add`,
  `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_le`,
  `pow_idealOfVars_mul_symbolicPower_le_pow_of_ge`,
  `pow_idealOfVars_mul_symbolicPower_le_pow`,
  `pow_idealOfVars_mul_symbolicPower_le_pow_add`.

## Source correspondence

Corresponds to Section 4 (lines 582–636) of `main.tex`
(`arXiv:2006.16748v1`):
- `\label{maximal.3}` (lines 584–603):
  `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le`,
  `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le_of_add`.
- `\label{maximal.1}` (lines 605–636):
  `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_le`,
  `pow_idealOfVars_mul_symbolicPower_le_pow_of_ge`,
  `pow_idealOfVars_mul_symbolicPower_le_pow`,
  `pow_idealOfVars_mul_symbolicPower_le_pow_add`.
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

open SimpleGraph MvPolynomial

/-! ### 1. Weight invariants, weighted cycle monomials, and odd-cycle decompositions -/

section OddCycleInvariants

/-- Maximum vertex weight among vertices in `nonTrivialVertices w` (`0` if empty). -/
noncomputable def maxNonTrivialWeight {V : Type*} [Fintype V] (w : V → ℕ) : ℕ :=
  (@Finset.filter V (fun x ↦ x ∈ nonTrivialVertices w) (Classical.decPred _) Finset.univ).sup w

/-- Definitional unfolding of `maxNonTrivialWeight`. -/
lemma maxNonTrivialWeight_def {V : Type*} [Fintype V] (w : V → ℕ) :
    maxNonTrivialWeight w = (@Finset.filter V (fun x ↦ x ∈ nonTrivialVertices w)
      (Classical.decPred _) Finset.univ).sup w := rfl

/-- Every vertex in `nonTrivialVertices w` has weight at most `maxNonTrivialWeight w`. -/
theorem le_maxNonTrivialWeight_of_mem {V : Type*} [Fintype V] {w : V → ℕ} {x : V}
    (hx : x ∈ nonTrivialVertices w) : w x ≤ maxNonTrivialWeight w := by
  classical
  change w x ≤ (Finset.univ.filter (fun y ↦ y ∈ nonTrivialVertices w)).sup w
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- When `nonTrivialVertices w` is nonempty, some nontrivial vertex achieves
`maxNonTrivialWeight w`. -/
theorem exists_mem_eq_maxNonTrivialWeight {V : Type*} [Fintype V] {w : V → ℕ}
    (hne : (nonTrivialVertices w).Nonempty) :
    ∃ v ∈ nonTrivialVertices w, w v = maxNonTrivialWeight w := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨v, hvF, hveq⟩ := Finset.exists_mem_eq_sup _
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩ w
  exact ⟨v, (Finset.mem_filter.mp hvF).2, hveq.symm⟩

/-- Under positive weights `1 ≤ w x` and nonempty `nonTrivialVertices w`,
`2 ≤ maxNonTrivialWeight w`. -/
theorem two_le_maxNonTrivialWeight {V : Type*} [Fintype V] {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hne : (nonTrivialVertices w).Nonempty) : 2 ≤ maxNonTrivialWeight w := by
  obtain ⟨v, hv, hveq⟩ := exists_mem_eq_maxNonTrivialWeight hne
  have := mem_nonTrivialVertices_iff.mp hv; have := hw v; omega

/-- Under positive weights `1 ≤ w x` and nonempty `nonTrivialVertices w`, every vertex weight is
bounded by `maxNonTrivialWeight w`. -/
theorem le_maxNonTrivialWeight {V : Type*} [Fintype V] {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hne : (nonTrivialVertices w).Nonempty) (x : V) : w x ≤ maxNonTrivialWeight w := by
  by_cases hx : x ∈ nonTrivialVertices w
  · exact le_maxNonTrivialWeight_of_mem hx
  · have hx1 : w x = 1 := not_not.mp (mt mem_nonTrivialVertices_iff.mpr hx)
    have h2 := two_le_maxNonTrivialWeight hw hne; omega

/-- When `nonTrivialVertices w = {v}`, `maxNonTrivialWeight w = w v`. -/
theorem maxNonTrivialWeight_singleton {V : Type*} [Fintype V] {w : V → ℕ} {v : V}
    (hv : nonTrivialVertices w = {v}) : maxNonTrivialWeight w = w v := by
  classical
  have hfilt : (Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w)) = {v} := by ext x; simp [hv]
  change (Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w)).sup w = w v
  rw [hfilt, Finset.sup_singleton]

/-- Total excess weight `∑ x ∈ nonTrivialVertices w, (w x - 1)`. -/
noncomputable def excessWeightSum {V : Type*} [Fintype V] (w : V → ℕ) : ℕ :=
  ∑ x ∈ @Finset.filter V (fun x ↦ x ∈ nonTrivialVertices w) (Classical.decPred _) Finset.univ,
    (w x - 1)

/-- Definitional unfolding of `excessWeightSum`. -/
lemma excessWeightSum_def {V : Type*} [Fintype V] (w : V → ℕ) :
    excessWeightSum w = ∑ x ∈ @Finset.filter V (fun x ↦ x ∈ nonTrivialVertices w)
      (Classical.decPred _) Finset.univ, (w x - 1) := rfl

/-- `excessWeightSum w` equals `∑ x : V, (w x - 1)`. -/
theorem excessWeightSum_eq_univ_sum {V : Type*} [Fintype V] (w : V → ℕ) :
    excessWeightSum w = ∑ x : V, (w x - 1) := by
  classical
  change (Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w)).sum (fun x ↦ w x - 1) =
    ∑ x : V, (w x - 1)
  refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun x _ hx ↦ ?_
  have hx1 : w x = 1 := not_not.mp (mt (fun h ↦ hx (Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, mem_nonTrivialVertices_iff.mpr h⟩)) id)
  rw [hx1, Nat.sub_self]

/-- When `nonTrivialVertices w = {v}`, `excessWeightSum w = w v - 1`. -/
theorem excessWeightSum_singleton {V : Type*} [Fintype V] {w : V → ℕ} {v : V}
    (hv : nonTrivialVertices w = {v}) : excessWeightSum w = w v - 1 := by
  classical
  have hfilt : (Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w)) = {v} := by ext x; simp [hv]
  change (Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w)).sum (fun x ↦ w x - 1) = w v - 1
  rw [hfilt, Finset.sum_singleton]

/-- Under positive weights `1 ≤ w x` and nonempty `nonTrivialVertices w`,
`maxNonTrivialWeight w ≤ excessWeightSum w + 1`. -/
theorem maxNonTrivialWeight_le_excessWeightSum_add_one {V : Type*} [Fintype V] {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hne : (nonTrivialVertices w).Nonempty) :
    maxNonTrivialWeight w ≤ excessWeightSum w + 1 := by
  classical
  obtain ⟨v, hv, hveq⟩ := exists_mem_eq_maxNonTrivialWeight hne
  have hle : w v - 1 ≤ excessWeightSum w := by
    rw [excessWeightSum_eq_univ_sum]
    exact Finset.single_le_sum (f := fun x ↦ w x - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have hv1 := hw v
  omega

/-- Bound `excessWeightSum w ≤ |nonTrivialVertices w| * (maxNonTrivialWeight w - 1)`. -/
theorem excessWeightSum_le_card_mul {V : Type*} [Fintype V] (w : V → ℕ) :
    excessWeightSum w ≤ (@Finset.filter V (fun x ↦ x ∈ nonTrivialVertices w)
      (Classical.decPred _) Finset.univ).card * (maxNonTrivialWeight w - 1) := by
  classical
  change (Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w)).sum (fun x ↦ w x - 1) ≤
    (Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w)).card * (maxNonTrivialWeight w - 1)
  exact (Finset.sum_le_sum fun x hx ↦ Nat.sub_le_sub_right
    (le_maxNonTrivialWeight_of_mem (Finset.mem_filter.mp hx).2) 1).trans_eq
    (by simp [Finset.sum_const, smul_eq_mul])

/-- The weighted odd-cycle product monomial
`c = (∏ j ∉ V^+, X j) * (∏ j ∈ V^+, X j ^ w j)`. -/
noncomputable def oddCycleWeightedMonomial (R : Type*) [CommSemiring R] {m : ℕ}
    (w : Fin m → ℕ) : MvPolynomial (Fin m) R :=
  (∏ i ∈ @Finset.filter (Fin m) (fun i ↦ i ∉ nonTrivialVertices w)
      (Classical.decPred _) Finset.univ, X i) *
    (∏ i ∈ @Finset.filter (Fin m) (fun i ↦ i ∈ nonTrivialVertices w)
      (Classical.decPred _) Finset.univ, X i ^ w i)

/-- Definitional unfolding of `oddCycleWeightedMonomial`. -/
lemma oddCycleWeightedMonomial_def (R : Type*) [CommSemiring R] {m : ℕ} (w : Fin m → ℕ) :
    oddCycleWeightedMonomial R w =
      (∏ i ∈ @Finset.filter (Fin m) (fun i ↦ i ∉ nonTrivialVertices w)
          (Classical.decPred _) Finset.univ, X i) *
        (∏ i ∈ @Finset.filter (Fin m) (fun i ↦ i ∈ nonTrivialVertices w)
          (Classical.decPred _) Finset.univ, X i ^ w i) := rfl

/-- `oddCycleWeightedMonomial R w` equals `∏ i : Fin m, X i ^ w i`. -/
theorem oddCycleWeightedMonomial_eq_prod_X_pow (R : Type*) [CommSemiring R] {m : ℕ}
    (w : Fin m → ℕ) :
    oddCycleWeightedMonomial R w = ∏ i : Fin m, (X i : MvPolynomial (Fin m) R) ^ w i := by
  classical
  have h1 : (∏ i ∈ @Finset.filter (Fin m) (fun i ↦ i ∉ nonTrivialVertices w)
      (Classical.decPred _) Finset.univ, (X i : MvPolynomial (Fin m) R)) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ nonTrivialVertices w),
        (X i : MvPolynomial (Fin m) R) ^ w i := by
    refine Finset.prod_congr (by ext i; simp) fun i hi ↦ ?_
    have hw1 : w i = 1 :=
      not_not.mp (mt mem_nonTrivialVertices_iff.mpr (Finset.mem_filter.mp hi).2)
    rw [hw1, pow_one]
  have h2 : (∏ i ∈ @Finset.filter (Fin m) (fun i ↦ i ∈ nonTrivialVertices w)
      (Classical.decPred _) Finset.univ, (X i : MvPolynomial (Fin m) R) ^ w i) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ i ∈ nonTrivialVertices w),
        (X i : MvPolynomial (Fin m) R) ^ w i := Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
  rw [oddCycleWeightedMonomial_def, h1, h2, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ nonTrivialVertices w)
    (fun i : Fin m ↦ (X i : MvPolynomial (Fin m) R) ^ w i)

/-- `weightSubstitutionAlgHom R w` sends `∏ i : Fin m, X i` to `oddCycleWeightedMonomial R w`. -/
theorem weightSubstitutionAlgHom_prod_X (R : Type*) [CommSemiring R] {m : ℕ} (w : Fin m → ℕ) :
    weightSubstitutionAlgHom R w (∏ i : Fin m, X i) = oddCycleWeightedMonomial R w := by
  rw [map_prod, oddCycleWeightedMonomial_eq_prod_X_pow]
  exact Finset.prod_congr rfl fun i _ ↦ weightSubstitutionAlgHom_X R w i

/-- Exponent vector `∑ i, single i (w i)` evaluated at `i`. -/
lemma oddCycleWeightedMonomial_exponent_apply {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    (∑ j : Fin m, Finsupp.single j (w j)) i = w i := by
  rw [Finset.sum_apply', Finset.sum_eq_single i
    (fun j _ hji ↦ Finsupp.single_eq_of_ne hji.symm)
    (fun hi ↦ False.elim (hi (Finset.mem_univ i))), Finsupp.single_eq_same]

/-- `oddCycleWeightedMonomial R w` as a monic monomial `monomial (∑ i, single i (w i)) 1`. -/
theorem oddCycleWeightedMonomial_eq_monomial (R : Type*) [CommSemiring R] {m : ℕ}
    (w : Fin m → ℕ) :
    oddCycleWeightedMonomial R w = monomial (∑ i : Fin m, Finsupp.single i (w i)) (1 : R) := by
  rw [oddCycleWeightedMonomial_eq_prod_X_pow, monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [oddCycleWeightedMonomial_exponent_apply]

/-- Total degree of `oddCycleWeightedMonomial`: `∑ i, w i = m + excessWeightSum w`. -/
theorem degree_oddCycleWeightedExponent {m : ℕ} {w : Fin m → ℕ} (hw : ∀ i, 1 ≤ w i) :
    (∑ i : Fin m, Finsupp.single i (w i)).degree = m + excessWeightSum w := by
  rw [map_sum Finsupp.degree _ Finset.univ, excessWeightSum_eq_univ_sum]
  have hterm (i : Fin m) : (Finsupp.single i (w i)).degree = 1 + (w i - 1) := by
    rw [Finsupp.degree_single]; have := hw i; omega
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private def finOfNatOdd (n k : ℕ) : Fin (2 * n + 1) :=
  ⟨k % (2 * n + 1), Nat.mod_lt k (Nat.succ_pos _)⟩

private lemma finOfNatOdd_add_one (n k : ℕ) : finOfNatOdd n (k + 1) = finOfNatOdd n k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.ext (by omega)
  · ext; have h1 : (1 : Fin (2 * n + 1)).val = 1 := by
      change 1 % (2 * n + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
    change (k + 1) % (2 * n + 1) = (k % (2 * n + 1) + (1 : Fin (2 * n + 1)).val) % (2 * n + 1)
    rw [h1, Nat.mod_add_mod]

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj i (i + 1) := by
  refine cycleGraph_adj'.mpr (Or.inr ?_)
  rw [add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)

private lemma card_indepSet_cycleGraph_le {n : ℕ} (hn : 1 ≤ n) {J : Finset (Fin (2 * n + 1))}
    (hJ : (cycleGraph (2 * n + 1)).IsIndepSet (J : Set (Fin (2 * n + 1)))) : J.card ≤ n := by
  let shift : Fin (2 * n + 1) ↪ Fin (2 * n + 1) := ⟨fun x ↦ x + 1, add_left_injective 1⟩
  have hdisj : Disjoint J (J.map shift) := Finset.disjoint_left.mpr fun _ hyJ hyS ↦ by
    obtain ⟨x, hxJ, rfl⟩ := Finset.mem_map.mp hyS
    have hadj := cycleGraph_adj_add_one hn x; exact hJ hxJ hyJ hadj.ne hadj
  have hcard := Finset.card_le_card (Finset.subset_univ (J ∪ J.map shift))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    at hcard; omega

/-- When every element of `nonTrivialVertices w` is a sink of an orientation `D` of
`cycleGraph (2 * n + 1)`, `excessWeightSum w ≤ n * (maxNonTrivialWeight w - 1)`. -/
theorem excessWeightSum_le_n_mul_maxNonTrivialWeight_sub_one {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) :
    excessWeightSum w ≤ n * (maxNonTrivialWeight w - 1) := by
  classical
  let F := @Finset.filter (Fin (2 * n + 1)) (fun x ↦ x ∈ nonTrivialVertices w)
    (Classical.decPred _) Finset.univ
  have hFind : (cycleGraph (2 * n + 1)).IsIndepSet (F : Set (Fin (2 * n + 1))) := by
    intro x hx y hy _ hadj
    have hx' : x ∈ nonTrivialVertices w := by simpa [F] using (Finset.mem_coe.mp hx)
    have hy' : y ∈ nonTrivialVertices w := by simpa [F] using (Finset.mem_coe.mp hy)
    exact (hDG.adj_or_adj_of_adj hadj).elim (hsink x hx' y) (hsink y hy' x)
  exact (excessWeightSum_le_card_mul w).trans
    (Nat.mul_le_mul_right _ (card_indepSet_cycleGraph_le hn hFind))

private lemma ideal_map_iSup_finset {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : Finset ι) (f : ι → Ideal R) :
    Ideal.map φ (⨆ i ∈ t, f i) = ⨆ i ∈ t, Ideal.map φ (f i) :=
  le_antisymm (Ideal.map_le_iff_le_comap.mpr (iSup₂_le fun i hi ↦ Ideal.map_le_iff_le_comap.mp
    (le_iSup_of_le i (le_iSup_of_le hi le_rfl))))
    (iSup₂_le fun i hi ↦ Ideal.map_mono (le_iSup_of_le i (le_iSup_of_le hi le_rfl)))

/-- **Weighted odd-cycle symbolic power decomposition**:
`symbolicPower (weightedEdgeIdeal K D w) s =
⨆ t ∈ Finset.Iic (s / (n + 1)), I ^ (s - t * (n + 1)) * (c) ^ t`. -/
theorem symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycle {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (s : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s =
      ⨆ t ∈ Finset.Iic (s / (n + 1)), (MvPolynomial.weightedEdgeIdeal K D w) ^ (s - t * (n + 1)) *
        (Ideal.span ({oddCycleWeightedMonomial K w} :
          Set (MvPolynomial (Fin (2 * n + 1)) K))) ^ t := by
  let Φ := (weightSubstitutionAlgHom K w).toRingHom
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink s,
    symbolicPower_edgeIdeal_eq_iSup_of_unicyclic (isUnicyclicWithOddCycle_cycleGraph hn) s,
    ideal_map_iSup_finset]
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  simp only [Function.Embedding.refl_apply, Ideal.map_mul, Ideal.map_pow,
    map_weightSubstitutionAlgHom_edgeIdeal K hDG hsink, Ideal.map_span, Set.image_singleton]
  have hprod : Φ (∏ i : Fin (2 * n + 1), (X i : MvPolynomial (Fin (2 * n + 1)) K)) =
      oddCycleWeightedMonomial K w := by simpa [Φ] using weightSubstitutionAlgHom_prod_X K w
  rw [hprod]

/-- For `s ≤ n` on a weighted oriented odd cycle `C_{2n+1}` where elements of `V^+` are sinks,
`symbolicPower (weightedEdgeIdeal K D w) s = (weightedEdgeIdeal K D w) ^ s`. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycle_le {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {s : ℕ} (hs : s ≤ n) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ s := by
  rw [symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycle hn hDG hw hsink s,
    show s / (n + 1) = 0 from Nat.div_eq_of_lt (by omega), show Finset.Iic (0 : ℕ) = {0} from rfl]
  simp [Ideal.one_eq_top]

private lemma exists_subset_isMinimalVertexCover_of_finite {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) :
    ∃ D : Set V, D ⊆ C ∧ G.IsMinimalVertexCover D := by
  have hnot : (C.toFinite.toFinset : Set V) ∉ G.indepLowerSet.alexanderDual := by
    rw [Set.Finite.coe_toFinset, SimpleGraph.notMem_alexanderDual_indepLowerSet_iff]; exact hC
  obtain ⟨T, hTC, hTmin⟩ := LowerSet.exists_subset_isMinimalNonFace hnot
  have hsub : (T : Set V) ⊆ (C.toFinite.toFinset : Set V) := Finset.coe_subset.mpr hTC
  rw [Set.Finite.coe_toFinset] at hsub
  exact ⟨(T : Set V), hsub, SimpleGraph.isMinimalNonFace_alexanderDual_indepLowerSet_iff.mp hTmin⟩

/-- Every ordinary power `(weightedEdgeIdeal K D w) ^ s` on an oriented odd cycle `C_{2n+1}`
(`1 ≤ n`) over a field `K` is nonzero. -/
theorem weightedEdgeIdeal_pow_ne_bot_of_oddCycle {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    (w : Fin (2 * n + 1) → ℕ) (s : ℕ) : (weightedEdgeIdeal K D w) ^ s ≠ ⊥ := fun h ↦ by
  have hne : weightedEdgeIdeal K D w ≠ ⊥ := by
    rw [weightedEdgeIdeal_ne_bot_iff]
    exact (hDG.adj_or_adj_of_adj (cycleGraph_adj_add_one hn 0)).elim
      (fun h ↦ ⟨0, 0 + 1, h⟩) (fun h ↦ ⟨0 + 1, 0, h⟩)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have has : a ^ s ∈ (weightedEdgeIdeal K D w) ^ s := Ideal.pow_mem_pow ha s
  rw [h, Submodule.mem_bot] at has; exact pow_ne_zero s ha0 has

/-- Every symbolic power `symbolicPower (weightedEdgeIdeal K D w) s` on an oriented odd cycle
`C_{2n+1}` (`1 ≤ n`) over a field `K` is nonzero. -/
theorem symbolicPower_weightedEdgeIdeal_ne_bot_of_oddCycle {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    (w : Fin (2 * n + 1) → ℕ) (s : ℕ) : symbolicPower (weightedEdgeIdeal K D w) s ≠ ⊥ :=
  fun hbot ↦ weightedEdgeIdeal_pow_ne_bot_of_oddCycle hn hDG w s
    (le_bot_iff.mp ((pow_le_symbolicPower _ s).trans_eq hbot))

/-- For `1 ≤ s`, `symbolicPower (weightedEdgeIdeal K D w) s` on a weighted oriented odd cycle whose
nontrivial vertices are sinks is a proper ideal. -/
theorem symbolicPower_weightedEdgeIdeal_ne_top_of_oddCycle {K : Type*} [Field K] {n : ℕ}
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {s : ℕ} (hs : 1 ≤ s) :
    symbolicPower (weightedEdgeIdeal K D w) s ≠ ⊤ := fun htop ↦ by
  obtain ⟨C, _, hCmin⟩ := exists_subset_isMinimalVertexCover_of_finite
    (SimpleGraph.isVertexCover_univ (G := cycleGraph (2 * n + 1)))
  let Cf : Finset (Fin (2 * n + 1)) := C.toFinite.toFinset
  have hCf_coe : (Cf : Set (Fin (2 * n + 1))) = C := Set.Finite.coe_toFinset _
  have hle := (monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks hDG.isLoopless hw hsink).mp
    (htop ▸ Submodule.mem_top : monomial (0 : Fin (2 * n + 1) →₀ ℕ) (1 : K) ∈ _)
    Cf (hCf_coe.symm ▸ (isStrongVertexCover_iff_isMinimalVertexCover_of_sinks hDG hsink).mpr hCmin)
  simp only [Finsupp.zero_apply, Nat.zero_div, Finset.sum_const_zero] at hle; omega

end OddCycleInvariants

/-! ### 2. Non-containment and irrelevant-power annihilation lemmas -/

section OddCycleColonLemmas

private lemma finset_prod_mem_pow {R ι : Type*} [CommSemiring R] (I : Ideal R)
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) : ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma monomial_nsmul_one_eq_pow {V R : Type*} [CommSemiring R] (c : V →₀ ℕ) (t : ℕ) :
    (monomial c (1 : R)) ^ t = monomial (t • c) (1 : R) := by
  induction t with
  | zero => rw [pow_zero, zero_smul, monomial_zero', map_one]
  | succ k ih => rw [pow_succ, ih, monomial_mul_monomial, one_mul, succ_nsmul]

private lemma monomial_one_mem_pow_idealOfVars {V K : Type*} [Field K]
    {α : V →₀ ℕ} {d : ℕ} (hd : d ≤ α.degree) : monomial α (1 : K) ∈ (idealOfVars V K) ^ d := by
  classical
  rw [mem_pow_idealOfVars_iff]; intro u hu
  have hsupp : (monomial α (1 : K)).support = {α} := by
    rw [support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp, Finset.mem_singleton] at hu; exact hu ▸ hd

private lemma finsupp_degree_eq_sum {m : ℕ} (γ : Fin m →₀ ℕ) : γ.degree = ∑ i : Fin m, γ i := by
  change γ.support.sum γ = ∑ i : Fin m, γ i
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx

/-- Every monic monomial in `(weightedEdgeIdeal K D w) ^ q` dominates a sum of `q` weighted edge
exponents of `D`. -/
theorem exists_weightedEdgeExponent_le_of_mem_pow {K : Type*} [Field K] {m : ℕ}
    {D : Digraph (Fin m)} {w : Fin m → ℕ} {q : ℕ} {μ : Fin m →₀ ℕ}
    (hmem : monomial μ (1 : K) ∈ (weightedEdgeIdeal K D w) ^ q) :
    ∃ f : Fin q → (Fin m →₀ ℕ),
      (∀ r, ∃ u v, D.Adj u v ∧ f r = weightedEdgeExponent w u v) ∧ (∑ r, f r) ≤ μ := by
  classical
  obtain ⟨g, hg, hgle⟩ :=
    (isMonomialIdeal_weightedEdgeIdeal K D w).mem_monomialUpperSet_pow_iff.mp
      (mem_monomialUpperSet_iff.mpr hmem)
  have hex (r : Fin q) :
      ∃ α ∈ {α : Fin m →₀ ℕ | ∃ u v, D.Adj u v ∧ α = weightedEdgeExponent w u v}, α ≤ g r := by
    have hgr := hg r; rw [mem_monomialUpperSet_iff, weightedEdgeIdeal_eq_span_monomial] at hgr
    have hsupp : (monomial (g r) (1 : K)).support = {g r} := by
      rw [support_monomial, ite_eq_right one_ne_zero]
    exact mem_ideal_span_monomial_image.mp hgr (g r)
      (by rw [hsupp]; exact Finset.mem_singleton_self _)
  choose f hf_mem hfle using hex
  exact ⟨f, hf_mem, (Finset.sum_le_sum fun r _ ↦ hfle r).trans hgle⟩

/-- On a loopless digraph `D` with positive weights whose nontrivial vertices are sinks, every
monic monomial `monomial β 1 ∈ (weightedEdgeIdeal K D w) ^ q` satisfies
`2 * q ≤ ∑ i, β i / w i`. -/
theorem sum_div_weight_le_of_mem_weightedEdgeIdeal_pow {K : Type*} [Field K] {m : ℕ}
    {D : Digraph (Fin m)} (hD : D.IsLoopless) {w : Fin m → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {q : ℕ} {β : Fin m →₀ ℕ}
    (hmem : monomial β (1 : K) ∈ (weightedEdgeIdeal K D w) ^ q) :
    2 * q ≤ ∑ i : Fin m, β i / w i := by
  classical
  obtain ⟨f, hf_edge, hf_le⟩ := exists_weightedEdgeExponent_le_of_mem_pow hmem
  choose u v huv hfr using hf_edge
  let γ : Fin m →₀ ℕ := ∑ r : Fin q, (Finsupp.single (u r) 1 + Finsupp.single (v r) 1)
  have hsink_eq (r : Fin q) :
      f r = sinkWeightedExponent w (Finsupp.single (u r) 1 + Finsupp.single (v r) 1) := by
    rw [hfr r]
    have hwu : w (u r) = 1 :=
      not_not.mp (mt mem_nonTrivialVertices_iff.mpr fun h ↦ hsink (u r) h (v r) (huv r))
    have hne : u r ≠ v r := hD.ne_of_adj (huv r)
    ext x; rw [weightedEdgeExponent_apply, sinkWeightedExponent_apply_eq_mul, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hux : u r = x
    · subst hux; simp [hne.symm, hwu]
    · by_cases hvx : v r = x
      · subst hvx; simp [hux]
      · simp [hux, hvx]
  have hγ_sink_le : sinkWeightedExponent w γ ≤ β := by
    have hsum_sink : sinkWeightedExponent w γ = ∑ r : Fin q, f r := by
      dsimp only [γ]; induction (Finset.univ : Finset (Fin q)) using Finset.cons_induction with
      | empty => simp
      | cons r t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, sinkWeightedExponent_add, ih, hsink_eq r]
    exact hsum_sink ▸ hf_le
  have hγ_deg : γ.degree = 2 * q := by
    dsimp only [γ]; rw [map_sum Finsupp.degree _ Finset.univ]
    have hdeg_r (r : Fin q) : (Finsupp.single (u r) 1 + Finsupp.single (v r) 1).degree = 2 := by
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    simp_rw [hdeg_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm q 2]
  exact hγ_deg ▸ (finsupp_degree_eq_sum γ).le.trans (Finset.sum_le_sum fun i _ ↦
    (Nat.le_div_iff_mul_le (hw i)).mpr (sinkWeightedExponent_apply_eq_mul w γ i ▸ hγ_sink_le i))

/-- **Non-containment sharpness on weighted oriented odd cycles**: on `C_{2n+1}` (`1 ≤ n`) with
positive weights where elements of `V^+` are sinks and `V^+ ≠ ∅`, for every `t ≥ 1`,
`𝔪 ^ ((t - 1) * maxNonTrivialWeight w + excessWeightSum w) * (span {c}) ^ t ≰ I ^ (t * (n + 1))`.
-/
theorem pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le {K : Type*} [Field K] {n : ℕ}
    (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    {t : ℕ} (ht : 1 ≤ t) :
    ¬ ((MvPolynomial.idealOfVars (Fin (2 * n + 1)) K) ^
          ((t - 1) * maxNonTrivialWeight w + excessWeightSum w) *
        (Ideal.span ({oddCycleWeightedMonomial K w} :
          Set (MvPolynomial (Fin (2 * n + 1)) K))) ^ t ≤
      (MvPolynomial.weightedEdgeIdeal K D w) ^ (t * (n + 1))) := by
  classical
  obtain ⟨v, hv_mem, hv_eq⟩ := exists_mem_eq_maxNonTrivialWeight hne
  have hv_w : 2 ≤ w v := by have := mem_nonTrivialVertices_iff.mp hv_mem; have := hw v; omega
  let f_exp := Finsupp.single v ((t - 1) * w v) + ∑ j : Fin (2 * n + 1), Finsupp.single j (w j - 1)
  let c_exp : Fin (2 * n + 1) →₀ ℕ := ∑ j : Fin (2 * n + 1), Finsupp.single j (w j)
  let β := f_exp + t • c_exp
  have hf_deg : f_exp.degree = (t - 1) * maxNonTrivialWeight w + excessWeightSum w := by
    dsimp only [f_exp]
    rw [map_add, Finsupp.degree_single, map_sum Finsupp.degree _ Finset.univ, hv_eq]
    congr 1; rw [excessWeightSum_eq_univ_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finsupp.degree_single j (w j - 1)
  have hc_pow : monomial (t • c_exp) (1 : K) ∈ Ideal.span {oddCycleWeightedMonomial K w} ^ t := by
    rw [← monomial_nsmul_one_eq_pow, ← oddCycleWeightedMonomial_eq_monomial]
    exact Ideal.pow_mem_pow (Ideal.subset_span rfl) t
  have hβ_mem : monomial β (1 : K) ∈ (idealOfVars (Fin (2 * n + 1)) K) ^
      ((t - 1) * maxNonTrivialWeight w + excessWeightSum w) *
      Ideal.span {oddCycleWeightedMonomial K w} ^ t := by
    rw [show monomial β (1 : K) = monomial f_exp (1 : K) * monomial (t • c_exp) (1 : K) by
      rw [monomial_mul_monomial, one_mul]]
    exact Ideal.mul_mem_mul (monomial_one_mem_pow_idealOfVars hf_deg.ge) hc_pow
  intro hle
  have hsum_le :=
    sum_div_weight_le_of_mem_weightedEdgeIdeal_pow hDG.isLoopless hw hsink (hle hβ_mem)
  have hf_v : f_exp v = (t - 1) * w v + (w v - 1) := by
    dsimp only [f_exp]; rw [Finsupp.add_apply, Finsupp.single_eq_same, Finset.sum_apply',
      Finset.sum_eq_single v (fun j _ hj ↦ Finsupp.single_eq_of_ne hj.symm)
        (fun h ↦ False.elim (h (Finset.mem_univ v))), Finsupp.single_eq_same]
  have hf_ne {i : Fin (2 * n + 1)} (hi : i ≠ v) : f_exp i = w i - 1 := by
    dsimp only [f_exp]; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi, zero_add,
      Finset.sum_apply', Finset.sum_eq_single i (fun j _ hj ↦ Finsupp.single_eq_of_ne hj.symm)
        (fun h ↦ False.elim (h (Finset.mem_univ i))), Finsupp.single_eq_same]
  have hdiv_apply (i : Fin (2 * n + 1)) : β i / w i = if i = v then 2 * t - 1 else t := by
    have hβi : β i = f_exp i + t * w i := by
      dsimp only [β]; rw [Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        oddCycleWeightedMonomial_exponent_apply]
    by_cases hiv : i = v
    · rw [ite_eq_left hiv, hβi, hiv, hf_v]
      have hnum : (t - 1) * w v + (w v - 1) + t * w v = (2 * t - 1) * w v + (w v - 1) := by
        have ht1 : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
        calc (t - 1) * w v + (w v - 1) + t * w v
            = (t - 1) * w v + (w v - 1) + ((t - 1) + 1) * w v := by nth_rw 2 [ht1]
          _ = (2 * (t - 1) + 1) * w v + (w v - 1) := by ring
          _ = (2 * t - 1) * w v + (w v - 1) := by congr 2; omega
      rw [hnum, add_comm ((2 * t - 1) * w v), Nat.add_mul_div_right _ _ (hw v),
        Nat.div_eq_of_lt (by omega : w v - 1 < w v), zero_add]
    · rw [ite_eq_right hiv, hβi, hf_ne hiv, Nat.add_mul_div_right _ _ (hw i),
        Nat.div_eq_of_lt (by have := hw i; omega), zero_add]
  have ht2 : 1 ≤ 2 * t * (n + 1) := by nlinarith
  have hsum_nat : 2 * t - 1 + 2 * n * t = 2 * t * (n + 1) - 1 := by
    have ht1 : 1 ≤ 2 * t := by omega
    zify [ht1, ht2]; ring
  have hsum_eq : ∑ i : Fin (2 * n + 1), β i / w i = 2 * t * (n + 1) - 1 := by
    simp_rw [hdiv_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ite_eq_left rfl,
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1,
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, show 2 * n + 1 - 1 = 2 * n by omega, hsum_nat]
  have hmul2 : 2 * (t * (n + 1)) = 2 * t * (n + 1) := by ring
  omega

/-- Euclidean-division form of `pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le` for
$s = k(n + 1) + r$ ($0 \le r \le n$) and $1 \le t \le k$. -/
theorem pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le_of_add {K : Type*} [Field K]
    {n : ℕ} (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))}
    (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1))) {w : Fin (2 * n + 1) → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hne : (nonTrivialVertices w).Nonempty) {s k r t : ℕ} (_hr : r ≤ n)
    (_hs : s = k * (n + 1) + r) (ht1 : 1 ≤ t) (_htk : t ≤ k) :
    ¬ ((MvPolynomial.idealOfVars (Fin (2 * n + 1)) K) ^
          ((t - 1) * maxNonTrivialWeight w + excessWeightSum w) *
        (Ideal.span ({oddCycleWeightedMonomial K w} :
          Set (MvPolynomial (Fin (2 * n + 1)) K))) ^ t ≤
      (MvPolynomial.weightedEdgeIdeal K D w) ^ (t * (n + 1))) :=
  pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_not_le hn hDG hw hsink hne ht1

private lemma cycle_edge_decomp_monomial_mem_pow {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (j : Fin (2 * n + 1)) :
    (X j : MvPolynomial (Fin (2 * n + 1)) K) ^ w j * oddCycleWeightedMonomial K w ∈
      (weightedEdgeIdeal K D w) ^ (n + 1) := by
  let Φ := (weightSubstitutionAlgHom K w).toRingHom
  let e_fun : Fin (n + 1) → MvPolynomial (Fin (2 * n + 1)) K := fun r ↦
    X (j + finOfNatOdd n (2 * r.val)) * X (j + finOfNatOdd n (2 * r.val + 1))
  have he_mem (r : Fin (n + 1)) : e_fun r ∈ (cycleGraph (2 * n + 1)).edgeIdeal K := by
    refine mul_X_mem_edgeIdeal_of_adj K ?_
    rw [finOfNatOdd_add_one, ← add_assoc]; exact cycleGraph_adj_add_one hn _
  let f_idx : Fin (n + 1) ⊕ Fin n → Fin (2 * n + 1) := Sum.elim
    (fun r ↦ j + finOfNatOdd n (2 * r.val)) (fun r ↦ j + finOfNatOdd n (2 * r.val + 1))
  have hfin_inj (x y : ℕ) (hx : x < 2 * n + 1) (hy : y < 2 * n + 1)
      (heq : j + finOfNatOdd n x = j + finOfNatOdd n y) : x = y := by
    have hxy := congrArg Fin.val (add_left_cancel heq)
    change x % (2 * n + 1) = y % (2 * n + 1) at hxy
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy
  have hf_inj : Function.Injective f_idx := by
    rintro (a | a) (b | b) heq
    · exact congrArg Sum.inl (Fin.ext (by
        have := hfin_inj (2 * a.val) (2 * b.val) (by omega) (by omega) heq; omega))
    · have := hfin_inj (2 * a.val) (2 * b.val + 1) (by omega) (by omega) heq; omega
    · have := hfin_inj (2 * a.val + 1) (2 * b.val) (by omega) (by omega) heq; omega
    · exact congrArg Sum.inr (Fin.ext (by
        have := hfin_inj (2 * a.val + 1) (2 * b.val + 1) (by omega) (by omega) heq; omega))
  let e_sum : (Fin (n + 1) ⊕ Fin n) ≃ Fin (2 * n + 1) := Equiv.ofBijective f_idx
    ((Fintype.bijective_iff_injective_and_card f_idx).mpr
      ⟨hf_inj, by simp [Fintype.card_sum, Fintype.card_fin]; omega⟩)
  have hsum_eq : (∏ r : Fin (n + 1), X (j + finOfNatOdd n (2 * r.val))) *
      (∏ r : Fin n, (X (j + finOfNatOdd n (2 * r.castSucc.val + 1)) :
        MvPolynomial (Fin (2 * n + 1)) K)) = ∏ i : Fin (2 * n + 1), X i :=
    (Fintype.prod_sum_type fun x : Fin (n + 1) ⊕ Fin n ↦
      (X (f_idx x) : MvPolynomial (Fin (2 * n + 1)) K)).symm.trans
      (Fintype.prod_equiv e_sum _ _ fun x ↦ by rcases x with r | r <;> rfl)
  have hprod_eq : (X j * ∏ i : Fin (2 * n + 1), (X i : MvPolynomial (Fin (2 * n + 1)) K)) =
      ∏ r : Fin (n + 1), e_fun r := by
    rw [Finset.prod_mul_distrib,
      Fin.prod_univ_castSucc (f := fun r : Fin (n + 1) ↦
        (X (j + finOfNatOdd n (2 * r.val + 1)) : MvPolynomial (Fin (2 * n + 1)) K)),
      Fin.val_last, show finOfNatOdd n (2 * n + 1) = 0 from Fin.ext (Nat.mod_self _), add_zero,
      ← hsum_eq]; ring
  have hprod_mem : (X j * ∏ i : Fin (2 * n + 1), (X i : MvPolynomial (Fin (2 * n + 1)) K)) ∈
      ((cycleGraph (2 * n + 1)).edgeIdeal K) ^ (n + 1) := by
    rw [hprod_eq]; simpa [Finset.card_univ, Fintype.card_fin] using
      finset_prod_mem_pow ((cycleGraph (2 * n + 1)).edgeIdeal K) Finset.univ e_fun fun r _ ↦
        he_mem r
  have hmap := Ideal.mem_map_of_mem Φ hprod_mem
  rw [map_weightSubstitutionAlgHom_edgeIdeal_pow K hDG hsink] at hmap
  have hleft : Φ (X j * ∏ i : Fin (2 * n + 1), (X i : MvPolynomial (Fin (2 * n + 1)) K)) =
      X j ^ w j * oddCycleWeightedMonomial K w := by
    rw [map_mul, show Φ (X j) = X j ^ w j from weightSubstitutionAlgHom_X K w j,
      show Φ (∏ i, X i) = oddCycleWeightedMonomial K w from weightSubstitutionAlgHom_prod_X K w]
  rwa [hleft] at hmap

private lemma pow_idealOfVars_mul_span_oddCycleWeightedMonomial_step_aux {K : Type*} [Field K]
    {n : ℕ} (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))}
    (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1))) {w : Fin (2 * n + 1) → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hne : (nonTrivialVertices w).Nonempty) :
    (idealOfVars (Fin (2 * n + 1)) K) ^ (excessWeightSum w + 1) *
        Ideal.span {oddCycleWeightedMonomial K w} ≤ (weightedEdgeIdeal K D w) ^ (n + 1) ∧
    (idealOfVars (Fin (2 * n + 1)) K) ^ (maxNonTrivialWeight w) *
        ((idealOfVars (Fin (2 * n + 1)) K) ^ (excessWeightSum w + 1) *
          Ideal.span {oddCycleWeightedMonomial K w}) ≤
      (idealOfVars (Fin (2 * n + 1)) K) ^ (excessWeightSum w + 1) *
        (weightedEdgeIdeal K D w) ^ (n + 1) := by
  classical
  have exists_le_of_deg_ge {α : Fin (2 * n + 1) →₀ ℕ} (hα : excessWeightSum w + 1 ≤ α.degree) :
      ∃ j : Fin (2 * n + 1), w j ≤ α j := by
    by_contra! hlt
    have hle_sum : α.degree ≤ ∑ j : Fin (2 * n + 1), (w j - 1) :=
      (finsupp_degree_eq_sum α).le.trans (Finset.sum_le_sum fun j _ ↦ by have := hlt j; omega)
    rw [← excessWeightSum_eq_univ_sum] at hle_sum; omega
  have hsplit_var (α : Fin (2 * n + 1) →₀ ℕ) (j : Fin (2 * n + 1)) (hj : w j ≤ α j) :
      α = (α - Finsupp.single j (w j)) + Finsupp.single j (w j) := by
    ext i; rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; exact (Nat.sub_add_cancel hj).symm
    · simp
  have hmon_split (α : Fin (2 * n + 1) →₀ ℕ) (j : Fin (2 * n + 1)) (hj : w j ≤ α j) (c : K) :
      monomial α c = monomial (α - Finsupp.single j (w j)) c *
        (X j : MvPolynomial (Fin (2 * n + 1)) K) ^ w j := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hsplit_var α j hj]
  refine ⟨?_, ?_⟩
  · rw [Ideal.mul_le]; intro a ha b hb
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [show a * (oddCycleWeightedMonomial K w * q) = q * (a * oddCycleWeightedMonomial K w) by
      ring]
    refine Ideal.mul_mem_left _ q ?_
    rw [a.as_sum, Finset.sum_mul]; refine Ideal.sum_mem _ fun α hα ↦ ?_
    obtain ⟨j, hj⟩ := exists_le_of_deg_ge ((mem_pow_idealOfVars_iff _ _).mp ha α hα)
    rw [hmon_split α j hj (a.coeff α), mul_assoc]
    exact Ideal.mul_mem_left _ _ (cycle_edge_decomp_monomial_mem_pow hn hDG hsink j)
  · rw [Ideal.mul_le]; intro g hg p hp
    refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_)
      (fun x y hx hy ↦ by rw [mul_add]; exact Ideal.add_mem _ hx hy)
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [show g * (a * (oddCycleWeightedMonomial K w * q)) =
      q * (g * a * oddCycleWeightedMonomial K w) by ring]
    refine Ideal.mul_mem_left _ q ?_
    rw [g.as_sum, Finset.sum_mul, Finset.sum_mul]; refine Ideal.sum_mem _ fun γ hγ ↦ ?_
    rw [a.as_sum, Finset.mul_sum, Finset.sum_mul]; refine Ideal.sum_mem _ fun α hα ↦ ?_
    have hγ_deg := (mem_pow_idealOfVars_iff _ _).mp hg γ hγ
    have hα_deg := (mem_pow_idealOfVars_iff _ _).mp ha α hα
    obtain ⟨j, hj⟩ := exists_le_of_deg_ge hα_deg
    have hwj_le := le_maxNonTrivialWeight hw hne j
    have hdeg_rem : excessWeightSum w + 1 ≤ (γ + (α - Finsupp.single j (w j))).degree := by
      have hsum : (α - Finsupp.single j (w j)).degree + (Finsupp.single j (w j)).degree =
          α.degree := by rw [← map_add Finsupp.degree, ← hsplit_var α j hj]
      rw [Finsupp.degree_single] at hsum; rw [map_add Finsupp.degree]; omega
    have h1 : monomial γ (g.coeff γ) = C (g.coeff γ) * monomial γ (1 : K) := by
      rw [C_mul_monomial, mul_one]
    have h2 : monomial (α - Finsupp.single j (w j)) (a.coeff α) =
        C (a.coeff α) * monomial (α - Finsupp.single j (w j)) (1 : K) := by
      rw [C_mul_monomial, mul_one]
    have hmon_eq : monomial γ (g.coeff γ) * monomial α (a.coeff α) * oddCycleWeightedMonomial K w =
        (C (g.coeff γ * a.coeff α) * monomial (γ + (α - Finsupp.single j (w j))) (1 : K)) *
          (X j ^ w j * oddCycleWeightedMonomial K w) := by
      rw [hmon_split α j hj (a.coeff α), h1, h2, map_mul]
      calc (C (g.coeff γ) * monomial γ (1 : K)) *
            (C (a.coeff α) * monomial (α - Finsupp.single j (w j)) 1 * X j ^ w j) *
            oddCycleWeightedMonomial K w
          = C (g.coeff γ) * C (a.coeff α) *
              (monomial γ 1 * monomial (α - Finsupp.single j (w j)) 1) *
              (X j ^ w j * oddCycleWeightedMonomial K w) := by ring
        _ = _ := by rw [monomial_mul_monomial, one_mul]
    rw [hmon_eq]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _
      (monomial_one_mem_pow_idealOfVars (K := K) hdeg_rem))
      (cycle_edge_decomp_monomial_mem_pow hn hDG hsink j)

/-- For `t ≥ 1` on a weighted oriented odd cycle `C_{2n+1}` (`1 ≤ n`) with positive weights where
elements of `V^+` are sinks and `V^+ ≠ ∅`,
`𝔪 ^ ((t - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) * (span {c}) ^ t` is contained in
`I ^ (t * (n + 1))`. -/
theorem pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_le {K : Type*} [Field K]
    {n : ℕ} (hn : 1 ≤ n) {D : Digraph (Fin (2 * n + 1))}
    (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1))) {w : Fin (2 * n + 1) → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hne : (nonTrivialVertices w).Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    (idealOfVars (Fin (2 * n + 1)) K) ^
          ((t - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) *
        Ideal.span {oddCycleWeightedMonomial K w} ^ t ≤
      (weightedEdgeIdeal K D w) ^ (t * (n + 1)) := by
  obtain ⟨hbase, hstep⟩ :=
    pow_idealOfVars_mul_span_oddCycleWeightedMonomial_step_aux (K := K) hn hDG hw hsink hne
  induction t with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hbase
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hexp : (k + 1 - 1) * maxNonTrivialWeight w + excessWeightSum w + 1 =
          ((k - 1) * maxNonTrivialWeight w + maxNonTrivialWeight w) + (excessWeightSum w + 1) := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        rw [Nat.add_sub_cancel]; nth_rw 1 [hk1]; ring
      let 𝔪 := idealOfVars (Fin (2 * n + 1)) K
      let C := Ideal.span ({oddCycleWeightedMonomial K w} : Set (MvPolynomial (Fin (2 * n + 1)) K))
      have hmul_eq : 𝔪 ^ ((k + 1 - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) *
            C ^ (k + 1) =
          𝔪 ^ ((k - 1) * maxNonTrivialWeight w) *
            (𝔪 ^ maxNonTrivialWeight w * (𝔪 ^ (excessWeightSum w + 1) * C)) * C ^ k := by
        simp only [hexp, pow_add, pow_succ']; ring
      have hmul_eq2 : (𝔪 ^ ((k - 1) * maxNonTrivialWeight w) *
            (𝔪 ^ (excessWeightSum w + 1) * (weightedEdgeIdeal K D w) ^ (n + 1)) * C ^ k) =
          (𝔪 ^ ((k - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) * C ^ k) *
            (weightedEdgeIdeal K D w) ^ (n + 1) := by
        simp only [pow_add, pow_one]; ring
      rw [hmul_eq, show (k + 1) * (n + 1) = k * (n + 1) + (n + 1) by ring]
      calc _ ≤ 𝔪 ^ ((k - 1) * maxNonTrivialWeight w) *
              (𝔪 ^ (excessWeightSum w + 1) * (weightedEdgeIdeal K D w) ^ (n + 1)) * C ^ k :=
            Ideal.mul_mono_left (Ideal.mul_mono_right hstep)
        _ = (𝔪 ^ ((k - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) * C ^ k) *
              (weightedEdgeIdeal K D w) ^ (n + 1) := hmul_eq2
        _ ≤ (weightedEdgeIdeal K D w) ^ (k * (n + 1)) * (weightedEdgeIdeal K D w) ^ (n + 1) :=
            Ideal.mul_mono_left (ih hk)
        _ = _ := (pow_add _ _ _).symm

/-- **Irrelevant-power annihilation for `s ≥ n + 1`**: on a weighted oriented odd cycle `C_{2n+1}`
(`1 ≤ n`) with positive weights where elements of `V^+` are sinks and `V^+ ≠ ∅`, for `s ≥ n + 1`,
`𝔪 ^ ((s / (n + 1) - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) * symbolicPower I s` is
contained in `I ^ s`. -/
theorem pow_idealOfVars_mul_symbolicPower_le_pow_of_ge {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    {s : ℕ} (hs : n + 1 ≤ s) :
    (MvPolynomial.idealOfVars (Fin (2 * n + 1)) K) ^
          ((s / (n + 1) - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) *
        symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s ≤
      (MvPolynomial.weightedEdgeIdeal K D w) ^ s := by
  let I := weightedEdgeIdeal K D w
  let 𝔪 := idealOfVars (Fin (2 * n + 1)) K
  let N := (s / (n + 1) - 1) * maxNonTrivialWeight w + excessWeightSum w + 1
  have _hk_ge_one : 1 ≤ s / (n + 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mpr (by simpa using hs)
  rw [symbolicPower_weightedEdgeIdeal_eq_iSup_of_oddCycle hn hDG hw hsink s, Ideal.mul_le]
  intro a ha b hb
  have hle_comap : ⨆ t ∈ Finset.Iic (s / (n + 1)),
      I ^ (s - t * (n + 1)) * Ideal.span {oddCycleWeightedMonomial K w} ^ t ≤
      Submodule.comap (LinearMap.mul (MvPolynomial (Fin (2 * n + 1)) K)
        (MvPolynomial (Fin (2 * n + 1)) K) a) (I ^ s : Submodule _ _) := by
    refine iSup₂_le fun t ht x hx ↦ ?_
    change a * x ∈ I ^ s
    have ht_le : t ≤ s / (n + 1) := Finset.mem_Iic.mp ht
    have htn_le : t * (n + 1) ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mp ht_le
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [zero_mul, Nat.sub_zero, pow_zero, Ideal.one_eq_top, Ideal.mul_top] at hx
      exact Ideal.mul_mem_left (I ^ s) a hx
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hN_split : N = ((s / (n + 1) - t) * maxNonTrivialWeight w) +
          ((t - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) := by
        dsimp only [N]
        have hk1 : 1 ≤ s / (n + 1) := ht1.trans ht_le
        rw [show s / (n + 1) - 1 = (s / (n + 1) - t) + (t - 1) by omega, add_mul]; omega
      have hmul_sub : 𝔪 ^ N * (I ^ (s - t * (n + 1)) *
          Ideal.span {oddCycleWeightedMonomial K w} ^ t) ≤ I ^ s := by
        calc _ = (𝔪 ^ ((s / (n + 1) - t) * maxNonTrivialWeight w) * I ^ (s - t * (n + 1))) *
              (𝔪 ^ ((t - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) *
                Ideal.span {oddCycleWeightedMonomial K w} ^ t) := by
              rw [hN_split, pow_add]; ring
          _ ≤ I ^ (s - t * (n + 1)) * I ^ (t * (n + 1)) := Ideal.mul_mono Ideal.mul_le_right
              (pow_idealOfVars_mul_span_oddCycleWeightedMonomial_pow_le hn hDG hw hsink hne ht1)
          _ = I ^ s := by rw [← pow_add, Nat.sub_add_cancel htn_le]
      exact hmul_sub (Ideal.mul_mem_mul ha hx)
  exact hle_comap hb

/-- **Irrelevant-power annihilation for all `s : ℕ`**: on a weighted oriented odd cycle `C_{2n+1}`
(`1 ≤ n`) with positive weights where elements of `V^+` are sinks and `V^+ ≠ ∅`, for every
`s : ℕ` (with `maxNonTrivialWeight w ≤ excessWeightSum w + 1` ensuring exact integer agreement with
`(k - 1) * w_v + w + 1` even when `k = s / (n + 1) = 0`),
`𝔪 ^ ((s / (n + 1)) * maxNonTrivialWeight w + excessWeightSum w + 1 - maxNonTrivialWeight w) *
symbolicPower I s ≤ I ^ s`. -/
theorem pow_idealOfVars_mul_symbolicPower_le_pow {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    (s : ℕ) :
    (MvPolynomial.idealOfVars (Fin (2 * n + 1)) K) ^
          ((s / (n + 1)) * maxNonTrivialWeight w + excessWeightSum w + 1 - maxNonTrivialWeight w) *
        symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s ≤
      (MvPolynomial.weightedEdgeIdeal K D w) ^ s := by
  have _hw_guard := maxNonTrivialWeight_le_excessWeightSum_add_one hw hne
  by_cases hs_le : s ≤ n
  · rw [symbolicPower_weightedEdgeIdeal_eq_pow_of_oddCycle_le hn hDG hw hsink hs_le]
    exact Ideal.mul_le.mpr fun _ _ _ hb ↦ Ideal.mul_mem_left _ _ hb
  · have hs : n + 1 ≤ s := by omega
    have hk1 : 1 ≤ s / (n + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).mpr (by simpa using hs)
    have hexp : (s / (n + 1)) * maxNonTrivialWeight w + excessWeightSum w + 1 -
        maxNonTrivialWeight w =
        (s / (n + 1) - 1) * maxNonTrivialWeight w + excessWeightSum w + 1 := by
      have hk_eq : s / (n + 1) = (s / (n + 1) - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      nth_rw 1 [hk_eq]
      rw [Nat.add_one_mul]
      omega
    rw [hexp]
    exact pow_idealOfVars_mul_symbolicPower_le_pow_of_ge hn hDG hw hsink hne hs

/-- Euclidean-division form of `pow_idealOfVars_mul_symbolicPower_le_pow_of_ge` for
$s = k(n + 1) + r$ ($0 \le r \le n$, $k \ge 1$). -/
theorem pow_idealOfVars_mul_symbolicPower_le_pow_add {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {D : Digraph (Fin (2 * n + 1))} (hDG : D.IsOrientationOf (cycleGraph (2 * n + 1)))
    {w : Fin (2 * n + 1) → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    {s k r : ℕ} (hr : r ≤ n) (hk : 1 ≤ k) (hs : s = k * (n + 1) + r) :
    (MvPolynomial.idealOfVars (Fin (2 * n + 1)) K) ^
          ((k - 1) * maxNonTrivialWeight w + excessWeightSum w + 1) *
        symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s ≤
      (MvPolynomial.weightedEdgeIdeal K D w) ^ s := by
  have hk_div : s / (n + 1) = k := by
    rw [hs, add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hr), zero_add]
  have hs_ge : n + 1 ≤ s := by
    calc n + 1 = 1 * (n + 1) := (one_mul _).symm
      _ ≤ k * (n + 1) := Nat.mul_le_mul_right _ hk
      _ ≤ s := by omega
  simpa only [hk_div] using
    pow_idealOfVars_mul_symbolicPower_le_pow_of_ge hn hDG hw hsink hne hs_ge

end OddCycleColonLemmas

end Papers.arxiv_2006_16748
