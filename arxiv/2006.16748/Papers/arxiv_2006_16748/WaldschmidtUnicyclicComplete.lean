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

public import Papers.arxiv_2006_16748.CompleteCliqueSymbolic
public import Papers.arxiv_2006_16748.WaldschmidtConstant
public import Papers.arxiv_2006_16748.WeightedSymbolicPowers

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel

/-!
# Symbolic Powers and Waldschmidt Constants for Bipartite, Unicyclic, and Complete Oriented Graphs

This module formalizes the bipartite, unicyclic, and complete-graph symbolic power decompositions,
initial degrees $\alpha(I(D)^{(s)})$, and Waldschmidt constants $\widehat{\alpha}(I(D))$ from
Section 3 of `main.tex` (`arXiv:2006.16748v1`) under standard Lean
axioms, when all nontrivial-weight vertices $V^+ = \{x \mid w(x) \neq 1\}$ are sinks of $D$:

1. **Bipartite graphs**: $I(D)^{(k)} = I(D)^k$ for all $k \in \mathbb{N}$.
2. **Unicyclic graphs with an odd cycle**: equality for $k \le n$, sum decomposition for
   $I(D)^{(s)}$, initial degrees, and Waldschmidt constants $(2n+1)/(n+1)$ and $2$.
3. **Complete graphs**: symbolic power decomposition for $s \ge n$, initial degree
   $s + \lceil s / (n - 2) \rceil$, and Waldschmidt constant $(n - 1)/(n - 2)$ ($n \ge 3$).
4. **Domain-authentic witnesses**: concrete `ℚ`-polynomial witnesses for the unicyclic and
   complete-graph regimes.

## Main declarations

- Cycle monomials & weight-map injectivity on monomial ideals: `weightedCycleExponent`,
  `weightedCycleMonomial`, `map_weightSubstitutionAlgHom_prod_X`,
  `map_weightSubstitutionAlgHom_span_prod_X`,
  `monomial_sinkWeightedExponent_mem_map_weightSubstitutionAlgHom_iff`,
  `map_weightSubstitutionAlgHom_injOn_isMonomialIdeal`.
- Bipartite graphs: `symbolicPower_weightedEdgeIdeal_eq_pow_of_isBipartite`.
- Unicyclic odd-cycle graphs: `symbolicPower_weightedEdgeIdeal_eq_pow_of_unicyclic_le`,
  `symbolicPower_weightedEdgeIdeal_succ_of_unicyclic`,
  `symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic`,
  `symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic_add`,
  `initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_disjoint`,
  `waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_disjoint`,
  `initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_inter`,
  `waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_inter`.
- Complete graphs: `symbolicPower_weightedEdgeIdeal_complete_eq_iSup`,
  `initialDegree_symbolicPower_weightedEdgeIdeal_complete`,
  `waldschmidtConstant_weightedEdgeIdeal_complete`.
- Concrete witnesses: `witnessUniDigraph`, `witnessUniWeight`,
  `witness_unicyclic_disjoint_initialDegree_and_waldschmidt`, `witnessK4Digraph`,
  `witnessK4Weight`, `witness_complete_initialDegree_and_waldschmidt`.

## Source correspondence

Corresponds to Section 3 (lines 380–466) of `main.tex`
(`arXiv:2006.16748v1`): lines 381–390 (bipartite corollary), `\label{uni-sym}` (lines 393–420), and
`\label{com-sym}` (lines 422–466).
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

/-! ### 1. Weighted cycle monomials, ideal-map transport, and degree bounds -/

section Helpers

/-- The exponent vector `∑ i, single (c i) (w (c i))` along an embedded cycle `c : Fin m ↪ V`. -/
noncomputable def weightedCycleExponent {V : Type*} (w : V → ℕ) {m : ℕ}
    (c : Fin m ↪ V) : V →₀ ℕ :=
  ∑ i : Fin m, Finsupp.single (c i) (w (c i))

/-- Definitional unfolding of `weightedCycleExponent`. -/
lemma weightedCycleExponent_def {V : Type*} (w : V → ℕ) {m : ℕ} (c : Fin m ↪ V) :
    weightedCycleExponent w c = ∑ i : Fin m, Finsupp.single (c i) (w (c i)) := rfl

/-- Total degree of `weightedCycleExponent w c` equals `∑ i : Fin m, w (c i)`. -/
@[simp, grind =]
theorem weightedCycleExponent_degree {V : Type*} (w : V → ℕ) {m : ℕ} (c : Fin m ↪ V) :
    (weightedCycleExponent w c).degree = ∑ i : Fin m, w (c i) := by
  rw [weightedCycleExponent_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finsupp.degree_single (c i) (w (c i))

/-- The weighted cycle monomial `∏ i : Fin m, X (c i) ^ w (c i)`. -/
noncomputable def weightedCycleMonomial (R : Type*) [CommSemiring R] {V : Type*} (w : V → ℕ)
    {m : ℕ} (c : Fin m ↪ V) : MvPolynomial V R :=
  ∏ i : Fin m, MvPolynomial.X (c i) ^ w (c i)

/-- Definitional unfolding of `weightedCycleMonomial`. -/
lemma weightedCycleMonomial_def (R : Type*) [CommSemiring R] {V : Type*} (w : V → ℕ) {m : ℕ}
    (c : Fin m ↪ V) :
    weightedCycleMonomial R w c = ∏ i : Fin m, MvPolynomial.X (c i) ^ w (c i) := rfl

/-- `weightedCycleMonomial R w c` equals `monomial (weightedCycleExponent w c) 1`. -/
theorem weightedCycleMonomial_eq_monomial (R : Type*) [CommSemiring R] {V : Type*} (w : V → ℕ)
    {m : ℕ} (c : Fin m ↪ V) :
    weightedCycleMonomial R w c = MvPolynomial.monomial (weightedCycleExponent w c) (1 : R) := by
  rw [weightedCycleMonomial_def, weightedCycleExponent_def]
  have hprod : ∀ s : Finset (Fin m),
      (∏ i ∈ s, (MvPolynomial.X (c i) : MvPolynomial V R) ^ w (c i)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (c i) (w (c i))) (1 : R) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i t _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
  exact hprod Finset.univ

/-- `weightSubstitutionAlgHom R w` sends `∏ i, X (c i)` to `weightedCycleMonomial R w c`. -/
theorem map_weightSubstitutionAlgHom_prod_X (R : Type*) [CommSemiring R] {V : Type*} (w : V → ℕ)
    {m : ℕ} (c : Fin m ↪ V) :
    weightSubstitutionAlgHom R w (∏ i : Fin m, MvPolynomial.X (c i)) =
      weightedCycleMonomial R w c := by
  rw [map_prod, weightedCycleMonomial_def]
  exact Finset.prod_congr rfl fun i _ ↦ weightSubstitutionAlgHom_X R w (c i)

/-- Mapping `(∏ i, X (c i))` along `weightSubstitutionAlgHom R w` yields
`Ideal.span {weightedCycleMonomial R w c}`. -/
theorem map_weightSubstitutionAlgHom_span_prod_X (R : Type*) [CommSemiring R] {V : Type*}
    (w : V → ℕ) {m : ℕ} (c : Fin m ↪ V) :
    Ideal.map (weightSubstitutionAlgHom R w).toRingHom
        (Ideal.span {∏ i : Fin m, (MvPolynomial.X (c i) : MvPolynomial V R)}) =
      Ideal.span {weightedCycleMonomial R w c} := by
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun p : MvPolynomial V R ↦ Ideal.span {p})
    (map_weightSubstitutionAlgHom_prod_X R w c)

private lemma ideal_map_finset_prod {A B ι : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (s : Finset ι) (g : ι → Ideal A) :
    Ideal.map f (∏ i ∈ s, g i) = ∏ i ∈ s, Ideal.map f (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | cons i t _ ih => rw [Finset.prod_cons, Finset.prod_cons, Ideal.map_mul, ih]

/-- Under positive weights `1 ≤ w x`, `monomial (sinkWeightedExponent w a) 1` belongs to
`Ideal.map (weightSubstitutionAlgHom R w) J` for a monomial ideal `J` iff `monomial a 1 ∈ J`. -/
theorem monomial_sinkWeightedExponent_mem_map_weightSubstitutionAlgHom_iff {V R : Type*}
    [CommSemiring R] [Nontrivial R] {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    {J : Ideal (MvPolynomial V R)} (hJ : MvPolynomial.IsMonomialIdeal J) (a : V →₀ ℕ) :
    MvPolynomial.monomial (sinkWeightedExponent w a) (1 : R) ∈
        Ideal.map (weightSubstitutionAlgHom R w).toRingHom J ↔
      MvPolynomial.monomial a (1 : R) ∈ J := by
  constructor
  · intro hmem
    have hmap : Ideal.map (weightSubstitutionAlgHom R w).toRingHom J =
        Ideal.span ((fun γ : V →₀ ℕ ↦ MvPolynomial.monomial γ (1 : R)) ''
          (sinkWeightedExponent w '' (MvPolynomial.monomialUpperSet J : Set (V →₀ ℕ)))) := by
      conv_lhs => rw [hJ.eq_span_monomial]
      rw [Ideal.map_span, Set.image_image, Set.image_image]; congr 1; ext p
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq,
        MvPolynomial.mem_monomialUpperSet_iff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        weightSubstitutionAlgHom_monomial]
    rw [hmap, MvPolynomial.mem_ideal_span_monomial_image] at hmem
    obtain ⟨_, ⟨m, hmJ, rfl⟩, hle⟩ := hmem (sinkWeightedExponent w a) (by
      classical
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      simp)
    exact MvPolynomial.monomial_one_mem_of_le (fun x ↦ Nat.le_of_mul_le_mul_right (by
      simpa only [sinkWeightedExponent_apply_eq_mul] using hle x) (hw x)) hmJ
  · intro ha; rw [← weightSubstitutionAlgHom_monomial]; exact Ideal.mem_map_of_mem _ ha

/-- Under positive weights `1 ≤ w x`, `Ideal.map (weightSubstitutionAlgHom R w)` is injective on
monomial ideals of `MvPolynomial V R`. -/
theorem map_weightSubstitutionAlgHom_injOn_isMonomialIdeal {V R : Type*} [CommSemiring R]
    [Nontrivial R] {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) {I J : Ideal (MvPolynomial V R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) :
    Ideal.map (weightSubstitutionAlgHom R w).toRingHom I =
        Ideal.map (weightSubstitutionAlgHom R w).toRingHom J ↔ I = J := by
  refine ⟨fun heq ↦ (hI.ext_iff hJ).mpr fun a ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← monomial_sinkWeightedExponent_mem_map_weightSubstitutionAlgHom_iff hw hI a,
    ← monomial_sinkWeightedExponent_mem_map_weightSubstitutionAlgHom_iff hw hJ a, heq]

private lemma finsupp_degree_mono {V : Type*} {a b : V →₀ ℕ} (hab : a ≤ b) :
    a.degree ≤ b.degree := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hab; rw [map_add]; exact Nat.le_add_right _ _

private lemma monomial_pow_eq {V R : Type*} [CommSemiring R] (a : V →₀ ℕ) (k : ℕ) :
    (MvPolynomial.monomial a (1 : R)) ^ k = MvPolynomial.monomial (k • a) (1 : R) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, MvPolynomial.monomial_mul_monomial, mul_one, succ_nsmul]

/-- The principal ideal spanned by `weightedCycleMonomial R w c` is a monomial ideal. -/
theorem isMonomialIdeal_weightedCycleSpan (R : Type*) [CommSemiring R] {V : Type*}
    (w : V → ℕ) {m : ℕ} (c : Fin m ↪ V) :
    MvPolynomial.IsMonomialIdeal (Ideal.span {weightedCycleMonomial R w c}) := by
  rw [weightedCycleMonomial_eq_monomial, ← Set.image_singleton
    (f := fun γ : V →₀ ℕ ↦ MvPolynomial.monomial γ (1 : R))]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image {weightedCycleExponent w c}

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

/-- Under positive weights `1 ≤ w x`, every monic monomial in `weightedEdgeIdeal R D w` has total
degree at least `2`. -/
theorem two_le_degree_of_mem_monomialUpperSet_weightedEdgeIdeal {V R : Type*}
    [CommSemiring R] [Nontrivial R] {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) {D : Digraph V}
    {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.monomialUpperSet (MvPolynomial.weightedEdgeIdeal R D w)) :
    2 ≤ α.degree := by
  rw [MvPolynomial.mem_monomialUpperSet_iff, MvPolynomial.weightedEdgeIdeal_eq_span_monomial,
    MvPolynomial.mem_ideal_span_monomial_image] at hα
  obtain ⟨_, ⟨u, v, _, rfl⟩, hle⟩ := hα α (by
    classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
  exact (by rw [MvPolynomial.weightedEdgeExponent_def, map_add, Finsupp.degree_single,
    Finsupp.degree_single]; have := hw v; omega :
    2 ≤ (MvPolynomial.weightedEdgeExponent w u v).degree).trans (finsupp_degree_mono hle)

/-- When `Set.range c` is disjoint from `nonTrivialVertices w`, `weightedCycleExponent w c` has
total degree `m`. -/
theorem weightedCycleExponent_degree_eq_of_disjoint {V : Type*} {w : V → ℕ} {m : ℕ}
    {c : Fin m ↪ V} (hdisj : Disjoint (Set.range c) (nonTrivialVertices w)) :
    (weightedCycleExponent w c).degree = m := by
  rw [weightedCycleExponent_degree]
  simp [fun i : Fin m ↦ not_not.mp (mt mem_nonTrivialVertices_iff.mpr
    (Set.disjoint_left.mp hdisj (Set.mem_range_self i)))]

/-- Under positive weights `1 ≤ w x`, `m ≤ (weightedCycleExponent w c).degree`. -/
theorem le_weightedCycleExponent_degree {V : Type*} {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) {m : ℕ}
    (c : Fin m ↪ V) : m ≤ (weightedCycleExponent w c).degree := by
  rw [weightedCycleExponent_degree]
  calc m = ∑ _ : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, w (c i) := Finset.sum_le_sum fun i _ ↦ hw (c i)

/-- Under positive weights `1 ≤ w x`, if an embedded odd cycle `c : Fin (2 * n + 1) ↪ V` meets
`nonTrivialVertices w`, then `2 * (n + 1) ≤ (weightedCycleExponent w c).degree`. -/
theorem two_mul_succ_le_weightedCycleExponent_degree_of_inter {V : Type*} {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) {n : ℕ} {c : Fin (2 * n + 1) ↪ V}
    (hinter : (Set.range c ∩ nonTrivialVertices w).Nonempty) :
    2 * (n + 1) ≤ (weightedCycleExponent w c).degree := by
  obtain ⟨_, ⟨i₀, rfl⟩, hi₀_mem⟩ := hinter
  have hi₀_ge : 2 ≤ w (c i₀) := by
    have := hw (c i₀); have := mem_nonTrivialVertices_iff.mp hi₀_mem; omega
  rw [weightedCycleExponent_degree, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hrest : 2 * n ≤ ∑ i ∈ Finset.univ.erase i₀, w (c i) := by
    calc 2 * n = ∑ _ ∈ Finset.univ.erase i₀, 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, w (c i) := Finset.sum_le_sum fun i _ ↦ hw (c i)
  omega

/-- Every monic monomial in `(Ideal.span {weightedCycleMonomial R w c}) ^ t` has degree at least
`t * (weightedCycleExponent w c).degree`. -/
theorem le_degree_of_mem_monomialUpperSet_span_weightedCycle {V R : Type*}
    [CommSemiring R] [Nontrivial R] (w : V → ℕ) {m : ℕ} (c : Fin m ↪ V) (t : ℕ) {β : V →₀ ℕ}
    (hβ : β ∈ MvPolynomial.monomialUpperSet ((Ideal.span {weightedCycleMonomial R w c}) ^ t)) :
    t * (weightedCycleExponent w c).degree ≤ β.degree := by
  refine le_degree_of_mem_monomialUpperSet_pow (isMonomialIdeal_weightedCycleSpan R w c)
    (fun α hα ↦ ?_) t hβ
  rw [MvPolynomial.mem_monomialUpperSet_iff, weightedCycleMonomial_eq_monomial,
    ← Set.image_singleton (f := fun γ : V →₀ ℕ ↦ MvPolynomial.monomial γ (1 : R)),
    MvPolynomial.mem_ideal_span_monomial_image] at hα
  obtain ⟨γ, hγ, hle⟩ := hα α (by
    classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
  rw [Set.mem_singleton_iff] at hγ; subst hγ; exact finsupp_degree_mono hle

private lemma cycleGraph_adj_add_one {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n + 1)) :
    (SimpleGraph.cycleGraph (2 * n + 1)).Adj i (i + 1) :=
  SimpleGraph.cycleGraph_adj'.mpr (Or.inr (by
    rw [add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)))

/-- On an odd cycle `C_{2n+1}` (`1 ≤ n`) embedded in `G` with orientation `D` whose nontrivial
vertices are sinks, some cycle edge `{c i, c (i + 1)}` avoids `nonTrivialVertices w` at both
endpoints. -/
theorem exists_non_nonTrivial_adj_cycle {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) {w : V → ℕ} (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    {n : ℕ} (hn : 1 ≤ n) (c : Fin (2 * n + 1) ↪ V)
    (hc : ∀ i j : Fin (2 * n + 1), (SimpleGraph.cycleGraph (2 * n + 1)).Adj i j →
      G.Adj (c i) (c j)) :
    ∃ i : Fin (2 * n + 1), c i ∉ nonTrivialVertices w ∧ c (i + 1) ∉ nonTrivialVertices w := by
  classical
  have hnot_both (i : Fin (2 * n + 1)) :
      ¬ (c i ∈ nonTrivialVertices w ∧ c (i + 1) ∈ nonTrivialVertices w) := fun ⟨hi, hi1⟩ ↦ by
    rcases hDG.adj_or_adj_of_adj (hc i (i + 1) (cycleGraph_adj_add_one hn i)) with hdir | hdir
    · exact (hsink (c i) hi).not_adj (c (i + 1)) hdir
    · exact (hsink (c (i + 1)) hi1).not_adj (c i) hdir
  by_contra! hcov
  let f : Fin (2 * n + 1) → ℕ := fun i ↦ if c i ∈ nonTrivialVertices w then 1 else 0
  have hf_step (i : Fin (2 * n + 1)) : f i + f (i + 1) = 1 := by
    dsimp only [f]
    by_cases hi : c i ∈ nonTrivialVertices w
    · rw [ite_eq_left hi, ite_eq_right (fun h ↦ hnot_both i ⟨hi, h⟩)]
    · rw [ite_eq_right hi, ite_eq_left (hcov i hi)]
  have hsum_eq : ∑ i : Fin (2 * n + 1), (f i + f (i + 1)) = 2 * n + 1 := by
    simp [hf_step]
  have hshift : ∑ i : Fin (2 * n + 1), f (i + 1) = ∑ i : Fin (2 * n + 1), f i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (2 * n + 1))) f
  rw [Finset.sum_add_distrib, hshift] at hsum_eq
  omega

/-- An edge `{u, v}` of `G` whose endpoints both lie outside `nonTrivialVertices w` contributes the
quadratic monomial `X u * X v` to `weightedEdgeIdeal R D w`. -/
theorem mem_weightedEdgeIdeal_of_adj_notMem {V R : Type*} [CommSemiring R]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {w : V → ℕ}
    {u v : V} (huv : G.Adj u v) (hu : u ∉ nonTrivialVertices w)
    (hv : v ∉ nonTrivialVertices w) :
    MvPolynomial.X u * MvPolynomial.X v ∈ MvPolynomial.weightedEdgeIdeal R D w := by
  have hwu : w u = 1 := not_not.mp (mt mem_nonTrivialVertices_iff.mpr hu)
  have hwv : w v = 1 := not_not.mp (mt mem_nonTrivialVertices_iff.mpr hv)
  rcases hDG.adj_or_adj_of_adj huv with hdir | hdir
  · simpa [MvPolynomial.weightedEdgeMonomial_def, hwv] using
      MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w hdir
  · simpa [MvPolynomial.weightedEdgeMonomial_def, hwu, mul_comm] using
      MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal R w hdir

/-- Monic monomial representation and total degree `2 * r + m * t` of
`(X u * X v) ^ r * (weightedCycleMonomial K w c) ^ t` when `Set.range c` misses
`nonTrivialVertices w`. -/
theorem degree_weightedCycleMonomial_mul_edge_pow {V : Type*} (K : Type*) [Field K]
    (w : V → ℕ) (u v : V) {m : ℕ} (c : Fin m ↪ V)
    (hdisj : Disjoint (Set.range c) (nonTrivialVertices w)) (r t : ℕ) :
    ∃ β : V →₀ ℕ,
      MvPolynomial.monomial β (1 : K) =
        (MvPolynomial.X u * MvPolynomial.X v) ^ r * (weightedCycleMonomial K w c) ^ t ∧
      β.degree = 2 * r + m * t := by
  let e : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  refine ⟨r • e + t • weightedCycleExponent w c, ?_, ?_⟩
  · rw [show (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V K) = MvPolynomial.monomial e 1
        by rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one],
      weightedCycleMonomial_eq_monomial, monomial_pow_eq, monomial_pow_eq,
      MvPolynomial.monomial_mul_monomial, mul_one]
  · rw [map_add, map_nsmul, map_nsmul,
      show e.degree = 2 by
        dsimp only [e]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single],
      weightedCycleExponent_degree_eq_of_disjoint hdisj, smul_eq_mul, smul_eq_mul]; ring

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

end Helpers

/-! ### 2. Bipartite weighted oriented graphs -/

section Bipartite

/-- If `D` is an orientation of a bipartite graph `G` with positive weights `1 ≤ w x` whose
nontrivial-weight vertices are sinks of `D`, then `symbolicPower (weightedEdgeIdeal K D w) k =
(weightedEdgeIdeal K D w) ^ k` for all `k : ℕ`. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_isBipartite {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) (hG : G.IsBipartite)
    {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (k : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ k := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink k,
    ← map_weightSubstitutionAlgHom_edgeIdeal_pow K hDG hsink k,
    symbolicPower_edgeIdeal_eq_pow_of_isBipartite hG k]

end Bipartite

/-! ### 3. Weighted oriented unicyclic graphs with an odd cycle -/

section UnicyclicOddCycle

/-- For a weighted orientation `D` of a unicyclic graph `G` with odd cycle `C_{2n+1}` (`1 ≤ n`),
positive weights `1 ≤ w x`, and sinks in `V^+`, $I(D)^{(k)} = I(D)^k$ for all $k \le n$. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_unicyclic_le {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {k : ℕ}
    (hk : k ≤ n) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ k := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink k,
    ← map_weightSubstitutionAlgHom_edgeIdeal_pow K hDG hsink k,
    symbolicPower_edgeIdeal_eq_pow_of_unicyclic_le hG hk]

/-- For a weighted orientation `D` of a unicyclic graph `G` with odd cycle `C_{2n+1}` (`1 ≤ n`),
positive weights `1 ≤ w x`, and sinks in `V^+`, $I(D)^{(n + 1)} = I(D)^{n + 1} + (c_w)$. -/
theorem symbolicPower_weightedEdgeIdeal_succ_of_unicyclic {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) (n + 1) =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ (n + 1) ⊔
        Ideal.span {weightedCycleMonomial K w c} := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink (n + 1),
    symbolicPower_edgeIdeal_succ_of_unicyclic hG, Ideal.map_sup,
    map_weightSubstitutionAlgHom_edgeIdeal_pow K hDG hsink (n + 1),
    map_weightSubstitutionAlgHom_span_prod_X]

/-- **Symbolic power decomposition for weighted oriented unicyclic graphs with an odd cycle.** -/
theorem symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (s : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s =
      ⨆ t ∈ Finset.Iic (s / (n + 1)),
        (MvPolynomial.weightedEdgeIdeal K D w) ^ (s - t * (n + 1)) *
          (Ideal.span {weightedCycleMonomial K w c}) ^ t := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink s,
    symbolicPower_edgeIdeal_eq_iSup_of_unicyclic hG s, Ideal.map_iSup]
  refine iSup_congr fun t ↦ ?_; rw [Ideal.map_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow,
    map_weightSubstitutionAlgHom_edgeIdeal K hDG hsink, map_weightSubstitutionAlgHom_span_prod_X]

/-- Euclidean-division form of `symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic` for
$s = k(n + 1) + r$ ($r \le n$). -/
theorem symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic_add {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {s k r : ℕ}
    (hr : r ≤ n) (hs : s = k * (n + 1) + r) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s =
      ⨆ t ∈ Finset.Iic k,
        (MvPolynomial.weightedEdgeIdeal K D w) ^ (s - t * (n + 1)) *
          (Ideal.span {weightedCycleMonomial K w c}) ^ t := by
  have hk_div : s / (n + 1) = k := by
    rw [hs, add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le hr), zero_add]
  simpa only [hk_div] using symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic hDG hG hw hsink s

private lemma unicyclic_degree_lower_bound {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    {d₀ : ℕ} (hd₀ : d₀ ≤ (weightedCycleExponent w c).degree) (s : ℕ) {β : V →₀ ℕ}
    (hβ : β ∈ MvPolynomial.monomialUpperSet
      (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s)) :
    ∃ t ≤ s / (n + 1), (s - t * (n + 1)) * 2 + t * d₀ ≤ β.degree := by
  let I := MvPolynomial.weightedEdgeIdeal K D w; let J := Ideal.span {weightedCycleMonomial K w c}
  have hI_mon := MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w
  have hJ_mon := isMonomialIdeal_weightedCycleSpan K w c
  rw [MvPolynomial.mem_monomialUpperSet_iff,
    symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic hDG hG hw hsink s] at hβ
  obtain ⟨t, ht_mem, hβ_term⟩ := exists_mem_finset_of_monomial_mem_iSup
    (Finset.Iic (s / (n + 1))) (fun t ↦ I ^ (s - t * (n + 1)) * J ^ t)
    (fun _ _ ↦ (hI_mon.pow _).mul (hJ_mon.pow _)) hβ
  rw [← MvPolynomial.mem_monomialUpperSet_iff,
    (hI_mon.pow _).mem_monomialUpperSet_mul_iff (hJ_mon.pow _)] at hβ_term
  obtain ⟨α₁, hα₁, α₂, hα₂, hle⟩ := hβ_term
  exact ⟨t, Finset.mem_Iic.mp ht_mem, (Nat.add_le_add
    (le_degree_of_mem_monomialUpperSet_pow hI_mon
      (fun _ hα ↦ two_le_degree_of_mem_monomialUpperSet_weightedEdgeIdeal hw hα) _ hα₁)
    ((Nat.mul_le_mul_left t hd₀).trans
      (le_degree_of_mem_monomialUpperSet_span_weightedCycle w c t hα₂))).trans
    ((map_add Finsupp.degree α₁ α₂) ▸ finsupp_degree_mono hle)⟩

/-- **Initial degree of `symbolicPower (weightedEdgeIdeal K D w) s` (odd cycle disjoint from
`V^+`)**: $\alpha(I(D)^{(s)}) = 2s - \lfloor s / (n + 1) \rfloor$ for all $s \in \mathbb{N}$. -/
theorem initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_disjoint {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G)
    {n : ℕ} {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hdisj : Disjoint (Set.range c) (nonTrivialVertices w)) (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s) =
      2 * s - s / (n + 1) := by
  let I := MvPolynomial.weightedEdgeIdeal K D w
  have hsym_mon :=
    isMonomialIdeal_symbolicPower (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w) s
  have hc_deg := weightedCycleExponent_degree_eq_of_disjoint hdisj
  refine initialDegree_eq_iff hsym_mon ?_ ?_
  · let q := s / (n + 1); let r := s - q * (n + 1)
    have hq_mul : q * (n + 1) ≤ s := Nat.div_mul_le_self s (n + 1)
    have hedge_mem : MvPolynomial.X (c 0) * MvPolynomial.X (c 1) ∈ I :=
      mem_weightedEdgeIdeal_of_adj_notMem hDG
        (hG.2.1 0 1 (by simpa using cycleGraph_adj_add_one hG.1 0))
        (Set.disjoint_left.mp hdisj (Set.mem_range_self 0))
        (Set.disjoint_left.mp hdisj (Set.mem_range_self 1))
    obtain ⟨β, hβ_eq, hβ_deg⟩ :=
      degree_weightedCycleMonomial_mul_edge_pow K w (c 0) (c 1) c hdisj r q
    have hβ_mem : MvPolynomial.monomial β (1 : K) ∈ symbolicPower I s := by
      rw [symbolicPower_weightedEdgeIdeal_eq_iSup_of_unicyclic hDG hG hw hsink s]
      refine Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem (Finset.mem_Iic.mpr le_rfl) ?_)
      rw [hβ_eq]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hedge_mem r)
        (Ideal.pow_mem_pow (Ideal.subset_span rfl) q)
    exact ⟨β, MvPolynomial.mem_monomialUpperSet_iff.mpr hβ_mem, by
      rw [hβ_deg, mul_comm 2 r, mul_comm (2 * n + 1) q]
      exact sub_mul_add_mul_odd hq_mul⟩
  · intro β hβ
    obtain ⟨t, ht_le, hdeg_le⟩ := unicyclic_degree_lower_bound hDG hG hw hsink hc_deg.ge s hβ
    rw [sub_mul_add_mul_odd ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp ht_le)] at hdeg_le
    have hle : t ≤ s / (n + 1) := ht_le; omega

/-- **Waldschmidt constant of a weighted oriented unicyclic graph (odd cycle disjoint from `V^+`)**:
$\widehat{\alpha}(I(D)) = (2n + 1) / (n + 1)$. -/
theorem waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_disjoint {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hdisj : Disjoint (Set.range c) (nonTrivialVertices w)) :
    waldschmidtConstant (MvPolynomial.weightedEdgeIdeal K D w) =
      (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
  refine waldschmidtConstant_eq_of_tendsto ?_
  have hinit := initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_disjoint
    (K := K) hDG hG hw hsink hdisj
  simp_rw [hinit]; exact tendsto_two_mul_sub_div_atTop

/-- **Initial degree of `symbolicPower (weightedEdgeIdeal K D w) s` (odd cycle meeting `V^+`)**:
$\alpha(I(D)^{(s)}) = 2s$ for all $s \in \mathbb{N}$. -/
theorem initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_inter {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hinter : (Set.range c ∩ nonTrivialVertices w).Nonempty) (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s) = 2 * s := by
  let I := MvPolynomial.weightedEdgeIdeal K D w
  have hsym_mon :=
    isMonomialIdeal_symbolicPower (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w) s
  have hc_deg := two_mul_succ_le_weightedCycleExponent_degree_of_inter hw hinter
  refine initialDegree_eq_iff hsym_mon ?_ ?_
  · obtain ⟨i₀, hi₀_not, hi₀1_not⟩ := exists_non_nonTrivial_adj_cycle hDG hsink hG.1 c hG.2.1
    have hedge_mem : MvPolynomial.X (c i₀) * MvPolynomial.X (c (i₀ + 1)) ∈ I :=
      mem_weightedEdgeIdeal_of_adj_notMem hDG
        (hG.2.1 i₀ (i₀ + 1) (cycleGraph_adj_add_one hG.1 i₀)) hi₀_not hi₀1_not
    obtain ⟨β, hβ_eq, hβ_deg⟩ := degree_edge_pow_witness (K := K) (c i₀) (c (i₀ + 1)) s
    exact ⟨β, MvPolynomial.mem_monomialUpperSet_iff.mpr
      (pow_le_symbolicPower I s (hβ_eq ▸ Ideal.pow_mem_pow hedge_mem s)), hβ_deg⟩
  · intro β hβ
    obtain ⟨t, ht_le, hdeg_le⟩ := unicyclic_degree_lower_bound hDG hG hw hsink hc_deg s hβ
    rwa [sub_mul_add_mul_even ((Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp ht_le)] at hdeg_le

/-- **Waldschmidt constant of a weighted oriented unicyclic graph (odd cycle meeting `V^+`)**:
$\widehat{\alpha}(I(D)) = 2$. -/
theorem waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_inter {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {n : ℕ}
    {c : Fin (2 * n + 1) ↪ V} (hG : IsUnicyclicWithOddCycle G n c) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    (hinter : (Set.range c ∩ nonTrivialVertices w).Nonempty) :
    waldschmidtConstant (MvPolynomial.weightedEdgeIdeal K D w) = 2 := by
  refine waldschmidtConstant_eq_of_tendsto ?_
  have hinit := initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_inter
    (K := K) hDG hG hw hsink hinter
  simp_rw [hinit]; exact tendsto_two_mul_div_atTop

end UnicyclicOddCycle

/-! ### 4. Weighted oriented complete graphs -/

section CompleteGraph

/-- **Symbolic power decomposition for weighted oriented complete graphs.** For an orientation `D`
of `⊤ : SimpleGraph V` (`Fintype.card V = n ≥ 2`) with `1 ≤ w x` and sinks in `V^+`, for `s ≥ n`,
$I(D)^{(s)} = \sum_{\sum_{j=1}^{n-1} j r_j = s} \prod_{j=1}^{n-1} (I(D)^{(j)})^{r_j}$. -/
theorem symbolicPower_weightedEdgeIdeal_complete_eq_iSup {V K : Type*} [Field K] [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) {D : Digraph V}
    (hDG : D.IsOrientationOf (⊤ : SimpleGraph V)) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {s : ℕ} (hs : n ≤ s) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s =
      ⨆ r ∈ {r : Fin (n - 1) → ℕ | ∑ j : Fin (n - 1), (j.val + 1) * r j = s},
        ∏ j : Fin (n - 1),
          (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) (j.val + 1)) ^ r j := by
  rw [← map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink s,
    symbolicPower_edgeIdeal_complete_eq_iSup hcard hn hs, Ideal.map_iSup]
  refine iSup_congr fun r ↦ ?_; rw [Ideal.map_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [ideal_map_finset_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Ideal.map_pow,
      map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal hDG hw hsink (j.val + 1)]

private lemma sum_add_div_eq (m : ℕ) (hm : 1 ≤ m) :
    ∀ d : ℕ, ∑ i : Fin m, (d + i.val) / m = d := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  intro d; induction d with
  | zero => exact Finset.sum_eq_zero fun i _ ↦ Nat.div_eq_of_lt (by simpa using i.isLt)
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hL : (∑ i : Fin m', (d + 1 + (i.castSucc : Fin (m' + 1)).val) / (m' + 1)) =
        ∑ i : Fin m', (d + (i.succ : Fin (m' + 1)).val) / (m' + 1) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (· / (m' + 1)) (by simp; omega)
    have hlast : (d + 1 + ((Fin.last m' : Fin (m' + 1)).val)) / (m' + 1) = d / (m' + 1) + 1 := by
      change (d + 1 + m') / (m' + 1) = d / (m' + 1) + 1
      rw [show d + 1 + m' = d + (m' + 1) by ring, Nat.add_div_right _ (Nat.succ_pos m')]
    rw [hL, hlast, show ∑ i : Fin m', (d + (i.succ : Fin (m' + 1)).val) / (m' + 1) +
        (d / (m' + 1) + 1) = ((d + ((0 : Fin (m' + 1)).val)) / (m' + 1) +
        ∑ i : Fin m', (d + (i.succ : Fin (m' + 1)).val) / (m' + 1)) + 1 by simp; ring,
      ← Fin.sum_univ_succ (fun i : Fin (m' + 1) ↦ (d + i.val) / (m' + 1)), ih]

private lemma isMinimalVertexCover_complete_erase {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) : (⊤ : SimpleGraph V).IsMinimalVertexCover (Finset.univ.erase u : Set V) := by
  rw [SimpleGraph.isMinimalVertexCover_iff]
  refine ⟨fun x y hxy ↦ ?_, fun D hD hsub z hz ↦ ?_⟩
  · by_cases hxu : x = u
    · subst hxu; exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxy.ne.symm, by simp⟩))
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxu, by simp⟩))
  · rcases hD ((Finset.mem_erase.mp (Finset.mem_coe.mp hz)).1 : (⊤ : SimpleGraph V).Adj z u) with
      hzD | huD
    · exact hzD
    · exfalso; have := hsub huD; rw [Finset.mem_coe, Finset.mem_erase] at this; exact this.1 rfl

/-- **Initial degree of `symbolicPower (weightedEdgeIdeal K D w) s` for weighted oriented complete
graphs**: when `3 ≤ n`, `1 ≤ w x`, and `nonTrivialVertices w` is nonempty and consists of sinks,
$\alpha(I(D)^{(s)}) = s + \lceil s / (n - 2) \rceil$ for all $s \in \mathbb{N}$. -/
theorem initialDegree_symbolicPower_weightedEdgeIdeal_complete {V K : Type*} [Field K] [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 3 ≤ n) {D : Digraph V}
    (hDG : D.IsOrientationOf (⊤ : SimpleGraph V)) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty)
    (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) s) =
      s + ⌈(s : ℚ) / ((n : ℚ) - 2)⌉₊ := by
  classical
  let I := MvPolynomial.weightedEdgeIdeal K D w
  have hsym_mon :=
    isMonomialIdeal_symbolicPower (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w) s
  obtain ⟨x_n, hxn_mem⟩ := hne
  have hxn_unique : ∀ u : V, u ∈ nonTrivialVertices w → u = x_n := fun u hu ↦ by
    by_contra hne_u
    rcases hDG.adj_or_adj_of_adj (hne_u : (⊤ : SimpleGraph V).Adj u x_n) with hdir | hdir
    · exact (hsink u hu).not_adj x_n hdir
    · exact (hsink x_n hxn_mem).not_adj u hdir
  have hwxn_ge : 2 ≤ w x_n := by
    have := hw x_n; have := mem_nonTrivialVertices_iff.mp hxn_mem; omega
  have hwu_one : ∀ u : V, u ≠ x_n → w u = 1 := fun u hu ↦
    not_not.mp (mt (fun h ↦ hxn_unique u (mem_nonTrivialVertices_iff.mpr h)) hu)
  have herase_strong (u : V) :
      IsStrongVertexCover D w ((Finset.univ.erase u : Finset V) : Set V) :=
    (isStrongVertexCover_iff_isMinimalVertexCover_of_sinks hDG hsink).mpr
      (isMinimalVertexCover_complete_erase u)
  let q : ℕ := ⌈(s : ℚ) / ((n : ℚ) - 2)⌉₊; let d : ℕ := s + q
  have hn2_pos_q : (0 : ℚ) < (n : ℚ) - 2 := by
    have h3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hn2_cast_q : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  refine initialDegree_eq_iff hsym_mon ?_ ?_
  · have hs_mul_q : s ≤ (n - 2) * q := by
      exact_mod_cast (by
        rw [hn2_cast_q, mul_comm]; exact (div_le_iff₀ hn2_pos_q).mp (Nat.le_ceil _) :
        (s : ℚ) ≤ ((n - 2 : ℕ) : ℚ) * q)
    have hd_le_mul : d ≤ (n - 1) * q := by
      have : (n - 1) * q = (n - 2) * q + q := by
        rw [show n - 1 = (n - 2) + 1 by omega, add_mul, one_mul]
      omega
    have hcard_er : Fintype.card {u : V // u ≠ x_n} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq x_n, hcard]
    let e : Fin (n - 1) ≃ {u : V // u ≠ x_n} := (Fintype.equivFinOfCardEq hcard_er).symm
    let a : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u ↦
      if h : u = x_n then 0 else (d + (e.symm ⟨u, h⟩).val) / (n - 1)
    have ha_ap (u : V) :
        a u = if h : u = x_n then 0 else (d + (e.symm ⟨u, h⟩).val) / (n - 1) := rfl
    have haxn : a x_n = 0 := by simp [ha_ap]
    have ha_le_q (u : V) : a u ≤ q := by
      rw [ha_ap]; split_ifs with h
      · exact Nat.zero_le q
      · have hi := (e.symm ⟨u, h⟩).isLt
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < n - 1)).mpr
          (by rw [Nat.succ_eq_add_one, add_mul, one_mul, mul_comm q]; omega))
    have ha_deg : a.degree = d := by
      rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ x_n), haxn,
        zero_add]
      have hbij : ∑ u ∈ Finset.univ.erase x_n, a u = ∑ i : Fin (n - 1), (d + i.val) / (n - 1) :=
        Finset.sum_bij (fun u hu ↦ e.symm ⟨u, (Finset.mem_erase.mp hu).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by
            simpa only [Equiv.apply_symm_apply] using congrArg (fun x ↦ (e x).1) h)
          (fun i _ ↦ ⟨(e i).1, Finset.mem_erase.mpr ⟨(e i).2, Finset.mem_univ _⟩, by simp⟩)
          (fun u hu ↦ by rw [ha_ap, dite_eq_right (Finset.mem_erase.mp hu).1])
      rw [hbij]
      exact sum_add_div_eq (n - 1) (by omega) d
    have ha_mem : MvPolynomial.monomial a (1 : K) ∈ symbolicPower I s := by
      rw [monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks hDG.isLoopless hw hsink]
      intro C hC
      have hC_cov :=
        ((isStrongVertexCover_iff_isMinimalVertexCover_of_sinks hDG hsink).mp hC).isVertexCover
      simp_rw [show ∀ u, a u / w u = a u from fun u ↦ by
        by_cases h : u = x_n; · subst h; rw [haxn, Nat.zero_div]
        · rw [hwu_one u h, Nat.div_one]]
      by_cases hC_univ : C = Finset.univ
      · rw [hC_univ, ← Finsupp.degree_eq_sum, ha_deg]; exact Nat.le_add_right s q
      · obtain ⟨u, _, hu_notC⟩ :=
          Finset.exists_mem_notMem_of_card_lt_card ((Finset.card_lt_iff_ne_univ C).mpr hC_univ)
        have herase_sub : Finset.univ.erase u ⊆ C := fun v hv ↦ by
          rcases hC_cov ((Finset.mem_erase.mp hv).1 : (⊤ : SimpleGraph V).Adj v u) with hvC | huC
          · exact Finset.mem_coe.mp hvC
          · exact False.elim (hu_notC (Finset.mem_coe.mp huC))
        have hsum_er : s ≤ ∑ v ∈ Finset.univ.erase u, a v := by
          have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ u)
          rw [← Finsupp.degree_eq_sum, ha_deg] at hadd; have hau := ha_le_q u; omega
        exact hsum_er.trans (Finset.sum_le_sum_of_subset herase_sub)
    exact ⟨a, MvPolynomial.mem_monomialUpperSet_iff.mpr ha_mem, ha_deg⟩
  · intro β hβ
    rw [MvPolynomial.mem_monomialUpperSet_iff,
      monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks hDG.isLoopless hw hsink] at hβ
    let a : V → ℕ := fun u ↦ β u / w u; let S' : ℕ := ∑ v ∈ Finset.univ.erase x_n, a v
    have hsum_er : ∑ u ∈ Finset.univ.erase x_n, (s + a u) ≤
        ∑ _ ∈ Finset.univ.erase x_n, (a x_n + S') :=
      Finset.sum_le_sum fun u (_ : u ∈ Finset.univ.erase x_n) ↦ by
        have hs_le := hβ (Finset.univ.erase u) (herase_strong u)
        have htot_u := Finset.add_sum_erase Finset.univ a (Finset.mem_univ u)
        have htot_xn := Finset.add_sum_erase Finset.univ a (Finset.mem_univ x_n)
        change s ≤ ∑ v ∈ Finset.univ.erase u, a v at hs_le
        change a u + ∑ v ∈ Finset.univ.erase u, a v = ∑ v : V, a v at htot_u
        change a x_n + S' = ∑ v : V, a v at htot_xn
        omega
    have hcard_er : (Finset.univ.erase x_n : Finset V).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x_n), Finset.card_univ, hcard]
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard_er, smul_eq_mul, Finset.sum_const,
      hcard_er, smul_eq_mul] at hsum_er
    have hmul_s : (n - 1) * s ≤ (n - 2) * S' + (n - 1) * a x_n := by
      have : (n - 1) * (a x_n + S') = (n - 1) * a x_n + (n - 2) * S' + S' := by
        rw [mul_add, show n - 1 = (n - 2) + 1 by omega, add_mul, one_mul]; ring
      change (n - 1) * s + S' ≤ _ at hsum_er; omega
    have hβ_deg : S' + 2 * a x_n ≤ β.degree := by
      have hβ_xn : 2 * a x_n ≤ β x_n :=
        calc 2 * a x_n ≤ w x_n * a x_n := Nat.mul_le_mul_right (a x_n) hwxn_ge
          _ = a x_n * w x_n := mul_comm _ _
          _ ≤ β x_n := Nat.div_mul_le_self (β x_n) (w x_n)
      have hβ_er : S' ≤ ∑ v ∈ Finset.univ.erase x_n, β v := Finset.sum_le_sum fun v _ ↦
        (Nat.le_mul_of_pos_right (a v) (hw v)).trans (Nat.div_mul_le_self (β v) (w v))
      rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ x_n)]; omega
    have hmul_deg : (n - 2) * s + s ≤ (n - 2) * β.degree := by
      have h1 : (n - 2) * S' + 2 * (n - 2) * a x_n ≤ (n - 2) * β.degree := by
        calc (n - 2) * S' + 2 * (n - 2) * a x_n = (n - 2) * (S' + 2 * a x_n) := by ring
          _ ≤ (n - 2) * β.degree := Nat.mul_le_mul_left (n - 2) hβ_deg
      have h2 := Nat.mul_le_mul_right (a x_n) (by omega : n - 1 ≤ 2 * (n - 2))
      have h3 : (n - 2) * s + s = (n - 1) * s := by
        rw [show n - 1 = (n - 2) + 1 by omega, add_mul, one_mul]
      omega
    have hs_le_deg : s ≤ β.degree := Nat.le_of_not_lt fun hlt ↦ by
      have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < n - 2); omega
    have hq_le_sub : q ≤ β.degree - s := Nat.ceil_le.mpr (by
      rw [div_le_iff₀ hn2_pos_q, ← hn2_cast_q, mul_comm]; exact_mod_cast (by
        have := show (n - 2) * β.degree = (n - 2) * s + (n - 2) * (β.degree - s) by
          rw [← mul_add, Nat.add_sub_of_le hs_le_deg]
        omega : s ≤ (n - 2) * (β.degree - s)))
    omega

/-- **Waldschmidt constant of a weighted oriented complete graph**:
$\widehat{\alpha}(I(D)) = (n - 1) / (n - 2)$. -/
theorem waldschmidtConstant_weightedEdgeIdeal_complete {V K : Type*} [Field K] [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = n) (hn : 3 ≤ n) {D : Digraph V}
    (hDG : D.IsOrientationOf (⊤ : SimpleGraph V)) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (hne : (nonTrivialVertices w).Nonempty) :
    waldschmidtConstant (MvPolynomial.weightedEdgeIdeal K D w) =
      ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
  refine waldschmidtConstant_eq_of_tendsto ?_
  simp_rw [initialDegree_symbolicPower_weightedEdgeIdeal_complete
    (K := K) hcard hn hDG hw hsink hne]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := hn2_pos.ne'
  have hn2_q : (0 : ℚ) < (n : ℚ) - 2 := by
    have h3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h1 : ((n : ℝ) - 1) / ((n : ℝ) - 2) = 1 + 1 / ((n : ℝ) - 2) := by field_simp [hn2_ne]; ring
  have h_upper : Filter.Tendsto (fun s : ℕ ↦ ((n : ℝ) - 1) / ((n : ℝ) - 2) + 1 / (s : ℝ))
      Filter.atTop (nhds (((n : ℝ) - 1) / ((n : ℝ) - 2))) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Filter.eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_div_of_nonneg_right (by
      exact_mod_cast Nat.le_ceil ((s : ℚ) / ((n : ℚ) - 2)) :
      (s : ℝ) / ((n : ℝ) - 2) ≤ (⌈(s : ℚ) / ((n : ℚ) - 2)⌉₊ : ℝ)) hs_pos.le
    rw [show ((s : ℝ) / ((n : ℝ) - 2)) / (s : ℝ) = 1 / ((n : ℝ) - 2) by
      field_simp [hn2_ne, hs_pos.ne']] at hdiv
    rw [h1, Nat.cast_add, add_div, div_self hs_pos.ne']; linarith
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_div_of_nonneg_right (by exact_mod_cast (Nat.ceil_lt_add_one
      (div_nonneg (Nat.cast_nonneg s) hn2_q.le)).le :
      (⌈(s : ℚ) / ((n : ℚ) - 2)⌉₊ : ℝ) ≤ (s : ℝ) / ((n : ℝ) - 2) + 1) hs_pos.le
    rw [show ((s : ℝ) / ((n : ℝ) - 2) + 1) / (s : ℝ) = 1 / ((n : ℝ) - 2) + 1 / (s : ℝ) by
      field_simp [hn2_ne, hs_pos.ne']] at hdiv
    rw [h1, Nat.cast_add, add_div, div_self hs_pos.ne']; linarith

end CompleteGraph

/-! ### 5. Joint non-vacuity benchmarks for unicyclic and complete graphs over `ℚ` -/

section Witnesses

/-- Benchmark 4-vertex unicyclic digraph (triangle `0-1-2` with pendant sink arc `0 → 3`). -/
def witnessUniDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3)

/-- Definitional unfolding of `witnessUniDigraph`. -/
lemma witnessUniDigraph_def :
    witnessUniDigraph = ⟨fun u v : Fin 4 ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3)⟩ := rfl

/-- Adjacency characterization of `witnessUniDigraph`. -/
@[simp, grind =]
theorem witnessUniDigraph_adj (u v : Fin 4) :
    witnessUniDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) := Iff.rfl

/-- Weight function on `Fin 4` assigning weight `2` to the pendant sink `3`. -/
def witnessUniWeight : Fin 4 → ℕ := ![1, 1, 1, 2]

/-- Definitional unfolding of `witnessUniWeight`. -/
lemma witnessUniWeight_def : witnessUniWeight = ![1, 1, 1, 2] := rfl

/-- Joint non-vacuity benchmark over `ℚ` on a unicyclic 4-vertex oriented graph whose 3-cycle
avoids the unique nontrivial sink vertex `3`. -/
theorem witness_unicyclic_disjoint_initialDegree_and_waldschmidt (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ witnessUniDigraph
        witnessUniWeight) s) = 2 * s - s / 2 ∧
      waldschmidtConstant (MvPolynomial.weightedEdgeIdeal ℚ witnessUniDigraph
        witnessUniWeight) = 3 / 2 := by
  let G := witnessUniDigraph.toSimpleGraphInclusive
  let c : Fin 3 ↪ Fin 4 := ⟨Fin.castLE (by decide), Fin.castLE_injective (by decide)⟩
  have hDG : witnessUniDigraph.IsOrientationOf G := by
    rw [Digraph.isOrientationOf_iff]
    exact ⟨fun u v _ _ ↦ by fin_cases u <;> fin_cases v <;> simp_all, rfl⟩
  have htree : (G.deleteEdges {s(c 0, c 1)}).IsTree := by
    let iso : SimpleGraph.pathGraph 4 ≃g G.deleteEdges {s(c 0, c 1)} :=
      { toFun := ![1, 2, 0, 3], invFun := ![2, 0, 1, 3]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := by
          intro i j; simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj, G,
            Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Set.mem_singleton_iff,
            witnessUniDigraph_adj, c]; fin_cases i <;> fin_cases j <;> decide }
    exact iso.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one 3)
  have hG_uni : IsUnicyclicWithOddCycle G 1 c := ⟨le_rfl, fun i j h ↦ by
    simp only [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      SimpleGraph.cycleGraph_adj', witnessUniDigraph_adj] at h ⊢
    fin_cases i <;> fin_cases j <;> simp_all [c], htree⟩
  have hw : ∀ x : Fin 4, 1 ≤ witnessUniWeight x := fun x ↦ by
    rw [witnessUniWeight_def]; fin_cases x <;> decide
  have hsink : ∀ x ∈ nonTrivialVertices witnessUniWeight, witnessUniDigraph.IsSink x :=
    fun x hx w ↦ by
      rw [mem_nonTrivialVertices_iff, witnessUniWeight_def] at hx
      fin_cases x <;> fin_cases w <;> simp_all
  have hdisj : Disjoint (Set.range c) (nonTrivialVertices witnessUniWeight) := by
    rw [Set.disjoint_left]; rintro x ⟨i, rfl⟩ hx
    rw [mem_nonTrivialVertices_iff, witnessUniWeight_def] at hx; fin_cases i <;> simp_all [c]
  have hwald := waldschmidtConstant_weightedEdgeIdeal_of_unicyclic_disjoint
    (K := ℚ) hDG hG_uni hw hsink hdisj
  norm_num at hwald
  exact ⟨initialDegree_symbolicPower_weightedEdgeIdeal_of_unicyclic_disjoint
    hDG hG_uni hw hsink hdisj s, hwald⟩

/-- Transitive tournament orientation `u < v` on `K₄`. -/
def witnessK4Digraph : Digraph (Fin 4) where Adj u v := u < v

/-- Definitional unfolding of `witnessK4Digraph`. -/
lemma witnessK4Digraph_def : witnessK4Digraph = ⟨fun u v : Fin 4 ↦ u < v⟩ := rfl

/-- Adjacency characterization of `witnessK4Digraph`. -/
@[simp, grind =]
theorem witnessK4Digraph_adj (u v : Fin 4) : witnessK4Digraph.Adj u v ↔ u < v := Iff.rfl

/-- Weight profile on `K₄` with unique nontrivial weight `2` at sink `3`. -/
def witnessK4Weight : Fin 4 → ℕ := ![1, 1, 1, 2]

/-- Definitional unfolding of `witnessK4Weight`. -/
lemma witnessK4Weight_def : witnessK4Weight = ![1, 1, 1, 2] := rfl

/-- Joint non-vacuity benchmark over `ℚ` on an orientation of `K_4` with a unique nontrivial
sink vertex `3`, yielding initial degree `s + ⌈s / 2⌉` and Waldschmidt constant `3 / 2`. -/
theorem witness_complete_initialDegree_and_waldschmidt (s : ℕ) :
    initialDegree (symbolicPower (MvPolynomial.weightedEdgeIdeal ℚ witnessK4Digraph
        witnessK4Weight) s) = s + ⌈(s : ℚ) / 2⌉₊ ∧
      waldschmidtConstant (MvPolynomial.weightedEdgeIdeal ℚ witnessK4Digraph
        witnessK4Weight) = 3 / 2 := by
  have hDG : witnessK4Digraph.IsOrientationOf (⊤ : SimpleGraph (Fin 4)) := by
    rw [Digraph.isOrientationOf_iff]
    refine ⟨fun u v huv hvu ↦ lt_asymm huv hvu, ?_⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.top_adj,
      witnessK4Digraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hw : ∀ x : Fin 4, 1 ≤ witnessK4Weight x := fun x ↦ by
    rw [witnessK4Weight_def]; fin_cases x <;> decide
  have hsink : ∀ x ∈ nonTrivialVertices witnessK4Weight, witnessK4Digraph.IsSink x :=
    fun x hx w ↦ by
      rw [mem_nonTrivialVertices_iff, witnessK4Weight_def] at hx
      fin_cases x <;> fin_cases w <;> simp_all
  have hne : (nonTrivialVertices witnessK4Weight).Nonempty :=
    ⟨3, mem_nonTrivialVertices_iff.mpr (by rw [witnessK4Weight_def]; decide)⟩
  have hinit := initialDegree_symbolicPower_weightedEdgeIdeal_complete (K := ℚ)
    (Fintype.card_fin 4) (by decide : 3 ≤ 4) hDG hw hsink hne s
  have hwald := waldschmidtConstant_weightedEdgeIdeal_complete (K := ℚ)
    (Fintype.card_fin 4) (by decide : 3 ≤ 4) hDG hw hsink hne
  norm_num at hinit hwald; exact ⟨hinit, hwald⟩

end Witnesses

end Papers.arxiv_2006_16748
