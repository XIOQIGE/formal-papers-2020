module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Recursive methods
   for some problems in coding and random permutations", arXiv:2012.10896 (v1),
   https://arxiv.org/abs/2012.10896v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Cycle Moments, Mean, and Variance of Uniform Random Permutations

This module formalizes the probabilistic conditioning theory and recursive moment identities for
the number of cycles in a uniformly chosen random permutation from Section 4 of Ghurumuruhan
Ganesan, *"Recursive methods for some problems in coding and random permutations"*
(`arXiv:2012.10896v1`), proved under standard Lean axioms.

Every element of $\{1, \dots, n\}$ (modeled on `Fin n`) belongs to a unique cycle orbit under a
deterministic permutation $\pi \in \mathrm{Sym}(\mathrm{Fin}\,n)$, including fixed points as
cycles of length $1$. Conditioning on the length $L_1$ of the cycle containing the first element
yields an order-preserving induced permutation on the remaining $n - L_1$ elements that is
conditionally uniform, leading to a double-sum recursion for all positive integer moments
$\mu_{n,s} = \mathbb{E}[N_n^s]$ and closed-form characterizations of the mean $H_n$ and variance
$M_n = H_n - \sum_{i=1}^n i^{-2}$.

## Main declarations

* `Papers.arxiv_2012_10896.permCycleCount` and
  `Papers.arxiv_2012_10896.permCycleCount_eq_cycleType_card_add_fixedPoints`: total cycle-orbit
  count $N_n(\pi)$ on `Fin n` and its decomposition into nontrivial cycles plus fixed points.
* `Papers.arxiv_2012_10896.PermSampleSpace`, `Papers.arxiv_2012_10896.uniformPermMeasure`,
  `Papers.arxiv_2012_10896.IsUniformRandomPerm`, and `Papers.arxiv_2012_10896.cycleMoment`:
  canonical and general probability-space models of uniform random permutations and raw moments
  $\mu_{n,s}$.
* `Papers.arxiv_2012_10896.firstCycleSet`, `Papers.arxiv_2012_10896.firstCycleLen`,
  `Papers.arxiv_2012_10896.inducedRemPerm`, `Papers.arxiv_2012_10896.prob_firstCycleLen_eq`,
  and `Papers.arxiv_2012_10896.cond_inducedRemPerm_eq`: conditioning on the first cycle and
  conditional uniformity of the induced permutation on the remaining elements.
* `Papers.arxiv_2012_10896.cycleMoment_recursion` and
  `Papers.arxiv_2012_10896.integral_permCycleCount_pow_eq_recursion`: double-sum recursion for
  all positive integer moments $\mu_{n,s}$.
* `Papers.arxiv_2012_10896.cycleMean`, `Papers.arxiv_2012_10896.harmonicSum`,
  `Papers.arxiv_2012_10896.cycleVar`, and `Papers.arxiv_2012_10896.cycleVarSeq`: mean,
  harmonic numbers, variance, MeasureTheory variance bridge, recursions, and uniqueness.

## Source correspondence

* Section 4, definitions of $N_n(\Pi)$ and $\mu_{n,s}$:
  `permCycleCount`, `PermSampleSpace`, `uniformPermMeasure`, `IsUniformRandomPerm`, `cycleMoment`.
* Section 4, Theorem: `cycleMoment_recursion`,
  `integral_permCycleCount_pow_eq_recursion`.
* Section 4, Conditioning proof:
  `firstCycleSet`, `firstCycleLen`, `inducedRemPerm`,
  `permCycleCount_eq_one_add_inducedRemPerm`, `prob_firstCycleTuple_and_inducedRemPerm_eq`,
  `prob_firstCycleTuple_eq`, `prob_firstCycleLen_eq`, `cond_inducedRemPerm_eq`,
  `condIntegral_permCycleCount_pow_eq`.
* Section 4, Corollary:
  `cycleMean_recursion`, `harmonicSum_satisfies_mean_recursion`, `cycleMean_eq_harmonicSum`,
  `eq_harmonicSum_iff_mean_recursion`, `variance_permCycleCount_eq_cycleVar`, `cycleVar_recursion`,
  `cycleVarSeq_satisfies_var_recursion`, `cycleVar_eq_cycleVarSeq`,
  `eq_cycleVarSeq_iff_var_recursion`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2012_10896

/-! ### 1. Permutations, Cycle Orbits, and Total Cycle Count -/

/-- Total number of cycle orbits $N_n(\pi)$ of $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$, counting
fixed points as cycles of length $1$. -/
noncomputable def permCycleCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin n))) (Fintype.ofFinite _)

/-- Unfolding lemma for `permCycleCount`. -/
lemma permCycleCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permCycleCount π =
      @Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin n)))
        (Fintype.ofFinite _) := by rfl

private lemma orbitRel_zpowers_iff_sameCycle {α : Type*} (π : Equiv.Perm α) (x y : α) :
    MulAction.orbitRel (Subgroup.zpowers π) α x y ↔ π.SameCycle x y := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨⟨_, k, rfl⟩, hgy⟩ ↦ Equiv.Perm.SameCycle.symm ⟨k, hgy⟩, fun hxy ↦ ?_⟩
  obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.symm hxy
  exact ⟨⟨π ^ k, k, rfl⟩, hk⟩

private lemma permCycleCount_eq_card_sameCycleQuotient {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permCycleCount π =
      @Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid π)) (Fintype.ofFinite _) := by
  rw [permCycleCount_def]
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin n))) :=
    Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid π)) := Fintype.ofFinite _
  exact Fintype.card_congr
    (Quotient.congr (Equiv.refl _) (fun x y ↦ orbitRel_zpowers_iff_sameCycle π x y))

@[simp] lemma permCycleCount_zero (π : Equiv.Perm (Fin 0)) : permCycleCount π = 0 := by
  rw [permCycleCount_def]
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin 0))) := Fintype.ofFinite _
  have _ : IsEmpty (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin 0))) :=
    ⟨fun q ↦ Quotient.inductionOn q Fin.elim0⟩
  exact Fintype.card_eq_zero

/-- A permutation of `Fin n` ($n \ge 1$) has at least one cycle orbit. -/
theorem permCycleCount_pos {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    1 ≤ permCycleCount π := by
  rw [permCycleCount_def]
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin n))) := Fintype.ofFinite _
  have _ : Nonempty (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin n))) :=
    ⟨Quotient.mk'' ⟨0, hn⟩⟩
  exact Fintype.card_pos

/-- The total number of cycle orbits of a permutation of `Fin n` is at most $n$. -/
theorem permCycleCount_le (n : ℕ) (π : Equiv.Perm (Fin n)) : permCycleCount π ≤ n := by
  rw [permCycleCount_def]
  let _ : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers π) (Fin n))) := Fintype.ofFinite _
  exact (Fintype.card_le_of_surjective Quotient.mk'' Quotient.mk''_surjective).trans_eq
    (Fintype.card_fin n)

private lemma sameCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (π : Equiv.Perm α) (x y : α) :
    (Equiv.permCongr e π).SameCycle (e x) (e y) ↔ π.SameCycle x y := by
  have hzpow : ∀ (k : ℤ) (a : α), ((Equiv.permCongr e π) ^ k) (e a) = e ((π ^ k) a) := fun k ↦ by
    induction k with
    | zero => intro a; simp
    | succ m ih =>
      intro a; rw [add_comm (m : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih a,
        Equiv.permCongr_apply, Equiv.symm_apply_apply, zpow_one_add, Equiv.Perm.mul_apply]
    | pred m ih =>
      intro a
      have hinv : (Equiv.permCongr e π)⁻¹ (e a) = e (π⁻¹ a) :=
        (Equiv.permCongr e π).injective (by simp)
      rw [show (-(m : ℤ) - 1) = -(m : ℤ) + (-1 : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply,
        zpow_neg_one, hinv, ih (π⁻¹ a), zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective ((hzpow k x).symm.trans hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, (hzpow k x).trans (congrArg e hk)⟩⟩

/-- Conjugating a permutation along `Fin m ≃ Fin n` preserves its total number of cycle orbits. -/
theorem permCycleCount_equiv_conj {m n : ℕ} (e : Fin m ≃ Fin n) (π : Equiv.Perm (Fin m)) :
    permCycleCount (Equiv.permCongr e π) = permCycleCount π := by
  rw [permCycleCount_eq_card_sameCycleQuotient, permCycleCount_eq_card_sameCycleQuotient]
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (Equiv.permCongr e π))) :=
    Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid π)) := Fintype.ofFinite _
  refine Fintype.card_congr (Quotient.congr e.symm fun x y ↦ ?_)
  change (Equiv.permCongr e π).SameCycle x y ↔ π.SameCycle (e.symm x) (e.symm y)
  simpa using sameCycle_permCongr_iff e π (e.symm x) (e.symm y)

/-- Inner conjugation of a permutation of `Fin n` preserves its total number of cycle orbits. -/
@[simp] theorem permCycleCount_conj {n : ℕ} (τ π : Equiv.Perm (Fin n)) :
    permCycleCount (τ * π * τ⁻¹) = permCycleCount π := by
  rw [show τ * π * τ⁻¹ = Equiv.permCongr τ π by ext x; simp [Equiv.Perm.mul_apply],
    permCycleCount_equiv_conj]

/-- Decomposition of `permCycleCount` into nontrivial cycles (`π.cycleType.card`) plus fixed
points. -/
theorem permCycleCount_eq_cycleType_card_add_fixedPoints {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permCycleCount π =
      π.cycleType.card + (Finset.univ.filter (fun x : Fin n ↦ π x = x)).card := by
  classical
  rw [permCycleCount_eq_card_sameCycleQuotient]
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid π)) := Fintype.ofFinite _
  let toSum : Fin n → π.cycleFactorsFinset ⊕ {x : Fin n // π x = x} := fun x ↦
    if hx : π x = x then Sum.inr ⟨x, hx⟩
    else Sum.inl ⟨π.cycleOf x,
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx)⟩
  have hresp : ∀ a b : Fin n, @Setoid.r _ (Equiv.Perm.SameCycle.setoid π) a b →
      toSum a = toSum b := by
    intro a b hab
    by_cases ha : π a = a
    · obtain rfl := Equiv.Perm.SameCycle.eq_of_left hab ha; rfl
    · have hb : π b ≠ b := fun hb ↦ ha ((Equiv.Perm.SameCycle.apply_eq_self_iff hab).mpr hb)
      simp only [toSum, ha, hb, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq]
      exact Equiv.Perm.SameCycle.cycleOf_eq hab
  let φ := Quotient.lift toSum hresp
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ Quotient.sound ?_)
      change π.SameCycle a b
      by_cases ha : π a = a <;> by_cases hb : π b = b
      · simp only [φ, Quotient.lift_mk, toSum, ha, hb, ↓reduceDIte, Sum.inr.injEq,
          Subtype.mk.injEq] at hab
        subst hab; exact Equiv.Perm.SameCycle.refl π a
      · simp [φ, toSum, ha, hb] at hab
      · simp [φ, toSum, ha, hb] at hab
      · simp only [φ, Quotient.lift_mk, toSum, ha, hb, ↓reduceDIte, Sum.inl.injEq,
          Subtype.mk.injEq] at hab
        exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
          (Equiv.Perm.mem_support.mpr ha) (Equiv.Perm.mem_support.mpr hb)).mpr hab
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · obtain ⟨⟨x, hx_c, -⟩, hc_eq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
        have hx_π : π x ≠ x := hc_eq x (Equiv.Perm.mem_support.mpr hx_c) ▸ hx_c
        refine ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) x, ?_⟩
        simp only [φ, Quotient.lift_mk, toSum, hx_π, ↓reduceDIte, Sum.inl.injEq]
        refine Subtype.ext (by_contra fun hne ↦ ?_)
        have hmem := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
          (Equiv.Perm.mem_support.mpr hx_π)
        rcases π.cycleFactorsFinset_pairwise_disjoint hmem hc hne x with h1 | h2
        · rw [Equiv.Perm.cycleOf_apply_self] at h1; exact hx_π h1
        · exact hx_c h2
      · exact ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) x, by simp [φ, toSum, hx]⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_sum, Fintype.card_coe, Equiv.Perm.cycleType_def,
    Multiset.card_map, Finset.card_def, Fintype.card_subtype]

/-- The identity permutation of `Fin n` has $n$ cycles (each element is a fixed-point $1$-cycle). -/
@[simp]
theorem permCycleCount_one (n : ℕ) : permCycleCount (1 : Equiv.Perm (Fin n)) = n := by
  rw [permCycleCount_eq_cycleType_card_add_fixedPoints]; simp

/-! ### 2. Probability Space Model and Cycle Moments -/

/-- Canonical finite discrete sample space of deterministic permutations of `Fin n`. -/
@[ext]
structure PermSampleSpace (n : ℕ) where
  /-- Underlying deterministic permutation of `Fin n`. -/
  perm : Equiv.Perm (Fin n)

/-- Canonical bijection between `PermSampleSpace n` and `Equiv.Perm (Fin n)`. -/
def permSampleSpaceEquiv (n : ℕ) : PermSampleSpace n ≃ Equiv.Perm (Fin n) :=
  ⟨PermSampleSpace.perm, PermSampleSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instDecidableEqPermSampleSpace (n : ℕ) : DecidableEq (PermSampleSpace n) :=
  Equiv.decidableEq (permSampleSpaceEquiv n)

instance instFintypePermSampleSpace (n : ℕ) : Fintype (PermSampleSpace n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (permSampleSpaceEquiv n).symm

instance instNonemptyPermSampleSpace (n : ℕ) : Nonempty (PermSampleSpace n) := ⟨⟨1⟩⟩
instance instMeasurableSpacePermSampleSpace (n : ℕ) : MeasurableSpace (PermSampleSpace n) := ⊤

instance instDiscreteMeasurableSpacePermSampleSpace (n : ℕ) :
    DiscreteMeasurableSpace (PermSampleSpace n) := ⟨fun _ ↦ trivial⟩

instance instMeasurableSingletonClassPermSampleSpace (n : ℕ) :
    MeasurableSingletonClass (PermSampleSpace n) := ⟨fun _ ↦ trivial⟩

@[simp] lemma card_permSampleSpace (n : ℕ) : Fintype.card (PermSampleSpace n) = n.factorial := by
  rw [Fintype.card_congr (permSampleSpaceEquiv n), Fintype.card_perm, Fintype.card_fin]

/-- Canonical uniform probability measure on `PermSampleSpace n`, assigning weight $1 / n!$ to
each permutation of `Fin n`. -/
noncomputable def uniformPermMeasure (n : ℕ) : Measure (PermSampleSpace n) :=
  ProbabilityTheory.uniformOn Set.univ

instance instIsProbabilityMeasureUniformPermMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure n) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- Predicate asserting that $X : \Omega \to \mathrm{Perm}(\mathrm{Fin}\,n)$ on $(\Omega, \mu)$ is
a uniformly distributed random permutation, assigning probability $1 / n!$ to each $\pi$. -/
def IsUniformRandomPerm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (X : Ω → Equiv.Perm (Fin n)) : Prop :=
  (∀ π : Equiv.Perm (Fin n), MeasurableSet {ω | X ω = π}) ∧
    ∀ π : Equiv.Perm (Fin n), μ {ω | X ω = π} = 1 / (n.factorial : ℝ≥0∞)

lemma isUniformRandomPerm_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (X : Ω → Equiv.Perm (Fin n)) :
    IsUniformRandomPerm μ n X =
      ((∀ π : Equiv.Perm (Fin n), MeasurableSet {ω | X ω = π}) ∧
        ∀ π : Equiv.Perm (Fin n), μ {ω | X ω = π} = 1 / (n.factorial : ℝ≥0∞)) := by rfl

@[simp, grind =]
lemma isUniformRandomPerm_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Ω → Equiv.Perm (Fin n)} :
    IsUniformRandomPerm μ n X ↔
      (∀ π : Equiv.Perm (Fin n), MeasurableSet {ω | X ω = π}) ∧
        ∀ π : Equiv.Perm (Fin n), μ {ω | X ω = π} = 1 / (n.factorial : ℝ≥0∞) := by rfl

/-- `PermSampleSpace.perm` on `(PermSampleSpace n, uniformPermMeasure n)` is a uniform random
permutation of `Fin n`. -/
theorem isUniformRandomPerm_canonical (n : ℕ) :
    IsUniformRandomPerm (uniformPermMeasure n) n PermSampleSpace.perm := by
  refine ⟨fun _ ↦ MeasurableSet.of_discrete, fun π ↦ ?_⟩
  have hset : {ω : PermSampleSpace n | ω.perm = π} = ({⟨π⟩} : Set (PermSampleSpace n)) := by
    ext ⟨τ⟩; simp
  rw [uniformPermMeasure, hset, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
    card_permSampleSpace]

section GeneralUniformPerm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X : Ω → Equiv.Perm (Fin n)}

/-- Under `IsUniformRandomPerm`, the preimage of any finite set $S$ of permutations is measurable.
-/
theorem IsUniformRandomPerm.measurableSet_mem_finset (hX : IsUniformRandomPerm μ n X)
    (S : Finset (Equiv.Perm (Fin n))) : MeasurableSet {ω | X ω ∈ S} := by
  have heq : {ω | X ω ∈ S} = ⋃ π ∈ S, {ω | X ω = π} := by ext ω; simp
  exact heq ▸ S.measurableSet_biUnion (fun π _ ↦ hX.1 π)

/-- Under `IsUniformRandomPerm`, the probability that $X \in S$ equals $|S| / n!$. -/
theorem IsUniformRandomPerm.meas_mem_finset (hX : IsUniformRandomPerm μ n X)
    (S : Finset (Equiv.Perm (Fin n))) :
    μ {ω | X ω ∈ S} = (S.card : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
  have heq : {ω | X ω ∈ S} = ⋃ π ∈ S, {ω | X ω = π} := by ext ω; simp
  have hdisj : Set.PairwiseDisjoint (S : Set (Equiv.Perm (Fin n))) (fun π ↦ {ω | X ω = π}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))
  rw [heq, measure_biUnion_finset hdisj (fun π _ ↦ hX.1 π)]; simp [hX.2, div_eq_mul_inv]

/-- Any measure supporting a uniform random permutation of `Fin n` is a probability measure. -/
theorem IsUniformRandomPerm.isProbabilityMeasure (hX : IsUniformRandomPerm μ n X) :
    IsProbabilityMeasure μ := by
  constructor
  have huniv : (Set.univ : Set Ω) = {ω | X ω ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))} := by
    ext ω; simp
  rw [huniv, hX.meas_mem_finset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (ENNReal.natCast_ne_top _)

/-- Any composition $f \circ X$ with a uniform random permutation $X$ is measurable. -/
theorem IsUniformRandomPerm.measurable_comp {β : Type*} [MeasurableSpace β]
    (hX : IsUniformRandomPerm μ n X) (f : Equiv.Perm (Fin n) → β) :
    Measurable (fun ω ↦ f (X ω)) := by
  classical
  intro B _
  have heq : (fun ω ↦ f (X ω)) ⁻¹' B =
      {ω | X ω ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ f π ∈ B)} := by ext ω; simp
  exact heq ▸ hX.measurableSet_mem_finset _

/-- Any real observable $f \circ X$ of a uniform random permutation lies in $L^p(\mu)$. -/
theorem IsUniformRandomPerm.memLp_comp (hX : IsUniformRandomPerm μ n X)
    (f : Equiv.Perm (Fin n) → ℝ) (p : ℝ≥0∞) : MemLp (fun ω ↦ f (X ω)) p μ := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  exact MemLp.of_bound (hX.measurable_comp f).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin n) ↦ ‖f π‖))
    (Filter.Eventually.of_forall fun ω ↦
      Finset.le_sup' (fun π : Equiv.Perm (Fin n) ↦ ‖f π‖) (Finset.mem_univ (X ω)))

/-- Any real observable $f \circ X$ of a uniform random permutation is Bochner integrable. -/
theorem IsUniformRandomPerm.integrable_comp (hX : IsUniformRandomPerm μ n X)
    (f : Equiv.Perm (Fin n) → ℝ) : Integrable (fun ω ↦ f (X ω)) μ :=
  memLp_one_iff_integrable.mp (hX.memLp_comp f 1)

/-- The expectation of $f(X)$ under `IsUniformRandomPerm μ n X` equals
$\frac{1}{n!}\sum_\pi f(\pi)$. -/
theorem IsUniformRandomPerm.integral_comp_eq_sum (hX : IsUniformRandomPerm μ n X)
    (f : Equiv.Perm (Fin n) → ℝ) :
    ∫ ω, f (X ω) ∂μ = (1 / (n.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin n), f π := by
  classical
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hpt : (fun ω ↦ f (X ω)) =
      fun ω ↦ ∑ π : Equiv.Perm (Fin n), ({ω' | X ω' = π} : Set Ω).indicator (fun _ ↦ f π) ω := by
    ext ω; rw [Finset.sum_eq_single (X ω)]
    · simp
    · exact fun _ _ hne ↦ Set.indicator_of_notMem hne.symm _
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [hpt, integral_finsetSum Finset.univ
    (fun π _ ↦ (integrable_const (f π)).indicator (hX.1 π)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [integral_indicator_const (f π) (hX.1 π), Measure.real, hX.2 π, smul_eq_mul]
  simp [ENNReal.toReal_inv]

/-- The expectation of $f(X)$ agrees with the canonical integral over `uniformPermMeasure n`. -/
theorem IsUniformRandomPerm.integral_comp_eq_canonical (hX : IsUniformRandomPerm μ n X)
    (f : Equiv.Perm (Fin n) → ℝ) :
    ∫ ω, f (X ω) ∂μ = ∫ ω, f ω.perm ∂(uniformPermMeasure n) := by
  rw [hX.integral_comp_eq_sum, (isUniformRandomPerm_canonical n).integral_comp_eq_sum]

end GeneralUniformPerm

/-- The $s$-th cycle-count moment $\mu_{n,s}$, equal to $0$ at $n = 0$ and $\mathbb{E}[N_n^s]$ for
$n \ge 1$. -/
noncomputable def cycleMoment (n s : ℕ) : ℝ :=
  if n = 0 then 0 else ∫ ω, (permCycleCount ω.perm : ℝ) ^ s ∂(uniformPermMeasure n)

lemma cycleMoment_def (n s : ℕ) :
    cycleMoment n s =
      if n = 0 then 0 else ∫ ω, (permCycleCount ω.perm : ℝ) ^ s ∂(uniformPermMeasure n) := by rfl

@[simp] theorem cycleMoment_zero (s : ℕ) : cycleMoment 0 s = 0 := by simp [cycleMoment]

/-- For $n \ge 1$ and any uniform random permutation $X$, $\mathbb{E}[N_n(X)^s] = \mu_{n,s}$. -/
theorem cycleMoment_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (hn : 1 ≤ n) {X : Ω → Equiv.Perm (Fin n)} (hX : IsUniformRandomPerm μ n X) (s : ℕ) :
    ∫ ω, (permCycleCount (X ω) : ℝ) ^ s ∂μ = cycleMoment n s := by
  have hn0 : n ≠ 0 := by omega
  rw [cycleMoment_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
  exact hX.integral_comp_eq_canonical (fun π ↦ (permCycleCount π : ℝ) ^ s)

/-- Finite-sum formula $\mu_{n,s} = \frac{1}{n!} \sum_{\pi} N_n(\pi)^s$ for $n \ge 1$. -/
theorem cycleMoment_eq_sum {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    cycleMoment n s =
      (1 / (n.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin n), (permCycleCount π : ℝ) ^ s := by
  rw [← cycleMoment_eq_integral hn (isUniformRandomPerm_canonical n) s]
  exact (isUniformRandomPerm_canonical n).integral_comp_eq_sum (fun π ↦ (permCycleCount π : ℝ) ^ s)

/-! ### 3. Conditioning on the First Cycle Length and Induced Permutation -/

/-- The cycle orbit $\mathcal{S}_1(\pi) \subseteq \mathrm{Fin}\,n$ containing `⟨0, hn⟩`. -/
noncomputable def firstCycleSet {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Set.toFinite (MulAction.orbit (Subgroup.zpowers π) (⟨0, hn⟩ : Fin n))).toFinset

lemma firstCycleSet_def {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    firstCycleSet hn π =
      (Set.toFinite (MulAction.orbit (Subgroup.zpowers π) (⟨0, hn⟩ : Fin n))).toFinset := by rfl

@[simp, grind =]
lemma mem_firstCycleSet_iff {n : ℕ} {hn : 1 ≤ n} {π : Equiv.Perm (Fin n)} {x : Fin n} :
    x ∈ firstCycleSet hn π ↔ π.SameCycle ⟨0, hn⟩ x := by
  rw [firstCycleSet_def, Set.Finite.mem_toFinset, ← MulAction.orbitRel_apply,
    orbitRel_zpowers_iff_sameCycle, Equiv.Perm.sameCycle_comm]

lemma zero_mem_firstCycleSet {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (⟨0, hn⟩ : Fin n) ∈ firstCycleSet hn π := by rw [mem_firstCycleSet_iff]

lemma apply_mem_compl_firstCycleSet_iff {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (x : Fin n) : π x ∈ (firstCycleSet hn π)ᶜ ↔ x ∈ (firstCycleSet hn π)ᶜ := by
  rw [Finset.mem_compl, Finset.mem_compl, mem_firstCycleSet_iff, mem_firstCycleSet_iff,
    Equiv.Perm.sameCycle_apply_right]

/-- Length $L_1(\pi) = |\mathcal{S}_1(\pi)|$ of the cycle orbit containing `⟨0, hn⟩`. -/
noncomputable def firstCycleLen {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (firstCycleSet hn π).card

lemma firstCycleLen_def {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    firstCycleLen hn π = (firstCycleSet hn π).card := by rfl

/-- The cycle containing `⟨0, hn⟩` has length at least $1$. -/
theorem one_le_firstCycleLen {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    1 ≤ firstCycleLen hn π :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, zero_mem_firstCycleSet hn π⟩

/-- The cycle containing `⟨0, hn⟩` has length at most $n$. -/
theorem firstCycleLen_le {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    firstCycleLen hn π ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

lemma card_compl_firstCycleSet {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (firstCycleSet hn π)ᶜ.card = n - firstCycleLen hn π := by
  rw [Finset.card_compl, Fintype.card_fin, firstCycleLen_def]

/-- Order-preserving induced permutation $\sigma$ on `Fin (n - firstCycleLen hn π)` obtained by
conjugating the restriction of $\pi$ to `(firstCycleSet hn π)ᶜ` along `orderIsoOfFin`. -/
noncomputable def inducedRemPerm {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n - firstCycleLen hn π)) :=
  Equiv.permCongr
    (((firstCycleSet hn π)ᶜ.orderIsoOfFin (card_compl_firstCycleSet hn π)).toEquiv.symm)
    (π.subtypePerm (apply_mem_compl_firstCycleSet_iff hn π))

/-- Defining order-embedding relation $j_{\sigma(l)} = \pi(j_l)$ for `inducedRemPerm`. -/
theorem orderEmbOfFin_inducedRemPerm_apply {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (l : Fin (n - firstCycleLen hn π)) :
    (firstCycleSet hn π)ᶜ.orderEmbOfFin (card_compl_firstCycleSet hn π)
        (inducedRemPerm hn π l) =
      π ((firstCycleSet hn π)ᶜ.orderEmbOfFin (card_compl_firstCycleSet hn π) l) := by
  let e := ((firstCycleSet hn π)ᶜ.orderIsoOfFin (card_compl_firstCycleSet hn π)).toEquiv
  have hcoe : ∀ m, (firstCycleSet hn π)ᶜ.orderEmbOfFin (card_compl_firstCycleSet hn π) m =
      (e m : Fin n) := fun _ ↦ rfl
  rw [hcoe, hcoe, inducedRemPerm, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

/-- Removing the cycle containing `⟨0, hn⟩` decreases the total number of cycles by $1$:
$N_n(\pi) = 1 + N_{n - L_1(\pi)}(\sigma)$. -/
theorem permCycleCount_eq_one_add_inducedRemPerm {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    permCycleCount π = 1 + permCycleCount (inducedRemPerm hn π) := by
  classical
  let π_rem : Equiv.Perm ↥((firstCycleSet hn π)ᶜ) :=
    π.subtypePerm (apply_mem_compl_firstCycleSet_iff hn π)
  let e := ((firstCycleSet hn π)ᶜ.orderIsoOfFin (card_compl_firstCycleSet hn π)).toEquiv
  have hrem_card : permCycleCount (inducedRemPerm hn π) =
      @Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid π_rem)) (Fintype.ofFinite _) := by
    rw [permCycleCount_eq_card_sameCycleQuotient]
    let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (inducedRemPerm hn π))) :=
      Fintype.ofFinite _
    let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid π_rem)) := Fintype.ofFinite _
    refine Fintype.card_congr (Quotient.congr e (fun a b ↦ ?_))
    change (inducedRemPerm hn π).SameCycle a b ↔ π_rem.SameCycle (e a) (e b)
    simpa [inducedRemPerm] using sameCycle_permCongr_iff e.symm π_rem (e a) (e b)
  rw [permCycleCount_eq_card_sameCycleQuotient, hrem_card]
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid π)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid π_rem)) := Fintype.ofFinite _
  let toSum : Fin n → Unit ⊕ Quotient (Equiv.Perm.SameCycle.setoid π_rem) := fun x ↦
    if hx : x ∈ firstCycleSet hn π then Sum.inl ()
    else Sum.inr (Quotient.mk (Equiv.Perm.SameCycle.setoid π_rem) ⟨x, Finset.mem_compl.mpr hx⟩)
  have hresp : ∀ a b : Fin n, @Setoid.r _ (Equiv.Perm.SameCycle.setoid π) a b →
      toSum a = toSum b := by
    intro a b hab
    have hmem : a ∈ firstCycleSet hn π ↔ b ∈ firstCycleSet hn π := by
      rw [mem_firstCycleSet_iff, mem_firstCycleSet_iff]
      exact ⟨fun ha ↦ ha.trans hab, fun hb ↦ hb.trans hab.symm⟩
    by_cases ha : a ∈ firstCycleSet hn π
    · simp only [toSum, ha, hmem.mp ha, ↓reduceDIte]
    · have hb : b ∉ firstCycleSet hn π := fun hb ↦ ha (hmem.mpr hb)
      simp only [toSum, ha, hb, ↓reduceDIte, Sum.inr.injEq]
      apply Quotient.sound
      change π_rem.SameCycle ⟨a, Finset.mem_compl.mpr ha⟩ ⟨b, Finset.mem_compl.mpr hb⟩
      rwa [Equiv.Perm.sameCycle_subtypePerm]
  let ψ := Quotient.lift toSum hresp
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab ↦ Quotient.sound ?_)
      change π.SameCycle a b
      by_cases ha : a ∈ firstCycleSet hn π <;> by_cases hb : b ∈ firstCycleSet hn π
      · rw [mem_firstCycleSet_iff] at ha hb; exact ha.symm.trans hb
      · simp [ψ, toSum, ha, hb] at hab
      · simp [ψ, toSum, ha, hb] at hab
      · simp only [ψ, Quotient.lift_mk, toSum, ha, hb, ↓reduceDIte, Sum.inr.injEq] at hab
        have hsc : π_rem.SameCycle ⟨a, Finset.mem_compl.mpr ha⟩ ⟨b, Finset.mem_compl.mpr hb⟩ :=
          Quotient.exact hab
        rwa [Equiv.Perm.sameCycle_subtypePerm] at hsc
    · rintro (⟨⟩ | q)
      · exact ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) ⟨0, hn⟩,
          by simp only [ψ, Quotient.lift_mk, toSum, zero_mem_firstCycleSet, ↓reduceDIte]⟩
      · refine Quotient.inductionOn q (fun ⟨x, hx⟩ ↦ ?_)
        exact ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid π) x,
          by simp only [ψ, Quotient.lift_mk, toSum, Finset.mem_compl.mp hx, ↓reduceDIte]⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_sum, Fintype.card_unit]

/-- When $L_1(\pi) = n$, $\pi$ consists of a single cycle ($N_n(\pi) = 1$). -/
theorem permCycleCount_eq_one_of_firstCycleLen_eq {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (hL : firstCycleLen hn π = n) : permCycleCount π = 1 := by
  rw [permCycleCount_eq_one_add_inducedRemPerm hn π]
  have hzero := permCycleCount_zero
    (Equiv.permCongr (finCongr (by omega : n - firstCycleLen hn π = 0)) (inducedRemPerm hn π))
  rw [permCycleCount_equiv_conj] at hzero
  omega

/-- Ordered $(k - 1)$-tuples of distinct elements in `Fin n \ {⟨0, hn⟩}`, representing cycles
$(1, i_1, \dots, i_{k-1})$ of length $k$. -/
abbrev FirstCycleTuple (n k : ℕ) (hn : 1 ≤ n) : Type :=
  Fin (k - 1) ↪ ↥({(⟨0, hn⟩ : Fin n)}ᶜ : Finset (Fin n))

/-- Event predicate asserting that the first cycle of $\pi$ has length $k$ and visits `t` in order.
-/
def HasFirstCycleTuple {n k : ℕ} (hn : 1 ≤ n) (t : FirstCycleTuple n k hn)
    (π : Equiv.Perm (Fin n)) : Prop :=
  firstCycleLen hn π = k ∧ ∀ m : Fin (k - 1), (π ^ (m.val + 1)) ⟨0, hn⟩ = (t m).val

private lemma firstCycleLen_le_of_pow_eq_zero {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    {d : ℕ} (hd : 1 ≤ d) (hfix : (π ^ d) ⟨0, hn⟩ = ⟨0, hn⟩) : firstCycleLen hn π ≤ d := by
  have hzpow : ∀ q : ℤ, ((π ^ d) ^ q) ⟨0, hn⟩ = ⟨0, hn⟩ :=
    fun q ↦ (Function.IsFixedPt.perm_zpow hfix q).eq
  have hsub : firstCycleSet hn π ⊆
      Finset.image (fun j : Fin d ↦ (π ^ j.val) ⟨0, hn⟩) Finset.univ := by
    intro x hx
    obtain ⟨r, rfl⟩ := mem_firstCycleSet_iff.mp hx
    let rem : ℤ := r % (d : ℤ)
    let quot : ℤ := r / (d : ℤ)
    have hr : r = rem + (d : ℤ) * quot := (Int.emod_add_mul_ediv r (d : ℤ)).symm
    have hrem_nat : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg (Int.emod_nonneg r (by omega))
    have hrem_lt : rem < (d : ℤ) := Int.emod_lt_of_pos r (by omega)
    rw [hr, zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast, hzpow quot, ← hrem_nat,
      zpow_natCast]
    exact Finset.mem_image.mpr ⟨⟨rem.toNat, by omega⟩, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private lemma pow_eq_pow_zero_inj_of_lt_firstCycleLen {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) {a b : ℕ} (ha : a < firstCycleLen hn π)
    (hb : b < firstCycleLen hn π) (hab : (π ^ a) ⟨0, hn⟩ = (π ^ b) ⟨0, hn⟩) : a = b := by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hb ha hab.symm (Ne.symm hne) (by omega)
  have hdiff : (π ^ (b - a)) ⟨0, hn⟩ = ⟨0, hn⟩ :=
    (π ^ a).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hab])
  have := firstCycleLen_le_of_pow_eq_zero hn π (by omega : 1 ≤ b - a) hdiff
  omega

private lemma firstCycleSet_eq_image_fin {n k : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (hk : firstCycleLen hn π = k) :
    firstCycleSet hn π = Finset.image (fun j : Fin k ↦ (π ^ j.val) ⟨0, hn⟩) Finset.univ := by
  have hinj : Function.Injective (fun j : Fin k ↦ (π ^ j.val) ⟨0, hn⟩) := fun _ _ hj ↦
    Fin.ext (pow_eq_pow_zero_inj_of_lt_firstCycleLen hn π (by omega) (by omega) hj)
  have hsub : Finset.image (fun j : Fin k ↦ (π ^ j.val) ⟨0, hn⟩) Finset.univ ⊆
      firstCycleSet hn π := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact mem_firstCycleSet_iff.mpr ⟨(j.val : ℤ), by simp⟩
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, ← hk]
  exact le_rfl

private lemma pow_firstCycleLen_eq_zero {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (π ^ firstCycleLen hn π) ⟨0, hn⟩ = ⟨0, hn⟩ := by
  set k := firstCycleLen hn π
  have hmem : (π ^ k) ⟨0, hn⟩ ∈ firstCycleSet hn π :=
    mem_firstCycleSet_iff.mpr ⟨(k : ℤ), by simp⟩
  rw [firstCycleSet_eq_image_fin hn π rfl] at hmem
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  by_cases hj0 : j.val = 0
  · simpa [hj0] using hj.symm
  · have hdiff : (π ^ (k - j.val)) ⟨0, hn⟩ = ⟨0, hn⟩ := (π ^ j.val).injective
      (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le j.isLt.le, hj.symm])
    have := firstCycleLen_le_of_pow_eq_zero hn π (by omega : 1 ≤ k - j.val) hdiff
    omega

private noncomputable def extractFirstCycleTuple {n k : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : firstCycleLen hn π = k) : FirstCycleTuple n k hn where
  toFun m := ⟨(π ^ (m.val + 1)) ⟨0, hn⟩, by
    rw [Finset.mem_compl, Finset.mem_singleton]; intro heq
    have := firstCycleLen_le_of_pow_eq_zero hn π (by omega : 1 ≤ m.val + 1) heq; omega⟩
  inj' m₁ m₂ hm := by
    have := pow_eq_pow_zero_inj_of_lt_firstCycleLen hn π (by omega) (by omega)
      (congrArg Subtype.val hm)
    ext; omega

private def cycShift (k : ℕ) (hk : 1 ≤ k) : Equiv.Perm (Fin k) where
  toFun j := if h : j.val + 1 < k then ⟨j.val + 1, h⟩ else ⟨0, hk⟩
  invFun j := if _ : j.val = 0 then ⟨k - 1, by omega⟩ else ⟨j.val - 1, by omega⟩
  left_inv := by
    rintro ⟨jv, hjv⟩; ext; by_cases h : jv + 1 < k
    · simp [h]
    · simp [h]; omega
  right_inv := by
    rintro ⟨jv, hjv⟩; ext; by_cases h : jv = 0
    · simp [h, show ¬ (k - 1 + 1 < k) by omega]
    · simp [h, show jv - 1 + 1 < k by omega]; omega

private lemma cycShift_pow_zero_eq {k : ℕ} (hk : 1 ≤ k) {r : ℕ} (hr : r < k) :
    ((cycShift k hk) ^ r) ⟨0, hk⟩ = ⟨r, hr⟩ := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]; simp [cycShift, hr]

private lemma cycShift_pow_self_zero {k : ℕ} (hk : 1 ≤ k) :
    ((cycShift k hk) ^ k) ⟨0, hk⟩ = ⟨0, hk⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ', Equiv.Perm.mul_apply, cycShift_pow_zero_eq hk (by omega : m < m + 1)]
  simp [cycShift]

private def tupleExtEmb {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (t : FirstCycleTuple n k hn) :
    Fin k ↪ Fin n where
  toFun j := if _ : j.val = 0 then ⟨0, hn⟩ else (t ⟨j.val - 1, by omega⟩).val
  inj' j₁ j₂ h := by
    dsimp at h; split_ifs at h with h₁ h₂ h₂
    · ext; omega
    · exact absurd h.symm (Finset.mem_singleton.not.mp
        (Finset.mem_compl.mp (t ⟨j₂.val - 1, by omega⟩).prop))
    · exact absurd h (Finset.mem_singleton.not.mp
        (Finset.mem_compl.mp (t ⟨j₁.val - 1, by omega⟩).prop))
    · have hval := congrArg Fin.val (t.injective (Subtype.ext h)); ext; dsimp at hval; omega

private lemma tupleExtEmb_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (t : FirstCycleTuple n k hn) :
    tupleExtEmb hn hk t ⟨0, hk⟩ = ⟨0, hn⟩ := rfl

private lemma tupleExtEmb_succ {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (t : FirstCycleTuple n k hn)
    (m : Fin (k - 1)) : tupleExtEmb hn hk t ⟨m.val + 1, by omega⟩ = (t m).val := by
  change (if _ : m.val + 1 = 0 then (⟨0, hn⟩ : Fin n) else (t ⟨m.val + 1 - 1, _⟩).val) = (t m).val
  simp

private def finsetSumComplEquiv {α : Type*} [DecidableEq α] [Fintype α] (S : Finset α) :
    ↥S ⊕ ↥(Sᶜ) ≃ α where
  toFun | Sum.inl x => x.val | Sum.inr x => x.val
  invFun a := if ha : a ∈ S then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, Finset.mem_compl.mpr ha⟩
  left_inv | Sum.inl ⟨_, ha⟩ => by simp [ha] | Sum.inr ⟨_, ha⟩ => by simp [Finset.mem_compl.mp ha]
  right_inv a := by by_cases ha : a ∈ S <;> simp [ha]

private noncomputable def decompDomEquiv {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  let c := tupleExtEmb hn hk t
  let S : Finset (Fin n) := Finset.map c Finset.univ
  have hSc : Sᶜ.card = n - k := by simp [S, Finset.card_compl]
  have hc_bij : Function.Bijective (fun j : Fin k ↦
      (⟨c j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ : ↥S)) :=
    ⟨fun _ _ hj ↦ c.injective (congrArg Subtype.val hj),
      fun ⟨_, hx⟩ ↦ let ⟨j, _, hj⟩ := Finset.mem_map.mp hx; ⟨j, Subtype.ext hj⟩⟩
  (Equiv.sumCongr (Equiv.ofBijective _ hc_bij) ((Sᶜ.orderIsoOfFin hSc).toEquiv)).trans
    (finsetSumComplEquiv S)

private noncomputable def buildPermFromDecomp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) : Equiv.Perm (Fin n) :=
  Equiv.permCongr (decompDomEquiv hn hk t) (Equiv.Perm.sumCongr (cycShift k hk) σ₀)

private lemma buildPermFromDecomp_apply_inl {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) (j : Fin k) :
    buildPermFromDecomp hn hk t σ₀ (tupleExtEmb hn hk t j) =
      tupleExtEmb hn hk t (cycShift k hk j) := by
  have hinl : ∀ i : Fin k, decompDomEquiv hn hk t (Sum.inl i) = tupleExtEmb hn hk t i :=
    fun _ ↦ rfl
  rw [← hinl j, buildPermFromDecomp, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.sumCongr_apply, Sum.map_inl, hinl]

private lemma buildPermFromDecomp_apply_inr {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) (l : Fin (n - k)) :
    buildPermFromDecomp hn hk t σ₀
        ((Finset.map (tupleExtEmb hn hk t) Finset.univ)ᶜ.orderEmbOfFin
          (by simp [Finset.card_compl]) l) =
      (Finset.map (tupleExtEmb hn hk t) Finset.univ)ᶜ.orderEmbOfFin
        (by simp [Finset.card_compl]) (σ₀ l) := by
  have hinr : ∀ m : Fin (n - k), decompDomEquiv hn hk t (Sum.inr m) =
      (Finset.map (tupleExtEmb hn hk t) Finset.univ)ᶜ.orderEmbOfFin
        (by simp [Finset.card_compl]) m := fun _ ↦ rfl
  rw [← hinr l, buildPermFromDecomp, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.Perm.sumCongr_apply, Sum.map_inr, hinr]

private lemma buildPermFromDecomp_pow_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) (r : ℕ) :
    ((buildPermFromDecomp hn hk t σ₀) ^ r) ⟨0, hn⟩ =
      tupleExtEmb hn hk t (((cycShift k hk) ^ r) ⟨0, hk⟩) := by
  induction r with
  | zero => exact (tupleExtEmb_zero hn hk t).symm
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, buildPermFromDecomp_apply_inl,
      ← Equiv.Perm.mul_apply, ← pow_succ']

private lemma firstCycleSet_buildPermFromDecomp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) :
    firstCycleSet hn (buildPermFromDecomp hn hk t σ₀) =
      Finset.map (tupleExtEmb hn hk t) Finset.univ := by
  set π := buildPermFromDecomp hn hk t σ₀
  have hpow_k : (π ^ k) ⟨0, hn⟩ = ⟨0, hn⟩ := by
    rw [buildPermFromDecomp_pow_zero, cycShift_pow_self_zero, tupleExtEmb_zero]
  have hle : firstCycleLen hn π ≤ k := firstCycleLen_le_of_pow_eq_zero hn π hk hpow_k
  have hsub : Finset.map (tupleExtEmb hn hk t) Finset.univ ⊆ firstCycleSet hn π := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
    refine mem_firstCycleSet_iff.mpr ⟨(j.val : ℤ), ?_⟩
    rw [zpow_natCast, buildPermFromDecomp_pow_zero, cycShift_pow_zero_eq hk j.isLt]
  exact ((Finset.eq_of_subset_of_card_le hsub (by simpa [firstCycleLen_def] using hle))).symm

private lemma firstCycleLen_buildPermFromDecomp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) :
    firstCycleLen hn (buildPermFromDecomp hn hk t σ₀) = k := by
  rw [firstCycleLen_def, firstCycleSet_buildPermFromDecomp, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

private lemma extractFirstCycleTuple_buildPermFromDecomp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) :
    extractFirstCycleTuple hn (buildPermFromDecomp hn hk t σ₀)
      (firstCycleLen_buildPermFromDecomp hn hk t σ₀) = t := by
  refine DFunLike.ext _ _ fun m ↦ Subtype.ext ?_
  change ((buildPermFromDecomp hn hk t σ₀) ^ (m.val + 1)) ⟨0, hn⟩ = (t m).val
  rw [buildPermFromDecomp_pow_zero, cycShift_pow_zero_eq hk (by omega : m.val + 1 < k),
    tupleExtEmb_succ]

private lemma orderEmbOfFin_eq_iff_of_finset_eq {α : Type*} [LinearOrder α]
    {s₁ s₂ : Finset α} (hs : s₁ = s₂) {k₁ k₂ : ℕ} (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂)
    {x : Fin k₁} {y : Fin k₂} :
    s₁.orderEmbOfFin h₁ x = s₂.orderEmbOfFin h₂ y ↔ x.val = y.val := by
  subst hs; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff

private lemma inducedRemPerm_buildPermFromDecomp {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) :
    Equiv.permCongr
        (finCongr (congrArg (n - ·) (firstCycleLen_buildPermFromDecomp hn hk t σ₀)))
        (inducedRemPerm hn (buildPermFromDecomp hn hk t σ₀)) = σ₀ := by
  set π := buildPermFromDecomp hn hk t σ₀
  set hL := firstCycleLen_buildPermFromDecomp hn hk t σ₀
  set S : Finset (Fin n) := Finset.map (tupleExtEmb hn hk t) Finset.univ
  have hSc_eq : (firstCycleSet hn π)ᶜ = Sᶜ :=
    congrArg compl (firstCycleSet_buildPermFromDecomp hn hk t σ₀)
  have hSc_card : Sᶜ.card = n - k := by simp [S, Finset.card_compl]
  let emb₁ := (firstCycleSet hn π)ᶜ.orderEmbOfFin (card_compl_firstCycleSet hn π)
  let emb₂ := Sᶜ.orderEmbOfFin hSc_card
  refine Equiv.Perm.ext fun l ↦ emb₂.injective ?_
  let l' : Fin (n - firstCycleLen hn π) := (finCongr (congrArg (n - ·) hL)).symm l
  have h1 : emb₂ ((Equiv.permCongr (finCongr (congrArg (n - ·) hL)) (inducedRemPerm hn π)) l) =
      emb₁ (inducedRemPerm hn π l') :=
    (orderEmbOfFin_eq_iff_of_finset_eq hSc_eq.symm hSc_card _).mpr rfl
  have h2 : emb₁ l' = emb₂ l := (orderEmbOfFin_eq_iff_of_finset_eq hSc_eq _ hSc_card).mpr rfl
  rw [h1, orderEmbOfFin_inducedRemPerm_apply hn π l', h2]
  exact buildPermFromDecomp_apply_inr hn hk t σ₀ l

private noncomputable def firstCycleDecompEquiv {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    {π : Equiv.Perm (Fin n) // firstCycleLen hn π = k} ≃
      FirstCycleTuple n k hn × Equiv.Perm (Fin (n - k)) where
  toFun p := (extractFirstCycleTuple hn p.val p.prop,
    Equiv.permCongr (finCongr (congrArg (n - ·) p.prop)) (inducedRemPerm hn p.val))
  invFun q := ⟨buildPermFromDecomp hn hk q.1 q.2, firstCycleLen_buildPermFromDecomp hn hk q.1 q.2⟩
  left_inv := by
    rintro ⟨π, hπ⟩; refine Subtype.ext (Equiv.Perm.ext fun x ↦ ?_); dsimp
    set t := extractFirstCycleTuple hn π hπ
    set σ₀ := Equiv.permCongr (finCongr (congrArg (n - ·) hπ)) (inducedRemPerm hn π)
    set S : Finset (Fin n) := Finset.map (tupleExtEmb hn hk t) Finset.univ
    have hc_eq : ∀ j : Fin k, tupleExtEmb hn hk t j = (π ^ j.val) ⟨0, hn⟩ := by
      rintro ⟨jv, hjv⟩
      change (if _ : jv = 0 then (⟨0, hn⟩ : Fin n) else (t ⟨jv - 1, _⟩).val) = (π ^ jv) ⟨0, hn⟩
      by_cases hj : jv = 0
      · subst hj; simp
      · simp only [hj, ↓reduceDIte]
        change (π ^ (jv - 1 + 1)) ⟨0, hn⟩ = (π ^ jv) ⟨0, hn⟩
        rw [show jv - 1 + 1 = jv by omega]
    have hS_eq : S = firstCycleSet hn π := by
      dsimp [S]; rw [firstCycleSet_eq_image_fin hn π hπ, Finset.map_eq_image]; ext y; simp [hc_eq]
    by_cases hx : x ∈ firstCycleSet hn π
    · rw [← hS_eq] at hx; rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
      rw [buildPermFromDecomp_apply_inl]; dsimp [cycShift]; split_ifs with hj_lt
      · rw [hc_eq ⟨j.val + 1, hj_lt⟩, hc_eq j, pow_succ', Equiv.Perm.mul_apply]
      · have hj_eq : j.val + 1 = k := by omega
        calc
          tupleExtEmb hn hk t ⟨0, hk⟩ = (π ^ k) ⟨0, hn⟩ :=
            (hπ ▸ pow_firstCycleLen_eq_zero hn π).symm
          _ = (π ^ (j.val + 1)) ⟨0, hn⟩ := congrArg (fun r ↦ (π ^ r) ⟨0, hn⟩) hj_eq.symm
          _ = π (tupleExtEmb hn hk t j) := by rw [pow_succ', Equiv.Perm.mul_apply, hc_eq j]
    · have hSc_eq : Sᶜ = (firstCycleSet hn π)ᶜ := congrArg compl hS_eq
      have hSc_card : Sᶜ.card = n - k := by simp [S, Finset.card_compl]
      have hx_Sc : x ∈ Sᶜ := hSc_eq ▸ Finset.mem_compl.mpr hx
      let l : Fin (n - k) := ((Sᶜ.orderIsoOfFin hSc_card).toEquiv).symm ⟨x, hx_Sc⟩
      have hl_eq : Sᶜ.orderEmbOfFin hSc_card l = x :=
        congrArg Subtype.val (((Sᶜ.orderIsoOfFin hSc_card).toEquiv).apply_symm_apply ⟨x, hx_Sc⟩)
      let l₁ : Fin (n - firstCycleLen hn π) := (finCongr (congrArg (n - ·) hπ)).symm l
      have hl₁_eq : (firstCycleSet hn π)ᶜ.orderEmbOfFin (card_compl_firstCycleSet hn π) l₁ = x :=
        ((orderEmbOfFin_eq_iff_of_finset_eq hSc_eq.symm (card_compl_firstCycleSet hn π) hSc_card
          (x := l₁) (y := l)).mpr rfl).trans hl_eq
      calc
        buildPermFromDecomp hn hk t σ₀ x
          = buildPermFromDecomp hn hk t σ₀ (Sᶜ.orderEmbOfFin hSc_card l) := congrArg _ hl_eq.symm
        _ = Sᶜ.orderEmbOfFin hSc_card (σ₀ l) := buildPermFromDecomp_apply_inr hn hk t σ₀ l
        _ = (firstCycleSet hn π)ᶜ.orderEmbOfFin (card_compl_firstCycleSet hn π)
              (inducedRemPerm hn π l₁) :=
            (orderEmbOfFin_eq_iff_of_finset_eq hSc_eq hSc_card _).mpr rfl
        _ = π x := (orderEmbOfFin_inducedRemPerm_apply hn π l₁).trans (congrArg π hl₁_eq)
  right_inv := fun ⟨t, σ₀⟩ ↦ Prod.ext (extractFirstCycleTuple_buildPermFromDecomp hn hk t σ₀)
    (inducedRemPerm_buildPermFromDecomp hn hk t σ₀)

private lemma firstCycleDecompEquiv_symm_eq_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (t : FirstCycleTuple n k hn) (σ₀ : Equiv.Perm (Fin (n - k))) (π : Equiv.Perm (Fin n)) :
    ((firstCycleDecompEquiv hn hk).symm (t, σ₀)).val = π ↔
      ∃ h : firstCycleLen hn π = k,
        HasFirstCycleTuple hn t π ∧
          Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn π) = σ₀ := by
  constructor
  · rintro rfl
    let q := (firstCycleDecompEquiv hn hk).symm (t, σ₀)
    have hpair := (firstCycleDecompEquiv hn hk).apply_symm_apply (t, σ₀)
    have ht : extractFirstCycleTuple hn q.val q.prop = t := congrArg Prod.fst hpair
    exact ⟨q.prop, ⟨q.prop, fun m ↦ congrArg Subtype.val (DFunLike.congr_fun ht m)⟩,
      congrArg Prod.snd hpair⟩
  · rintro ⟨h, ⟨_, ht⟩, hσ⟩
    have hext : extractFirstCycleTuple hn π h = t := DFunLike.ext _ _ fun m ↦ Subtype.ext (ht m)
    have hpair : firstCycleDecompEquiv hn hk ⟨π, h⟩ = (t, σ₀) := Prod.ext hext hσ
    exact (congrArg Subtype.val ((firstCycleDecompEquiv hn hk).eq_symm_apply.mpr hpair)).symm

private lemma card_firstCycleTuple {n k : ℕ} (hn : 1 ≤ n) :
    Fintype.card (FirstCycleTuple n k hn) = (n - 1).descFactorial (k - 1) := by
  have hcompl : Fintype.card ↥({(⟨0, hn⟩ : Fin n)}ᶜ : Finset (Fin n)) = n - 1 := by
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [Fintype.card_embedding_eq, Fintype.card_fin, hcompl]

private lemma factorial_sub_mul_descFactorial_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n - k).factorial * (n - 1).descFactorial (k - 1) = (n - 1).factorial := by
  simpa [show (n - 1) - (k - 1) = n - k by omega] using
    Nat.factorial_mul_descFactorial (show k - 1 ≤ n - 1 by omega)

/-- A fixed ordered first-cycle tuple `t` of length $k$ and a fixed induced permutation $\sigma_0$
of `Fin (n - k)` uniquely determine a single permutation, so their joint event has probability
$1 / n!$. -/
theorem prob_firstCycleTuple_and_inducedRemPerm_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {X : Ω → Equiv.Perm (Fin n)}
    (hX : IsUniformRandomPerm μ n X) (t : FirstCycleTuple n k hn)
    (σ₀ : Equiv.Perm (Fin (n - k))) :
    μ {ω | ∃ h : firstCycleLen hn (X ω) = k,
        HasFirstCycleTuple hn t (X ω) ∧
          Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀} =
      1 / (n.factorial : ℝ≥0∞) := by
  let π₀ := ((firstCycleDecompEquiv hn hk).symm (t, σ₀)).val
  have hev : {ω | ∃ h : firstCycleLen hn (X ω) = k,
      HasFirstCycleTuple hn t (X ω) ∧
        Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀} =
      {ω | X ω = π₀} := by
    ext ω
    exact ((firstCycleDecompEquiv_symm_eq_iff hn hk t σ₀ (X ω)).symm).trans eq_comm
  rw [hev, hX.2 π₀]

/-- For any ordered first-cycle tuple `t` of length $k$ ($k \ge 1$),
$\mathbb{P}_n(\mathcal{S}_1 = (1, i_1, \dots, i_{k-1})) = (n - k)! / n!$. -/
theorem prob_firstCycleTuple_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {X : Ω → Equiv.Perm (Fin n)}
    (hX : IsUniformRandomPerm μ n X) (t : FirstCycleTuple n k hn) :
    μ {ω | HasFirstCycleTuple hn t (X ω)} =
      ((n - k).factorial : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
  classical
  let emb : Equiv.Perm (Fin (n - k)) ↪ Equiv.Perm (Fin n) :=
    ⟨fun σ₀ ↦ ((firstCycleDecompEquiv hn hk).symm (t, σ₀)).val, fun _ _ h ↦
      (Prod.mk.inj ((firstCycleDecompEquiv hn hk).symm.injective (Subtype.ext h))).2⟩
  let S : Finset (Equiv.Perm (Fin n)) := Finset.map emb Finset.univ
  have hev : {ω | HasFirstCycleTuple hn t (X ω)} = {ω | X ω ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S, Finset.mem_map, Finset.mem_univ, true_and]
    change HasFirstCycleTuple hn t (X ω) ↔
      ∃ σ₀, ((firstCycleDecompEquiv hn hk).symm (t, σ₀)).val = X ω
    simp_rw [firstCycleDecompEquiv_symm_eq_iff hn hk t _ (X ω)]
    exact ⟨fun ht ↦ ⟨_, ht.1, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
  rw [hev, hX.meas_mem_finset S]; simp [S, Fintype.card_perm, Fintype.card_fin]

/-- Measurability of `{ω | firstCycleLen hn (X ω) = k}` for any uniform random permutation $X$. -/
theorem measurableSet_firstCycleLen_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Ω → Equiv.Perm (Fin n)} (hX : IsUniformRandomPerm μ n X) (k : ℕ) :
    MeasurableSet {ω | firstCycleLen hn (X ω) = k} := by
  classical
  have heq : {ω | firstCycleLen hn (X ω) = k} =
      {ω | X ω ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ firstCycleLen hn π = k)} := by
    ext ω; simp
  exact heq ▸ hX.measurableSet_mem_finset _

private lemma card_filter_firstCycleLen_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ firstCycleLen hn π = k)).card =
      (n - 1).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (firstCycleDecompEquiv hn hk),
    Fintype.card_prod, card_firstCycleTuple hn, Fintype.card_perm, Fintype.card_fin, mul_comm]
  exact factorial_sub_mul_descFactorial_pred hk hkn

/-- Uniform first-cycle-length law: for every $1 \le k \le n$, $\mathbb{P}_n(L_1 = k) = 1 / n$. -/
theorem prob_firstCycleLen_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {X : Ω → Equiv.Perm (Fin n)}
    (hX : IsUniformRandomPerm μ n X) :
    μ {ω | firstCycleLen hn (X ω) = k} = 1 / (n : ℝ≥0∞) := by
  classical
  let S := Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ firstCycleLen hn π = k)
  have heq : {ω | firstCycleLen hn (X ω) = k} = {ω | X ω ∈ S} := by ext ω; simp [S]
  rw [heq, hX.meas_mem_finset S, card_filter_firstCycleLen_eq hn hk hkn,
    ← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul]
  have hne0 : ((n - 1).factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simpa using ENNReal.mul_div_mul_right 1 (n : ℝ≥0∞) hne0 (ENNReal.natCast_ne_top _)

private lemma prob_firstCycleLen_and_inducedRemPerm_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {X : Ω → Equiv.Perm (Fin n)} (hX : IsUniformRandomPerm μ n X)
    (σ₀ : Equiv.Perm (Fin (n - k))) :
    μ {ω | ∃ h : firstCycleLen hn (X ω) = k,
        Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀} =
      ((n - 1).descFactorial (k - 1) : ℝ≥0∞) / (n.factorial : ℝ≥0∞) := by
  classical
  let emb : FirstCycleTuple n k hn ↪ Equiv.Perm (Fin n) :=
    ⟨fun t ↦ ((firstCycleDecompEquiv hn hk).symm (t, σ₀)).val, fun _ _ h ↦
      (Prod.mk.inj ((firstCycleDecompEquiv hn hk).symm.injective (Subtype.ext h))).1⟩
  let S : Finset (Equiv.Perm (Fin n)) := Finset.map emb Finset.univ
  have hev : {ω | ∃ h : firstCycleLen hn (X ω) = k,
      Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀} =
      {ω | X ω ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S, Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ h : firstCycleLen hn (X ω) = k,
        Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀) ↔
      ∃ t, ((firstCycleDecompEquiv hn hk).symm (t, σ₀)).val = X ω
    simp_rw [firstCycleDecompEquiv_symm_eq_iff hn hk _ σ₀ (X ω)]
    exact ⟨fun ⟨h, hσ⟩ ↦ ⟨extractFirstCycleTuple hn (X ω) h, h, ⟨h, fun _ ↦ rfl⟩, hσ⟩,
      fun ⟨_, h, _, hσ⟩ ↦ ⟨h, hσ⟩⟩
  rw [hev, hX.meas_mem_finset S, Finset.card_map, Finset.card_univ, card_firstCycleTuple hn]

private lemma cond_inducedRemPerm_eq_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {X : Ω → Equiv.Perm (Fin n)}
    (hX : IsUniformRandomPerm μ n X) (σ₀ : Equiv.Perm (Fin (n - k))) :
    μ[{ω | ∃ h : firstCycleLen hn (X ω) = k,
        Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀} |
      {ω | firstCycleLen hn (X ω) = k}] =
      1 / ((n - k).factorial : ℝ≥0∞) := by
  set A : Set Ω := {ω | firstCycleLen hn (X ω) = k}
  set B : Set Ω := {ω | ∃ h : firstCycleLen hn (X ω) = k,
      Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀}
  have hAB : A ∩ B = B := Set.inter_eq_right.mpr (fun _ ⟨h, _⟩ ↦ h)
  rw [ProbabilityTheory.cond_apply (measurableSet_firstCycleLen_eq hn hX k), hAB,
    prob_firstCycleLen_eq hn hk hkn hX, prob_firstCycleLen_and_inducedRemPerm_eq hn hk hX σ₀]
  have hfac : n.factorial = n * ((n - k).factorial * (n - 1).descFactorial (k - 1)) := by
    rw [factorial_sub_mul_descFactorial_pred hk hkn]
    exact (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hdesc_ne0 : ((n - 1).descFactorial (k - 1) : ℝ≥0∞) ≠ 0 := by
    intro h0
    have hmul := factorial_sub_mul_descFactorial_pred hk hkn
    rw [Nat.cast_eq_zero.mp h0, mul_zero] at hmul
    exact Nat.factorial_ne_zero (n - 1) hmul.symm
  rw [one_div, inv_inv, hfac, Nat.cast_mul, Nat.cast_mul]
  calc
    (n : ℝ≥0∞) * (((n - 1).descFactorial (k - 1) : ℝ≥0∞) /
        ((n : ℝ≥0∞) * (((n - k).factorial : ℝ≥0∞) * ((n - 1).descFactorial (k - 1) : ℝ≥0∞))))
      = (n : ℝ≥0∞) * (((1 : ℝ≥0∞) * ((n - 1).descFactorial (k - 1) : ℝ≥0∞)) /
          (((n : ℝ≥0∞) * ((n - k).factorial : ℝ≥0∞)) *
            ((n - 1).descFactorial (k - 1) : ℝ≥0∞))) := by rw [one_mul, mul_assoc]
    _ = (n : ℝ≥0∞) * (1 / ((n : ℝ≥0∞) * ((n - k).factorial : ℝ≥0∞))) := by
        rw [ENNReal.mul_div_mul_right 1 _ hdesc_ne0 (ENNReal.natCast_ne_top _)]
    _ = ((n : ℝ≥0∞) * 1) / ((n : ℝ≥0∞) * ((n - k).factorial : ℝ≥0∞)) := by
        simp only [div_eq_mul_inv, one_mul, mul_one]
    _ = 1 / ((n - k).factorial : ℝ≥0∞) :=
        ENNReal.mul_div_mul_left 1 _ (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)

/-- Conditional uniformity of the induced permutation $\sigma$ on `Fin (n - k)` given $L_1 = k$
for $1 \le k \le n - 1$: $\mathbb{P}_n(\sigma = \sigma_0 \mid L_1 = k) = 1 / (n - k)!$. -/
theorem cond_inducedRemPerm_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) {X : Ω → Equiv.Perm (Fin n)}
    (hX : IsUniformRandomPerm μ n X) (σ₀ : Equiv.Perm (Fin (n - k))) :
    μ[{ω | ∃ h : firstCycleLen hn (X ω) = k,
        Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀} |
      {ω | firstCycleLen hn (X ω) = k}] =
      1 / ((n - k).factorial : ℝ≥0∞) :=
  cond_inducedRemPerm_eq_of_le hn hk (by omega) hX σ₀

private noncomputable def conditionedRemPermRV {Ω : Type*} (n k : ℕ) (hn : 1 ≤ n)
    (X : Ω → Equiv.Perm (Fin n)) (ω : Ω) : Equiv.Perm (Fin (n - k)) :=
  if h : firstCycleLen hn (X ω) = k then
    Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω))
  else 1

private lemma isUniformRandomPerm_cond_firstCycleLen {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Ω → Equiv.Perm (Fin n)} (hX : IsUniformRandomPerm μ n X) :
    IsUniformRandomPerm (μ[|{ω | firstCycleLen hn (X ω) = k}]) (n - k)
      (conditionedRemPermRV n k hn X) := by
  classical
  set A : Set Ω := {ω | firstCycleLen hn (X ω) = k}
  have hA_meas : MeasurableSet A := measurableSet_firstCycleLen_eq hn hX k
  refine ⟨fun σ₀ ↦ ?_, fun σ₀ ↦ ?_⟩
  · have heq : {ω | conditionedRemPermRV n k hn X ω = σ₀} =
        {ω | X ω ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
          (if h : firstCycleLen hn π = k then
            Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn π)
          else 1) = σ₀)} := by ext ω; simp [conditionedRemPermRV]
    exact heq ▸ hX.measurableSet_mem_finset _
  · have hinter : A ∩ {ω | conditionedRemPermRV n k hn X ω = σ₀} =
        A ∩ {ω | ∃ h : firstCycleLen hn (X ω) = k,
          Equiv.permCongr (finCongr (congrArg (n - ·) h)) (inducedRemPerm hn (X ω)) = σ₀} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A, conditionedRemPermRV]
      exact ⟨fun ⟨h, hEq⟩ ↦ ⟨h, h, by simpa [h] using hEq⟩,
        fun ⟨h, _, hEq⟩ ↦ ⟨h, by simp [h, hEq]⟩⟩
    rw [ProbabilityTheory.cond_apply hA_meas, hinter, ← ProbabilityTheory.cond_apply hA_meas]
    exact cond_inducedRemPerm_eq_of_le hn hk hkn hX σ₀

/-! ### 4. Recursive Formula for All Cycle Moments -/

/-- Conditional expectation of $N_n(X)^s$ given $L_1(X) = k$: for $1 \le k \le n - 1$ it equals
$1 + \sum_{r=1}^s \binom{s}{r} \mu_{n-k, r}$, and for $k = n$ it equals $1$. -/
theorem condIntegral_permCycleCount_pow_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k s : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hs : 1 ≤ s)
    {X : Ω → Equiv.Perm (Fin n)} (hX : IsUniformRandomPerm μ n X) :
    ∫ ω, (permCycleCount (X ω) : ℝ) ^ s ∂(μ[|{ω | firstCycleLen hn (X ω) = k}]) =
      if k = n then 1
      else 1 + ∑ r ∈ Finset.Icc 1 s, (Nat.choose s r : ℝ) * cycleMoment (n - k) r := by
  set A : Set Ω := {ω | firstCycleLen hn (X ω) = k}
  set ν : Measure Ω := μ[|A]
  have hσ_unif : IsUniformRandomPerm ν (n - k) (conditionedRemPermRV n k hn X) :=
    isUniformRandomPerm_cond_firstCycleLen hn hk hkn hX
  have _ : IsProbabilityMeasure ν := hσ_unif.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂ν, ω ∈ A :=
    ProbabilityTheory.ae_cond_mem (measurableSet_firstCycleLen_eq hn hX k)
  split_ifs with hkeq
  · subst hkeq
    have hae_one : (fun ω ↦ (permCycleCount (X ω) : ℝ) ^ s) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hae] with ω hω
      simp [permCycleCount_eq_one_of_firstCycleLen_eq hn (X ω) hω]
    rw [integral_congr_ae hae_one, integral_const]; simp
  · have hnk : 1 ≤ n - k := by omega
    have hae_eq : (fun ω ↦ (permCycleCount (X ω) : ℝ) ^ s) =ᵐ[ν]
        fun ω ↦ (1 : ℝ) + ∑ r ∈ Finset.Icc 1 s,
          (Nat.choose s r : ℝ) * (permCycleCount (conditionedRemPermRV n k hn X ω) : ℝ) ^ r := by
      filter_upwards [hae] with ω hω
      have hω' : firstCycleLen hn (X ω) = k := hω
      have hcnt : permCycleCount (X ω) = 1 + permCycleCount (conditionedRemPermRV n k hn X ω) := by
        simp only [conditionedRemPermRV, hω', ↓reduceDIte, permCycleCount_equiv_conj]
        exact permCycleCount_eq_one_add_inducedRemPerm hn (X ω)
      rw [hcnt, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ), add_pow]
      have hsplit : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), pow_zero, Nat.choose_zero_right, Nat.cast_one,
        one_pow, one_mul, one_mul]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [integral_congr_ae hae_eq,
      integral_add (integrable_const _)
        (integrable_finsetSum _ fun r _ ↦
          (hσ_unif.integrable_comp (fun σ ↦ (permCycleCount σ : ℝ) ^ r)).const_mul _),
      integral_const, integral_finsetSum _ fun r _ ↦
        (hσ_unif.integrable_comp (fun σ ↦ (permCycleCount σ : ℝ) ^ r)).const_mul _]
    simp only [probReal_univ, one_smul, add_right_inj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, cycleMoment_eq_integral hnk hσ_unif r]

/-- Law of total expectation for `cycleMoment n s` obtained by conditioning on $L_1$:
$\mu_{n,s} = \frac{1}{n} \sum_{k=1}^n \mathbb{E}_n[N_n^s \mid L_1 = k]$. -/
theorem integral_permCycleCount_pow_eq_sum_cond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Ω → Equiv.Perm (Fin n)} (hX : IsUniformRandomPerm μ n X) (s : ℕ) :
    ∫ ω, (permCycleCount (X ω) : ℝ) ^ s ∂μ =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
        ∫ ω, (permCycleCount (X ω) : ℝ) ^ s ∂(μ[|{ω | firstCycleLen hn (X ω) = k}]) := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  set Y : Ω → ℝ := fun ω ↦ (permCycleCount (X ω) : ℝ) ^ s
  have hY_int : Integrable Y μ := hX.integrable_comp (fun π ↦ (permCycleCount π : ℝ) ^ s)
  have hpt : Y = fun ω ↦ ∑ k ∈ Finset.Icc 1 n,
      ({ω' | firstCycleLen hn (X ω') = k} : Set Ω).indicator Y ω := by
    ext ω
    rw [Finset.sum_eq_single (firstCycleLen hn (X ω))]
    · simp
    · exact fun _ _ hne ↦ Set.indicator_of_notMem hne.symm _
    · exact fun hmem ↦ absurd
        (Finset.mem_Icc.mpr ⟨one_le_firstCycleLen hn (X ω), firstCycleLen_le hn (X ω)⟩) hmem
  calc
    ∫ ω, Y ω ∂μ = ∑ k ∈ Finset.Icc 1 n,
        ∫ ω, ({ω' | firstCycleLen hn (X ω') = k} : Set Ω).indicator Y ω ∂μ := by
        conv_lhs => rw [hpt]
        exact integral_finsetSum _ fun k _ ↦
          hY_int.indicator (measurableSet_firstCycleLen_eq hn hX k)
    _ = ∑ k ∈ Finset.Icc 1 n,
          (1 / (n : ℝ)) * ∫ ω, Y ω ∂(μ[|{ω | firstCycleLen hn (X ω) = k}]) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
        rw [integral_indicator (measurableSet_firstCycleLen_eq hn hX k),
          ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc]
        have hinv : (1 / (n : ℝ)) * ((μ {ω | firstCycleLen hn (X ω) = k})⁻¹).toReal = 1 := by
          rw [prob_firstCycleLen_eq hn hk1 hkn hX, one_div (n : ℝ≥0∞), inv_inv,
            ENNReal.toReal_natCast, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))]
        rw [hinv, one_mul]
    _ = (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
          ∫ ω, Y ω ∂(μ[|{ω | firstCycleLen hn (X ω) = k}]) := (Finset.mul_sum ..).symm

/-- Recursive formula for the $s$-th cycle moment $\mu_{n,s}$ ($n \ge 1$, $s \ge 1$):
$$\mu_{n,s} = 1 + \frac{1}{n} \sum_{r=1}^s \sum_{j=1}^{n-1} \binom{s}{r} \mu_{j,r}.$$ -/
theorem cycleMoment_recursion {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    cycleMoment n s =
      1 + (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc 1 s, ∑ j ∈ Finset.Icc 1 (n - 1),
        (Nat.choose s r : ℝ) * cycleMoment j r := by
  have hcanon := isUniformRandomPerm_canonical n
  rw [← cycleMoment_eq_integral hn hcanon s, integral_permCycleCount_pow_eq_sum_cond hn hcanon s]
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    condIntegral_permCycleCount_pow_eq hn hn le_rfl hs hcanon,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hsum_rem : ∑ k ∈ Finset.Icc 1 (n - 1),
        ∫ ω, (permCycleCount ω.perm : ℝ) ^ s
          ∂((uniformPermMeasure n)[|{ω | firstCycleLen hn ω.perm = k}]) =
      ((n - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 1 (n - 1), ∑ r ∈ Finset.Icc 1 s,
        (Nat.choose s r : ℝ) * cycleMoment (n - k) r := by
    trans ∑ k ∈ Finset.Icc 1 (n - 1),
        ((1 : ℝ) + ∑ r ∈ Finset.Icc 1 s, (Nat.choose s r : ℝ) * cycleMoment (n - k) r)
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ n := by rw [Finset.mem_Icc] at hk; omega
      rw [condIntegral_permCycleCount_pow_eq hn (Finset.mem_Icc.mp hk).1
        (by rw [Finset.mem_Icc] at hk; omega) hs hcanon,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    · rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul, mul_one]
  rw [hsum_rem, Finset.sum_comm]
  have hreindex : ∀ r : ℕ,
      ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose s r : ℝ) * cycleMoment (n - k) r =
        ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose s r : ℝ) * cycleMoment j r := fun r ↦
    Finset.sum_bij (fun k _ ↦ n - k)
      (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ hk₁ _ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hcast_n : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : 1 + (n - 1) = n)
  calc
    (1 / (n : ℝ)) * (1 + (((n - 1 : ℕ) : ℝ) + ∑ x ∈ Finset.Icc 1 s,
        ∑ y ∈ Finset.Icc 1 (n - 1), (Nat.choose s x : ℝ) * cycleMoment (n - y) x))
      = (1 / (n : ℝ)) * ((1 + ((n - 1 : ℕ) : ℝ)) + ∑ r ∈ Finset.Icc 1 s,
          ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose s r : ℝ) * cycleMoment j r) := by
        rw [← add_assoc]; congr 2; exact Finset.sum_congr rfl fun r _ ↦ hreindex r
    _ = 1 + (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc 1 s,
          ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.choose s r : ℝ) * cycleMoment j r := by
        rw [hcast_n, mul_add, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))]

/-- General probability-space form of the recursive formula for $\mathbb{E}[N_n(X)^s]$ ($n \ge 1$,
$s \ge 1$) under any `IsUniformRandomPerm μ n X`. -/
theorem integral_permCycleCount_pow_eq_recursion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) {X : Ω → Equiv.Perm (Fin n)}
    (hX : IsUniformRandomPerm μ n X) :
    ∫ ω, (permCycleCount (X ω) : ℝ) ^ s ∂μ =
      1 + (1 / (n : ℝ)) * ∑ r ∈ Finset.Icc 1 s, ∑ j ∈ Finset.Icc 1 (n - 1),
        (Nat.choose s r : ℝ) * cycleMoment j r := by
  rw [cycleMoment_eq_integral hn hX s, cycleMoment_recursion hn hs]

/-! ### 5. Mean, Harmonic Numbers, Variance, and Uniqueness -/

/-- Mean number of cycles $\mu_n := \mu_{n,1}$ in a uniform random permutation of `Fin n`. -/
noncomputable def cycleMean (n : ℕ) : ℝ := cycleMoment n 1
lemma cycleMean_def (n : ℕ) : cycleMean n = cycleMoment n 1 := by rfl

/-- Real-valued harmonic sum $H_n := \sum_{j=1}^n \frac{1}{j}$ (with $H_0 = 0$). -/
noncomputable def harmonicSum (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)
lemma harmonicSum_def (n : ℕ) : harmonicSum n = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) := by rfl

/-- Bridge identifying `harmonicSum n` with the real cast of Mathlib's rational `harmonic n`. -/
@[simp] theorem harmonicSum_eq_harmonic (n : ℕ) : harmonicSum n = (harmonic n : ℝ) := by
  rw [harmonicSum_def, harmonic, Rat.cast_sum]
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun _ hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
    (fun _ hj₁ _ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩,
      by omega⟩)
    (fun j hj ↦ ?_)
  have hj_sub : j - 1 + 1 = j := by rw [Finset.mem_Icc] at hj; omega
  push_cast; rw [← Nat.cast_add_one, hj_sub, one_div]

/-- Base value `harmonicSum 0 = 0`. -/
lemma harmonicSum_zero : harmonicSum 0 = 0 := by simp
/-- Base value `harmonicSum 1 = 1`. -/
lemma harmonicSum_one : harmonicSum 1 = 1 := by simp

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + 1), f i = (∑ i ∈ Finset.Icc 1 m, f i) + f (m + 1) := by
  have h : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

/-- Step identity `harmonicSum (n + 1) = harmonicSum n + 1 / (n + 1)`. -/
lemma harmonicSum_succ (n : ℕ) : harmonicSum (n + 1) = harmonicSum n + 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [harmonicSum_def, harmonicSum_def, sum_Icc_one_succ]

/-- Variance $v_n := \mu_{n,2} - \mu_{n,1}^2$ of the cycle count of a uniform random permutation of
`Fin n`. -/
noncomputable def cycleVar (n : ℕ) : ℝ := cycleMoment n 2 - (cycleMoment n 1) ^ 2
lemma cycleVar_def (n : ℕ) : cycleVar n = cycleMoment n 2 - (cycleMoment n 1) ^ 2 := by rfl

/-- Closed-form variance sequence $M_n := H_n - \sum_{i=1}^n \frac{1}{i^2}$. -/
noncomputable def cycleVarSeq (n : ℕ) : ℝ :=
  harmonicSum n - ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) ^ 2)
lemma cycleVarSeq_def (n : ℕ) :
    cycleVarSeq n = harmonicSum n - ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) ^ 2) := by rfl
@[simp] lemma cycleVarSeq_zero : cycleVarSeq 0 = 0 := by simp [cycleVarSeq_def]
@[simp] lemma cycleVarSeq_one : cycleVarSeq 1 = 0 := by simp [cycleVarSeq_def]
/-- Step identity for `cycleVarSeq`. -/
lemma cycleVarSeq_succ (n : ℕ) : cycleVarSeq (n + 1) =
    cycleVarSeq n + 1 / ((n + 1 : ℕ) : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  rw [cycleVarSeq_def, harmonicSum_succ, sum_Icc_one_succ, cycleVarSeq_def]; ring

/-- Measure-theoretic variance bridge: for $n \ge 1$ and any uniform random permutation $X$ on
$(\Omega, \mathcal{F}, \mu)$, `ProbabilityTheory.variance` of $N_n(X)$ equals `cycleVar n`. -/
theorem variance_permCycleCount_eq_cycleVar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {X : Ω → Equiv.Perm (Fin n)} (hX : IsUniformRandomPerm μ n X) :
    ProbabilityTheory.variance (fun ω ↦ (permCycleCount (X ω) : ℝ)) μ = cycleVar n := by
  have _ : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hLp : MemLp (fun ω ↦ (permCycleCount (X ω) : ℝ)) 2 μ :=
    hX.memLp_comp (fun π ↦ (permCycleCount π : ℝ)) 2
  rw [ProbabilityTheory.variance_eq_sub hLp, cycleVar_def]
  have h2 : ∫ ω, ((fun ω' ↦ (permCycleCount (X ω') : ℝ)) ^ 2) ω ∂μ = cycleMoment n 2 := by
    simpa [Pi.pow_apply] using cycleMoment_eq_integral hn hX 2
  have h1 : ∫ ω, (permCycleCount (X ω) : ℝ) ∂μ = cycleMoment n 1 := by
    simpa [pow_one] using cycleMoment_eq_integral hn hX 1
  rw [h2, h1]

@[simp] lemma cycleMean_zero : cycleMean 0 = 0 := by simp [cycleMean_def]

/-- Base value of the mean number of cycles at $n = 1$: $\mu_1 = 1$. -/
@[simp] theorem cycleMean_one : cycleMean 1 = 1 := by
  rw [cycleMean_def, cycleMoment_recursion le_rfl le_rfl]; simp

/-- Recursive relation for `cycleMean` valid for all $n \ge 1$:
$\mu_n = 1 + \frac{1}{n} \sum_{i=1}^{n-1} \mu_i$. -/
theorem cycleMean_recursion_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    cycleMean n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), cycleMean i := by
  rw [cycleMean_def, cycleMoment_recursion hn le_rfl]
  rw [show Finset.Icc (1 : ℕ) 1 = {1} from rfl, Finset.sum_singleton]; simp [cycleMean_def]

/-- Recursive relation for `cycleMean` for $n \ge 2$:
$\mu_n = 1 + \frac{1}{n} \sum_{i=1}^{n-1} \mu_i$. -/
theorem cycleMean_recursion {n : ℕ} (hn : 2 ≤ n) :
    cycleMean n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), cycleMean i :=
  cycleMean_recursion_of_one_le (by omega)

private lemma sum_harmonicSum_Icc_pred {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), harmonicSum i = (n : ℝ) * (harmonicSum n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega : 1 ≤ m + 1)
    rw [show m + 1 - 1 = m by omega] at ih'
    rw [show m + 1 + 1 - 1 = m + 1 by omega, sum_Icc_one_succ, ih', harmonicSum_succ (m + 1)]
    have hm_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hm_ne ⊢; field_simp; ring

/-- The harmonic numbers $H_n$ satisfy the mean recursion for all $n \ge 1$. -/
theorem harmonicSum_satisfies_mean_recursion_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    harmonicSum n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), harmonicSum i := by
  rw [sum_harmonicSum_Icc_pred hn]
  have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- The harmonic numbers $H_n$ satisfy $H_n = 1 + \frac{1}{n}\sum_{i=1}^{n-1} H_i$ for $n \ge 2$. -/
theorem harmonicSum_satisfies_mean_recursion {n : ℕ} (hn : 2 ≤ n) :
    harmonicSum n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), harmonicSum i :=
  harmonicSum_satisfies_mean_recursion_of_one_le (by omega)

/-- Uniqueness characterization of $H_n$ as the unique sequence satisfying $u_1 = 1$ and
$u_n = 1 + \frac{1}{n} \sum_{i=1}^{n-1} u_i$ for $n \ge 2$. -/
theorem eq_harmonicSum_iff_mean_recursion {u : ℕ → ℝ} :
    (u 1 = 1 ∧ ∀ n, 2 ≤ n → u n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), u i) ↔
      ∀ n, 1 ≤ n → u n = harmonicSum n := by
  constructor
  · rintro ⟨hu1, hrec⟩ n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | _
      · simp [hu1]
      · have hn2 : 2 ≤ n := by omega
        rw [hrec n hn2, harmonicSum_satisfies_mean_recursion hn2]
        exact congrArg (1 + (1 / (n : ℝ)) * ·) (Finset.sum_congr rfl fun i hi ↦
          ih i (by rw [Finset.mem_Icc] at hi; omega) (Finset.mem_Icc.mp hi).1)
  · intro h
    refine ⟨by simp [h 1 le_rfl], fun n hn2 ↦ ?_⟩
    rw [h n (by omega), harmonicSum_satisfies_mean_recursion hn2]
    exact congrArg (1 + (1 / (n : ℝ)) * ·)
      (Finset.sum_congr rfl fun i hi ↦ (h i (Finset.mem_Icc.mp hi).1).symm)

/-- Single-equation uniqueness characterization of $H_n$: $u_n = 1 + \frac{1}{n}\sum_{i=1}^{n-1}
u_i$ holds for all $n \ge 1$ if and only if $u_n = H_n$ for all $n \ge 1$. -/
theorem eq_harmonicSum_iff_mean_recursion_of_one_le {u : ℕ → ℝ} :
    (∀ n, 1 ≤ n → u n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), u i) ↔
      ∀ n, 1 ≤ n → u n = harmonicSum n := by
  rw [← eq_harmonicSum_iff_mean_recursion]
  refine ⟨fun h ↦ ⟨by simpa using h 1 le_rfl, fun n hn2 ↦ h n (by omega)⟩,
    fun ⟨hu1, hrec⟩ n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | _
  · simpa using hu1
  · exact hrec n (by omega)

/-- Exact identity $\mu_n = H_n$ between the mean cycle count and the harmonic sum for all $n$. -/
theorem cycleMean_eq_harmonicSum (n : ℕ) : cycleMean n = harmonicSum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact eq_harmonicSum_iff_mean_recursion.mp ⟨cycleMean_one, fun _ hm ↦ cycleMean_recursion hm⟩
      n hn

@[simp] lemma cycleVar_zero : cycleVar 0 = 0 := by simp [cycleVar_def]

/-- Base value of the cycle-count variance at $n = 1$: $v_1 = 0$. -/
@[simp] theorem cycleVar_one : cycleVar 1 = 0 := by
  rw [cycleVar_def, cycleMoment_recursion le_rfl (by decide : 1 ≤ 2),
    cycleMoment_recursion le_rfl le_rfl]; simp

private lemma sum_harmonicSum_sq_Icc_pred {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), (harmonicSum i) ^ 2 =
      (n : ℝ) * (1 + (harmonicSum n - 1) ^ 2) - harmonicSum n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega : 1 ≤ m + 1)
    rw [show m + 1 - 1 = m by omega] at ih'
    rw [show m + 1 + 1 - 1 = m + 1 by omega, sum_Icc_one_succ, ih', harmonicSum_succ (m + 1)]
    have hm_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hm_ne ⊢; field_simp; ring

/-- Key quadratic harmonic sum identity:
$\frac{1}{n} \sum_{i=1}^{n-1} H_i^2 = 1 + (H_n - 1)^2 - \frac{H_n}{n}$ for all $n \ge 1$. -/
theorem avg_harmonicSum_sq_eq {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), (harmonicSum i) ^ 2 =
      1 + (harmonicSum n - 1) ^ 2 - harmonicSum n / (n : ℝ) := by
  rw [sum_harmonicSum_sq_Icc_pred hn]
  have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Recursive relation for the second cycle moment $d_n = \mu_{n,2}$ ($n \ge 1$):
$\mu_{n,2} = 2 H_n - 1 + \frac{1}{n} \sum_{i=1}^{n-1} \mu_{i,2}$. -/
theorem cycleMoment_two_recursion {n : ℕ} (hn : 1 ≤ n) :
    cycleMoment n 2 =
      2 * harmonicSum n - 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), cycleMoment i 2 := by
  rw [cycleMoment_recursion hn (by decide : 1 ≤ 2)]
  have hIcc : Finset.Icc (1 : ℕ) 2 = insert 1 {2} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
  have hc2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
  simp_rw [hc1, hc2, one_mul, ← Finset.mul_sum, ← cycleMean_def, cycleMean_eq_harmonicSum,
    sum_harmonicSum_Icc_pred hn]
  have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Recursive equation for the variance $v_n = \mathrm{Var}(N_n)$ for all $n \ge 1$:
$$v_n = 1 + \frac{1}{n} \sum_{i=1}^{n-1} v_i - \frac{H_n}{n}.$$ -/
theorem cycleVar_recursion {n : ℕ} (hn : 1 ≤ n) :
    cycleVar n =
      1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), cycleVar i - harmonicSum n / (n : ℝ) := by
  have hmean : cycleMoment n 1 = harmonicSum n := by rw [← cycleMean_def, cycleMean_eq_harmonicSum]
  have hdecomp : ∑ i ∈ Finset.Icc 1 (n - 1), cycleMoment i 2 =
      (∑ i ∈ Finset.Icc 1 (n - 1), cycleVar i) +
        ∑ i ∈ Finset.Icc 1 (n - 1), (harmonicSum i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cycleVar_def, ← cycleMean_def, cycleMean_eq_harmonicSum]; ring
  rw [cycleVar_def, hmean, cycleMoment_two_recursion hn, hdecomp, mul_add, avg_harmonicSum_sq_eq hn]
  ring

/-- Specialization of `cycleVar_recursion` to $n \ge 2$. -/
theorem cycleVar_recursion_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    cycleVar n =
      1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), cycleVar i - harmonicSum n / (n : ℝ) :=
  cycleVar_recursion (by omega)

private lemma sum_cycleVarSeq_Icc_pred {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), cycleVarSeq i =
      (n : ℝ) * (cycleVarSeq n - 1) + harmonicSum n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega : 1 ≤ m + 1)
    rw [show m + 1 - 1 = m by omega] at ih'
    rw [show m + 1 + 1 - 1 = m + 1 by omega, sum_Icc_one_succ, ih', cycleVarSeq_succ (m + 1),
      harmonicSum_succ (m + 1)]
    have hm_ne : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hm_ne ⊢; field_simp; ring

/-- The sequence $M_n = H_n - \sum_{i=1}^n i^{-2}$ satisfies the variance recursion for $n \ge 1$.
-/
theorem cycleVarSeq_satisfies_var_recursion {n : ℕ} (hn : 1 ≤ n) :
    cycleVarSeq n =
      1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), cycleVarSeq i -
        harmonicSum n / (n : ℝ) := by
  rw [sum_cycleVarSeq_Icc_pred hn]
  have _ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Specialization of `cycleVarSeq_satisfies_var_recursion` to $n \ge 2$. -/
theorem cycleVarSeq_satisfies_var_recursion_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    cycleVarSeq n =
      1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), cycleVarSeq i -
        harmonicSum n / (n : ℝ) :=
  cycleVarSeq_satisfies_var_recursion (by omega)

/-- Uniqueness characterization of $M_n = H_n - \sum_{i=1}^n i^{-2}$ as the unique sequence
satisfying $v_1 = 0$ and $v_n = 1 + \frac{1}{n} \sum_{i=1}^{n-1} v_i - \frac{H_n}{n}$ for
$n \ge 2$. -/
theorem eq_cycleVarSeq_iff_var_recursion {v : ℕ → ℝ} :
    (v 1 = 0 ∧ ∀ n, 2 ≤ n →
        v n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), v i - harmonicSum n / (n : ℝ)) ↔
      ∀ n, 1 ≤ n → v n = cycleVarSeq n := by
  constructor
  · rintro ⟨hv1, hrec⟩ n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le hn with rfl | _
      · simp [hv1]
      · have hn2 : 2 ≤ n := by omega
        rw [hrec n hn2, cycleVarSeq_satisfies_var_recursion_of_two_le hn2]; congr 3
        exact Finset.sum_congr rfl fun i hi ↦
          ih i (by rw [Finset.mem_Icc] at hi; omega) (Finset.mem_Icc.mp hi).1
  · intro h
    refine ⟨by simp [h 1 le_rfl], fun n hn2 ↦ ?_⟩
    rw [h n (by omega), cycleVarSeq_satisfies_var_recursion_of_two_le hn2]; congr 3
    exact Finset.sum_congr rfl fun i hi ↦ (h i (Finset.mem_Icc.mp hi).1).symm

/-- Single-equation uniqueness characterization of $M_n$: $v_n = 1 + \frac{1}{n} \sum_{i=1}^{n-1}
v_i - \frac{H_n}{n}$ holds for all $n \ge 1$ if and only if $v_n = M_n$ for all $n \ge 1$. -/
theorem eq_cycleVarSeq_iff_var_recursion_of_one_le {v : ℕ → ℝ} :
    (∀ n, 1 ≤ n →
        v n = 1 + (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1), v i - harmonicSum n / (n : ℝ)) ↔
      ∀ n, 1 ≤ n → v n = cycleVarSeq n := by
  rw [← eq_cycleVarSeq_iff_var_recursion]
  refine ⟨fun h ↦ ⟨by simpa using h 1 le_rfl, fun n hn2 ↦ h n (by omega)⟩,
    fun ⟨hv1, hrec⟩ n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | _
  · simpa using hv1
  · exact hrec n (by omega)

/-- Closed-form variance identity $v_n = H_n - \sum_{i=1}^n \frac{1}{i^2}$ for all $n \ge 1$. -/
theorem cycleVar_eq_cycleVarSeq {n : ℕ} (hn : 1 ≤ n) : cycleVar n = cycleVarSeq n :=
  eq_cycleVarSeq_iff_var_recursion_of_one_le.mp (fun _ hm ↦ cycleVar_recursion hm) n hn

/-! ### 6. Concrete Benchmark Evaluations -/

/-- The expected number of cycles in a uniform random permutation of $2$ elements is $3 / 2$. -/
theorem cycleMean_two : cycleMean 2 = 3 / 2 := by
  rw [cycleMean_eq_harmonicSum, harmonicSum_succ 1, harmonicSum_one]; norm_num

/-- The expected number of cycles in a uniform random permutation of $3$ elements is $11 / 6$. -/
theorem cycleMean_three : cycleMean 3 = 11 / 6 := by
  rw [cycleMean_eq_harmonicSum, harmonicSum_succ 2, harmonicSum_succ 1, harmonicSum_one]; norm_num

/-- The variance of the cycle count for $n = 2$ is $1 / 4$. -/
theorem cycleVar_two : cycleVar 2 = 1 / 4 := by
  rw [cycleVar_eq_cycleVarSeq (by decide : 1 ≤ 2), cycleVarSeq_succ 1, cycleVarSeq_one]; norm_num

/-- The variance of the cycle count for $n = 3$ is $17 / 36$. -/
theorem cycleVar_three : cycleVar 3 = 17 / 36 := by
  rw [cycleVar_eq_cycleVarSeq (by decide : 1 ≤ 3), cycleVarSeq_succ 2, cycleVarSeq_succ 1,
    cycleVarSeq_one]; norm_num

/-- The second moment $\mu_{2,2} = \mathbb{E}[N_2^2]$ equals $5 / 2$. -/
theorem cycleMoment_two_two : cycleMoment 2 2 = 5 / 2 := by
  have hvar := cycleVar_def 2; have hm := cycleMean_two
  rw [cycleMean_def] at hm; rw [cycleVar_two, hm] at hvar; linarith

/-- The second moment $\mu_{3,2} = \mathbb{E}[N_3^2]$ equals $23 / 6$. -/
theorem cycleMoment_three_two : cycleMoment 3 2 = 23 / 6 := by
  have hvar := cycleVar_def 3; have hm := cycleMean_three
  rw [cycleMean_def] at hm; rw [cycleVar_three, hm] at hvar; linarith

end Papers.arxiv_2012_10896
