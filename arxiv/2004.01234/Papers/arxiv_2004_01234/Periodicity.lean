module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. McCarthy, "The Ergodic Theorem for
   Random Walks on Finite Quantum Groups", arXiv:2004.01234 (v2),
   https://arxiv.org/abs/2004.01234, DOI: https://doi.org/10.1080/00927872.2021.1908551.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.MarkovErgodic.CyclicPartition
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2004_01234.Irreducibility
public import Papers.arxiv_2004_01234.SpectralAndDuals

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Periodicity, Cyclic Partitions, and the Ergodic Theorem on Finite Quantum Groups

This module formalizes Section 4 (Subsections 4.1 and 4.2) of J. P. McCarthy, *"The Ergodic Theorem
for Random Walks on Finite Quantum Groups"*, `arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021,
3850--3871), under standard Lean axioms.

On a finite quantum group function algebra $A = F(G)$ (`[CStarHopfAlgebra A] [PartialOrder A]
[StarOrderedRing A] [FiniteDimensional ℂ A]`), we formalize $T_\nu$-cyclic partitions of unity
(`IsCyclicPartition`), periodic quantum random walks (`IsPeriodicWalk`), and walk period
(`walkPeriod`), together with Fagnola--Pellicer's shift equivalence $T_\nu(p_i) = p_{i-1}$, the
maximal cyclic partition realization of period $d = |\sigma(T_\nu) \cap \mathbb{T}|$, cyclic
reindexing and Haar equipartition $\int_G p_i = d^{-1}$, McCarthy's Cesàro/Cayley squeeze proof
that $p_0$ is a group-like projection, the cocommutative $\widehat{S_3}$ periodic random walk whose
identity projection $\chi_{\langle (0\ 1)\rangle}$ is a non-normal quasi-subgroup, the main
ergodic theorem characterizing ergodicity by the absence of support on proper quasi-subgroups and
their cyclic cosets, and the ergodicity corollary for faithful states.

## Main declarations

- `Papers.arxiv_2004_01234.IsCyclicPartition`, `Papers.arxiv_2004_01234.IsPeriodicWalk`,
  `Papers.arxiv_2004_01234.walkPeriod`,
  `Papers.arxiv_2004_01234.isCyclicPartition_iff_forall_stochasticOperator_eq`,
  `Papers.arxiv_2004_01234.stochasticOperator_pow_isCyclicPartition`.
- `Papers.arxiv_2004_01234.zmodFourOddCosetState`,
  `Papers.arxiv_2004_01234.zmodFourCosetPartition`,
  `Papers.arxiv_2004_01234.erratum_cyclicPartition_corner_eq_counterexample`.
- `Papers.arxiv_2004_01234.walkPeriod_eq_peripheralPeriod`,
  `Papers.arxiv_2004_01234.isPeriodicWalk_iff_not_isErgodicWalk`,
  `Papers.arxiv_2004_01234.exists_isCyclicPartition_of_isPeriodicWalk`.
- `Papers.arxiv_2004_01234.haarState_isCyclicPartition_eq_inv`,
  `Papers.arxiv_2004_01234.existsUnique_counit_eq_one_of_isProjPartitionOfUnity`,
  `Papers.arxiv_2004_01234.exists_reindex_isCyclicPartition_counit_and_apply`,
  `Papers.arxiv_2004_01234.isGroupLikeProj_zero_of_isCyclicPartition`.
- `Papers.arxiv_2004_01234.symmThreePermRep`, `Papers.arxiv_2004_01234.symmThreeCyclicVec`,
  `Papers.arxiv_2004_01234.symmThreePermState`,
  `Papers.arxiv_2004_01234.symmThreeCyclicPartition`,
  `Papers.arxiv_2004_01234.isCyclicPartition_symmThreeCyclicPartition`.
- `Papers.arxiv_2004_01234.IsSupportedOnCyclicCosetOfProperQuasiSubgroup`,
  `Papers.arxiv_2004_01234.isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset`,
  `Papers.arxiv_2004_01234.isErgodicWalk_of_isFaithful`.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`, Section 4, `main.tex:520-689`):
  - §4 Definition 4.1 (`main.tex:526-530`) and Fagnola--Pellicer Proposition 4.1 (`main.tex:531`):
    `IsCyclicPartition`, `IsPeriodicWalk`, `walkPeriod`,
    `isCyclicPartition_iff_forall_stochasticOperator_eq`,
    `stochasticOperator_pow_isCyclicPartition`,
    `stochasticOperator_pow_period_isCyclicPartition`,
    `stochasticOperator_convPow_period_isCyclicPartition`.
  - §4 Definition 4.1 corner-image counterexample (`main.tex:528`): `zmodFourOddCosetState`,
    `zmodFourCosetPartition`, `erratum_cyclicPartition_corner_eq_counterexample`.
  - §4 Proposition 4.2 (`main.tex:532-536`): `walkPeriod_eq_peripheralPeriod`,
    `isPeriodicWalk_iff_not_isErgodicWalk`, `exists_isCyclicPartition_of_isPeriodicWalk`.
  - §4 Proposition 4.3 (`main.tex:538-575`): `haarState_isCyclicPartition_eq_inv`,
    `existsUnique_counit_eq_one_of_isProjPartitionOfUnity`,
    `exists_reindex_isCyclicPartition_counit_and_apply`.
  - §4 Theorem 4.4 (`main.tex:581-625`, Eq. (12)): `isGroupLikeProj_zero_of_isCyclicPartition`.
  - §4.1 Cocommutative Example (`main.tex:629-655`): `symmThreePermRep`, `symmThreeCyclicVec`,
    `symmThreePermState`, `symmThreePermState_mem_stateSpace`, `symmThreePermState_apply_single`,
    `isIrreducibleWalk_symmThreePermState`, `symmThreeCyclicPartition`,
    `isCyclicPartition_symmThreeCyclicPartition`.
  - §4.1 Definition 4.5 (`main.tex:657-659`) and §4.2 Main Theorem 4.6 (`main.tex:664-682`),
    Corollary 4.7 (`main.tex:684-689`): `IsSupportedOnCyclicCosetOfProperQuasiSubgroup`,
    `isSupportedOnCyclicCosetOfProperQuasiSubgroup_witness_props`,
    `isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset`,
    `isErgodicWalk_of_isFaithful`.

## Formalization notes

- Section 4, Definition 4.1 (`main.tex:528`): prints the corner-image equality
  $T_\nu(p_i F(G) p_i) = p_{i-1} F(G) p_{i-1}$ instead of Fagnola and Pellicer's inclusion
  $T_\nu(p_i F(G) p_i) \subseteq p_{i-1} F(G) p_{i-1}$. On $G = \mathbb{Z}/4\mathbb{Z}$ with
  $\nu = \frac{1}{2}(\delta_1 + \delta_3)$ and the two-coset partition $p_0 = \delta_0 + \delta_2$,
  $p_1 = \delta_1 + \delta_3$, the walk is irreducible and $T_\nu(p_i) = p_{i-1}$, but
  $T_\nu(p_1 F(G) p_1) \subsetneq p_0 F(G) p_0$ (and no partition of unity satisfies corner-image
  equality); see `erratum_cyclicPartition_corner_eq_counterexample`.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace MonoidAlgebra TensorProduct

/-! ### Cyclic Partitions of Unity, Periodicity, and Shift Equivalence -/

section CyclicPartitionDefs

variable {A : Type*} [CStarHopfAlgebra A]

/-- A partition of unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ of $*$-projections in $F(G)$ is
*$T_\nu$-cyclic* if $T_\nu(p_i F(G) p_i) \subseteq p_{i-1} F(G) p_{i-1}$ for every
$i \in \mathbb{Z}/d\mathbb{Z}$. -/
def IsCyclicPartition (ν : WeakDual ℂ A) {d : ℕ} [NeZero d] (p : ZMod d → A) : Prop :=
  (stochasticOperator ν).IsCyclicProjPartition p

theorem isCyclicPartition_def (ν : WeakDual ℂ A) {d : ℕ} [NeZero d] (p : ZMod d → A) :
    IsCyclicPartition ν p = (stochasticOperator ν).IsCyclicProjPartition p := by
  rfl

@[simp, grind =]
theorem isCyclicPartition_iff {ν : WeakDual ℂ A} {d : ℕ} [NeZero d] {p : ZMod d → A} :
    IsCyclicPartition ν p ↔ (stochasticOperator ν).IsCyclicProjPartition p := by
  rfl

/-- A random walk driven by $\nu$ is *periodic* if there exists a $T_\nu$-cyclic partition of
unity of size $d \ge 2$. -/
def IsPeriodicWalk (ν : WeakDual ℂ A) : Prop :=
  ∃ (d : ℕ) (_ : NeZero d) (p : ZMod d → A), 2 ≤ d ∧ IsCyclicPartition ν p

theorem isPeriodicWalk_def (ν : WeakDual ℂ A) :
    IsPeriodicWalk ν =
      ∃ (d : ℕ) (_ : NeZero d) (p : ZMod d → A), 2 ≤ d ∧ IsCyclicPartition ν p := by
  rfl

@[simp, grind =]
theorem isPeriodicWalk_iff {ν : WeakDual ℂ A} :
    IsPeriodicWalk ν ↔
      ∃ (d : ℕ) (_ : NeZero d) (p : ZMod d → A), 2 ≤ d ∧ IsCyclicPartition ν p := by
  rfl

/-- The *period* of a random walk driven by $\nu$, defined as the supremum of all $d \ge 1$
admitting a $T_\nu$-cyclic partition of unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$. -/
def walkPeriod (ν : WeakDual ℂ A) : ℕ :=
  sSup {d : ℕ | ∃ (_ : NeZero d) (p : ZMod d → A), IsCyclicPartition ν p}

theorem walkPeriod_def (ν : WeakDual ℂ A) :
    walkPeriod ν = sSup {d : ℕ | ∃ (_ : NeZero d) (p : ZMod d → A), IsCyclicPartition ν p} := by
  rfl

/-- For a state $\nu \in M_p(G)$, a partition of unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ of
$*$-projections is $T_\nu$-cyclic if and only if $T_\nu(p_i) = p_{i-1}$ for all
$i \in \mathbb{Z}/d\mathbb{Z}$. -/
theorem isCyclicPartition_iff_forall_stochasticOperator_eq [PartialOrder A] [StarOrderedRing A]
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) {d : ℕ} [NeZero d] {p : ZMod d → A}
    (hp : CStarAlgebra.IsProjPartitionOfUnity p) :
    IsCyclicPartition ν p ↔ ∀ i : ZMod d, stochasticOperator ν (p i) = p (i - 1) :=
  LinearMap.IsCyclicProjPartition.iff_forall_apply_eq (isSchwarzMap_stochasticOperator hν) hp

/-- Iterated cyclic shift $T_\nu^k(p_i) = p_{i-k}$ along a $T_\nu$-cyclic partition of unity. -/
theorem stochasticOperator_pow_isCyclicPartition [PartialOrder A] [StarOrderedRing A]
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) {d : ℕ} [NeZero d] {p : ZMod d → A}
    (hp : IsCyclicPartition ν p) (k : ℕ) (i : ZMod d) :
    ((stochasticOperator ν) ^ k) (p i) = p (i - (k : ZMod d)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih,
        (isCyclicPartition_iff_forall_stochasticOperator_eq hν hp.1).mp hp (i - (k : ZMod d)),
        Nat.cast_add, Nat.cast_one, sub_sub]

/-- Each projection $p_i$ in a $T_\nu$-cyclic partition of unity of size $d$ is invariant under
$T_\nu^d$. -/
theorem stochasticOperator_pow_period_isCyclicPartition [PartialOrder A] [StarOrderedRing A]
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) {d : ℕ} [NeZero d] {p : ZMod d → A}
    (hp : IsCyclicPartition ν p) (i : ZMod d) :
    ((stochasticOperator ν) ^ d) (p i) = p i := by
  rw [stochasticOperator_pow_isCyclicPartition hν hp d i, ZMod.natCast_self, sub_zero]

/-- Each projection $p_i$ in a $T_\nu$-cyclic partition of unity of size $d$ is harmonic for
$T_{\nu^{\star d}}$. -/
theorem stochasticOperator_convPow_period_isCyclicPartition [PartialOrder A] [StarOrderedRing A]
    [FiniteDimensional ℂ A] {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) {d : ℕ} [NeZero d]
    {p : ZMod d → A} (hp : IsCyclicPartition ν p) (i : ZMod d) :
    stochasticOperator (ν.convPow d) (p i) = p i := by
  rw [← stochasticOperator_pow_eq_convPow, stochasticOperator_pow_period_isCyclicPartition hν hp i]

end CyclicPartitionDefs

/-! ### Counterexample: Corner-Image Equality vs. Inclusion -/

section CornerEqualityCounterexample

/-- Uniform state $\nu = \frac{1}{2}(\delta_1 + \delta_3)$ on $F(\mathbb{Z}/4\mathbb{Z})$. -/
def zmodFourOddCosetState : WeakDual ℂ (GroupFunctionAlgebra (Multiplicative (ZMod 4))) :=
  StrongDual.toWeakDual
    ({ toFun := fun f ↦ (1 / 2 : ℂ) * (f (Multiplicative.ofAdd 1) + f (Multiplicative.ofAdd 3))
       map_add' := fun f g ↦ by simp only [GroupFunctionAlgebra.add_apply]; ring
       map_smul' := fun c f ↦ by
         simp only [GroupFunctionAlgebra.smul_apply, RingHom.id_apply]; ring } :
      GroupFunctionAlgebra (Multiplicative (ZMod 4)) →ₗ[ℂ] ℂ).toContinuousLinearMap

theorem zmodFourOddCosetState_def :
    zmodFourOddCosetState =
      StrongDual.toWeakDual
        ({ toFun := fun f ↦
            (1 / 2 : ℂ) * (f (Multiplicative.ofAdd 1) + f (Multiplicative.ofAdd 3))
           map_add' := fun f g ↦ by simp only [GroupFunctionAlgebra.add_apply]; ring
           map_smul' := fun c f ↦ by
             simp only [GroupFunctionAlgebra.smul_apply, RingHom.id_apply]; ring } :
          GroupFunctionAlgebra (Multiplicative (ZMod 4)) →ₗ[ℂ] ℂ).toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem zmodFourOddCosetState_apply (f : GroupFunctionAlgebra (Multiplicative (ZMod 4))) :
    zmodFourOddCosetState f =
      (1 / 2 : ℂ) * (f (Multiplicative.ofAdd 1) + f (Multiplicative.ofAdd 3)) := by
  rfl

/-- Two-coset projection partition $p_0 = \delta_0 + \delta_2$, $p_1 = \delta_1 + \delta_3$ on
$F(\mathbb{Z}/4\mathbb{Z})$. -/
def zmodFourCosetPartition (i : ZMod 2) : GroupFunctionAlgebra (Multiplicative (ZMod 4)) :=
  if i = 0 then
    GroupFunctionAlgebra.delta (Multiplicative.ofAdd 0) +
      GroupFunctionAlgebra.delta (Multiplicative.ofAdd 2)
  else
    GroupFunctionAlgebra.delta (Multiplicative.ofAdd 1) +
      GroupFunctionAlgebra.delta (Multiplicative.ofAdd 3)

private lemma zmodTwo_eq (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i; decide

private lemma zmodFour_eq (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a; decide

private lemma zmodFourCosetPartition_zero :
    zmodFourCosetPartition 0 =
      GroupFunctionAlgebra.delta (Multiplicative.ofAdd 0) +
        GroupFunctionAlgebra.delta (Multiplicative.ofAdd 2) := by
  simp [zmodFourCosetPartition]

private lemma zmodFourCosetPartition_one :
    zmodFourCosetPartition 1 =
      GroupFunctionAlgebra.delta (Multiplicative.ofAdd 1) +
        GroupFunctionAlgebra.delta (Multiplicative.ofAdd 3) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmodFourCosetPartition, h10]

private lemma delta_ofAdd_apply (a b : ZMod 4) :
    GroupFunctionAlgebra.delta (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) =
      if b = a then (1 : ℂ) else 0 := by
  simp [GroupFunctionAlgebra.delta_apply]

private lemma sum_multiplicative_zmodFour {M : Type*} [AddCommMonoid M]
    (F : Multiplicative (ZMod 4) → M) :
    ∑ x : Multiplicative (ZMod 4), F x =
      F (Multiplicative.ofAdd 0) + F (Multiplicative.ofAdd 1) +
        F (Multiplicative.ofAdd 2) + F (Multiplicative.ofAdd 3) := by
  have heq : (Finset.univ : Finset (Multiplicative (ZMod 4))) =
      {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
        Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} := by
    ext x
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective x
    rcases zmodFour_eq a with rfl | rfl | rfl | rfl <;> simp
  have h0 : Multiplicative.ofAdd (0 : ZMod 4) ∉
      ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} : Finset _) := by
    decide
  have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∉
      ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} : Finset _) := by decide
  have h2 : Multiplicative.ofAdd (2 : ZMod 4) ∉ ({Multiplicative.ofAdd 3} : Finset _) := by
    decide
  rw [heq, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_singleton]
  simp only [add_assoc]

private lemma zmodFourOddCosetState_mem_stateSpace :
    zmodFourOddCosetState ∈
      TauCeti.stateSpace (GroupFunctionAlgebra (Multiplicative (ZMod 4))) := by
  rw [TauCeti.mem_stateSpace_iff]
  refine ⟨fun f hf ↦ ?_, le_antisymm ?_ ?_⟩
  · have hf' := GroupFunctionAlgebra.nonneg_iff.mp hf
    have hhalf : (0 : ℂ) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by norm_num)
    rw [zmodFourOddCosetState_apply]
    exact mul_nonneg hhalf (add_nonneg (hf' _) (hf' _))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    change ‖zmodFourOddCosetState f‖ ≤ 1 * ‖f‖
    rw [zmodFourOddCosetState_apply, norm_mul, one_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf, GroupFunctionAlgebra.norm_def]
    have h1 : ‖f (Multiplicative.ofAdd 1)‖ ≤ ‖(⇑f : Multiplicative (ZMod 4) → ℂ)‖ :=
      norm_le_pi_norm (⇑f) _
    have h3 : ‖f (Multiplicative.ofAdd 3)‖ ≤ ‖(⇑f : Multiplicative (ZMod 4) → ℂ)‖ :=
      norm_le_pi_norm (⇑f) _
    linarith [norm_add_le (f (Multiplicative.ofAdd 1)) (f (Multiplicative.ofAdd 3))]
  · have h1 : (1 : ℂ) = zmodFourOddCosetState 1 := by
      rw [zmodFourOddCosetState_apply, GroupFunctionAlgebra.one_apply,
        GroupFunctionAlgebra.one_apply]
      norm_num
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖WeakDual.toStrongDual zmodFourOddCosetState 1‖ := by rw [h1]; rfl
      _ ≤ ‖WeakDual.toStrongDual zmodFourOddCosetState‖ *
            ‖(1 : GroupFunctionAlgebra (Multiplicative (ZMod 4)))‖ :=
          (WeakDual.toStrongDual zmodFourOddCosetState).le_opNorm 1
      _ = ‖WeakDual.toStrongDual zmodFourOddCosetState‖ := by rw [norm_one, mul_one]

private lemma zmodFourOddCosetState_delta (a : ZMod 4) :
    zmodFourOddCosetState (GroupFunctionAlgebra.delta (Multiplicative.ofAdd a)) =
      if a = 1 ∨ a = 3 then (1 / 2 : ℂ) else 0 := by
  rw [zmodFourOddCosetState_apply, delta_ofAdd_apply, delta_ofAdd_apply]
  rcases zmodFour_eq a with rfl | rfl | rfl | rfl <;>
    simp [show (1 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (0 : ZMod 4) ≠ 1 by decide, show (0 : ZMod 4) ≠ 3 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (1 : ZMod 4) ≠ 3 by decide,
      show (1 : ZMod 4) ≠ 2 by decide, show (3 : ZMod 4) ≠ 2 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, show (2 : ZMod 4) ≠ 3 by decide]

private lemma stochasticOperator_zmodFourOddCosetState_apply
    (f : GroupFunctionAlgebra (Multiplicative (ZMod 4))) (y : Multiplicative (ZMod 4)) :
    stochasticOperator zmodFourOddCosetState f y =
      (1 / 2 : ℂ) *
        (f (Multiplicative.ofAdd 1 * y) + f (Multiplicative.ofAdd 3 * y)) := by
  rw [stochasticOperator_eq_markovSlice, CStarHopfAlgebra.markovSlice_groupFunctionAlgebra_apply,
    sum_multiplicative_zmodFour]
  simp only [zmodFourOddCosetState_delta,
    show ¬ ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) by decide,
    show ¬ ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) by decide,
    true_or, or_true, ite_true, ite_false, zero_mul, zero_add, add_zero]
  ring

private lemma stochasticOperator_zmodFourOddCosetState_delta (a : ZMod 4) :
    stochasticOperator zmodFourOddCosetState
        (GroupFunctionAlgebra.delta (Multiplicative.ofAdd a)) =
      (1 / 2 : ℂ) • (GroupFunctionAlgebra.delta (Multiplicative.ofAdd (a - 1)) +
        GroupFunctionAlgebra.delta (Multiplicative.ofAdd (a - 3))) := by
  apply GroupFunctionAlgebra.ext; intro y
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective y
  rw [stochasticOperator_zmodFourOddCosetState_apply, GroupFunctionAlgebra.smul_apply,
    GroupFunctionAlgebra.add_apply, ← ofAdd_add, ← ofAdd_add,
    delta_ofAdd_apply, delta_ofAdd_apply, delta_ofAdd_apply, delta_ofAdd_apply]
  have h1 : (1 + b = a) ↔ (b = a - 1) := ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by subst h; ring⟩
  have h3 : (3 + b = a) ↔ (b = a - 3) := ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by subst h; ring⟩
  simp only [h1, h3]

private lemma stochasticOperator_zmodFourOddCosetState_shift_two
    (f : GroupFunctionAlgebra (Multiplicative (ZMod 4))) (y : Multiplicative (ZMod 4)) :
    stochasticOperator zmodFourOddCosetState f (y * Multiplicative.ofAdd 2) =
      stochasticOperator zmodFourOddCosetState f y := by
  rw [stochasticOperator_zmodFourOddCosetState_apply,
    stochasticOperator_zmodFourOddCosetState_apply]
  have h1 : Multiplicative.ofAdd (1 : ZMod 4) * (y * Multiplicative.ofAdd 2) =
      Multiplicative.ofAdd 3 * y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]; ring
  have h3 : Multiplicative.ofAdd (3 : ZMod 4) * (y * Multiplicative.ofAdd 2) =
      Multiplicative.ofAdd 1 * y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    have h4 : (3 : ZMod 4) + 2 = 1 := by decide
    rw [← add_assoc, add_comm (3 : ZMod 4) (Multiplicative.toAdd y), add_assoc, h4,
      add_comm (Multiplicative.toAdd y) 1]
  rw [h1, h3, add_comm]

private lemma zmodFourCosetPartition_isProjPartitionOfUnity :
    CStarAlgebra.IsProjPartitionOfUnity zmodFourCosetPartition := by
  have hd (a : ZMod 4) : IsStarProjection (GroupFunctionAlgebra.delta (Multiplicative.ofAdd a)) :=
    GroupFunctionAlgebra.isStarProjection_delta _
  have horth {a b : ZMod 4} (hab : a ≠ b) :
      GroupFunctionAlgebra.delta (Multiplicative.ofAdd a) *
        GroupFunctionAlgebra.delta (Multiplicative.ofAdd b) = 0 :=
    GroupFunctionAlgebra.delta_mul_of_ne fun h ↦ hab (Multiplicative.ofAdd.injective h)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rcases zmodTwo_eq i with rfl | rfl
    · rw [zmodFourCosetPartition_zero]; exact (hd 0).add (hd 2) (horth (by decide))
    · rw [zmodFourCosetPartition_one]; exact (hd 1).add (hd 3) (horth (by decide))
  · rcases zmodTwo_eq i with rfl | rfl
    · intro h0
      have hev := congrArg (fun f : GroupFunctionAlgebra (Multiplicative (ZMod 4)) ↦
        f (Multiplicative.ofAdd 0)) h0
      rw [zmodFourCosetPartition_zero, GroupFunctionAlgebra.add_apply,
        GroupFunctionAlgebra.zero_apply, delta_ofAdd_apply, delta_ofAdd_apply] at hev
      simp [show (0 : ZMod 4) ≠ 2 by decide] at hev
    · intro h0
      have hev := congrArg (fun f : GroupFunctionAlgebra (Multiplicative (ZMod 4)) ↦
        f (Multiplicative.ofAdd 1)) h0
      rw [zmodFourCosetPartition_one, GroupFunctionAlgebra.add_apply,
        GroupFunctionAlgebra.zero_apply, delta_ofAdd_apply, delta_ofAdd_apply] at hev
      simp [show (1 : ZMod 4) ≠ 3 by decide] at hev
  · rcases zmodTwo_eq i with rfl | rfl <;> rcases zmodTwo_eq j with rfl | rfl
    · exact absurd rfl hij
    · rw [zmodFourCosetPartition_zero, zmodFourCosetPartition_one, add_mul, mul_add, mul_add,
        horth (by decide), horth (by decide), horth (by decide), horth (by decide)]
      simp
    · rw [zmodFourCosetPartition_one, zmodFourCosetPartition_zero, add_mul, mul_add, mul_add,
        horth (by decide), horth (by decide), horth (by decide), horth (by decide)]
      simp
    · exact absurd rfl hij
  · have hsum2 : ∑ i : ZMod 2, zmodFourCosetPartition i =
        zmodFourCosetPartition 0 + zmodFourCosetPartition 1 := by
      have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
        ext i; rcases zmodTwo_eq i with rfl | rfl <;> simp
      rw [hu, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rw [hsum2, zmodFourCosetPartition_zero, zmodFourCosetPartition_one,
      ← GroupFunctionAlgebra.sum_delta, sum_multiplicative_zmodFour]
    abel

/-- Concrete counterexample to the corner-image equality $T_\nu(p_i F(G) p_i) = p_{i-1} F(G)
p_{i-1}$: on $G = \mathbb{Z}/4\mathbb{Z}$, $\nu = \frac{1}{2}(\delta_1 + \delta_3)$ drives an
irreducible non-ergodic random walk for which $p_0 = \delta_0 + \delta_2$, $p_1 = \delta_1 +
\delta_3$ is a $T_\nu$-cyclic partition of unity satisfying $T_\nu(p_i) = p_{i-1}$, yet
$T_\nu(p_1 F(G) p_1) \neq p_0 F(G) p_0$, and in fact no partition of unity of $*$-projections on
$F(\mathbb{Z}/4\mathbb{Z})$ satisfies corner-image equality under $T_\nu$. -/
theorem erratum_cyclicPartition_corner_eq_counterexample :
    zmodFourOddCosetState ∈ TauCeti.stateSpace (GroupFunctionAlgebra (Multiplicative (ZMod 4))) ∧
      IsIrreducibleWalk zmodFourOddCosetState ∧
      ¬ IsErgodicWalk zmodFourOddCosetState ∧
      IsCyclicPartition zmodFourOddCosetState zmodFourCosetPartition ∧
      (∀ i : ZMod 2, stochasticOperator zmodFourOddCosetState (zmodFourCosetPartition i) =
        zmodFourCosetPartition (i - 1)) ∧
      stochasticOperator zmodFourOddCosetState ''
          {x | zmodFourCosetPartition 1 * x * zmodFourCosetPartition 1 = x} ≠
        {y | zmodFourCosetPartition 0 * y * zmodFourCosetPartition 0 = y} ∧
      ∀ (d : ℕ) [NeZero d] (q : ZMod d → GroupFunctionAlgebra (Multiplicative (ZMod 4))),
        CStarAlgebra.IsProjPartitionOfUnity q →
        ¬ ∀ i : ZMod d,
          stochasticOperator zmodFourOddCosetState '' {x | q i * x * q i = x} =
            {y | q (i - 1) * y * q (i - 1) = y} := by
  have hmem := zmodFourOddCosetState_mem_stateSpace
  have hIrr : IsIrreducibleWalk zmodFourOddCosetState := by
    rw [isIrreducibleWalk_groupFunctionAlgebra_iff_closure_eq_top hmem, eq_top_iff]
    intro g _
    have hg1 : Multiplicative.ofAdd (1 : ZMod 4) ∈
        {x : Multiplicative (ZMod 4) |
          zmodFourOddCosetState (GroupFunctionAlgebra.delta x) ≠ 0} := by
      rw [Set.mem_ofPred_eq, zmodFourOddCosetState_delta]
      norm_num
    have hpow_mem (k : ℕ) : (Multiplicative.ofAdd (1 : ZMod 4)) ^ k ∈
        Subgroup.closure {x : Multiplicative (ZMod 4) |
          zmodFourOddCosetState (GroupFunctionAlgebra.delta x) ≠ 0} :=
      Subgroup.pow_mem _ (Subgroup.subset_closure hg1) k
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    rcases zmodFour_eq a with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact hpow_mem 1
    · simpa [← ofAdd_nsmul] using hpow_mem 2
    · simpa [← ofAdd_nsmul] using hpow_mem 3
  have hshift : ∀ i : ZMod 2,
      stochasticOperator zmodFourOddCosetState (zmodFourCosetPartition i) =
        zmodFourCosetPartition (i - 1) := by
    intro i; rcases zmodTwo_eq i with rfl | rfl
    · have h01 : (0 : ZMod 2) - 1 = 1 := by decide
      rw [h01, zmodFourCosetPartition_zero, zmodFourCosetPartition_one, map_add,
        stochasticOperator_zmodFourOddCosetState_delta,
        stochasticOperator_zmodFourOddCosetState_delta]
      have hs01 : (0 : ZMod 4) - 1 = 3 := by decide
      have hs03 : (0 : ZMod 4) - 3 = 1 := by decide
      have hs21 : (2 : ZMod 4) - 1 = 1 := by decide
      have hs23 : (2 : ZMod 4) - 3 = 3 := by decide
      rw [hs01, hs03, hs21, hs23]; module
    · have h10 : (1 : ZMod 2) - 1 = 0 := by decide
      rw [h10, zmodFourCosetPartition_one, zmodFourCosetPartition_zero, map_add,
        stochasticOperator_zmodFourOddCosetState_delta,
        stochasticOperator_zmodFourOddCosetState_delta]
      have hs11 : (1 : ZMod 4) - 1 = 0 := by decide
      have hs13 : (1 : ZMod 4) - 3 = 2 := by decide
      have hs31 : (3 : ZMod 4) - 1 = 2 := by decide
      have hs33 : (3 : ZMod 4) - 3 = 0 := by decide
      rw [hs11, hs13, hs31, hs33]; module
  have hcyc : IsCyclicPartition zmodFourOddCosetState zmodFourCosetPartition :=
    (isCyclicPartition_iff_forall_stochasticOperator_eq hmem
      zmodFourCosetPartition_isProjPartitionOfUnity).mpr hshift
  have hnot_erg : ¬ IsErgodicWalk zmodFourOddCosetState := by
    intro herg
    have hlim := ((isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow
      zmodFourOddCosetState).mp herg) (zmodFourCosetPartition 0)
    have hsub : Tendsto (fun k : ℕ ↦
        ((stochasticOperator zmodFourOddCosetState) ^ (2 * k)) (zmodFourCosetPartition 0)) atTop
        (𝓝 (CStarHopfAlgebra.haarState _ (zmodFourCosetPartition 0) • (1 : _))) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
    have hconst : (fun k : ℕ ↦
        ((stochasticOperator zmodFourOddCosetState) ^ (2 * k)) (zmodFourCosetPartition 0)) =
        fun _ ↦ zmodFourCosetPartition 0 := funext fun k ↦ by
      rw [stochasticOperator_pow_isCyclicPartition hmem hcyc (2 * k) 0]
      have h2k : ((2 * k : ℕ) : ZMod 2) = 0 := by
        push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
      rw [h2k, sub_zero]
    rw [hconst] at hsub
    have heq : zmodFourCosetPartition 0 =
        CStarHopfAlgebra.haarState _ (zmodFourCosetPartition 0) • (1 : _) :=
      tendsto_nhds_unique tendsto_const_nhds hsub
    have hev0 := congrArg (fun f : GroupFunctionAlgebra (Multiplicative (ZMod 4)) ↦
      f (Multiplicative.ofAdd 0)) heq
    have hev1 := congrArg (fun f : GroupFunctionAlgebra (Multiplicative (ZMod 4)) ↦
      f (Multiplicative.ofAdd 1)) heq
    rw [zmodFourCosetPartition_zero, GroupFunctionAlgebra.add_apply,
      GroupFunctionAlgebra.smul_apply, GroupFunctionAlgebra.one_apply,
      delta_ofAdd_apply, delta_ofAdd_apply] at hev0 hev1
    simp [show (0 : ZMod 4) ≠ 2 by decide] at hev0
    simp [show (1 : ZMod 4) ≠ 0 by decide, show (1 : ZMod 4) ≠ 2 by decide] at hev1
    exact one_ne_zero (hev0.trans hev1.symm)
  have hcorner_ne {d : ℕ} [NeZero d]
      (q : ZMod d → GroupFunctionAlgebra (Multiplicative (ZMod 4)))
      (hq : CStarAlgebra.IsProjPartitionOfUnity q) :
      stochasticOperator zmodFourOddCosetState '' {x | q 1 * x * q 1 = x} ≠
        {y | q 0 * y * q 0 = y} := by
    intro heq
    obtain ⟨g, hg0⟩ : ∃ g : Multiplicative (ZMod 4), q 0 g ≠ 0 := by
      by_contra hall; push Not at hall
      exact hq.ne_zero 0 (GroupFunctionAlgebra.ext hall)
    have hq0g : q 0 g = 1 :=
      (GroupFunctionAlgebra.apply_eq_zero_or_one_of_isStarProjection
        (hq.isStarProjection 0) g).resolve_left hg0
    have hdelta_mem : GroupFunctionAlgebra.delta g ∈ {y | q 0 * y * q 0 = y} := by
      apply GroupFunctionAlgebra.ext; intro s
      simp only [GroupFunctionAlgebra.mul_apply, GroupFunctionAlgebra.delta_apply]
      split_ifs with hsg
      · subst hsg; rw [hq0g]; ring
      · ring
    rw [← heq, Set.mem_image] at hdelta_mem
    obtain ⟨x, _, hx_eq⟩ := hdelta_mem
    have hshift2 := congrArg (fun f : GroupFunctionAlgebra (Multiplicative (ZMod 4)) ↦
      f (g * Multiplicative.ofAdd 2)) hx_eq
    rw [stochasticOperator_zmodFourOddCosetState_shift_two, hx_eq] at hshift2
    have hne_g : g * Multiplicative.ofAdd (2 : ZMod 4) ≠ g := fun h ↦
      absurd (congrArg Multiplicative.toAdd (mul_left_cancel (h.trans (mul_one g).symm)))
        (by decide)
    rw [GroupFunctionAlgebra.delta_of_ne hne_g, GroupFunctionAlgebra.delta_self] at hshift2
    exact one_ne_zero hshift2
  exact ⟨hmem, hIrr, hnot_erg, hcyc, hshift,
    hcorner_ne zmodFourCosetPartition zmodFourCosetPartition_isProjPartitionOfUnity,
    fun d _ q hq hall ↦ hcorner_ne q hq (by simpa using hall 1)⟩

end CornerEqualityCounterexample

/-! ### Periodicity, Peripheral Period, and Maximal Cyclic Partitions -/

section PeriodicityAndPeripheral

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

omit [FiniteDimensional ℂ A] in
private lemma nontrivial_of_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    Nontrivial A := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 := TauCeti.map_one_of_mem_stateSpace hν
  rw [h10, map_zero] at h1
  exact zero_ne_one h1

/-- For an irreducible random walk driven by $\nu \in M_p(G)$, the walk period equals the
peripheral period $d = |\sigma(T_\nu) \cap \mathbb{T}|$, which is the greatest size of a
$T_\nu$-cyclic partition of unity. -/
theorem walkPeriod_eq_peripheralPeriod {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hIrr : IsIrreducibleWalk ν) :
    walkPeriod ν = CStarAlgebra.peripheralPeriod (stochasticOperator ν) ∧
      IsGreatest {d : ℕ | ∃ (_ : NeZero d) (p : ZMod d → A), IsCyclicPartition ν p}
        (walkPeriod ν) := by
  have : Nontrivial A := nontrivial_of_mem_stateSpace hν
  have hS := isSchwarzMap_stochasticOperator hν
  have hFP : (stochasticOperator ν).IsHereditarilyIrreducible :=
    isFagnolaPellicerIrreducible_iff.mp
      ((isFagnolaPellicerIrreducible_iff_isIrreducibleWalk hν).mpr hIrr)
  have hhaar := CStarHopfAlgebra.haarState_mem_stateSpace (A := A)
  have hfaith := CStarHopfAlgebra.isFaithful_haarState (A := A)
  have hinv : ∀ x : A, CStarHopfAlgebra.haarState A (stochasticOperator ν x) =
      CStarHopfAlgebra.haarState A x := fun x ↦ by
    rw [stochasticOperator_eq_markovSlice]; exact CStarHopfAlgebra.haarState_markovSlice hν x
  let S : Set ℕ := {d : ℕ | ∃ (_ : NeZero d) (p : ZMod d → A), IsCyclicPartition ν p}
  let d₀ : ℕ := CStarAlgebra.peripheralPeriod (stochasticOperator ν)
  obtain ⟨hd₀, _, _, _, hcyc₀⟩ :=
    hS.exists_unitary_pow_eq_one_cyclicProjPartition hhaar hfaith hinv hFP
  have hd₀_mem : d₀ ∈ S := ⟨hd₀, _, hcyc₀⟩
  have hupper : d₀ ∈ upperBounds S := by
    rintro m ⟨hm, p, hp⟩
    exact (hp.dvd_peripheralPeriod hS hhaar hfaith hinv hFP).2
  have hgreat : IsGreatest S d₀ := ⟨hd₀_mem, hupper⟩
  have hsup : walkPeriod ν = d₀ := hgreat.csSup_eq
  exact ⟨hsup, hsup ▸ hgreat⟩

/-- For an irreducible random walk driven by $\nu \in M_p(G)$, periodicity is equivalent to
non-ergodicity and to $2 \le \mathrm{walkPeriod}\ \nu$. -/
theorem isPeriodicWalk_iff_not_isErgodicWalk {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hIrr : IsIrreducibleWalk ν) :
    (IsPeriodicWalk ν ↔ ¬ IsErgodicWalk ν) ∧ (IsPeriodicWalk ν ↔ 2 ≤ walkPeriod ν) := by
  have : Nontrivial A := nontrivial_of_mem_stateSpace hν
  have hS := isSchwarzMap_stochasticOperator hν
  have hFP : (stochasticOperator ν).IsHereditarilyIrreducible :=
    isFagnolaPellicerIrreducible_iff.mp
      ((isFagnolaPellicerIrreducible_iff_isIrreducibleWalk hν).mpr hIrr)
  have hhaar := CStarHopfAlgebra.haarState_mem_stateSpace (A := A)
  have hfaith := CStarHopfAlgebra.isFaithful_haarState (A := A)
  have hinv : ∀ x : A, CStarHopfAlgebra.haarState A (stochasticOperator ν x) =
      CStarHopfAlgebra.haarState A x := fun x ↦ by
    rw [stochasticOperator_eq_markovSlice]; exact CStarHopfAlgebra.haarState_markovSlice hν x
  have herg_iff : IsErgodicWalk ν ↔ ¬ IsPeriodicWalk ν := by
    rw [isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow,
      hS.forall_tendsto_pow_iff_isHereditarilyIrreducible_and_not_exists_cyc hhaar hfaith hinv,
      isPeriodicWalk_iff]
    simp only [isCyclicPartition_iff]
    exact ⟨fun ⟨_, hnocyc⟩ ⟨d, hd, p, hd2, hp⟩ ↦ hnocyc ⟨d, hd, hd2, p, hp⟩,
      fun hnocyc ↦ ⟨hFP, fun ⟨d, hd, hd2, p, hp⟩ ↦ hnocyc ⟨d, hd, p, hd2, hp⟩⟩⟩
  obtain ⟨_, hgreat⟩ := walkPeriod_eq_peripheralPeriod hν hIrr
  refine ⟨⟨fun hp he ↦ herg_iff.mp he hp,
    fun hne ↦ Classical.byContradiction fun hnp ↦ hne (herg_iff.mpr hnp)⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd, p, hd2, hp⟩
    exact hd2.trans (hgreat.2 ⟨hd, p, hp⟩)
  · intro hper2
    obtain ⟨hd, p, hp⟩ := hgreat.1
    exact ⟨walkPeriod ν, hd, p, hper2, hp⟩

/-- For an irreducible periodic random walk driven by $\nu \in M_p(G)$, there exists a
$T_\nu$-cyclic partition of unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ of maximal period
$d = \mathrm{walkPeriod}\ \nu \ge 2$ satisfying $T_\nu(p_i) = p_{i-1}$. -/
theorem exists_isCyclicPartition_of_isPeriodicWalk {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hIrr : IsIrreducibleWalk ν) (hPer : IsPeriodicWalk ν) :
    ∃ (d : ℕ) (_ : NeZero d) (p : ZMod d → A),
      2 ≤ d ∧ d = walkPeriod ν ∧ IsCyclicPartition ν p ∧
        ∀ i : ZMod d, stochasticOperator ν (p i) = p (i - 1) := by
  obtain ⟨_, hgreat⟩ := walkPeriod_eq_peripheralPeriod hν hIrr
  have hd2 : 2 ≤ walkPeriod ν := (isPeriodicWalk_iff_not_isErgodicWalk hν hIrr).2.mp hPer
  obtain ⟨hd, p, hp⟩ := hgreat.1
  exact ⟨walkPeriod ν, hd, p, hd2, rfl, hp,
    (isCyclicPartition_iff_forall_stochasticOperator_eq hν hp.1).mp hp⟩

end PeriodicityAndPeripheral

/-! ### Haar Equipartition, Canonical Indexing, and Group-Like Identity Component -/

section CanonicalIndexingAndGroupLike

variable {A : Type*} [CStarHopfAlgebra A]

/-- In any partition of unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ of $*$-projections in
$F(G)$, there is a unique index $i_0 \in \mathbb{Z}/d\mathbb{Z}$ with $\varepsilon(p_{i_0}) = 1$,
and $\varepsilon(p_i) = 0$ for all $i \neq i_0$. -/
theorem existsUnique_counit_eq_one_of_isProjPartitionOfUnity {d : ℕ} [NeZero d] {p : ZMod d → A}
    (hp : CStarAlgebra.IsProjPartitionOfUnity p) :
    (∃! i₀ : ZMod d, Coalgebra.counit (R := ℂ) (p i₀) = 1) ∧
      ∀ i₀ : ZMod d, Coalgebra.counit (R := ℂ) (p i₀) = 1 →
        ∀ i : ZMod d, i ≠ i₀ → Coalgebra.counit (R := ℂ) (p i) = 0 := by
  have horth_counit (i₀ : ZMod d) (hε₀ : Coalgebra.counit (R := ℂ) (p i₀) = 1) (i : ZMod d)
      (hi : i ≠ i₀) : Coalgebra.counit (R := ℂ) (p i) = 0 := by
    have hmul : Coalgebra.counit (R := ℂ) (p i * p i₀) = 0 := by
      rw [hp.mul_eq_zero hi, map_zero]
    rwa [Bialgebra.counit_mul (R := ℂ), hε₀, mul_one] at hmul
  refine ⟨?_, horth_counit⟩
  have hex : ∃ i₀ : ZMod d, Coalgebra.counit (R := ℂ) (p i₀) = 1 := by
    by_contra hall; push Not at hall
    have hall0 : ∀ i : ZMod d, Coalgebra.counit (R := ℂ) (p i) = 0 := fun i ↦
      (counit_eq_zero_or_one_of_isStarProjection (hp.isStarProjection i)).resolve_right (hall i)
    have hsum : ∑ i : ZMod d, Coalgebra.counit (R := ℂ) (p i) = 1 := by
      rw [← map_sum, hp.sum_eq_one, Bialgebra.counit_one]
    rw [Finset.sum_eq_zero fun i _ ↦ hall0 i] at hsum
    exact zero_ne_one hsum
  obtain ⟨i₀, hε₀⟩ := hex
  refine ⟨i₀, hε₀, fun i hεi ↦ ?_⟩
  by_contra hne
  dsimp only at hεi
  rw [horth_counit i₀ hε₀ i hne] at hεi
  exact zero_ne_one hεi

section FiniteQuantumGroup

variable [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]

/-- Haar equipartition along a $T_\nu$-cyclic partition of unity: every component $p_i$ satisfies
$\int_G p_i = d^{-1}$. -/
theorem haarState_isCyclicPartition_eq_inv {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    {d : ℕ} [NeZero d] {p : ZMod d → A} (hp : IsCyclicPartition ν p) (i : ZMod d) :
    CStarHopfAlgebra.haarState A (p i) = (d : ℂ)⁻¹ := by
  have hstep (j : ZMod d) :
      CStarHopfAlgebra.haarState A (p (j - 1)) = CStarHopfAlgebra.haarState A (p j) := by
    rw [← (isCyclicPartition_iff_forall_stochasticOperator_eq hν hp.1).mp hp j,
      stochasticOperator_eq_markovSlice, CStarHopfAlgebra.haarState_markovSlice hν (p j)]
  have hpow_haar (k : ℕ) :
      CStarHopfAlgebra.haarState A (p (i - (k : ZMod d))) =
        CStarHopfAlgebra.haarState A (p i) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, ← sub_sub, hstep, ih]
  have hall_eq (j : ZMod d) :
      CStarHopfAlgebra.haarState A (p j) = CStarHopfAlgebra.haarState A (p i) := by
    have hj : i - ((i - j).val : ZMod d) = j := by rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    rw [← hj, hpow_haar]
  have hsum : (d : ℂ) * CStarHopfAlgebra.haarState A (p i) = 1 := by
    calc (d : ℂ) * CStarHopfAlgebra.haarState A (p i)
        = ∑ _j : ZMod d, CStarHopfAlgebra.haarState A (p i) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ j : ZMod d, CStarHopfAlgebra.haarState A (p j) :=
          Finset.sum_congr rfl fun j _ ↦ (hall_eq j).symm
      _ = CStarHopfAlgebra.haarState A (∑ j : ZMod d, p j) := (map_sum _ _ _).symm
      _ = CStarHopfAlgebra.haarState A 1 := by rw [hp.1.sum_eq_one]
      _ = 1 := TauCeti.map_one_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  exact eq_inv_of_mul_eq_one_right (mul_comm (d : ℂ) _ ▸ hsum)

/-- Cyclic reindexing of a $T_\nu$-cyclic partition of unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$
so that $\varepsilon(q_0) = 1$ (and $\varepsilon(q_i) = 0$ for $i \neq 0$), $\nu(q_1) = 1$ (and
$\nu(q_i) = 0$ for $i \neq 1$), and $\int_G q_i = d^{-1}$ for every $i \in \mathbb{Z}/d\mathbb{Z}$.
-/
theorem exists_reindex_isCyclicPartition_counit_and_apply {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) {d : ℕ} [NeZero d] {p : ZMod d → A}
    (hp : IsCyclicPartition ν p) :
    ∃ i₀ : ZMod d,
      let q : ZMod d → A := fun i ↦ p (i + i₀)
      IsCyclicPartition ν q ∧
        (∀ i : ZMod d, Coalgebra.counit (R := ℂ) (q i) = if i = 0 then 1 else 0) ∧
        (∀ i : ZMod d, ν (q i) = if i = 1 then 1 else 0) ∧
        ∀ i : ZMod d, CStarHopfAlgebra.haarState A (q i) = (d : ℂ)⁻¹ := by
  obtain ⟨⟨i₀, hε₀, _⟩, horth⟩ := existsUnique_counit_eq_one_of_isProjPartitionOfUnity hp.1
  refine ⟨i₀, ?_⟩
  dsimp only
  let q : ZMod d → A := fun i ↦ p (i + i₀)
  have hq_part : CStarAlgebra.IsProjPartitionOfUnity q :=
    ⟨fun i ↦ hp.1.isStarProjection (i + i₀),
     fun i ↦ hp.1.ne_zero (i + i₀),
     fun i j hij ↦ hp.1.mul_eq_zero (fun h ↦ hij (add_right_cancel h)),
     (Fintype.sum_equiv (Equiv.addRight i₀) _ _ fun _ ↦ rfl).trans hp.1.sum_eq_one⟩
  have hq_shift (i : ZMod d) : stochasticOperator ν (q i) = q (i - 1) := by
    dsimp only [q]
    rw [(isCyclicPartition_iff_forall_stochasticOperator_eq hν hp.1).mp hp (i + i₀),
      add_sub_right_comm]
  have hq_cyc : IsCyclicPartition ν q :=
    (isCyclicPartition_iff_forall_stochasticOperator_eq hν hq_part).mpr hq_shift
  have hq_counit (i : ZMod d) : Coalgebra.counit (R := ℂ) (q i) = if i = 0 then 1 else 0 := by
    split_ifs with hi
    · subst hi; dsimp only [q]; rw [zero_add]; exact hε₀
    · exact horth i₀ hε₀ (i + i₀) (by simpa using hi)
  have hq_nu (i : ZMod d) : ν (q i) = if i = 1 then 1 else 0 := by
    have hev : ν (q i) = Coalgebra.counit (R := ℂ) (stochasticOperator ν (q i)) := by
      rw [stochasticOperator_eq_markovSlice, CStarHopfAlgebra.counit_markovSlice]
    rw [hev, hq_shift, hq_counit]
    split_ifs with h1 h2 <;> simp_all [sub_eq_zero]
  exact ⟨hq_cyc, hq_counit, hq_nu, haarState_isCyclicPartition_eq_inv hν hq_cyc⟩

private lemma convPow_mul_eq_convPow_convPow (ν : WeakDual ℂ A) (d k : ℕ) :
    ν.convPow (d * k) = (ν.convPow d).convPow k := by
  induction k with
  | zero => rw [Nat.mul_zero, WeakDual.convPow_zero, WeakDual.convPow_zero]
  | succ k ih =>
      calc ν.convPow (d * (k + 1)) = ν.convPow (d + d * k) := by rw [Nat.mul_succ, Nat.add_comm]
        _ = (ν.convPow d).conv (ν.convPow (d * k)) := (convPow_add ν d (d * k)).symm
        _ = (ν.convPow d).conv ((ν.convPow d).convPow k) := by rw [ih]
        _ = (ν.convPow d).convPow (k + 1) := (WeakDual.convPow_succ _ k).symm

/-- For an irreducible random walk driven by $\nu \in M_p(G)$ and a $T_\nu$-cyclic partition of
unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ normalized by $\varepsilon(p_0) = 1$, the identity-
component projection $p_0$ is a group-like projection. -/
theorem isGroupLikeProj_zero_of_isCyclicPartition {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hIrr : IsIrreducibleWalk ν) {d : ℕ} [NeZero d]
    {p : ZMod d → A} (hp : IsCyclicPartition ν p)
    (hε0 : Coalgebra.counit (R := ℂ) (p 0) = 1) :
    CStarHopfAlgebra.IsGroupLikeProj (p 0) := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [hp.1.zero_eq_one_of_eq_one]
    exact CStarHopfAlgebra.isGroupLikeProj_one
  · let φ : WeakDual ℂ A := ν.convPow d
    have hφ : φ ∈ TauCeti.stateSpace A := ν.convPow_mem_stateSpace hν d
    have hφ_p0 (k : ℕ) : φ.convPow k (p 0) = 1 := by
      have hev : ν.convPow (d * k) (p 0) =
          Coalgebra.counit (R := ℂ) (((stochasticOperator ν) ^ (d * k)) (p 0)) := by
        rw [← (stochasticOperator_properties hν hν).2.2.1 (d * k) (p 0),
          CStarHopfAlgebra.counitState_apply]
      rw [← convPow_mul_eq_convPow_convPow, hev,
        stochasticOperator_pow_isCyclicPartition hν hp (d * k) 0, Nat.cast_mul,
        ZMod.natCast_self, zero_mul, sub_zero]
      exact hε0
    have hcesaro_p0 {n : ℕ} (hn : 1 ≤ n) : cesaroAvgState φ n (p 0) = 1 := by
      rw [cesaroAvgState_apply,
        Finset.sum_congr rfl fun k _ ↦ hφ_p0 k, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    obtain ⟨k₀, hk₀_pos, hCayley⟩ := exists_uniform_bound_of_isIrreducibleWalk hν hIrr
    let s₀ : A := stateSupportProj (cesaroAvgState_mem_stateSpace hφ hk₀_pos)
    have hs₀_proj : IsStarProjection s₀ := isStarProjection_stateSupportProj _
    have hs₀_le : s₀ ≤ p 0 :=
      (apply_eq_one_iff_stateSupportProj_le (cesaroAvgState_mem_stateSpace hφ hk₀_pos)
        (hp.1.isStarProjection 0)).mp (hcesaro_p0 hk₀_pos)
    have hs₀_eq : s₀ = p 0 := by
      by_contra hs₀_ne
      have hs₀_mul : s₀ * p 0 = s₀ :=
        (hs₀_proj.le_iff_mul_eq_left (hp.1.isStarProjection 0)).mp hs₀_le
      have hr_proj : IsStarProjection (p 0 - s₀) :=
        hs₀_proj.sub_of_mul_eq_left (hp.1.isStarProjection 0) hs₀_mul
      obtain ⟨kr, hkr_pos, hkr_le, hkr_re⟩ :=
        hCayley (p 0 - s₀) hr_proj (sub_ne_zero.mpr (Ne.symm hs₀_ne))
      have hkr_p0_re : 0 < (ν.convPow kr (p 0)).re := by
        rw [map_sub, Complex.sub_re] at hkr_re
        have hs₀_nn := Complex.nonneg_iff.mp
          (TauCeti.map_nonneg_of_mem_stateSpace (ν.convPow_mem_stateSpace hν kr) hs₀_proj.nonneg)
        linarith [hs₀_nn.1]
      have hdvd_kr : d ∣ kr := by
        rw [← ZMod.natCast_eq_zero_iff]
        by_contra hmod0
        have hzero_counit : Coalgebra.counit (R := ℂ) (p (0 - (kr : ZMod d))) = 0 :=
          (existsUnique_counit_eq_one_of_isProjPartitionOfUnity hp.1).2 0 hε0 _
            (by simpa using hmod0)
        have hev_kr : ν.convPow kr (p 0) =
            Coalgebra.counit (R := ℂ) (((stochasticOperator ν) ^ kr) (p 0)) := by
          rw [← (stochasticOperator_properties hν hν).2.2.1 kr (p 0),
            CStarHopfAlgebra.counitState_apply]
        rw [hev_kr, stochasticOperator_pow_isCyclicPartition hν hp kr 0, hzero_counit,
          Complex.zero_re] at hkr_p0_re
        exact lt_irrefl 0 hkr_p0_re
      obtain ⟨lr, rfl⟩ := hdvd_kr
      have hlr_pos : 1 ≤ lr := by
        rcases lr.eq_zero_or_pos with rfl | hpos
        · simp at hkr_pos
        · exact hpos
      have hlr_le : lr ≤ k₀ :=
        (Nat.le_mul_of_pos_left lr (Nat.pos_of_ne_zero (NeZero.ne d))).trans hkr_le
      have hlr_lt : (φ.convPow lr s₀).re < 1 := by
        rw [convPow_mul_eq_convPow_convPow, map_sub, Complex.sub_re, hφ_p0 lr,
          Complex.one_re] at hkr_re
        linarith
      have hsum_re : ∑ k ∈ Finset.Icc 1 k₀, (φ.convPow k s₀).re = (k₀ : ℝ) := by
        have h1 : cesaroAvgState φ k₀ s₀ = 1 :=
          apply_stateSupportProj (cesaroAvgState_mem_stateSpace hφ hk₀_pos)
        rw [cesaroAvgState_apply] at h1
        have hsum_c : ∑ k ∈ Finset.Icc 1 k₀, φ.convPow k s₀ = (k₀ : ℂ) := by
          have hk₀_ne : (k₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc ∑ k ∈ Finset.Icc 1 k₀, φ.convPow k s₀
              = (k₀ : ℂ) * ((k₀ : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 k₀, φ.convPow k s₀) := by
                rw [← mul_assoc, mul_inv_cancel₀ hk₀_ne, one_mul]
            _ = (k₀ : ℂ) := by rw [h1, mul_one]
        simpa [Complex.re_sum] using congrArg Complex.re hsum_c
      have hle_one (k : ℕ) : (φ.convPow k s₀).re ≤ 1 := by
        have h1sub : 0 ≤ φ.convPow k (1 - s₀) :=
          TauCeti.map_nonneg_of_mem_stateSpace (φ.convPow_mem_stateSpace hφ k)
            hs₀_proj.one_sub.nonneg
        rw [map_sub, TauCeti.map_one_of_mem_stateSpace (φ.convPow_mem_stateSpace hφ k)] at h1sub
        have hre := (Complex.nonneg_iff.mp h1sub).1
        rw [Complex.sub_re, Complex.one_re] at hre
        linarith
      have hstrict : ∑ k ∈ Finset.Icc 1 k₀, (φ.convPow k s₀).re <
          ∑ _k ∈ Finset.Icc 1 k₀, (1 : ℝ) :=
        Finset.sum_lt_sum (fun k _ ↦ hle_one k) ⟨lr, Finset.mem_Icc.mpr ⟨hlr_pos, hlr_le⟩, hlr_lt⟩
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hstrict
      linarith
    have hlim_p0 : WeakDual.cesaroLimitState φ hφ (p 0) = 1 := by
      have ht := ((WeakDual.eval_continuous (p 0)).tendsto (WeakDual.cesaroLimitState φ hφ)).comp
        (WeakDual.tendsto_cesaro_convPow_Icc_complex hφ)
      refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply, ← cesaroAvgState_def]
      exact (hcesaro_p0 hn).symm
    have hlim_le : stateSupportProj (WeakDual.cesaroLimitState_mem_stateSpace hφ) ≤ p 0 :=
      (apply_eq_one_iff_stateSupportProj_le (WeakDual.cesaroLimitState_mem_stateSpace hφ)
        (hp.1.isStarProjection 0)).mp hlim_p0
    have hs₀_le_lim : s₀ ≤ stateSupportProj (WeakDual.cesaroLimitState_mem_stateSpace hφ) :=
      (stateSupportProj_cesaroAvgState_le_cesaroLimitState hφ hk₀_pos).2.1
    have hp0_eq_lim : p 0 = stateSupportProj (WeakDual.cesaroLimitState_mem_stateSpace hφ) :=
      le_antisymm (hs₀_eq ▸ hs₀_le_lim) hlim_le
    rw [hp0_eq_lim, stateSupportProj_def]
    exact (WeakDual.isIdempotentState_cesaroLimitState hφ).isGroupLikeProj_supportProjection _

end FiniteQuantumGroup

end CanonicalIndexingAndGroupLike

/-! ### Cocommutative Dual $S_3$ Periodic Random Walk -/

section CocommutativeSymmThreeExample

/-- Unitary permutation operator on $\mathbb{C}^3$ associated with $\sigma \in S_3$. -/
def symmThreePermLinearIsometryEquiv (σ : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun x := WithLp.toLp 2 fun i : Fin 3 ↦ x (σ⁻¹ i)
  invFun x := WithLp.toLp 2 fun i : Fin 3 ↦ x (σ i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl)

/-- Unitary permutation representation $\rho : S_3 \to \mathcal{U}(\mathbb{C}^3)$ given by
$(\rho(\sigma)e_i) = e_{\sigma(i)}$. -/
def symmThreePermRep :
    Equiv.Perm (Fin 3) →* (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun := symmThreePermLinearIsometryEquiv
  map_one' := by ext x i; rfl
  map_mul' _ _ := by ext x i; rfl

/-- Unit vector $\xi = \left(\frac{1}{\sqrt{2}}, -\frac{1}{\sqrt{2}}, 0\right) \in \mathbb{C}^3$.
-/
def symmThreeCyclicVec : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ), 0]

theorem norm_symmThreeCyclicVec : ‖symmThreeCyclicVec‖ = 1 := by
  have hsq : ‖symmThreeCyclicVec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [symmThreeCyclicVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_neg, norm_zero]
    have hnorm_s : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ = (Real.sqrt 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    rw [hnorm_s]
    ring_nf
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg symmThreeCyclicVec]

/-- Cocommutative matrix-coefficient state $u(\sigma) = \langle \rho(\sigma)\xi, \xi \rangle$ on
$F(\widehat{S_3}) = \mathbb{C}[S_3]$. -/
def symmThreePermState : WeakDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  MonoidAlgebra.posDefFunctional fun σ : Equiv.Perm (Fin 3) ↦
    ⟪symmThreePermRep σ symmThreeCyclicVec, symmThreeCyclicVec⟫_ℂ

theorem symmThreePermState_mem_stateSpace :
    symmThreePermState ∈ TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  posDefFunctional_matrixCoeff_swap_mem_stateSpace symmThreePermRep norm_symmThreeCyclicVec

private lemma perm_fin3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = c[0, 1, 2] ∨ σ = c[0, 2, 1] := by
  revert σ; decide

/-- Explicit values of `symmThreePermState` on the group basis $\{\delta^\sigma\}_{\sigma \in
S_3}$: $1$ at $1$, $-1$ at $(0\ 1)$, and $-\frac{1}{2}\mathrm{sgn}(\sigma)$ otherwise. -/
theorem symmThreePermState_apply_single (σ : Equiv.Perm (Fin 3)) :
    symmThreePermState (MonoidAlgebra.single σ 1) =
      if σ = 1 then 1
      else if σ = Equiv.swap 0 1 then -1
      else -(1 / 2 : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [symmThreePermState, MonoidAlgebra.posDefFunctional_single, one_mul,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp only [symmThreePermRep, symmThreePermLinearIsometryEquiv, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, symmThreeCyclicVec, RCLike.inner_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
  have hs2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
      Complex.ofReal_inv, Complex.ofReal_ofNat]
  rcases perm_fin3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp; linear_combination 2 * hs2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have h0 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 0 = 1 := by decide
    have h1 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 1 = 0 := by decide
    rw [h0, h1]; simp; linear_combination -2 * hs2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have h0 : (Equiv.swap (0 : Fin 3) 2)⁻¹ 0 = 2 := by decide
    have h1 : (Equiv.swap (0 : Fin 3) 2)⁻¹ 1 = 1 := by decide
    have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
    rw [h0, h1, hsgn]; simp; linear_combination hs2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have h0 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 1 = 2 := by decide
    have hsgn : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
    rw [h0, h1, hsgn]; simp; linear_combination hs2
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have h0 : ((c[0, 1, 2] : Equiv.Perm (Fin 3))⁻¹) 0 = 2 := by decide
    have h1 : ((c[0, 1, 2] : Equiv.Perm (Fin 3))⁻¹) 1 = 0 := by decide
    have hsgn : Equiv.Perm.sign (c[0, 1, 2] : Equiv.Perm (Fin 3)) = 1 := by decide
    rw [h0, h1, hsgn]; simp [hs2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    have h0 : ((c[0, 2, 1] : Equiv.Perm (Fin 3))⁻¹) 0 = 1 := by decide
    have h1 : ((c[0, 2, 1] : Equiv.Perm (Fin 3))⁻¹) 1 = 2 := by decide
    have hsgn : Equiv.Perm.sign (c[0, 2, 1] : Equiv.Perm (Fin 3)) = 1 := by decide
    rw [h0, h1, hsgn]; simp [hs2]

/-- The stochastic operator of `symmThreePermState` on $\mathbb{C}[S_3]$ is irreducible in the
sense of Fagnola and Pellicer and drives an irreducible random walk. -/
theorem isIrreducibleWalk_symmThreePermState :
    IsFagnolaPellicerIrreducible symmThreePermState ∧ IsIrreducibleWalk symmThreePermState := by
  have hmem := symmThreePermState_mem_stateSpace
  have hFP : IsFagnolaPellicerIrreducible symmThreePermState := by
    rw [isFagnolaPellicerIrreducible_iff_forall_harmonic hmem]
    intro p hp hfix
    have hcoeff_ne1 {σ : Equiv.Perm (Fin 3)} (hσ : σ ≠ 1) :
        symmThreePermState (MonoidAlgebra.single σ 1) ≠ 1 := by
      rw [symmThreePermState_apply_single]
      split_ifs with h1 hswap
      · exact absurd h1 hσ
      · norm_num
      · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;> norm_num
    have hT_coeff (a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) (σ : Equiv.Perm (Fin 3)) :
        (stochasticOperator symmThreePermState a).coeff σ =
          a.coeff σ * symmThreePermState (MonoidAlgebra.single σ 1) := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
          rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, hx, hy, add_mul]
      | single τ c =>
          rw [stochasticOperator_eq_markovSlice, symmThreePermState,
            MonoidAlgebra.markovSlice_posDefFunctional_single,
            MonoidAlgebra.posDefFunctional_single, one_mul,
            MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
          by_cases h : τ = σ
          · subst h; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), zero_mul]
    have hcoeff0 {σ : Equiv.Perm (Fin 3)} (hσ : σ ≠ 1) : p.coeff σ = 0 := by
      have hfix_σ := congrArg (fun a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ a.coeff σ) hfix
      rw [hT_coeff] at hfix_σ
      have hsub : p.coeff σ * (symmThreePermState (MonoidAlgebra.single σ 1) - 1) = 0 := by
        linear_combination hfix_σ
      exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (hcoeff_ne1 hσ))
    have hp_scalar : p = MonoidAlgebra.single 1 (p.coeff 1) :=
      MonoidAlgebra.ext (Finsupp.ext fun σ ↦ by
        rw [MonoidAlgebra.coeff_single]
        by_cases hσ : σ = 1
        · subst hσ; exact Finsupp.single_eq_same.symm
        · rw [hcoeff0 hσ, Finsupp.single_eq_of_ne hσ])
    have hidem : p.coeff 1 * p.coeff 1 = p.coeff 1 := by
      have hmul := congrArg (fun a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ a.coeff 1)
        hp.isIdempotentElem.eq
      conv_lhs at hmul => rw [hp_scalar, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      exact hmul
    have hsub : p.coeff 1 * (p.coeff 1 - 1) = 0 := by linear_combination hidem
    rcases mul_eq_zero.mp hsub with hc0 | hc1
    · left; rw [hp_scalar, hc0, MonoidAlgebra.single_zero]
    · right; rw [hp_scalar, sub_eq_zero.mp hc1, MonoidAlgebra.one_def]
  exact ⟨hFP, (isFagnolaPellicerIrreducible_iff_isIrreducibleWalk hmem).mp hFP⟩

/-- Two-element cyclic partition $(p_0, p_1)$ of unity on $\mathbb{C}[S_3]$ given by
$p_0 = \chi_{\langle (0\ 1)\rangle}$ (`symmThreeNonCentralQuasiSubgroup`) and $p_1 = 1 - p_0$. -/
def symmThreeCyclicPartition : ZMod 2 → MonoidAlgebra ℂ (Equiv.Perm (Fin 3))
  | ⟨0, _⟩ => symmThreeNonCentralQuasiSubgroup
  | ⟨1, _⟩ => 1 - symmThreeNonCentralQuasiSubgroup

/-- The partition $(p_0, p_1) = (\chi_{\langle (0\ 1)\rangle}, 1 - \chi_{\langle (0\ 1)\rangle})$
is $T_u$-cyclic for `symmThreePermState` (so the walk is periodic and non-ergodic), while $p_0$
does not lie in the center of $\mathbb{C}[S_3]$ and therefore does not correspond to a quantum
subgroup of $\widehat{S_3}$. -/
theorem isCyclicPartition_symmThreeCyclicPartition :
    IsCyclicPartition symmThreePermState symmThreeCyclicPartition ∧
      IsPeriodicWalk symmThreePermState ∧
      ¬ IsErgodicWalk symmThreePermState ∧
      symmThreeCyclicPartition 0 ∉
        Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
  have hmem := symmThreePermState_mem_stateSpace
  obtain ⟨hp₀_gl, hp₀_ne_one, _, hp₀_not_center⟩ :=
    isGroupLikeProj_and_not_central_symmThreeNonCentralQuasiSubgroup
  have hp₀ : IsStarProjection symmThreeNonCentralQuasiSubgroup := hp₀_gl.isStarProjection
  have hpart : CStarAlgebra.IsProjPartitionOfUnity symmThreeCyclicPartition := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · exact hp₀
      · exact hp₀.one_sub
    · fin_cases i
      · exact hp₀_gl.ne_zero
      · exact sub_ne_zero.mpr hp₀_ne_one.symm
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hp₀.mul_one_sub_self
      · exact hp₀.one_sub_mul_self
      · exact absurd rfl hij
    · have hsum2 : ∑ i : ZMod 2, symmThreeCyclicPartition i =
          symmThreeCyclicPartition 0 + symmThreeCyclicPartition 1 := by
        change ∑ i : Fin 2, symmThreeCyclicPartition i = _
        exact Fin.sum_univ_two _
      rw [hsum2]; exact add_sub_cancel _ _
  have hset : (symmThreeSwapSubgroup : Set (Equiv.Perm (Fin 3))) =
      (({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
    apply Set.Subset.antisymm
    · have hle : symmThreeSwapSubgroup ≤
          { carrier := {τ : Equiv.Perm (Fin 3) | τ 2 = 2}
            one_mem' := rfl
            mul_mem' := fun {a b} ha hb ↦ by change a (b 2) = 2; rw [hb, ha]
            inv_mem' := fun {a} ha ↦
              (congrArg (a⁻¹ ·) ha.symm).trans (a.symm_apply_apply 2) } := by
        rw [symmThreeSwapSubgroup_def, Subgroup.closure_le]
        intro τ hτ; rw [Set.mem_singleton_iff.mp hτ]
        change Equiv.swap (0 : Fin 3) 1 2 = 2; decide
      intro τ hτ
      have h2 : τ 2 = 2 := hle hτ
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases perm_fin3_cases τ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
    · intro τ hτ
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hτ
      rcases hτ with rfl | rfl
      · exact symmThreeSwapSubgroup.one_mem
      · rw [symmThreeSwapSubgroup_def]; exact Subgroup.subset_closure rfl
  have hp₀_expand : symmThreeNonCentralQuasiSubgroup =
      (2 : ℂ)⁻¹ • (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) 1 +
        MonoidAlgebra.single (Equiv.swap 0 1) 1) := by
    apply MonoidAlgebra.ext; apply Finsupp.ext; intro σ
    rw [symmThreeNonCentralQuasiSubgroup_def, MonoidAlgebra.coeff_subgroupProj]
    have hcard : Nat.card symmThreeSwapSubgroup = 2 := by
      change Nat.card (symmThreeSwapSubgroup : Set (Equiv.Perm (Fin 3))) = 2
      rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]; decide
    rw [hcard, hset]
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, Finsupp.smul_apply,
      Finsupp.add_apply, MonoidAlgebra.coeff_single, smul_eq_mul, Finset.coe_insert,
      Finset.coe_singleton, Nat.cast_ofNat]
    by_cases h1 : σ = 1
    · subst h1
      have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
      rw [Set.indicator_of_mem (Set.mem_insert 1 _), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne, add_zero, mul_one]
    · by_cases h2 : σ = Equiv.swap 0 1
      · subst h2
        have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
        rw [Set.indicator_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, zero_add, mul_one]
      · have hnot : σ ∉ ({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) := by simp [h1, h2]
        rw [Set.indicator_of_notMem hnot, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
          add_zero, mul_zero]
  have hTp0 : stochasticOperator symmThreePermState symmThreeNonCentralQuasiSubgroup =
      1 - symmThreeNonCentralQuasiSubgroup := by
    rw [hp₀_expand, map_smul, map_add, stochasticOperator_eq_markovSlice, symmThreePermState,
      MonoidAlgebra.markovSlice_posDefFunctional_single,
      MonoidAlgebra.markovSlice_posDefFunctional_single]
    have hu1 : ⟪symmThreePermRep 1 symmThreeCyclicVec, symmThreeCyclicVec⟫_ℂ = 1 := by
      have h := symmThreePermState_apply_single 1
      rw [symmThreePermState, MonoidAlgebra.posDefFunctional_single, one_mul,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h
      exact h
    have huswap :
        ⟪symmThreePermRep (Equiv.swap 0 1) symmThreeCyclicVec, symmThreeCyclicVec⟫_ℂ = -1 := by
      have h := symmThreePermState_apply_single (Equiv.swap 0 1)
      rw [symmThreePermState, MonoidAlgebra.posDefFunctional_single, one_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h
      exact h
    rw [hu1, huswap, mul_one, mul_neg_one, MonoidAlgebra.single_neg, MonoidAlgebra.one_def]
    module
  have hcyc : IsCyclicPartition symmThreePermState symmThreeCyclicPartition := by
    rw [isCyclicPartition_iff_forall_stochasticOperator_eq hmem hpart]
    intro i; fin_cases i
    · exact hTp0
    · change stochasticOperator symmThreePermState (1 - symmThreeNonCentralQuasiSubgroup) =
        symmThreeNonCentralQuasiSubgroup
      rw [map_sub, (stochasticOperator_unital_and_positive hmem).1, hTp0, sub_sub_cancel]
  have hper : IsPeriodicWalk symmThreePermState := ⟨2, inferInstance, _, le_rfl, hcyc⟩
  have hnot_erg : ¬ IsErgodicWalk symmThreePermState :=
    ((isPeriodicWalk_iff_not_isErgodicWalk hmem isIrreducibleWalk_symmThreePermState.2).1).mp hper
  exact ⟨hcyc, hper, hnot_erg, hp₀_not_center⟩

end CocommutativeSymmThreeExample

/-! ### Cyclic Cosets of Proper Quasi-Subgroups and Main Ergodic Theorem -/

section ErgodicTheorem

variable {A : Type*} [CStarHopfAlgebra A]

/-- A functional $\nu$ on $F(G)$ is *supported on a cyclic coset of a proper quasi-subgroup* if
there exist distinct $*$-projections $p_0 \neq p_1$ such that $\nu(p_1) = 1$, $p_0$ is a
group-like projection, $T_\nu(p_1) = p_0$, and $T_\nu^d(p_1) = p_1$ for some $d \ge 1$. -/
def IsSupportedOnCyclicCosetOfProperQuasiSubgroup (ν : WeakDual ℂ A) : Prop :=
  ∃ p₀ p₁ : A, IsStarProjection p₀ ∧ IsStarProjection p₁ ∧ p₀ ≠ p₁ ∧
    ν p₁ = 1 ∧ CStarHopfAlgebra.IsGroupLikeProj p₀ ∧
    stochasticOperator ν p₁ = p₀ ∧
    ∃ d : ℕ, 1 ≤ d ∧ ((stochasticOperator ν) ^ d) p₁ = p₁

theorem isSupportedOnCyclicCosetOfProperQuasiSubgroup_def (ν : WeakDual ℂ A) :
    IsSupportedOnCyclicCosetOfProperQuasiSubgroup ν =
      ∃ p₀ p₁ : A, IsStarProjection p₀ ∧ IsStarProjection p₁ ∧ p₀ ≠ p₁ ∧
        ν p₁ = 1 ∧ CStarHopfAlgebra.IsGroupLikeProj p₀ ∧
        stochasticOperator ν p₁ = p₀ ∧
        ∃ d : ℕ, 1 ≤ d ∧ ((stochasticOperator ν) ^ d) p₁ = p₁ := by
  rfl

@[simp, grind =]
theorem isSupportedOnCyclicCosetOfProperQuasiSubgroup_iff {ν : WeakDual ℂ A} :
    IsSupportedOnCyclicCosetOfProperQuasiSubgroup ν ↔
      ∃ p₀ p₁ : A, IsStarProjection p₀ ∧ IsStarProjection p₁ ∧ p₀ ≠ p₁ ∧
        ν p₁ = 1 ∧ CStarHopfAlgebra.IsGroupLikeProj p₀ ∧
        stochasticOperator ν p₁ = p₀ ∧
        ∃ d : ℕ, 1 ≤ d ∧ ((stochasticOperator ν) ^ d) p₁ = p₁ := by
  rfl

section MainErgodicTheorem

variable [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]

/-- Any witness $(p_0, p_1, d)$ showing that a state $\nu \in M_p(G)$ is supported on a cyclic
coset of a proper quasi-subgroup automatically satisfies $p_0 \neq 1$, $p_1 \neq 1$, and
$2 \le d$. -/
theorem isSupportedOnCyclicCosetOfProperQuasiSubgroup_witness_props
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    {p₀ p₁ : A} (hp₁ : IsStarProjection p₁) (hne : p₀ ≠ p₁)
    (hTp₁ : stochasticOperator ν p₁ = p₀) {d : ℕ} (hd1 : 1 ≤ d)
    (hpow : ((stochasticOperator ν) ^ d) p₁ = p₁) :
    p₀ ≠ 1 ∧ p₁ ≠ 1 ∧ 2 ≤ d := by
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd_eq : d = 1 := by omega
    subst hd_eq
    rw [pow_one, hTp₁] at hpow
    exact hne hpow
  have hp₁_ne : p₁ ≠ 1 := by
    intro h1
    rw [h1, (stochasticOperator_unital_and_positive hν).1] at hTp₁
    exact hne (hTp₁.symm.trans h1.symm)
  have hp₀_ne : p₀ ≠ 1 := by
    intro h0
    have hT_sub : stochasticOperator ν (1 - p₁) = 0 := by
      rw [map_sub, (stochasticOperator_unital_and_positive hν).1, hTp₁, h0, sub_self]
    have hhaar0 : CStarHopfAlgebra.haarState A (star (1 - p₁) * (1 - p₁)) = 0 := by
      rw [hp₁.one_sub.isSelfAdjoint.star_eq, hp₁.one_sub.isIdempotentElem.eq,
        ← CStarHopfAlgebra.haarState_markovSlice hν (1 - p₁),
        ← stochasticOperator_eq_markovSlice, hT_sub, map_zero]
    have h1sub0 : 1 - p₁ = 0 :=
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) (1 - p₁) hhaar0
    exact hp₁_ne (sub_eq_zero.mp h1sub0).symm
  exact ⟨hp₀_ne, hp₁_ne, hd2⟩

/-- **The Ergodic Theorem for Random Walks on Finite Quantum Groups**: a random walk driven by
$\nu \in M_p(G)$ is ergodic if and only if $\nu$ is neither supported on a proper
quasi-subgroup nor supported on a cyclic coset of a proper quasi-subgroup. -/
theorem isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    IsErgodicWalk ν ↔
      ¬ IsSupportedOnProperQuasiSubgroup ν ∧
        ¬ IsSupportedOnCyclicCosetOfProperQuasiSubgroup ν := by
  refine ⟨fun hErg ↦ ⟨?_, ?_⟩, fun ⟨hNotSub, hNotCoset⟩ ↦ ?_⟩
  · simp only [isSupportedOnProperQuasiSubgroup_iff, isSupportedOnQuasiSubgroup_iff]
    rintro ⟨p, hp_ne, hp_gl, hνp⟩
    have hlim := isErgodicWalk_iff_tendsto_convPow.mp hErg
    have heval := ((WeakDual.eval_continuous (1 - p)).tendsto (CStarHopfAlgebra.haarState A)).comp
      hlim
    have hzero : (fun k : ℕ ↦ ν.convPow k (1 - p)) = fun _ ↦ (0 : ℂ) := funext fun k ↦ by
      have hsup : IsSupportedOnQuasiSubgroup ν p :=
        isSupportedOnQuasiSubgroup_iff.mpr ⟨hp_gl, hνp⟩
      rw [map_sub, TauCeti.map_one_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k),
        (isSupportedOnQuasiSubgroup_iff.mp (hsup.convPow hν k)).2, sub_self]
    change Tendsto (fun k : ℕ ↦ ν.convPow k (1 - p)) atTop
      (𝓝 (CStarHopfAlgebra.haarState A (1 - p))) at heval
    rw [hzero] at heval
    have hhaar0 : CStarHopfAlgebra.haarState A (star (1 - p) * (1 - p)) = 0 := by
      rw [hp_gl.isStarProjection.one_sub.isSelfAdjoint.star_eq,
        hp_gl.isStarProjection.one_sub.isIdempotentElem.eq]
      exact tendsto_nhds_unique heval tendsto_const_nhds
    have h1sub0 : 1 - p = 0 :=
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) (1 - p) hhaar0
    exact hp_ne (sub_eq_zero.mp h1sub0).symm
  · rintro ⟨p₀, p₁, _, hp₁, hne, _, hp₀_gl, hTp₁, d, hd1, hpow_d⟩
    have hp₁_ne : p₁ ≠ 1 :=
      (isSupportedOnCyclicCosetOfProperQuasiSubgroup_witness_props hν hp₁ hne hTp₁ hd1
        hpow_d).2.1
    have hpow_p0 : ((stochasticOperator ν) ^ d) p₀ = p₀ := by
      calc ((stochasticOperator ν) ^ d) p₀
          = ((stochasticOperator ν) ^ d) (stochasticOperator ν p₁) := by rw [hTp₁]
        _ = ((stochasticOperator ν) ^ (d + 1)) p₁ := by
            rw [pow_succ, mul_apply_eq_comp]
        _ = stochasticOperator ν (((stochasticOperator ν) ^ d) p₁) := by
            rw [pow_succ', mul_apply_eq_comp]
        _ = p₀ := by rw [hpow_d, hTp₁]
    have hpow_dk (k : ℕ) : ((stochasticOperator ν) ^ (d * k)) p₀ = p₀ := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, hpow_p0, ih]
    have hconv_subseq (k : ℕ) : ν.convPow (d * k + 1) p₁ = 1 := by
      rw [← (stochasticOperator_properties hν hν).2.2.1 (d * k + 1) p₁,
        CStarHopfAlgebra.counitState_apply, pow_succ, mul_apply_eq_comp, hTp₁, hpow_dk k,
        hp₀_gl.counit_eq_one]
    have hlim := ((WeakDual.eval_continuous p₁).tendsto (CStarHopfAlgebra.haarState A)).comp
      (isErgodicWalk_iff_tendsto_convPow.mp hErg)
    have hsub : Tendsto (fun k : ℕ ↦ ν.convPow (d * k + 1) p₁) atTop
        (𝓝 (CStarHopfAlgebra.haarState A p₁)) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩)
    simp_rw [hconv_subseq] at hsub
    have hhaar1 : CStarHopfAlgebra.haarState A p₁ = 1 :=
      tendsto_nhds_unique hsub tendsto_const_nhds
    have hhaar0 : CStarHopfAlgebra.haarState A (star (1 - p₁) * (1 - p₁)) = 0 := by
      rw [hp₁.one_sub.isSelfAdjoint.star_eq, hp₁.one_sub.isIdempotentElem.eq, map_sub,
        TauCeti.map_one_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace, hhaar1,
        sub_self]
    have h1sub0 : 1 - p₁ = 0 :=
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) (1 - p₁) hhaar0
    exact hp₁_ne (sub_eq_zero.mp h1sub0).symm
  · have hIrr : IsIrreducibleWalk ν :=
      (isIrreducibleWalk_iff_not_supportedOnProperQuasiSubgroup hν).mpr hNotSub
    by_contra hNotErg
    have hPer : IsPeriodicWalk ν :=
      ((isPeriodicWalk_iff_not_isErgodicWalk hν hIrr).1).mpr hNotErg
    obtain ⟨d, hd, p, hd2, _, hp_cyc, _⟩ :=
      exists_isCyclicPartition_of_isPeriodicWalk hν hIrr hPer
    obtain ⟨i₀, hq_cyc, hq_ε, hq_ν, _⟩ :=
      exists_reindex_isCyclicPartition_counit_and_apply hν hp_cyc
    let q : ZMod d → A := fun i ↦ p (i + i₀)
    have hq_ε0 : Coalgebra.counit (R := ℂ) (q 0) = 1 := by simpa [q] using hq_ε 0
    have hq_ν1 : ν (q 1) = 1 := by
      have h10 : (1 : ZMod d) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
        exact one_ne_zero hv
      simpa [q] using hq_ν 1
    have hq0_gl : CStarHopfAlgebra.IsGroupLikeProj (q 0) :=
      isGroupLikeProj_zero_of_isCyclicPartition hν hIrr hq_cyc hq_ε0
    have hq_ne : q 0 ≠ q 1 := hq_cyc.1.zero_ne_one_of_two_le hd2
    have hTq1 : stochasticOperator ν (q 1) = q 0 := by
      have hs := (isCyclicPartition_iff_forall_stochasticOperator_eq hν hq_cyc.1).mp hq_cyc 1
      simpa [q] using hs
    have hpow_d : ((stochasticOperator ν) ^ d) (q 1) = q 1 :=
      stochasticOperator_pow_period_isCyclicPartition hν hq_cyc 1
    exact hNotCoset ⟨q 0, q 1, hq_cyc.1.isStarProjection 0, hq_cyc.1.isStarProjection 1,
      hq_ne, hq_ν1, hq0_gl, hTq1, d, by omega, hpow_d⟩

/-- Every random walk driven by a faithful state $\nu \in M_p(G)$ is ergodic. -/
theorem isErgodicWalk_of_isFaithful {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hfaith : ν.IsFaithful) : IsErgodicWalk ν := by
  have hsupp1 : stateSupportProj hν = 1 := by
    rw [stateSupportProj_def]
    exact (WeakDual.isFaithful_iff_supportProjection_eq_one ν
      (WeakDual.isPositive_of_mem_stateSpace hν)).mp hfaith
  rw [isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset hν]
  refine ⟨?_, ?_⟩
  · simp only [isSupportedOnProperQuasiSubgroup_iff, isSupportedOnQuasiSubgroup_iff]
    rintro ⟨p, hp_ne, hp_gl, hνp⟩
    have hle : 1 ≤ p :=
      hsupp1 ▸ (apply_eq_one_iff_stateSupportProj_le hν hp_gl.isStarProjection).mp hνp
    exact hp_ne (le_antisymm hp_gl.isStarProjection.le_one hle)
  · rintro ⟨p₀, p₁, _, hp₁, hne, hνp₁, _, hTp₁, d, hd1, hpow⟩
    have hle : 1 ≤ p₁ :=
      hsupp1 ▸ (apply_eq_one_iff_stateSupportProj_le hν hp₁).mp hνp₁
    have hp₁_ne : p₁ ≠ 1 :=
      (isSupportedOnCyclicCosetOfProperQuasiSubgroup_witness_props hν hp₁ hne hTp₁ hd1 hpow).2.1
    exact hp₁_ne (le_antisymm hp₁.le_one hle)

end MainErgodicTheorem

end ErgodicTheorem

end Papers.arxiv_2004_01234
