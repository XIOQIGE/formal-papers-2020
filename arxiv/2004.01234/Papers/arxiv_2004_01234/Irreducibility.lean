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

public import PaperLib.Analysis.CStarAlgebra.MarkovErgodic.HereditaryIrreducible
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.GroupRealizations
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Papers.arxiv_2004_01234.Defs

/-!
# Irreducible Random Walks, Idempotent States, Subharmonic Projections, and Quasi-Subgroups

This module formalizes Section 3 of J. P. McCarthy, *"The Ergodic Theorem for Random Walks on
Finite Quantum Groups"*, `arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under
standard Lean axioms. On a finite quantum group function algebra $A = F(G)$ (`[CStarHopfAlgebra A]
[PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]`), we formalize walk reducibility and
irreducibility, quantum subgroups (`IsQuantumSubgroupHom`, `subgroupIndicatorProj`), idempotent
states, group-like projections, and quasi-subgroups, the five-way Franz--Skalski subgroup
equivalence, cocommutative idempotents on `MonoidAlgebra ℂ G` (witnessed on
$\mathrm{Equiv.Perm}\ (\mathrm{Fin}\ 3)$ together with a supporting extension for finite simple
groups), Fagnola--Pellicer subharmonic irreducibility and the uniform quantum Cayley bound, and
the quasi-subgroup irreducibility criterion.

## Main declarations

- `Papers.arxiv_2004_01234.IsReducibleWalk`, `Papers.arxiv_2004_01234.IsIrreducibleWalk`,
  `Papers.arxiv_2004_01234.IsQuantumSubgroupHom`,
  `Papers.arxiv_2004_01234.subgroupIndicatorProj`,
  `Papers.arxiv_2004_01234.IsSupportedOnQuantumSubgroup`.
- `Papers.arxiv_2004_01234.isIdempotentState_of_tendsto_convPow`,
  `Papers.arxiv_2004_01234.isIdempotentState_iff_exists_groupLikeProj`,
  `Papers.arxiv_2004_01234.stateSupportProj_idempotentState`,
  `Papers.arxiv_2004_01234.IsSupportedOnQuasiSubgroup`,
  `Papers.arxiv_2004_01234.IsSupportedOnProperQuasiSubgroup`,
  `Papers.arxiv_2004_01234.quantumSubgroup_tfae_of_isGroupLikeProj`,
  `Papers.arxiv_2004_01234.symmThreeNonCentralQuasiSubgroup`,
  `Papers.arxiv_2004_01234.simple_group_subgroupIndicatorProj_le_subgroupProj`.
- `Papers.arxiv_2004_01234.IsFagnolaPellicerIrreducible`,
  `Papers.arxiv_2004_01234.isFagnolaPellicerIrreducible_iff_isIrreducibleWalk`,
  `Papers.arxiv_2004_01234.exists_uniform_bound_of_isIrreducibleWalk`,
  `Papers.arxiv_2004_01234.stateSupportProj_cesaroAvgState_mono`,
  `Papers.arxiv_2004_01234.isIrreducibleWalk_iff_not_supportedOnProperQuasiSubgroup`.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`, Section 3, `main.tex:294-515`):
  - §3 Definition 3.1 (`main.tex:296-298`): `IsReducibleWalk`, `IsIrreducibleWalk`,
    `support_convPow_groupFunctionAlgebra`, `isIrreducibleWalk_groupFunctionAlgebra_iff`,
    `isIrreducibleWalk_groupFunctionAlgebra_iff_closure_eq_top`.
  - §3 Definition 3.2 (`main.tex:305-310`): `IsQuantumSubgroupHom`,
    `existsUnique_subgroupIndicatorProj`, `subgroupIndicatorProj`, `IsSupportedOnQuantumSubgroup`.
  - §3.1 (`main.tex:312-382`, Def. 3.3, Prop. 3.4, Prop. 3.5, Def. 3.6, Thm. 3.7):
    `isIdempotentState_of_tendsto_convPow`, `groupLikeProj_counit_and_antipode`,
    `isIdempotentState_iff_exists_groupLikeProj`, `stateSupportProj_idempotentState`,
    `IsSupportedOnQuasiSubgroup`, `IsSupportedOnProperQuasiSubgroup`,
    `quantumSubgroup_tfae_of_isGroupLikeProj`, `quantumSubgroup_tfae_of_isIdempotentState`.
  - §3.1.3 (`main.tex:393-411`): `idempotentState_subgroupProj_eq_posDefFunctional`,
    `rieszDensity_posDefFunctional_indicator`, `quantumSubgroup_monoidAlgebra_iff_normal`,
    `symmThreeNonCentralQuasiSubgroup`, plus the finite simple group extension
    `simple_group_subgroupIndicatorProj_le_subgroupProj`.
  - §3.2 (`main.tex:415-464`, Def. 3.8, Thm. 3.9, Thm. 3.10, Eq. (10), Cor. 3.11):
    `stochasticOperator_eq_self_of_isSupportedOnQuasiSubgroup`, `IsFagnolaPellicerIrreducible`,
    `isFagnolaPellicerIrreducible_iff_forall_harmonic`,
    `isFagnolaPellicerIrreducible_iff_isIrreducibleWalk`,
    `exists_uniform_bound_of_isIrreducibleWalk`.
  - §3.3 (`main.tex:465-515`, Prop. 3.12, Thm. 3.13, Eq. (11)): `IsSupportedOnQuasiSubgroup.conv`,
    `cesaroAvgState`, `stateSupportProj_cesaroAvgState_mono`,
    `isIrreducibleWalk_iff_not_supportedOnProperQuasiSubgroup`.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder MonoidAlgebra Pointwise TensorProduct

/-! ### Reducible and Irreducible Random Walks -/

section ReducibleAndIrreducible
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private lemma complex_ne_zero_iff_re_pos_of_nonneg {z : ℂ} (hz : 0 ≤ z) : z ≠ 0 ↔ 0 < z.re := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hz
  refine ⟨fun hne ↦ lt_of_le_of_ne hre fun h0 ↦
    hne (Complex.ext h0.symm (by simpa using him.symm)), fun hpos h0 ↦ ?_⟩
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- A random walk driven by $\nu \in M_p(G)$ is *reducible* if there exists a nonzero
$*$-projection $q \in 2^G$ such that $\nu^{\star k}(q) = 0$ for every $k \ge 1$. -/
def IsReducibleWalk (ν : WeakDual ℂ A) : Prop :=
  ∃ q : A, IsStarProjection q ∧ q ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → ν.convPow k q = 0
theorem isReducibleWalk_def (ν : WeakDual ℂ A) : IsReducibleWalk ν =
    (∃ q : A, IsStarProjection q ∧ q ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → ν.convPow k q = 0) := by rfl
@[simp, grind =] theorem isReducibleWalk_iff {ν : WeakDual ℂ A} : IsReducibleWalk ν ↔
    ∃ q : A, IsStarProjection q ∧ q ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k → ν.convPow k q = 0 := by rfl

/-- A random walk driven by $\nu \in M_p(G)$ is *irreducible* if it is not reducible. -/
def IsIrreducibleWalk (ν : WeakDual ℂ A) : Prop := ¬ IsReducibleWalk ν
theorem isIrreducibleWalk_def (ν : WeakDual ℂ A) :
    IsIrreducibleWalk ν = ¬ IsReducibleWalk ν := by rfl
@[simp, grind =] theorem isIrreducibleWalk_iff_not_reducible {ν : WeakDual ℂ A} :
    IsIrreducibleWalk ν ↔ ¬ IsReducibleWalk ν := by rfl

/-- Quantifier characterization: for every nonzero $q \in 2^G$, some $k \ge 1$ has
$\nu^{\star k}(q) \neq 0$. -/
theorem isIrreducibleWalk_iff {ν : WeakDual ℂ A} : IsIrreducibleWalk ν ↔
    ∀ q : A, IsStarProjection q → q ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ ν.convPow k q ≠ 0 := by
  simp only [isIrreducibleWalk_iff_not_reducible, isReducibleWalk_iff]; push Not; rfl

/-- For $\nu \in M_p(G)$, irreducibility is equivalent to $\mathrm{Re}\,\nu^{\star k}(q) > 0$ for
some $k \ge 1$ on every nonzero $q \in 2^G$. -/
theorem isIrreducibleWalk_iff_exists_re_pos {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    IsIrreducibleWalk ν ↔
      ∀ q : A, IsStarProjection q → q ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ 0 < (ν.convPow k q).re := by
  rw [isIrreducibleWalk_iff]
  refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ imp_congr_right fun _ ↦
    exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  exact complex_ne_zero_iff_re_pos_of_nonneg
    (WeakDual.isPositive_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k) q hq.nonneg)

/-- Complex-order positivity form of irreducibility for $\nu \in M_p(G)$. -/
theorem isIrreducibleWalk_iff_exists_pos {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    IsIrreducibleWalk ν ↔
      ∀ q : A, IsStarProjection q → q ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ 0 < ν.convPow k q := by
  rw [isIrreducibleWalk_iff_exists_re_pos hν]
  refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ imp_congr_right fun _ ↦
    exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  have him : 0 = (ν.convPow k q).im := (Complex.nonneg_iff.mp
    (WeakDual.isPositive_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k) q hq.nonneg)).2
  exact ⟨fun hre ↦ Complex.lt_def.mpr ⟨hre, him⟩, fun hlt ↦ (Complex.lt_def.mp hlt).1⟩
end ReducibleAndIrreducible

/-! ### Quantum Subgroups and Subgroup Indicator Projections -/

section QuantumSubgroups
private lemma eq_of_isStarProjection_of_annihilator_eq {R : Type*} [Ring R] [StarRing R] {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hset : ({x : R | x * p = 0} : Set R) = {x : R | x * q = 0}) : q = p := by
  have h1p : (1 - p) * q = 0 := by
    have hmem : 1 - p ∈ ({x : R | x * p = 0} : Set R) := hp.one_sub_mul_self
    rwa [hset] at hmem
  have h1q : (1 - q) * p = 0 := by
    have hmem : 1 - q ∈ ({x : R | x * q = 0} : Set R) := hq.one_sub_mul_self
    rwa [← hset] at hmem
  rw [sub_mul, one_mul] at h1p h1q
  calc q = star (p * q) := by rw [← sub_eq_zero.mp h1p, hq.isSelfAdjoint.star_eq]
    _ = p := by rw [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq,
                  ← sub_eq_zero.mp h1q]

/-- A unital $*$-homomorphism $\pi_{\mathrm{hom}} : F(G) \to F(H)$ exhibits $H$ as a *quantum
subgroup* of $G$ if it is surjective and intertwines comultiplication. -/
def IsQuantumSubgroupHom {A B : Type*} [CStarHopfAlgebra A] [CStarHopfAlgebra B]
    (π_hom : A →⋆ₐ[ℂ] B) : Prop :=
  Function.Surjective π_hom ∧ ∀ a : A, Coalgebra.comul (R := ℂ) (π_hom a) =
    TensorProduct.map π_hom.toLinearMap π_hom.toLinearMap (Coalgebra.comul (R := ℂ) a)
theorem isQuantumSubgroupHom_def {A B : Type*} [CStarHopfAlgebra A] [CStarHopfAlgebra B]
    (π_hom : A →⋆ₐ[ℂ] B) : IsQuantumSubgroupHom π_hom =
      (Function.Surjective π_hom ∧ ∀ a : A, Coalgebra.comul (R := ℂ) (π_hom a) =
        TensorProduct.map π_hom.toLinearMap π_hom.toLinearMap
          (Coalgebra.comul (R := ℂ) a)) := by rfl
@[simp, grind =] theorem isQuantumSubgroupHom_iff {A B : Type*} [CStarHopfAlgebra A]
    [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B} : IsQuantumSubgroupHom π_hom ↔
      Function.Surjective π_hom ∧ ∀ a : A, Coalgebra.comul (R := ℂ) (π_hom a) =
        TensorProduct.map π_hom.toLinearMap π_hom.toLinearMap
          (Coalgebra.comul (R := ℂ) a) := by rfl

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- Every quantum subgroup homomorphism $\pi_{\mathrm{hom}} : F(G) \to F(H)$ determines a unique
central group-like projection $\mathds{1}_H \in Z(F(G))$ generating $\ker \pi_{\mathrm{hom}}$. -/
theorem existsUnique_subgroupIndicatorProj {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) :
    ∃! p : A, p ∈ Subalgebra.center ℂ A ∧ CStarHopfAlgebra.IsGroupLikeProj p ∧
      (RingHom.ker π_hom : Set A) = {x : A | x * p = 0} ∧ π_hom p = 1 := by
  obtain ⟨p, ⟨hpc, ⟨hp, _, hker, hp1⟩⟩, _⟩ :=
    CStarHopfAlgebra.existsUnique_central_isGroupLikeProj_of_surjective π_hom hπ.1 hπ.2
  exact ⟨p, ⟨hpc, hp, hker, hp1⟩, fun q ⟨_, hq, hkerq, _⟩ ↦
    eq_of_isStarProjection_of_annihilator_eq hp.isStarProjection hq.isStarProjection
      (hker.symm.trans hkerq)⟩

/-- The unique central group-like indicator projection $\mathds{1}_H \in F(G)$ of a quantum
subgroup homomorphism $\pi_{\mathrm{hom}} : F(G) \to F(H)$. -/
def subgroupIndicatorProj {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    (hπ : IsQuantumSubgroupHom π_hom) : A := (existsUnique_subgroupIndicatorProj hπ).choose
theorem subgroupIndicatorProj_def {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    (hπ : IsQuantumSubgroupHom π_hom) :
    subgroupIndicatorProj hπ = (existsUnique_subgroupIndicatorProj hπ).choose := by rfl
theorem subgroupIndicatorProj_mem_center {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    (hπ : IsQuantumSubgroupHom π_hom) : subgroupIndicatorProj hπ ∈ Subalgebra.center ℂ A :=
  (existsUnique_subgroupIndicatorProj hπ).choose_spec.1.1
theorem isGroupLikeProj_subgroupIndicatorProj {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) :
    CStarHopfAlgebra.IsGroupLikeProj (subgroupIndicatorProj hπ) :=
  (existsUnique_subgroupIndicatorProj hπ).choose_spec.1.2.1
@[simp] theorem isStarProjection_subgroupIndicatorProj {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) :
    IsStarProjection (subgroupIndicatorProj hπ) :=
  (isGroupLikeProj_subgroupIndicatorProj hπ).isStarProjection
theorem ker_eq_mul_subgroupIndicatorProj_eq_zero {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) :
    (RingHom.ker π_hom : Set A) = {x : A | x * subgroupIndicatorProj hπ = 0} :=
  (existsUnique_subgroupIndicatorProj hπ).choose_spec.1.2.2.1
@[simp, grind =] theorem map_subgroupIndicatorProj {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) :
    π_hom (subgroupIndicatorProj hπ) = 1 :=
  (existsUnique_subgroupIndicatorProj hπ).choose_spec.1.2.2.2

/-- Any $*$-projection $q$ satisfying $\ker \pi_{\mathrm{hom}} = \{x \mid x q = 0\}$ equals
`subgroupIndicatorProj hπ`. -/
theorem eq_subgroupIndicatorProj_of_ker_eq {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    (hπ : IsQuantumSubgroupHom π_hom) {q : A} (hq : IsStarProjection q)
    (hker : (RingHom.ker π_hom : Set A) = {x : A | x * q = 0}) : q = subgroupIndicatorProj hπ :=
  eq_of_isStarProjection_of_annihilator_eq (isStarProjection_subgroupIndicatorProj hπ) hq
    ((ker_eq_mul_subgroupIndicatorProj_eq_zero hπ).symm.trans hker)

/-- Direct-sum decomposition $F(G) = F(G)\mathds{1}_H \oplus \ker \pi_{\mathrm{hom}}$. -/
theorem mul_subgroupIndicatorProj_decomp {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    (hπ : IsQuantumSubgroupHom π_hom) (x : A) :
    x = x * subgroupIndicatorProj hπ + x * (1 - subgroupIndicatorProj hπ) ∧
      x * (1 - subgroupIndicatorProj hπ) ∈ RingHom.ker π_hom ∧
      π_hom (x * subgroupIndicatorProj hπ) = π_hom x :=
  ⟨by rw [← mul_add, add_sub_cancel, mul_one], by change π_hom _ = 0; simp, by simp⟩

/-- A state $\nu \in M_p(G)$ is *supported on the quantum subgroup* $H$ if
$p_\nu \le \mathds{1}_H$. -/
def IsSupportedOnQuantumSubgroup {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    (hπ : IsQuantumSubgroupHom π_hom) {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) : Prop :=
  stateSupportProj hν ≤ subgroupIndicatorProj hπ
theorem isSupportedOnQuantumSubgroup_def {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    (hπ : IsQuantumSubgroupHom π_hom) {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    IsSupportedOnQuantumSubgroup hπ hν =
      (stateSupportProj hν ≤ subgroupIndicatorProj hπ) := by rfl
@[simp, grind =] theorem isSupportedOnQuantumSubgroup_iff {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} {hπ : IsQuantumSubgroupHom π_hom} {ν : WeakDual ℂ A}
    {hν : ν ∈ TauCeti.stateSpace A} :
    IsSupportedOnQuantumSubgroup hπ hν ↔ stateSupportProj hν ≤ subgroupIndicatorProj hπ := by rfl
theorem isSupportedOnQuantumSubgroup_iff_apply_eq_one {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    IsSupportedOnQuantumSubgroup hπ hν ↔ ν (subgroupIndicatorProj hπ) = 1 :=
  (apply_eq_one_iff_stateSupportProj_le hν (isStarProjection_subgroupIndicatorProj hπ)).symm

/-- If $\nu, \mu \in M_p(G)$ are supported on a quantum subgroup $H$, so is $\nu \star \mu$. -/
theorem IsSupportedOnQuantumSubgroup.conv {B : Type*} [CStarHopfAlgebra B] {π_hom : A →⋆ₐ[ℂ] B}
    {hπ : IsQuantumSubgroupHom π_hom} {ν μ : WeakDual ℂ A} {hν : ν ∈ TauCeti.stateSpace A}
    {hμ : μ ∈ TauCeti.stateSpace A} (hνH : IsSupportedOnQuantumSubgroup hπ hν)
    (hμH : IsSupportedOnQuantumSubgroup hπ hμ) :
    IsSupportedOnQuantumSubgroup hπ (WeakDual.conv_mem_stateSpace hν hμ) := by
  rw [isSupportedOnQuantumSubgroup_iff_apply_eq_one] at hνH hμH ⊢
  let p := subgroupIndicatorProj hπ
  have hp_gl := isGroupLikeProj_subgroupIndicatorProj hπ
  have hp_proj := isStarProjection_subgroupIndicatorProj hπ
  have h1 : 1 - p ∈ μ.leftNullIdeal (WeakDual.isPositive_of_mem_stateSpace hμ) := by
    rw [WeakDual.mem_leftNullIdeal_iff, hp_proj.one_sub.isSelfAdjoint.star_eq,
      hp_proj.one_sub.isIdempotentElem.eq, map_sub, TauCeti.map_one_of_mem_stateSpace hμ, hμH,
      sub_self]
  have h0 : μ (CStarHopfAlgebra.markovSlice ν p * (1 - p)) = 0 :=
    (WeakDual.isPositive_of_mem_stateSpace hμ).apply_eq_zero_of_mem_leftNullIdeal
      ((WeakDual.isClosedLeftIdeal_leftNullIdeal μ _).mul_mem _ h1)
  have hmul : μ (CStarHopfAlgebra.markovSlice ν p * p) = μ (CStarHopfAlgebra.markovSlice ν p) := by
    rwa [mul_sub, mul_one, map_sub, sub_eq_zero, eq_comm] at h0
  rw [WeakDual.conv_apply_eq_markovSlice, ← hmul, hp_gl.markovSlice_mul_self ν, map_smul, hνH,
    smul_eq_mul, one_mul]
  exact hμH
end QuantumSubgroups

/-! ### Idempotent States, Group-Like Projections, and Quasi-Subgroups -/

section QuasiSubgroupDefs
variable {A : Type*} [CStarHopfAlgebra A]

/-- A functional $\nu$ is *supported on the quasi-subgroup* $p \in 2^G$ if $p$ is a group-like
projection and $\nu(p) = 1$. -/
def IsSupportedOnQuasiSubgroup (ν : WeakDual ℂ A) (p : A) : Prop :=
  CStarHopfAlgebra.IsGroupLikeProj p ∧ ν p = 1

theorem isSupportedOnQuasiSubgroup_def (ν : WeakDual ℂ A) (p : A) :
    IsSupportedOnQuasiSubgroup ν p = (CStarHopfAlgebra.IsGroupLikeProj p ∧ ν p = 1) := by rfl
@[simp, grind =] theorem isSupportedOnQuasiSubgroup_iff {ν : WeakDual ℂ A} {p : A} :
    IsSupportedOnQuasiSubgroup ν p ↔ CStarHopfAlgebra.IsGroupLikeProj p ∧ ν p = 1 := by rfl

/-- A functional $\nu$ is *supported on a proper quasi-subgroup* if $\nu(p) = 1$ for some
group-like projection $p \neq 1$. -/
def IsSupportedOnProperQuasiSubgroup (ν : WeakDual ℂ A) : Prop :=
  ∃ p : A, p ≠ 1 ∧ IsSupportedOnQuasiSubgroup ν p

theorem isSupportedOnProperQuasiSubgroup_def (ν : WeakDual ℂ A) :
    IsSupportedOnProperQuasiSubgroup ν = ∃ p : A, p ≠ 1 ∧ IsSupportedOnQuasiSubgroup ν p := by rfl
@[simp, grind =] theorem isSupportedOnProperQuasiSubgroup_iff {ν : WeakDual ℂ A} :
    IsSupportedOnProperQuasiSubgroup ν ↔ ∃ p : A, p ≠ 1 ∧ IsSupportedOnQuasiSubgroup ν p := by rfl

/-- Strict-inequality form $p < 1$ of `IsSupportedOnProperQuasiSubgroup`. -/
theorem isSupportedOnProperQuasiSubgroup_iff_lt_one [PartialOrder A] [StarOrderedRing A]
    {ν : WeakDual ℂ A} :
    IsSupportedOnProperQuasiSubgroup ν ↔ ∃ p : A, p < 1 ∧ IsSupportedOnQuasiSubgroup ν p :=
  exists_congr fun _ ↦ ⟨fun ⟨hne, hp⟩ ↦
    ⟨lt_of_le_of_ne (isSupportedOnQuasiSubgroup_iff.mp hp).1.isStarProjection.le_one hne, hp⟩,
    fun ⟨hlt, hp⟩ ↦ ⟨hlt.ne, hp⟩⟩
end QuasiSubgroupDefs

section IdempotentStates
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

theorem convPow_add (ω : WeakDual ℂ A) (m n : ℕ) :
    (ω.convPow m).conv (ω.convPow n) = ω.convPow (m + n) := by
  induction m with
  | zero => rw [WeakDual.convPow_zero, WeakDual.counitState_conv, Nat.zero_add]
  | succ _ ih =>
      rw [WeakDual.convPow_succ, WeakDual.conv_assoc, ih, Nat.succ_add, WeakDual.convPow_succ]

/-- If the convolution powers $(\nu^{\star k})_{k \ge 1}$ of $\nu \in M_p(G)$ converge to
$\nu_\infty$, then $\nu_\infty$ is an idempotent state. -/
theorem isIdempotentState_of_tendsto_convPow {ν φ : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hlim : Tendsto (fun k : ℕ ↦ ν.convPow (k + 1)) atTop (𝓝 φ)) : φ.IsIdempotentState := by
  have heval (a : A) : Tendsto (fun k : ℕ ↦ ν.convPow (k + 1) a) atTop (𝓝 (φ a)) :=
    ((WeakDual.eval_continuous a).tendsto φ).comp hlim
  have hmem : φ ∈ TauCeti.stateSpace A :=
    TauCeti.isCompact_stateSpace.isClosed.mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ ν.convPow_mem_stateSpace hν (k + 1))
  refine ⟨hmem, DFunLike.ext _ _ fun a ↦ ?_⟩
  let r := ℛ ℂ a
  have hconv : Tendsto
      (fun k : ℕ ↦ ∑ i ∈ r.index, ν.convPow (k + 1) (r.left i) * ν.convPow (k + 1) (r.right i))
      atTop (𝓝 ((φ.conv φ) a)) := by
    rw [WeakDual.conv_apply_repr φ φ r]; classical
    induction r.index using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((heval (r.left i)).mul (heval (r.right i))).add ih
  have hdouble : Tendsto (fun k : ℕ ↦ ν.convPow ((2 * k + 1) + 1) a) atTop (𝓝 (φ a)) :=
    (heval a).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have heq :
      (fun k : ℕ ↦ ∑ i ∈ r.index, ν.convPow (k + 1) (r.left i) * ν.convPow (k + 1) (r.right i)) =
        fun k : ℕ ↦ ν.convPow ((2 * k + 1) + 1) a := funext fun k ↦ by
    rw [← WeakDual.conv_apply_repr _ _ r, convPow_add,
      show (k + 1) + (k + 1) = (2 * k + 1) + 1 by omega]
  rw [heq] at hconv; exact tendsto_nhds_unique hconv hdouble

/-- Landstad--Van Daele identities $\varepsilon(p) = 1$ and $S(p) = p$ for group-like $p$. -/
theorem groupLikeProj_counit_and_antipode {p : A} (hp : CStarHopfAlgebra.IsGroupLikeProj p) :
    Coalgebra.counit (R := ℂ) p = 1 ∧ HopfAlgebra.antipode ℂ p = p :=
  ⟨hp.counit_eq_one, hp.antipode_eq_self⟩

/-- Franz--Skalski characterization of idempotent states via group-like projections. -/
theorem isIdempotentState_iff_exists_groupLikeProj {φ : WeakDual ℂ A} :
    φ.IsIdempotentState ↔ ∃ p : A, CStarHopfAlgebra.IsGroupLikeProj p ∧ ∀ f : A,
      φ f = (CStarHopfAlgebra.haarState A p)⁻¹ * CStarHopfAlgebra.haarState A (f * p) := by
  refine ⟨fun hφ ↦ ⟨φ.supportProjection hφ.isPositive,
    hφ.isGroupLikeProj_supportProjection hφ.isPositive, fun f ↦
      (DFunLike.congr_fun (hφ.eq_idempotentState hφ.isPositive) f).trans
        ((hφ.isGroupLikeProj_supportProjection hφ.isPositive).idempotentState_apply f)⟩,
    fun ⟨p, hp, happly⟩ ↦ ?_⟩
  have hφ_eq : φ = hp.idempotentState :=
    DFunLike.ext _ _ fun f ↦ (happly f).trans (hp.idempotentState_apply f).symm
  exact hφ_eq ▸ hp.isIdempotentState_idempotentState

/-- For a state $\varphi \in M_p(G)$, $\varphi \star \varphi = \varphi$ iff $\varphi$ is given by
integration against a normalized group-like projection $p \in 2^G$. -/
theorem conv_self_iff_exists_groupLikeProj {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    φ.conv φ = φ ↔ ∃ p : A, CStarHopfAlgebra.IsGroupLikeProj p ∧ ∀ f : A,
      φ f = (CStarHopfAlgebra.haarState A p)⁻¹ * CStarHopfAlgebra.haarState A (f * p) := by
  rw [← isIdempotentState_iff_exists_groupLikeProj, WeakDual.isIdempotentState_iff]
  exact ⟨fun hconv ↦ ⟨hφ, hconv⟩, And.right⟩

/-- Riesz density $f_\varphi = \left(\int_G p_\varphi\right)^{-1} p_\varphi$ of an idempotent
state $\varphi \in M_p(G)$. -/
theorem rieszDensity_of_isIdempotentState {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState) :
    φ.rieszDensity = (CStarHopfAlgebra.haarState A (stateSupportProj hφ.mem_stateSpace))⁻¹ •
      stateSupportProj hφ.mem_stateSpace := by
  rw [stateSupportProj_def]; exact hφ.rieszDensity_eq _

/-- Kawada--Itô characterization on `GroupFunctionAlgebra G`: idempotent states are normalized
subgroup-indicator Haar states. -/
theorem isIdempotentState_groupFunctionAlgebra_iff {G : Type*} [Group G] [Fintype G]
    {φ : WeakDual ℂ (GroupFunctionAlgebra G)} : φ.IsIdempotentState ↔
      ∃ H : Subgroup G,
        φ = (GroupFunctionAlgebra.isGroupLikeProj_indicatorProj_subgroup H).idempotentState := by
  rw [isIdempotentState_iff_exists_groupLikeProj]
  refine ⟨fun ⟨p, hp, happly⟩ ↦ ?_, fun ⟨H, hH⟩ ↦ ⟨GroupFunctionAlgebra.indicatorProj (H : Set G),
    GroupFunctionAlgebra.isGroupLikeProj_indicatorProj_subgroup H, fun f ↦
      hH ▸ (GroupFunctionAlgebra.isGroupLikeProj_indicatorProj_subgroup H).idempotentState_apply
        f⟩⟩
  obtain ⟨H, rfl⟩ := GroupFunctionAlgebra.isGroupLikeProj_iff_exists_subgroup.mp hp
  have hgl := GroupFunctionAlgebra.isGroupLikeProj_indicatorProj_subgroup H
  exact ⟨H, DFunLike.ext _ _ fun f ↦ (happly f).trans (hgl.idempotentState_apply f).symm⟩

/-- The support projection $p_{\phi_S}$ of the idempotent state $\phi_S$ associated with a
group-like projection $p$ equals $p$. -/
@[simp, grind =] theorem stateSupportProj_idempotentState {p : A}
    (hp : CStarHopfAlgebra.IsGroupLikeProj p) :
    stateSupportProj hp.idempotentState_mem_stateSpace = p := by
  rw [stateSupportProj_def]; exact hp.supportProjection_idempotentState _

theorem isSupportedOnQuasiSubgroup_iff_stateSupportProj_le {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) {p : A} : IsSupportedOnQuasiSubgroup ν p ↔
      CStarHopfAlgebra.IsGroupLikeProj p ∧ stateSupportProj hν ≤ p :=
  isSupportedOnQuasiSubgroup_iff.trans
    (and_congr_right fun hp ↦ apply_eq_one_iff_stateSupportProj_le hν hp.isStarProjection)

theorem isSupportedOnQuantumSubgroup_iff_quasiSubgroup {B : Type*} [CStarHopfAlgebra B]
    {π_hom : A →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    IsSupportedOnQuantumSubgroup hπ hν ↔
      IsSupportedOnQuasiSubgroup ν (subgroupIndicatorProj hπ) := by
  rw [isSupportedOnQuantumSubgroup_iff_apply_eq_one, isSupportedOnQuasiSubgroup_iff]
  exact ⟨fun h1 ↦ ⟨isGroupLikeProj_subgroupIndicatorProj hπ, h1⟩, And.right⟩

theorem isSupportedOnProperQuasiSubgroup_iff_stateSupportProj_le {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : IsSupportedOnProperQuasiSubgroup ν ↔
      ∃ p : A, CStarHopfAlgebra.IsGroupLikeProj p ∧ p < 1 ∧ stateSupportProj hν ≤ p := by
  rw [isSupportedOnProperQuasiSubgroup_iff_lt_one]
  refine exists_congr fun p ↦ ?_
  rw [isSupportedOnQuasiSubgroup_iff_stateSupportProj_le hν]; tauto
end IdempotentStates

/-! ### Franz--Skalski Quantum-Subgroup Equivalence -/

section FranzSkalskiSubgroupTheorem
universe u
variable {A : Type u} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- Five-way Franz--Skalski equivalence for a group-like projection $p = \mathds{1}_S \in 2^G$:
quantum-subgroup realization, two-sidedness, $*$-invariance, or $S$-invariance of $N_{\phi_S}$,
and centrality $p \in Z(F(G))$. -/
theorem quantumSubgroup_tfae_of_isGroupLikeProj {p : A}
    (hp : CStarHopfAlgebra.IsGroupLikeProj p) :
    List.TFAE
      [∃ (B : Type u) (_ : CStarHopfAlgebra B) (π_hom : A →⋆ₐ[ℂ] B),
          IsQuantumSubgroupHom π_hom ∧ (RingHom.ker π_hom : Set A) = {x : A | x * p = 0},
        ∀ x ∈ hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState, ∀ a : A,
          x * a ∈ hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState,
        ∀ x ∈ hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState,
          star x ∈ hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState,
        ∀ x ∈ hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState,
          HopfAlgebra.antipode ℂ x ∈
            hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState,
        p ∈ Subalgebra.center ℂ A] := by
  tfae_have 1 ↔ 5 := ⟨fun ⟨_, _, _, hπ, hker⟩ ↦ by
      rw [eq_subgroupIndicatorProj_of_ker_eq hπ hp.isStarProjection hker]
      exact subgroupIndicatorProj_mem_center hπ,
    fun hp_center ↦ ⟨CStarHopfAlgebra.SubgroupCorner hp hp_center, inferInstance,
      CStarHopfAlgebra.subgroupCornerProj hp hp_center,
      ⟨CStarHopfAlgebra.surjective_subgroupCornerProj hp hp_center,
        CStarHopfAlgebra.comul_subgroupCornerProj hp hp_center⟩,
      CStarHopfAlgebra.ker_subgroupCornerProj hp hp_center⟩⟩
  tfae_have 5 ↔ 2 := hp.mem_center_iff_leftNullIdeal_mul_mem hp.isPositive_idempotentState
  tfae_have 5 ↔ 3 := hp.mem_center_iff_leftNullIdeal_star_mem hp.isPositive_idempotentState
  tfae_have 5 ↔ 4 := hp.mem_center_iff_leftNullIdeal_antipode_mem hp.isPositive_idempotentState
  tfae_finish

/-- Five-way Franz--Skalski equivalence stated directly for an idempotent state $\phi \in M_p(G)$
with left null ideal $N_\phi$ and group-like support projection $p_\phi$. -/
theorem quantumSubgroup_tfae_of_isIdempotentState {φ : WeakDual ℂ A} (hφ : φ.IsIdempotentState) :
    List.TFAE
      [∃ (B : Type u) (_ : CStarHopfAlgebra B) (π_hom : A →⋆ₐ[ℂ] B),
          IsQuantumSubgroupHom π_hom ∧
            (RingHom.ker π_hom : Set A) = {x : A | x * stateSupportProj hφ.mem_stateSpace = 0},
        ∀ x ∈ φ.leftNullIdeal hφ.isPositive, ∀ a : A, x * a ∈ φ.leftNullIdeal hφ.isPositive,
        ∀ x ∈ φ.leftNullIdeal hφ.isPositive, star x ∈ φ.leftNullIdeal hφ.isPositive,
        ∀ x ∈ φ.leftNullIdeal hφ.isPositive,
          HopfAlgebra.antipode ℂ x ∈ φ.leftNullIdeal hφ.isPositive,
        stateSupportProj hφ.mem_stateSpace ∈ Subalgebra.center ℂ A] := by
  have hp : CStarHopfAlgebra.IsGroupLikeProj (stateSupportProj hφ.mem_stateSpace) := by
    rw [stateSupportProj_def]; exact hφ.isGroupLikeProj_supportProjection hφ.isPositive
  have hφ_apply (f : A) : φ f = hp.idempotentState f := by
    refine (DFunLike.congr_fun (hφ.eq_idempotentState hφ.isPositive) f).trans ?_
    rw [CStarHopfAlgebra.IsGroupLikeProj.idempotentState_apply,
      CStarHopfAlgebra.IsGroupLikeProj.idempotentState_apply, stateSupportProj_def]
  have hnull : φ.leftNullIdeal hφ.isPositive =
      hp.idempotentState.leftNullIdeal hp.isPositive_idempotentState := by
    ext x; rw [WeakDual.mem_leftNullIdeal_iff, WeakDual.mem_leftNullIdeal_iff, hφ_apply]
  rw [hnull]; exact quantumSubgroup_tfae_of_isGroupLikeProj hp
end FranzSkalskiSubgroupTheorem

/-! ### Cocommutative Idempotents and Non-Subgroup Quasi-Subgroups -/

private lemma monoidAlgebra_coeff_finset_sum {G ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra ℂ G) (g : G) : (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih]

section CocommutativeIdempotents
universe u

variable {G : Type u} [Group G] [Finite G]

/-- On $\mathbb{C}[G]$, the idempotent state associated with $\chi_H = \mathrm{subgroupProj}\ H$
is the positive-definite functional given by the subgroup indicator $\mathds{1}_H$. -/
theorem idempotentState_subgroupProj_eq_posDefFunctional (H : Subgroup G) :
    (MonoidAlgebra.isGroupLikeProj_subgroupProj H).idempotentState =
      MonoidAlgebra.posDefFunctional ((H : Set G).indicator 1) := by
  apply (MonoidAlgebra.posDefFunctionalEquiv G).symm.injective; ext g
  rw [MonoidAlgebra.posDefFunctionalEquiv_symm_apply, ← MonoidAlgebra.posDefFunctionalEquiv_apply,
    LinearEquiv.symm_apply_apply, CStarHopfAlgebra.IsGroupLikeProj.idempotentState_apply,
    CStarHopfAlgebra.haarState_monoidAlgebra_apply,
    MonoidAlgebra.coeff_subgroupProj_of_mem H H.one_mem, inv_inv]
  by_cases hg : g ∈ H
  · have hcard : (Nat.card H : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)
    rw [Set.indicator_of_mem hg 1, Pi.one_apply,
      MonoidAlgebra.single_mul_subgroupProj_of_mem H hg,
      CStarHopfAlgebra.haarState_monoidAlgebra_apply,
      MonoidAlgebra.coeff_subgroupProj_of_mem H H.one_mem, mul_inv_cancel₀ hcard]
  · rw [Set.indicator_of_notMem hg 1, CStarHopfAlgebra.haarState_monoidAlgebra_apply]
    have hcoeff0 :
        (MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.subgroupProj H).coeff 1 = 0 := by
      rw [MonoidAlgebra.subgroupProj_def, mul_smul_comm, Finset.mul_sum, MonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, monoidAlgebra_coeff_finset_sum, smul_eq_mul]
      have hsum0 : (∑ x ∈ (Set.toFinite (H : Set G)).toFinset,
          (MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single x (1 : ℂ)).coeff 1) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne (fun hc ↦ hg <| by
              have hx_mem : x ∈ H := (Set.toFinite (H : Set G)).mem_toFinset.mp hx
              simpa [eq_inv_of_mul_eq_one_left hc.symm] using H.inv_mem hx_mem)]
      rw [hsum0, mul_zero]
    rw [hcoeff0, mul_zero]

/-- For any subgroup $H \le G$, $\mathds{1}_H$ defines an idempotent state on $\mathbb{C}[G]$. -/
theorem isIdempotentState_posDefFunctional_indicator (H : Subgroup G) :
    (MonoidAlgebra.posDefFunctional ((H : Set G).indicator 1)).IsIdempotentState := by
  rw [← idempotentState_subgroupProj_eq_posDefFunctional]
  exact (MonoidAlgebra.isGroupLikeProj_subgroupProj H).isIdempotentState_idempotentState

@[simp, grind =] theorem stateSupportProj_posDefFunctional_indicator (H : Subgroup G) :
    stateSupportProj (isIdempotentState_posDefFunctional_indicator H).mem_stateSpace =
      MonoidAlgebra.subgroupProj H := by
  have heq := idempotentState_subgroupProj_eq_posDefFunctional H; simp [← heq]

/-- On $\mathbb{C}[G]$, $\chi_H = \mathrm{subgroupProj}\ H$ arises from a quantum subgroup of
$\widehat{G}$ if and only if $H$ is a normal subgroup of $G$. -/
theorem quantumSubgroup_monoidAlgebra_iff_normal (H : Subgroup G) :
    (∃ (B : Type u) (_ : CStarHopfAlgebra B) (π_hom : MonoidAlgebra ℂ G →⋆ₐ[ℂ] B),
      IsQuantumSubgroupHom π_hom ∧ (RingHom.ker π_hom : Set (MonoidAlgebra ℂ G)) =
        {x : MonoidAlgebra ℂ G | x * MonoidAlgebra.subgroupProj H = 0}) ↔ H.Normal :=
  ((quantumSubgroup_tfae_of_isGroupLikeProj (MonoidAlgebra.isGroupLikeProj_subgroupProj H)).out 1
    5).trans (MonoidAlgebra.subgroupProj_mem_center_iff_normal H)
end CocommutativeIdempotents

section CocommutativeRieszAndExample
universe u

/-- Riesz density $\varphi_{\mathds{1}_H} = \sum_{h \in H} \delta^h =
\left(\int_{\widehat{G}} \chi_H\right)^{-1} \chi_H$ on $\mathbb{C}[G]$. -/
theorem rieszDensity_posDefFunctional_indicator {G : Type u} [Group G] [Fintype G]
    (H : Subgroup G) :
    (MonoidAlgebra.posDefFunctional ((H : Set G).indicator 1)).rieszDensity =
      ∑ g : G, MonoidAlgebra.single g ((H : Set G).indicator 1 g) ∧
    (MonoidAlgebra.posDefFunctional ((H : Set G).indicator 1)).rieszDensity =
      (CStarHopfAlgebra.haarState (MonoidAlgebra ℂ G) (MonoidAlgebra.subgroupProj H))⁻¹ •
        MonoidAlgebra.subgroupProj H := by
  refine ⟨?_, ?_⟩
  · rw [MonoidAlgebra.rieszDensity_posDefFunctional]
    refine Finset.sum_congr rfl fun g _ ↦ congrArg (MonoidAlgebra.single g) ?_
    by_cases hg : g ∈ H
    · rw [Set.indicator_of_mem (H.inv_mem hg), Set.indicator_of_mem hg]; rfl
    · have hginv : g⁻¹ ∉ (H : Set G) := fun h ↦ hg (by simpa using H.inv_mem h)
      rw [Set.indicator_of_notMem hginv, Set.indicator_of_notMem hg]
  · rw [← idempotentState_subgroupProj_eq_posDefFunctional]
    exact (MonoidAlgebra.isGroupLikeProj_subgroupProj H).rieszDensity_idempotentState

/-- The non-normal two-element transposition subgroup $\langle (0\ 1) \rangle \le S_3$. -/
def symmThreeSwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 0 1}

theorem symmThreeSwapSubgroup_def :
    symmThreeSwapSubgroup = Subgroup.closure {Equiv.swap (0 : Fin 3) 1} := by rfl

/-- Concrete non-central proper group-like projection $\chi_{\langle (0\ 1)\rangle} \in
\mathbb{C}[S_3]$ witnessing a proper quasi-subgroup of $\widehat{S_3}$ that is not a subgroup. -/
def symmThreeNonCentralQuasiSubgroup : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  MonoidAlgebra.subgroupProj symmThreeSwapSubgroup

theorem symmThreeNonCentralQuasiSubgroup_def :
    symmThreeNonCentralQuasiSubgroup = MonoidAlgebra.subgroupProj symmThreeSwapSubgroup := by rfl

/-- `symmThreeNonCentralQuasiSubgroup` is a proper group-like projection ($\neq 1, \eta$) in
$\mathbb{C}[S_3]$ that does not lie in the center. -/
theorem isGroupLikeProj_and_not_central_symmThreeNonCentralQuasiSubgroup :
    CStarHopfAlgebra.IsGroupLikeProj symmThreeNonCentralQuasiSubgroup ∧
      symmThreeNonCentralQuasiSubgroup ≠ 1 ∧
      symmThreeNonCentralQuasiSubgroup ≠
        CStarHopfAlgebra.haarProjection (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      symmThreeNonCentralQuasiSubgroup ∉
        Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
  rw [symmThreeNonCentralQuasiSubgroup_def]
  let K : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {σ | σ 2 = 2}, one_mem' := rfl
      mul_mem' := fun {σ τ} hσ hτ ↦ by change σ (τ 2) = 2; rw [hτ, hσ]
      inv_mem' := fun {σ} hσ ↦ by
        change σ⁻¹ 2 = 2; exact (congrArg (σ⁻¹ ·) hσ.symm).trans (σ.symm_apply_apply 2) }
  have hle : symmThreeSwapSubgroup ≤ K := by
    rw [symmThreeSwapSubgroup_def, Subgroup.closure_le]; intro σ hσ
    rw [Set.mem_singleton_iff.mp hσ]; change Equiv.swap (0 : Fin 3) 1 2 = 2; decide
  have hmem_swap : Equiv.swap (0 : Fin 3) 1 ∈ symmThreeSwapSubgroup := by
    rw [symmThreeSwapSubgroup_def]; exact Subgroup.subset_closure rfl
  have hne_bot : symmThreeSwapSubgroup ≠ ⊥ := fun hbot ↦ by
    have h0 := congrArg (· (0 : Fin 3)) (Subgroup.mem_bot.mp (hbot ▸ hmem_swap))
    revert h0; decide
  have hne_top : symmThreeSwapSubgroup ≠ ⊤ := fun htop ↦ by
    have hmem : Equiv.swap (1 : Fin 3) 2 ∈ K := hle (htop ▸ Subgroup.mem_top _)
    change Equiv.swap (1 : Fin 3) 2 2 = 2 at hmem; revert hmem; decide
  have hnot_normal : ¬ symmThreeSwapSubgroup.Normal := fun hnorm ↦ by
    let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hconj : g * h * g⁻¹ ∈ K := hle (hnorm.conj_mem h hmem_swap g)
    change (g * h * g⁻¹) 2 = 2 at hconj; revert hconj; decide
  refine ⟨MonoidAlgebra.isGroupLikeProj_subgroupProj _,
    (MonoidAlgebra.subgroupProj_eq_one_iff _).not.mpr hne_bot, ?_,
    (MonoidAlgebra.subgroupProj_mem_center_iff_normal _).not.mpr hnot_normal⟩
  rw [← MonoidAlgebra.subgroupProj_top, Ne, MonoidAlgebra.subgroupProj_inj]; exact hne_top

/-- Supporting simple-group subgroup-containment property on cocommutative duals: if $G$ is a
finite simple group and $H \le G$ is non-normal, then the only quantum subgroup of $\widehat{G}$
contained in the quasi-subgroup $\chi_H$ (satisfying $\mathds{1}_K \le \chi_H$) is the trivial
counit subgroup $\chi_G = \eta_{\widehat{G}}$ of $\widehat{G}$. -/
theorem simple_group_subgroupIndicatorProj_le_subgroupProj {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {H : Subgroup G} (hH : ¬ H.Normal) {B : Type*} [CStarHopfAlgebra B]
    {π_hom : MonoidAlgebra ℂ G →⋆ₐ[ℂ] B} (hπ : IsQuantumSubgroupHom π_hom) :
    subgroupIndicatorProj hπ ≤ MonoidAlgebra.subgroupProj H →
      subgroupIndicatorProj hπ = MonoidAlgebra.subgroupProj (⊤ : Subgroup G) ∧
        subgroupIndicatorProj hπ = CStarHopfAlgebra.haarProjection (MonoidAlgebra ℂ G) := by
  intro hle
  obtain ⟨N, hpN⟩ := MonoidAlgebra.isGroupLikeProj_monoidAlgebra_iff.mp
    (isGroupLikeProj_subgroupIndicatorProj hπ)
  have hN_norm : N.Normal := by
    have hc := subgroupIndicatorProj_mem_center hπ
    rw [hpN, MonoidAlgebra.subgroupProj_mem_center_iff_normal] at hc
    exact hc
  have hmul : MonoidAlgebra.subgroupProj N * MonoidAlgebra.subgroupProj H =
      MonoidAlgebra.subgroupProj N := by
    rw [← hpN]
    exact ((isStarProjection_subgroupIndicatorProj hπ).le_iff_mul_eq_left
      (MonoidAlgebra.isStarProjection_subgroupProj H)).mp hle
  have hHN : H ≤ N := by
    intro h hh
    have hmul_h : MonoidAlgebra.subgroupProj N * MonoidAlgebra.single h (1 : ℂ) =
        MonoidAlgebra.subgroupProj N := by
      calc MonoidAlgebra.subgroupProj N * MonoidAlgebra.single h (1 : ℂ)
          = (MonoidAlgebra.subgroupProj N * MonoidAlgebra.subgroupProj H) *
              MonoidAlgebra.single h (1 : ℂ) := by rw [hmul]
        _ = MonoidAlgebra.subgroupProj N *
              (MonoidAlgebra.subgroupProj H * MonoidAlgebra.single h (1 : ℂ)) := mul_assoc _ _ _
        _ = MonoidAlgebra.subgroupProj N * MonoidAlgebra.subgroupProj H := by
              rw [MonoidAlgebra.subgroupProj_mul_single_of_mem H hh]
        _ = MonoidAlgebra.subgroupProj N := hmul
    by_contra hhN
    have hcoeff := congrArg (fun x : MonoidAlgebra ℂ G ↦ x.coeff 1) hmul_h
    have hzero : (MonoidAlgebra.subgroupProj N * MonoidAlgebra.single h (1 : ℂ)).coeff 1 = 0 := by
      rw [MonoidAlgebra.subgroupProj_def, smul_mul_assoc, Finset.sum_mul,
        MonoidAlgebra.coeff_smul, Finsupp.smul_apply, monoidAlgebra_coeff_finset_sum]
      have hsum0 : ∑ x ∈ (Set.toFinite (N : Set G)).toFinset,
          (MonoidAlgebra.single x (1 : ℂ) * MonoidAlgebra.single h (1 : ℂ)).coeff 1 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne fun hc ↦ hhN <| by
              have hxN : x ∈ N := (Set.toFinite (N : Set G)).mem_toFinset.mp hx
              simpa [eq_inv_of_mul_eq_one_right hc.symm] using N.inv_mem hxN]
      rw [hsum0, smul_zero]
    rw [hzero, MonoidAlgebra.coeff_subgroupProj_of_mem N N.one_mem] at hcoeff
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)) hcoeff.symm
  have hH_bot : H ≠ ⊥ := fun hbot ↦ hH (hbot ▸ Subgroup.normal_bot)
  have hN_bot : N ≠ ⊥ := fun hbot ↦ hH_bot (le_bot_iff.mp (hbot ▸ hHN))
  have hN_top : N = ⊤ := hN_norm.eq_bot_or_eq_top.resolve_left hN_bot
  rw [hpN, hN_top]
  exact ⟨rfl, MonoidAlgebra.subgroupProj_top⟩
end CocommutativeRieszAndExample

/-! ### Subharmonic Projections and Fagnola--Pellicer Irreducibility -/

section SubharmonicDefs
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A]

/-- The stochastic operator $T_\nu$ is *irreducible in the sense of Fagnola and Pellicer* if
$F(G)$ admits no nontrivial proper $T_\nu$-invariant hereditary $C^*$-subalgebra. -/
def IsFagnolaPellicerIrreducible (ν : WeakDual ℂ A) : Prop :=
  (stochasticOperator ν).IsHereditarilyIrreducible

theorem isFagnolaPellicerIrreducible_def (ν : WeakDual ℂ A) :
    IsFagnolaPellicerIrreducible ν = (stochasticOperator ν).IsHereditarilyIrreducible := by rfl
@[simp, grind =] theorem isFagnolaPellicerIrreducible_iff {ν : WeakDual ℂ A} :
    IsFagnolaPellicerIrreducible ν ↔ (stochasticOperator ν).IsHereditarilyIrreducible := by rfl
end SubharmonicDefs

section SubharmonicProjections
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private lemma haarState_stochasticOperator {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (x : A) : CStarHopfAlgebra.haarState A (stochasticOperator ν x) =
      CStarHopfAlgebra.haarState A x := by
  rw [stochasticOperator_eq_markovSlice]; exact CStarHopfAlgebra.haarState_markovSlice hν x

/-- If $\nu \in M_p(G)$ is supported on a group-like projection $p \in 2^G$, then $T_\nu(p) = p$
and the hereditary corner $p F(G) p$ is $T_\nu$-invariant. -/
theorem stochasticOperator_eq_self_of_isSupportedOnQuasiSubgroup {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) {p : A} (hp : CStarHopfAlgebra.IsGroupLikeProj p)
    (hνp : IsSupportedOnQuasiSubgroup ν p) : stochasticOperator ν p = p ∧
      ∀ x ∈ hp.isStarProjection.corner, stochasticOperator ν x ∈ hp.isStarProjection.corner := by
  have hp_proj : IsStarProjection p := hp.isStarProjection
  have hTp_mul : stochasticOperator ν p * p = p := by
    rw [stochasticOperator_eq_markovSlice, hp.markovSlice_mul_self,
      (isSupportedOnQuasiSubgroup_iff.mp hνp).2, one_smul]
  have hTp_nonneg : 0 ≤ stochasticOperator ν p :=
    (stochasticOperator_unital_and_positive hν).2 p hp_proj.nonneg
  have hp_mul_Tp : p * stochasticOperator ν p = p := by
    calc p * stochasticOperator ν p = star (stochasticOperator ν p * p) := by
          rw [star_mul, hp_proj.isSelfAdjoint.star_eq,
            (IsSelfAdjoint.of_nonneg hTp_nonneg).star_eq]
      _ = p := by rw [hTp_mul, hp_proj.isSelfAdjoint.star_eq]
  have hdiff : stochasticOperator ν p - p = star (1 - p) * stochasticOperator ν p * (1 - p) := by
    rw [hp_proj.one_sub.isSelfAdjoint.star_eq, sub_mul (1 : A), one_mul, hp_mul_Tp,
      mul_sub, mul_one, sub_mul, hTp_mul, hp_proj.isIdempotentElem.eq, sub_self, sub_zero]
  have hsub : (stochasticOperator ν).IsSubharmonicProj p :=
    ⟨hp_proj, sub_nonneg.mp (hdiff ▸ star_left_conjugate_nonneg hTp_nonneg (1 - p))⟩
  have hharm : (stochasticOperator ν).IsHarmonicProj p :=
    hsub.isHarmonicProj (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
      (haarState_stochasticOperator hν)
  exact ⟨hharm.2, fun x hx ↦
    (isSchwarzMap_stochasticOperator hν).apply_mem_corner hp_proj hp_proj hharm.2 hx⟩

/-- For $\nu \in M_p(G)$ and $p \in 2^G$, $p \le T_\nu(p)$ is equivalent to $T_\nu(p) = p$. -/
theorem stochasticOperator_le_iff_eq_of_isStarProjection {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) {p : A} (hp : IsStarProjection p) :
    p ≤ stochasticOperator ν p ↔ stochasticOperator ν p = p :=
  ⟨fun hle ↦ (LinearMap.IsSubharmonicProj.isHarmonicProj
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
      (haarState_stochasticOperator hν) ⟨hp, hle⟩).2, fun heq ↦ heq.symm.le⟩

/-- Fagnola--Pellicer subharmonic-projection criterion (`T_ν(p) = p` form). -/
theorem isFagnolaPellicerIrreducible_iff_forall_harmonic {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : IsFagnolaPellicerIrreducible ν ↔
      ∀ p : A, IsStarProjection p → stochasticOperator ν p = p → p = 0 ∨ p = 1 := by
  rw [isFagnolaPellicerIrreducible_iff,
    (isSchwarzMap_stochasticOperator hν).isHereditarilyIrreducible_iff_forall_isHarmonicProj
      CStarHopfAlgebra.isFaithful_haarState (haarState_stochasticOperator hν)]
  exact forall_congr' fun p ↦ by rw [LinearMap.isHarmonicProj_iff, and_imp]

/-- Fagnola--Pellicer subharmonic-projection criterion (`p ≤ T_ν(p)` form). -/
theorem isFagnolaPellicerIrreducible_iff_forall_isSubharmonicProj {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : IsFagnolaPellicerIrreducible ν ↔
      ∀ p : A, (stochasticOperator ν).IsSubharmonicProj p → p = 0 ∨ p = 1 := by
  rw [isFagnolaPellicerIrreducible_iff]
  have hS := isSchwarzMap_stochasticOperator hν
  exact hS.isHereditarilyIrreducible_iff_forall_isSubharmonicProj
    CStarHopfAlgebra.isFaithful_haarState (haarState_stochasticOperator hν)

/-- Equivalence of Fagnola--Pellicer operator irreducibility of $T_\nu$ and irreducibility of the
random walk driven by $\nu \in M_p(G)$. -/
theorem isFagnolaPellicerIrreducible_iff_isIrreducibleWalk {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : IsFagnolaPellicerIrreducible ν ↔ IsIrreducibleWalk ν := by
  refine ⟨fun hFP ↦ ?_, fun hIrr ↦ ?_⟩
  · rw [isIrreducibleWalk_iff_exists_pos hν]; intro q hq hq_ne
    have hS := isSchwarzMap_stochasticOperator hν
    obtain ⟨k, hk, hpos⟩ := hS.exists_apply_pow_pos_of_isStarProjection_of_mem_stateSpace
      CStarHopfAlgebra.isFaithful_haarState (haarState_stochasticOperator hν)
      (isFagnolaPellicerIrreducible_iff.mp hFP) hq hq_ne
      CStarHopfAlgebra.counitState_mem_stateSpace
    rw [(stochasticOperator_properties hν hν).2.2.1 k q] at hpos
    exact ⟨k, (Finset.mem_Icc.mp hk).1, hpos⟩
  · rw [isFagnolaPellicerIrreducible_iff_forall_harmonic hν]; intro q hq hfix
    by_contra hntriv; push Not at hntriv; obtain ⟨hq0, hq1⟩ := hntriv
    have hpow_fix {r : A} (hr : stochasticOperator ν r = r) (k : ℕ) :
        ((stochasticOperator ν) ^ k) r = r := by
      induction k with
      | zero => rfl
      | succ _ ih => rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, hr]
    have hconv_counit {r : A} (hr : stochasticOperator ν r = r) (k : ℕ) :
        ν.convPow k r = Coalgebra.counit (R := ℂ) r := by
      rw [← (stochasticOperator_properties hν hν).2.2.1 k r, hpow_fix hr k,
        CStarHopfAlgebra.counitState_apply]
    rcases counit_eq_zero_or_one_of_isStarProjection hq with hε0 | hε1
    · exact hIrr ⟨q, hq, hq0, fun k _ ↦ (hconv_counit hfix k).trans hε0⟩
    · have hp_fix : stochasticOperator ν (1 - q) = 1 - q := by
        rw [map_sub, (stochasticOperator_unital_and_positive hν).1, hfix]
      have hp_ε : Coalgebra.counit (R := ℂ) (1 - q) = 0 := by
        rw [map_sub, Bialgebra.counit_one, hε1, sub_self]
      exact hIrr ⟨1 - q, hq.one_sub, sub_ne_zero.mpr hq1.symm,
        fun k _ ↦ (hconv_counit hp_fix k).trans hp_ε⟩

/-- Explicit dimension-bounded quantum Cayley step bound $1 \le k \le \dim_{\mathbb{C}} F(G)$. -/
theorem exists_pos_convPow_le_finrank_of_isIrreducibleWalk {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hIrr : IsIrreducibleWalk ν) {q : A}
    (hq : IsStarProjection q) (hq_ne : q ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Module.finrank ℂ A ∧ 0 < (ν.convPow k q).re := by
  have hS := isSchwarzMap_stochasticOperator hν
  have hFP := isFagnolaPellicerIrreducible_iff.mp
    ((isFagnolaPellicerIrreducible_iff_isIrreducibleWalk hν).mpr hIrr)
  obtain ⟨k, hk, hpos⟩ := hS.exists_apply_pow_pos_of_isStarProjection_of_mem_stateSpace
    CStarHopfAlgebra.isFaithful_haarState (haarState_stochasticOperator hν) hFP hq hq_ne
    CStarHopfAlgebra.counitState_mem_stateSpace
  rw [(stochasticOperator_properties hν hν).2.2.1 k q] at hpos
  exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, (Complex.lt_def.mp hpos).1⟩

/-- Uniform step bound for irreducible quantum random walks: there exists $k_0 \ge 1$ such that
for every nonzero $q \in 2^G$, some $1 \le k \le k_0$ has $\mathrm{Re}\,\nu^{\star k}(q) > 0$. -/
theorem exists_uniform_bound_of_isIrreducibleWalk {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hIrr : IsIrreducibleWalk ν) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ q : A, IsStarProjection q → q ≠ 0 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ k₀ ∧ 0 < (ν.convPow k q).re := by
  refine ⟨max 1 (Module.finrank ℂ A), le_max_left 1 _, fun q hq hq_ne ↦ ?_⟩
  obtain ⟨k, hk1, hkf, hpos⟩ :=
    exists_pos_convPow_le_finrank_of_isIrreducibleWalk hν hIrr hq hq_ne
  exact ⟨k, hk1, hkf.trans (le_max_right 1 _), hpos⟩
end SubharmonicProjections

/-! ### Quasi-Subgroup Irreducibility Criterion and Classical Specialization -/

section IrreducibilityCriterion
private lemma weakDual_finset_sum_apply {A ι : Type*} [CStarHopfAlgebra A] (s : Finset ι)
    (f : ι → WeakDual ℂ A) (a : A) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (f i a + ·) ih

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- If $\nu$ and $\mu \in M_p(G)$ are supported on a quasi-subgroup $p \in 2^G$, so is
$\nu \star \mu$. -/
theorem IsSupportedOnQuasiSubgroup.conv {ν μ : WeakDual ℂ A} {p : A}
    (hμ : μ ∈ TauCeti.stateSpace A) (hνp : IsSupportedOnQuasiSubgroup ν p)
    (hμp : IsSupportedOnQuasiSubgroup μ p) : IsSupportedOnQuasiSubgroup (ν.conv μ) p := by
  rw [isSupportedOnQuasiSubgroup_iff] at hνp hμp ⊢
  obtain ⟨hp_gl, hν1⟩ := hνp
  obtain ⟨_, hμ1⟩ := hμp
  refine ⟨hp_gl, ?_⟩
  let r := Coalgebra.Repr.arbitrary (R := ℂ) p
  let pair : A ⊗[ℂ] A →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((WeakDual.toStrongDual ν : A →ₗ[ℂ] ℂ).smulRight
      (WeakDual.toStrongDual μ : A →ₗ[ℂ] ℂ))
  have hpair_tmul (x y : A) : pair (x ⊗ₜ[ℂ] y) = ν x * μ y := rfl
  have hr_mul :
      ∑ i ∈ r.index, r.left i ⊗ₜ[ℂ] (r.right i * p) = p ⊗ₜ[ℂ] p := by
    calc ∑ i ∈ r.index, r.left i ⊗ₜ[ℂ] (r.right i * p)
        = ∑ i ∈ r.index, (r.left i ⊗ₜ[ℂ] r.right i) * (1 ⊗ₜ[ℂ] p) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = Coalgebra.comul (R := ℂ) p * (1 ⊗ₜ[ℂ] p) := by rw [← Finset.sum_mul, r.eq]
      _ = p ⊗ₜ[ℂ] p := hp_gl.comul_mul_one_tmul
  have hpair_eq : ∑ i ∈ r.index, ν (r.left i) * μ (r.right i * p) = 1 := by
    have h := congrArg pair hr_mul
    rw [map_sum, hpair_tmul, hν1, hμ1, mul_one] at h
    simpa only [hpair_tmul] using h
  have hterm (i : A × A) : μ (r.right i * p) = μ (r.right i) := by
    have hp_ge : stateSupportProj hμ ≤ p :=
      (apply_eq_one_iff_stateSupportProj_le hμ hp_gl.isStarProjection).mp hμ1
    let rμ : A := p - stateSupportProj hμ
    have hrμ_proj : IsStarProjection rμ :=
      ((isStarProjection_stateSupportProj hμ).le_iff_sub hp_gl.isStarProjection).mp hp_ge
    have hrμ_null :
        rμ ∈ μ.leftNullIdeal (WeakDual.isPositive_of_mem_stateSpace hμ) := by
      rw [WeakDual.mem_leftNullIdeal_iff, hrμ_proj.isSelfAdjoint.star_eq,
        hrμ_proj.isIdempotentElem.eq, map_sub, hμ1, apply_stateSupportProj hμ, sub_self]
    have hleft_null :
        μ (r.right i * rμ) = 0 :=
      (WeakDual.isPositive_of_mem_stateSpace hμ).apply_eq_zero_of_mem_leftNullIdeal
        ((WeakDual.isClosedLeftIdeal_leftNullIdeal μ _).mul_mem (r.right i) hrμ_null)
    calc μ (r.right i * p)
        = μ (r.right i * (stateSupportProj hμ + rμ)) := by simp [rμ]
      _ = μ (r.right i * stateSupportProj hμ) + μ (r.right i * rμ) := by
          rw [mul_add, map_add]
      _ = μ (r.right i * stateSupportProj hμ) := by rw [hleft_null, add_zero]
      _ = μ (r.right i) := (stateSupportProj_sandwich hμ (r.right i)).2.1
  rw [WeakDual.conv_apply_repr ν μ r]
  calc ∑ i ∈ r.index, ν (r.left i) * μ (r.right i)
      = ∑ i ∈ r.index, ν (r.left i) * μ (r.right i * p) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
    _ = 1 := hpair_eq

/-- If $\nu \in M_p(G)$ is supported on a quasi-subgroup $p \in 2^G$, so is $\nu^{\star k}$ for
all $k \in \mathbb{N}$. -/
theorem IsSupportedOnQuasiSubgroup.convPow {ν : WeakDual ℂ A} {p : A}
    (hν : ν ∈ TauCeti.stateSpace A) (hνp : IsSupportedOnQuasiSubgroup ν p) (k : ℕ) :
    IsSupportedOnQuasiSubgroup (ν.convPow k) p := by
  induction k with
  | zero =>
      rw [WeakDual.convPow_zero]
      exact ⟨hνp.1, hνp.1.counit_eq_one⟩
  | succ k ih =>
      rw [WeakDual.convPow_succ]
      exact hνp.conv (ν.convPow_mem_stateSpace hν k) ih

theorem stateSupportProj_conv_le_of_isGroupLikeProj {ν μ : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hμ : μ ∈ TauCeti.stateSpace A) {p : A}
    (hp : CStarHopfAlgebra.IsGroupLikeProj p) (hν_le : stateSupportProj hν ≤ p)
    (hμ_le : stateSupportProj hμ ≤ p) :
    stateSupportProj (WeakDual.conv_mem_stateSpace hν hμ) ≤ p := by
  have hνp : IsSupportedOnQuasiSubgroup ν p :=
    ⟨hp, (apply_eq_one_iff_stateSupportProj_le hν hp.isStarProjection).mpr hν_le⟩
  have hμp : IsSupportedOnQuasiSubgroup μ p :=
    ⟨hp, (apply_eq_one_iff_stateSupportProj_le hμ hp.isStarProjection).mpr hμ_le⟩
  exact (apply_eq_one_iff_stateSupportProj_le (WeakDual.conv_mem_stateSpace hν hμ)
    hp.isStarProjection).mp (hνp.conv hμ hμp).2

/-- The $n$-step Cesàro average $\nu_n = \frac{1}{n} \sum_{k=1}^n \nu^{\star k}$. -/
def cesaroAvgState (ν : WeakDual ℂ A) (n : ℕ) : WeakDual ℂ A :=
  (n : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, ν.convPow k
theorem cesaroAvgState_def (ν : WeakDual ℂ A) (n : ℕ) :
    cesaroAvgState ν n = (n : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, ν.convPow k := by rfl
@[simp, grind =] theorem cesaroAvgState_apply (ν : WeakDual ℂ A) (n : ℕ) (a : A) :
    cesaroAvgState ν n a = (n : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ν.convPow k a := by
  rw [cesaroAvgState_def]; change (n : ℂ)⁻¹ * (∑ k ∈ Finset.Icc 1 n, ν.convPow k) a = _
  rw [weakDual_finset_sum_apply]
@[simp, grind =] theorem cesaroAvgState_one (ν : WeakDual ℂ A) : cesaroAvgState ν 1 = ν := by
  rw [cesaroAvgState_def, Nat.cast_one, inv_one, one_smul, Finset.Icc_self, Finset.sum_singleton,
    WeakDual.convPow_one]
theorem cesaroAvgState_mem_stateSpace {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) {n : ℕ}
    (hn : 1 ≤ n) : cesaroAvgState ν n ∈ TauCeti.stateSpace A := by
  rw [cesaroAvgState_def]; exact WeakDual.cesaroAvg_mem_stateSpace hν hn

private lemma apply_cesaroLimitState_supportProj_eq_one {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    ν (stateSupportProj (WeakDual.cesaroLimitState_mem_stateSpace hν)) = 1 := by
  let φ := ν.cesaroLimitState hν
  have hφ_mem : φ ∈ TauCeti.stateSpace A := WeakDual.cesaroLimitState_mem_stateSpace hν
  have hφ_idem : φ.IsIdempotentState := WeakDual.isIdempotentState_cesaroLimitState hν
  let p := stateSupportProj hφ_mem
  have hp_gl : CStarHopfAlgebra.IsGroupLikeProj p := by
    rw [show p = φ.supportProjection (WeakDual.isPositive_of_mem_stateSpace hφ_mem) from
      stateSupportProj_def hφ_mem]
    exact hφ_idem.isGroupLikeProj_supportProjection (WeakDual.isPositive_of_mem_stateSpace hφ_mem)
  have hφp : φ p = 1 := apply_stateSupportProj hφ_mem
  calc ν p = φ (ν p • p) := by rw [map_smul, smul_eq_mul, hφp, mul_one]
    _ = φ (CStarHopfAlgebra.markovSlice ν p) := by
          rw [← hp_gl.markovSlice_mul_self ν, (stateSupportProj_sandwich hφ_mem _).2.1]
    _ = (ν.conv φ) p := (WeakDual.conv_apply_eq_markovSlice ν φ p).symm
    _ = 1 := by rw [WeakDual.conv_cesaroLimitState hν, hφp]

private lemma convPow_apply_le_cesaroAvgState_eq_one {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ν.convPow k (stateSupportProj (cesaroAvgState_mem_stateSpace hν (hk1.trans hkn))) = 1 := by
  let hσ := cesaroAvgState_mem_stateSpace hν (hk1.trans hkn)
  let q := stateSupportProj hσ
  have hq : IsStarProjection q := isStarProjection_stateSupportProj hσ
  have hσ_zero : cesaroAvgState ν n (1 - q) = 0 := by
    rw [map_sub, TauCeti.map_one_of_mem_stateSpace hσ, apply_stateSupportProj hσ, sub_self]
  have hsum_zero : ∑ j ∈ Finset.Icc 1 n, ν.convPow j (1 - q) = 0 := by
    rw [cesaroAvgState_apply] at hσ_zero
    exact (mul_eq_zero.mp hσ_zero).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  have hre_zero : ∑ j ∈ Finset.Icc 1 n, (ν.convPow j (1 - q)).re = 0 := by
    simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hsum_zero
  have hnn (j : ℕ) : 0 ≤ ν.convPow j (1 - q) :=
    TauCeti.map_nonneg_of_mem_stateSpace (ν.convPow_mem_stateSpace hν j) hq.one_sub.nonneg
  have hre_k : (ν.convPow k (1 - q)).re = 0 := le_antisymm
    (hre_zero ▸ Finset.single_le_sum (fun j _ ↦ (Complex.nonneg_iff.mp (hnn j)).1)
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩))
    (Complex.nonneg_iff.mp (hnn k)).1
  have hk_zero : ν.convPow k (1 - q) = 0 :=
    Complex.ext hre_k (Complex.nonneg_iff.mp (hnn k)).2.symm
  rwa [map_sub, TauCeti.map_one_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k), sub_eq_zero,
    eq_comm] at hk_zero

/-- Monotone Cesàro support-projection chain $p_{\nu_m} \le p_{\nu_n}$ ($1 \le m \le n$). -/
theorem stateSupportProj_cesaroAvgState_mono {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    stateSupportProj (cesaroAvgState_mem_stateSpace hν hm) ≤
      stateSupportProj (cesaroAvgState_mem_stateSpace hν (hm.trans hmn)) := by
  let q := stateSupportProj (cesaroAvgState_mem_stateSpace hν (hm.trans hmn))
  have hq : IsStarProjection q := isStarProjection_stateSupportProj _
  rw [← apply_eq_one_iff_stateSupportProj_le (cesaroAvgState_mem_stateSpace hν hm) hq,
    cesaroAvgState_apply]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 m) : ν.convPow k q = 1 := by
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    exact convPow_apply_le_cesaroAvgState_eq_one hν hk1 (hkm.trans hmn)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Full Cesàro support-projection chain $p_\nu \le p_{\nu_n} \le p_{\nu_\infty} \le \mathds{1}_G$
for every $n \ge 1$. -/
theorem stateSupportProj_cesaroAvgState_le_cesaroLimitState {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) {n : ℕ} (hn : 1 ≤ n) :
    stateSupportProj hν ≤ stateSupportProj (cesaroAvgState_mem_stateSpace hν hn) ∧
      stateSupportProj (cesaroAvgState_mem_stateSpace hν hn) ≤
        stateSupportProj (WeakDual.cesaroLimitState_mem_stateSpace hν) ∧
      stateSupportProj (WeakDual.cesaroLimitState_mem_stateSpace hν) ≤ 1 := by
  refine ⟨?_, ?_, (isStarProjection_stateSupportProj _).le_one⟩
  · have h1 := stateSupportProj_cesaroAvgState_mono hν (le_refl 1) hn
    have heq : stateSupportProj (cesaroAvgState_mem_stateSpace hν (le_refl 1)) =
        stateSupportProj hν := by
      simp only [stateSupportProj_def]; congr 1; exact cesaroAvgState_one ν
    rwa [heq] at h1
  · let hlim := WeakDual.cesaroLimitState_mem_stateSpace hν
    let p_lim := stateSupportProj hlim
    have hφ_idem : (ν.cesaroLimitState hν).IsIdempotentState :=
      WeakDual.isIdempotentState_cesaroLimitState hν
    have hp_gl : CStarHopfAlgebra.IsGroupLikeProj p_lim := by
      rw [show p_lim = (ν.cesaroLimitState hν).supportProjection
        (WeakDual.isPositive_of_mem_stateSpace hlim) from stateSupportProj_def hlim]
      exact hφ_idem.isGroupLikeProj_supportProjection (WeakDual.isPositive_of_mem_stateSpace hlim)
    rw [← apply_eq_one_iff_stateSupportProj_le (cesaroAvgState_mem_stateSpace hν hn)
      hp_gl.isStarProjection, cesaroAvgState_apply]
    have hν_sup : IsSupportedOnQuasiSubgroup ν p_lim :=
      ⟨hp_gl, apply_cesaroLimitState_supportProj_eq_one hν⟩
    have hsum : ∑ k ∈ Finset.Icc 1 n, ν.convPow k p_lim = (n : ℂ) := by
      calc ∑ k ∈ Finset.Icc 1 n, ν.convPow k p_lim
          = ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ) :=
              Finset.sum_congr rfl fun k _ ↦ (hν_sup.convPow hν k).2
        _ = (n : ℂ) := by rw [Finset.sum_const, Nat.card_Icc]; simp [show n + 1 - 1 = n by omega]
    rw [hsum]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Reducibility criterion: $\nu \in M_p(G)$ drives a reducible random walk if and only if $\nu$
is supported on a proper quasi-subgroup. -/
theorem isReducibleWalk_iff_supportedOnProperQuasiSubgroup {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : IsReducibleWalk ν ↔ IsSupportedOnProperQuasiSubgroup ν := by
  refine ⟨fun ⟨q, hq, hq_ne, hq_zero⟩ ↦ ?_, fun ⟨p, hp_ne_one, hνp⟩ ↦ ?_⟩
  · let hlim := WeakDual.cesaroLimitState_mem_stateSpace hν
    let hpos := WeakDual.isPositive_of_mem_stateSpace hlim
    let hIdem := WeakDual.isIdempotentState_cesaroLimitState hν
    let p_lim := stateSupportProj hlim
    have hlim_eval : Tendsto (fun n : ℕ ↦ cesaroAvgState ν n q) atTop
        (𝓝 (ν.cesaroLimitState hν q)) :=
      (WeakDual.eval_continuous q).continuousAt.tendsto.comp
        (WeakDual.tendsto_cesaro_convPow_Icc_complex hν)
    have hzero_seq : (fun n : ℕ ↦ cesaroAvgState ν n q) = fun _ ↦ (0 : ℂ) := funext fun n ↦ by
      rw [cesaroAvgState_apply,
        Finset.sum_eq_zero fun k hk ↦ hq_zero k (Finset.mem_Icc.mp hk).1, mul_zero]
    rw [hzero_seq] at hlim_eval
    have hlim_q : ν.cesaroLimitState hν q = 0 := tendsto_nhds_unique hlim_eval tendsto_const_nhds
    have hne_haar : ν.cesaroLimitState hν ≠ CStarHopfAlgebra.haarState A := fun h_eq ↦ by
      have hhaar_q : CStarHopfAlgebra.haarState A (star q * q) = 0 := by
        rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq, ← h_eq, hlim_q]
      exact hq_ne ((WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) q hhaar_q)
    have hp_lim_eq : p_lim = (ν.cesaroLimitState hν).supportProjection hpos :=
      stateSupportProj_def hlim
    have hp_ne_one : p_lim ≠ 1 := fun h1 ↦ by
      rw [hp_lim_eq] at h1
      exact hne_haar ((hIdem.eq_haarState_iff_supportProjection_eq_one hpos).mpr h1)
    exact ⟨p_lim, hp_ne_one, isSupportedOnQuasiSubgroup_iff.mpr
      ⟨hp_lim_eq ▸ hIdem.isGroupLikeProj_supportProjection hpos,
        apply_cesaroLimitState_supportProj_eq_one hν⟩⟩
  · obtain ⟨hp_gl, _⟩ := isSupportedOnQuasiSubgroup_iff.mp hνp
    refine ⟨1 - p, hp_gl.isStarProjection.one_sub, sub_ne_zero.mpr hp_ne_one.symm, fun k _ ↦ ?_⟩
    rw [map_sub, TauCeti.map_one_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k),
      (hνp.convPow hν k).2, sub_self]

/-- Main irreducibility criterion: $\nu \in M_p(G)$ drives an irreducible random walk if and only
if $\nu$ is not supported on any proper quasi-subgroup. -/
theorem isIrreducibleWalk_iff_not_supportedOnProperQuasiSubgroup {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    IsIrreducibleWalk ν ↔ ¬ IsSupportedOnProperQuasiSubgroup ν := by
  rw [isIrreducibleWalk_iff_not_reducible, isReducibleWalk_iff_supportedOnProperQuasiSubgroup hν]
end IrreducibilityCriterion

/-! ### Classical Finite-Group Support Powers and Irreducibility -/

section ClassicalGroupIrreducibility
variable {G : Type*} [Group G] [Fintype G]

/-- Pointwise multiplication of classical state supports on `GroupFunctionAlgebra G`:
$\mathrm{supp}(\mu \star \nu) = (\mathrm{supp}\ \mu)(\mathrm{supp}\ \nu)$. -/
theorem support_conv_groupFunctionAlgebra {μ ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hμ : μ ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) :
    {g : G | (μ.conv ν) (GroupFunctionAlgebra.delta g) ≠ 0} =
      {g : G | μ (GroupFunctionAlgebra.delta g) ≠ 0} *
        {g : G | ν (GroupFunctionAlgebra.delta g) ≠ 0} := by
  ext s; simp only [Set.mem_mul, WeakDual.conv_groupFunctionAlgebra_delta]
  change (∑ t : G, μ (GroupFunctionAlgebra.delta (s * t⁻¹)) *
      ν (GroupFunctionAlgebra.delta t)) ≠ 0 ↔
    ∃ x, μ (GroupFunctionAlgebra.delta x) ≠ 0 ∧
      ∃ y, ν (GroupFunctionAlgebra.delta y) ≠ 0 ∧ x * y = s
  have hterm_nonneg (t : G) :
      0 ≤ μ (GroupFunctionAlgebra.delta (s * t⁻¹)) * ν (GroupFunctionAlgebra.delta t) :=
    mul_nonneg (GroupFunctionAlgebra.apply_delta_nonneg_of_mem_stateSpace hμ (s * t⁻¹))
      (GroupFunctionAlgebra.apply_delta_nonneg_of_mem_stateSpace hν t)
  refine ⟨fun hsum ↦ ?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_⟩
  · contrapose! hsum; refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hμt : μ (GroupFunctionAlgebra.delta (s * t⁻¹)) = 0
    · rw [hμt, zero_mul]
    · have hνt : ν (GroupFunctionAlgebra.delta t) = 0 := by
        by_contra hνt; exact hsum (s * t⁻¹) hμt t hνt (inv_mul_cancel_right s t)
      rw [hνt, mul_zero]
  · subst hxy
    have hnn := hterm_nonneg y; rw [mul_inv_cancel_right] at hnn
    have hpos_y : 0 < (μ (GroupFunctionAlgebra.delta (x * y * y⁻¹)) *
        ν (GroupFunctionAlgebra.delta y)).re := by
      rw [mul_inv_cancel_right]
      exact (complex_ne_zero_iff_re_pos_of_nonneg hnn).mp (mul_ne_zero hx hy)
    intro h0
    have hre0 : (∑ t : G, (μ (GroupFunctionAlgebra.delta (x * y * t⁻¹)) *
        ν (GroupFunctionAlgebra.delta t)).re) = 0 := by rw [← Complex.re_sum, h0, Complex.zero_re]
    exact hpos_y.ne' ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      (Complex.nonneg_iff.mp (hterm_nonneg t)).1).mp hre0 y (Finset.mem_univ y))

/-- Classical convolution-power support identity $\mathrm{supp}(\nu^{\star k}) =
(\mathrm{supp}\ \nu)^k$ for every $k \in \mathbb{N}$. -/
theorem support_convPow_groupFunctionAlgebra {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) (k : ℕ) :
    {g : G | (ν.convPow k) (GroupFunctionAlgebra.delta g) ≠ 0} =
      {g : G | ν (GroupFunctionAlgebra.delta g) ≠ 0} ^ k := by
  induction k with
  | zero =>
      ext g; rw [pow_zero]
      change (ν.convPow 0) (GroupFunctionAlgebra.delta g) ≠ 0 ↔ g ∈ (1 : Set G)
      rw [WeakDual.convPow_zero, CStarHopfAlgebra.counitState_apply,
        GroupFunctionAlgebra.counit_apply, GroupFunctionAlgebra.delta_eq_indicatorProj_singleton,
        Set.mem_one]
      by_cases hg : g = 1
      · subst hg; simp
      · have h1g : (1 : G) ∉ ({g} : Set G) := Ne.symm hg
        simp [GroupFunctionAlgebra.indicatorProj_of_notMem h1g, hg]
  | succ k ih =>
      rw [WeakDual.convPow_succ,
        support_conv_groupFunctionAlgebra hν (ν.convPow_mem_stateSpace hν k), ih, pow_succ']

/-- On `GroupFunctionAlgebra G`, $\nu \in M_p(G)$ is irreducible iff $p_\nu$ is not bounded above
by $\mathds{1}_H$ for any proper subgroup $H < G$. -/
theorem isIrreducibleWalk_groupFunctionAlgebra_iff {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) : IsIrreducibleWalk ν ↔
      ¬ ∃ H : Subgroup G, H ≠ ⊤ ∧
        stateSupportProj hν ≤ GroupFunctionAlgebra.indicatorProj (H : Set G) := by
  rw [isIrreducibleWalk_iff_not_supportedOnProperQuasiSubgroup hν]
  refine not_congr ?_
  simp only [isSupportedOnProperQuasiSubgroup_iff,
    isSupportedOnQuasiSubgroup_iff_stateSupportProj_le hν,
    GroupFunctionAlgebra.isGroupLikeProj_iff_exists_subgroup]
  refine ⟨fun ⟨p, hp1, ⟨H, hpH⟩, hle⟩ ↦ ?_,
    fun ⟨H, hH, hle⟩ ↦ ⟨GroupFunctionAlgebra.indicatorProj (H : Set G), ?_, ⟨H, rfl⟩, hle⟩⟩
  · subst hpH; refine ⟨H, fun htop ↦ hp1 ?_, hle⟩
    rw [htop, Subgroup.coe_top, GroupFunctionAlgebra.indicatorProj_univ]
  · rw [Ne, GroupFunctionAlgebra.indicatorProj_eq_one_iff, Subgroup.coe_eq_univ]; exact hH

/-- Subgroup-generation form of classical irreducibility on `GroupFunctionAlgebra G`. -/
theorem isIrreducibleWalk_groupFunctionAlgebra_iff_closure_eq_top
    {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) :
    IsIrreducibleWalk ν ↔
      Subgroup.closure {g : G | ν (GroupFunctionAlgebra.delta g) ≠ 0} = ⊤ := by
  rw [isIrreducibleWalk_groupFunctionAlgebra_iff hν]
  have hsupp : stateSupportProj hν =
      GroupFunctionAlgebra.indicatorProj {g : G | ν (GroupFunctionAlgebra.delta g) ≠ 0} := by
    rw [stateSupportProj_def, GroupFunctionAlgebra.supportProjection_eq_indicatorProj]
  simp only [hsupp, GroupFunctionAlgebra.indicatorProj_le_indicatorProj_iff,
    ← Subgroup.closure_le]
  exact ⟨fun h ↦ by_contra fun hne ↦ h ⟨_, hne, le_rfl⟩,
    fun htop ⟨_, hH, hle⟩ ↦ hH (top_unique (htop ▸ hle))⟩
end ClassicalGroupIrreducibility
end Papers.arxiv_2004_01234
