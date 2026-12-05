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

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2004_01234.Irreducibility
public import Papers.arxiv_2004_01234.PureStateWalks
public import Papers.arxiv_2004_01234.SpectralAndDuals

/-!
# Pure States on $\mathbb{Z}_2$-Graded Quantum Groups and Sekine $Y_2$

This module formalizes Section 5.1 (*Pure States on Kac--Paljutkin and Sekine Quantum Groups*) of
J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under standard Lean axioms.

Section 5.1 formalizes $\mathbb{Z}_2$-graded $C^*$-Hopf algebra splits $A = p_A A \oplus p_B A$
(in both coproduct-identity and subspace-inclusion form, Eq. (13)), proves that walks supported
under $p_A$ stay in $p_A$ and are reducible while walks supported under $p_B$ alternate parity
($p_A$ at even steps, $p_B$ at odd steps), deduces non-ergodicity of every pure state on such a
quantum group, instantiates the split on the non-commutative Sekine quantum group $Y_2$ with
function algebra $\mathbb{C}[D_4]$, and gives a counterexample to the Section 5.1 remark
(`main.tex:751`) on $F(\widehat{S_3}) = \mathbb{C}[S_3] \cong \mathbb{C} \oplus \mathbb{C} \oplus
M_2(\mathbb{C})$.

## Main declarations

- `Papers.arxiv_2004_01234.IsZ2GradedCStarHopfSplit` (with
  `isZ2GradedCStarHopfSplit_iff_comul_mem_subspace`,
  `IsZ2GradedCStarHopfSplit.isReducibleWalk_and_not_ergodic_of_le_left`,
  `IsZ2GradedCStarHopfSplit.convPow_alternating_and_not_ergodic_of_le_right`, and
  `IsZ2GradedCStarHopfSplit.not_isErgodicWalk_of_mem_extremePoints`):
  non-ergodicity of pure-state random walks on $\mathbb{Z}_2$-graded finite quantum groups.
- `Papers.arxiv_2004_01234.sekineTwoProjA`, `Papers.arxiv_2004_01234.sekineTwoProjB`,
  `Papers.arxiv_2004_01234.isZ2GradedCStarHopfSplit_sekineTwo`,
  `Papers.arxiv_2004_01234.sekineTwo_noncommutative_and_corners`,
  `Papers.arxiv_2004_01234.not_isErgodicWalk_of_mem_extremePoints_sekineTwo`: non-commutative
  Sekine $Y_2$ realization on $\mathbb{C}[D_4]$.
- `Papers.arxiv_2004_01234.symmThreeTrivProj`, `Papers.arxiv_2004_01234.symmThreeSgnProj`,
  `Papers.arxiv_2004_01234.symmThreeAbelianProj`,
  `Papers.arxiv_2004_01234.symmThreeMatrixProj`,
  `Papers.arxiv_2004_01234.erratum_single_factor_mn1_symmThree_counterexample`: counterexample
  on $\mathbb{C}[S_3]$ for the $B = M_{n_1}(\mathbb{C})$ remark at `main.tex:751`.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §5.1 (`main.tex:735-752`, Eq. (13) at `main.tex:742`): `IsZ2GradedCStarHopfSplit`,
    `leftIdealCornerSubmodule`, `isZ2GradedCStarHopfSplit_iff_comul_mem_subspace`,
    `IsZ2GradedCStarHopfSplit.isGroupLikeProj_left`,
    `IsZ2GradedCStarHopfSplit.isReducibleWalk_and_not_ergodic_of_le_left`,
    `IsZ2GradedCStarHopfSplit.convPow_alternating_and_not_ergodic_of_le_right`,
    `IsZ2GradedCStarHopfSplit.not_isErgodicWalk_of_mem_extremePoints`, `sekineTwoProjA`,
    `sekineTwoProjB`, `isZ2GradedCStarHopfSplit_sekineTwo`, `sekineTwo_noncommutative_and_corners`,
    `not_isErgodicWalk_of_mem_extremePoints_sekineTwo`,
    `erratum_single_factor_mn1_symmThree_counterexample`.

## Formalization notes

- Section 5.1 (`main.tex:751`): asserts that whenever $n_1$ is the number of one-dimensional
  factors of $F(G)$ and the non-commutative complement consists of a single factor
  $B = M_{n_1}(\mathbb{C})$, the $\mathbb{Z}_2$-graded relations Eq. (13) hold and no pure state is
  ergodic. On $F(\widehat{S_3}) = \mathbb{C}[S_3] \cong (\mathbb{C} \oplus \mathbb{C}) \oplus
  M_2(\mathbb{C})$, there are $n_1 = 2$ one-dimensional factors and
  $B \cong M_2(\mathbb{C}) = M_{n_1}(\mathbb{C})$, yet no $\mathbb{Z}_2$-graded split exists and
  `symmThreeIrrepPureState` is both pure and ergodic
  (`erratum_single_factor_mn1_symmThree_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace MonoidAlgebra Pointwise TensorProduct

/-! ### Section 5.1: Pure States on $\mathbb{Z}_2$-Graded Quantum Groups and Sekine $Y_2$ -/

section Z2GradedQuantumGroups

/-- A $\mathbb{Z}_2$-graded $C^*$-Hopf algebra split $A = p_A A \oplus p_B A$ determined by two
nonzero orthogonal central $*$-projections $p_A + p_B = 1$ satisfying $\Delta(p_A) = p_A \otimes p_A
+ p_B \otimes p_B$ and $\Delta(p_B) = p_A \otimes p_B + p_B \otimes p_A$. -/
def IsZ2GradedCStarHopfSplit {A : Type*} [CStarHopfAlgebra A] (pA pB : A) : Prop :=
  pA ∈ Subalgebra.center ℂ A ∧
  pB ∈ Subalgebra.center ℂ A ∧
  IsStarProjection pA ∧
  IsStarProjection pB ∧
  pA ≠ 0 ∧
  pB ≠ 0 ∧
  pA * pB = 0 ∧
  pA + pB = 1 ∧
  Coalgebra.comul (R := ℂ) pA = pA ⊗ₜ[ℂ] pA + pB ⊗ₜ[ℂ] pB ∧
  Coalgebra.comul (R := ℂ) pB = pA ⊗ₜ[ℂ] pB + pB ⊗ₜ[ℂ] pA

/-- Equivalence characterization of `IsZ2GradedCStarHopfSplit`. -/
@[simp, grind =]
theorem isZ2GradedCStarHopfSplit_iff {A : Type*} [CStarHopfAlgebra A] {pA pB : A} :
    IsZ2GradedCStarHopfSplit pA pB ↔
      pA ∈ Subalgebra.center ℂ A ∧ pB ∈ Subalgebra.center ℂ A ∧
      IsStarProjection pA ∧ IsStarProjection pB ∧ pA ≠ 0 ∧ pB ≠ 0 ∧
      pA * pB = 0 ∧ pA + pB = 1 ∧
      Coalgebra.comul (R := ℂ) pA = pA ⊗ₜ[ℂ] pA + pB ⊗ₜ[ℂ] pB ∧
      Coalgebra.comul (R := ℂ) pB = pA ⊗ₜ[ℂ] pB + pB ⊗ₜ[ℂ] pA := Iff.rfl

/-- Definitional unfolding of `IsZ2GradedCStarHopfSplit`. -/
theorem isZ2GradedCStarHopfSplit_def {A : Type*} [CStarHopfAlgebra A] (pA pB : A) :
    IsZ2GradedCStarHopfSplit pA pB =
      (pA ∈ Subalgebra.center ℂ A ∧ pB ∈ Subalgebra.center ℂ A ∧
        IsStarProjection pA ∧ IsStarProjection pB ∧ pA ≠ 0 ∧ pB ≠ 0 ∧
        pA * pB = 0 ∧ pA + pB = 1 ∧
        Coalgebra.comul (R := ℂ) pA = pA ⊗ₜ[ℂ] pA + pB ⊗ₜ[ℂ] pB ∧
        Coalgebra.comul (R := ℂ) pB = pA ⊗ₜ[ℂ] pB + pB ⊗ₜ[ℂ] pA) :=
  propext isZ2GradedCStarHopfSplit_iff

/-- The two-sided ideal corner $p A$ generated by a central projection $p \in Z(A)$. -/
def leftIdealCornerSubmodule {A : Type*} [Ring A] [Algebra ℂ A] (p : A) : Submodule ℂ A :=
  LinearMap.range (LinearMap.mulLeft ℂ p)

/-- Definitional unfolding of `leftIdealCornerSubmodule`. -/
theorem leftIdealCornerSubmodule_def {A : Type*} [Ring A] [Algebra ℂ A] (p : A) :
    leftIdealCornerSubmodule p = LinearMap.range (LinearMap.mulLeft ℂ p) := by
  rfl

private lemma mul_eq_zero_of_mem_map₂_left {A : Type*} [Ring A] [Algebra ℂ A]
    {q₁ q₂ p₁ p₂ : A} (hq₁ : q₁ * p₁ = 0) {z : A ⊗[ℂ] A}
    (hz : z ∈ Submodule.map₂ (TensorProduct.mk ℂ A A)
      (leftIdealCornerSubmodule p₁) (leftIdealCornerSubmodule p₂)) :
    (q₁ ⊗ₜ[ℂ] q₂) * z = 0 := by
  let K : Submodule ℂ (A ⊗[ℂ] A) := LinearMap.ker (LinearMap.mulLeft ℂ (q₁ ⊗ₜ[ℂ] q₂))
  refine (Submodule.map₂_le (r := K)).mpr ?_ hz
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  change (q₁ ⊗ₜ[ℂ] q₂) * ((p₁ * a) ⊗ₜ[ℂ] (p₂ * b)) = 0
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, hq₁, zero_mul, TensorProduct.zero_tmul]

private lemma mul_eq_zero_of_mem_map₂_right {A : Type*} [Ring A] [Algebra ℂ A]
    {q₁ q₂ p₁ p₂ : A} (hq₂ : q₂ * p₂ = 0) {z : A ⊗[ℂ] A}
    (hz : z ∈ Submodule.map₂ (TensorProduct.mk ℂ A A)
      (leftIdealCornerSubmodule p₁) (leftIdealCornerSubmodule p₂)) :
    (q₁ ⊗ₜ[ℂ] q₂) * z = 0 := by
  let K : Submodule ℂ (A ⊗[ℂ] A) := LinearMap.ker (LinearMap.mulLeft ℂ (q₁ ⊗ₜ[ℂ] q₂))
  refine (Submodule.map₂_le (r := K)).mpr ?_ hz
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  change (q₁ ⊗ₜ[ℂ] q₂) * ((p₁ * a) ⊗ₜ[ℂ] (p₂ * b)) = 0
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc q₂, hq₂, zero_mul, TensorProduct.tmul_zero]

/-- For nonzero orthogonal central $*$-projections $p_A + p_B = 1$, the coproduct identities of
`IsZ2GradedCStarHopfSplit pA pB` are equivalent to the subspace inclusions
$\Delta(p_A A) \subseteq p_A A \otimes p_A A + p_B A \otimes p_B A$ and
$\Delta(p_B A) \subseteq p_A A \otimes p_B A + p_B A \otimes p_A A$. -/
theorem isZ2GradedCStarHopfSplit_iff_comul_mem_subspace {A : Type*} [CStarHopfAlgebra A]
    {pA pB : A} (hpA_center : pA ∈ Subalgebra.center ℂ A) (hpB_center : pB ∈ Subalgebra.center ℂ A)
    (hpA_proj : IsStarProjection pA) (hpB_proj : IsStarProjection pB)
    (hpA_ne : pA ≠ 0) (hpB_ne : pB ≠ 0) (hpAB : pA * pB = 0) (hp_sum : pA + pB = 1) :
    IsZ2GradedCStarHopfSplit pA pB ↔
      (∀ x ∈ leftIdealCornerSubmodule pA,
        Coalgebra.comul (R := ℂ) x ∈
          Submodule.map₂ (TensorProduct.mk ℂ A A)
            (leftIdealCornerSubmodule pA) (leftIdealCornerSubmodule pA) ⊔
          Submodule.map₂ (TensorProduct.mk ℂ A A)
            (leftIdealCornerSubmodule pB) (leftIdealCornerSubmodule pB)) ∧
      (∀ x ∈ leftIdealCornerSubmodule pB,
        Coalgebra.comul (R := ℂ) x ∈
          Submodule.map₂ (TensorProduct.mk ℂ A A)
            (leftIdealCornerSubmodule pA) (leftIdealCornerSubmodule pB) ⊔
          Submodule.map₂ (TensorProduct.mk ℂ A A)
            (leftIdealCornerSubmodule pB) (leftIdealCornerSubmodule pA)) := by
  have hpBA : pB * pA = 0 := (Subalgebra.mem_center_iff.mp hpA_center pB).trans hpAB
  refine ⟨fun hsplit ↦ ?_, fun ⟨hsubA, hsubB⟩ ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hΔA, hΔB⟩ := hsplit
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      change Coalgebra.comul (R := ℂ) (pA * a) ∈ _
      rw [Bialgebra.comul_mul, hΔA, add_mul]
      let r := ℛ ℂ a
      rw [← r.eq, Finset.mul_sum, Finset.mul_sum]
      refine Submodule.add_mem_sup
        (Submodule.sum_mem _ fun i _ ↦ ?_) (Submodule.sum_mem _ fun i _ ↦ ?_)
      · rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.apply_mem_map₂ _ ⟨r.left i, rfl⟩ ⟨r.right i, rfl⟩
      · rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.apply_mem_map₂ _ ⟨r.left i, rfl⟩ ⟨r.right i, rfl⟩
    · rintro _ ⟨a, rfl⟩
      change Coalgebra.comul (R := ℂ) (pB * a) ∈ _
      rw [Bialgebra.comul_mul, hΔB, add_mul]
      let r := ℛ ℂ a
      rw [← r.eq, Finset.mul_sum, Finset.mul_sum]
      refine Submodule.add_mem_sup
        (Submodule.sum_mem _ fun i _ ↦ ?_) (Submodule.sum_mem _ fun i _ ↦ ?_)
      · rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.apply_mem_map₂ _ ⟨r.left i, rfl⟩ ⟨r.right i, rfl⟩
      · rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.apply_mem_map₂ _ ⟨r.left i, rfl⟩ ⟨r.right i, rfl⟩
  · have hpA_mem : pA ∈ leftIdealCornerSubmodule pA := ⟨1, mul_one pA⟩
    have hpB_mem : pB ∈ leftIdealCornerSubmodule pB := ⟨1, mul_one pB⟩
    have hAB_ΔA : (pA ⊗ₜ[ℂ] pB) * Coalgebra.comul (R := ℂ) pA = 0 := by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsubA pA hpA_mem)
      rw [← huv, mul_add, mul_eq_zero_of_mem_map₂_right hpBA hu,
        mul_eq_zero_of_mem_map₂_left hpAB hv, add_zero]
    have hBA_ΔA : (pB ⊗ₜ[ℂ] pA) * Coalgebra.comul (R := ℂ) pA = 0 := by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsubA pA hpA_mem)
      rw [← huv, mul_add, mul_eq_zero_of_mem_map₂_left hpBA hu,
        mul_eq_zero_of_mem_map₂_right hpAB hv, add_zero]
    have hAA_ΔB : (pA ⊗ₜ[ℂ] pA) * Coalgebra.comul (R := ℂ) pB = 0 := by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsubB pB hpB_mem)
      rw [← huv, mul_add, mul_eq_zero_of_mem_map₂_right hpAB hu,
        mul_eq_zero_of_mem_map₂_left hpAB hv, add_zero]
    have hBB_ΔB : (pB ⊗ₜ[ℂ] pB) * Coalgebra.comul (R := ℂ) pB = 0 := by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsubB pB hpB_mem)
      rw [← huv, mul_add, mul_eq_zero_of_mem_map₂_left hpBA hu,
        mul_eq_zero_of_mem_map₂_right hpBA hv, add_zero]
    have hΔsum : Coalgebra.comul (R := ℂ) pA + Coalgebra.comul (R := ℂ) pB = 1 ⊗ₜ[ℂ] 1 := by
      rw [← map_add, hp_sum, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    have hAA_ΔA : (pA ⊗ₜ[ℂ] pA) * Coalgebra.comul (R := ℂ) pA = pA ⊗ₜ[ℂ] pA := by
      have h := congrArg ((pA ⊗ₜ[ℂ] pA) * ·) hΔsum
      rw [mul_add, hAA_ΔB, add_zero, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h
      exact h
    have hBB_ΔA : (pB ⊗ₜ[ℂ] pB) * Coalgebra.comul (R := ℂ) pA = pB ⊗ₜ[ℂ] pB := by
      have h := congrArg ((pB ⊗ₜ[ℂ] pB) * ·) hΔsum
      rw [mul_add, hBB_ΔB, add_zero, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h
      exact h
    have h1_decomp :
        (1 : A) ⊗ₜ[ℂ] 1 = pA ⊗ₜ[ℂ] pA + pA ⊗ₜ[ℂ] pB + pB ⊗ₜ[ℂ] pA + pB ⊗ₜ[ℂ] pB := by
      rw [← hp_sum, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
        ← add_assoc]
    have hΔA : Coalgebra.comul (R := ℂ) pA = pA ⊗ₜ[ℂ] pA + pB ⊗ₜ[ℂ] pB := by
      calc Coalgebra.comul (R := ℂ) pA
          = ((1 : A) ⊗ₜ[ℂ] 1) * Coalgebra.comul (R := ℂ) pA := by
              rw [← Algebra.TensorProduct.one_def, one_mul]
        _ = (pA ⊗ₜ[ℂ] pA) * Coalgebra.comul (R := ℂ) pA +
              (pA ⊗ₜ[ℂ] pB) * Coalgebra.comul (R := ℂ) pA +
              (pB ⊗ₜ[ℂ] pA) * Coalgebra.comul (R := ℂ) pA +
              (pB ⊗ₜ[ℂ] pB) * Coalgebra.comul (R := ℂ) pA := by
              rw [h1_decomp, add_mul, add_mul, add_mul]
        _ = pA ⊗ₜ[ℂ] pA + pB ⊗ₜ[ℂ] pB := by
              rw [hAA_ΔA, hAB_ΔA, hBA_ΔA, hBB_ΔA, add_zero, add_zero]
    have hΔB : Coalgebra.comul (R := ℂ) pB = pA ⊗ₜ[ℂ] pB + pB ⊗ₜ[ℂ] pA := by
      rw [eq_sub_of_add_eq' hΔsum, h1_decomp, hΔA]
      abel
    exact ⟨hpA_center, hpB_center, hpA_proj, hpB_proj, hpA_ne, hpB_ne, hpAB, hp_sum, hΔA, hΔB⟩

namespace IsZ2GradedCStarHopfSplit

section Consequences

variable {A : Type*} [CStarHopfAlgebra A] {pA pB : A}

/-- In a $\mathbb{Z}_2$-graded $C^*$-Hopf split $A = p_A A \oplus p_B A$, the even projection $p_A$
is a group-like projection. -/
theorem isGroupLikeProj_left (hsplit : IsZ2GradedCStarHopfSplit pA pB) :
    CStarHopfAlgebra.IsGroupLikeProj pA := by
  obtain ⟨hpA_center, _, hpA_proj, _, hpA_ne, _, hpAB, _, hΔA, _⟩ := hsplit
  have hpBA : pB * pA = 0 := (Subalgebra.mem_center_iff.mp hpA_center pB).trans hpAB
  refine ⟨hpA_proj, hpA_ne, ?_⟩
  rw [hΔA, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, mul_one, hpA_proj.isIdempotentElem.eq, hpBA, TensorProduct.tmul_zero, add_zero]

variable [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma conv_apply_pA_pB (hsplit : IsZ2GradedCStarHopfSplit pA pB)
    (μ ν : WeakDual ℂ A) :
    (μ.conv ν) pA = μ pA * ν pA + μ pB * ν pB ∧
      (μ.conv ν) pB = μ pA * ν pB + μ pB * ν pA := by
  obtain ⟨_, _, _, _, _, _, _, _, hΔA, hΔB⟩ := hsplit
  refine ⟨?_, ?_⟩
  · exact (μ.conv_apply_repr ν ⟨Finset.univ (α := Fin 2), ![pA, pB], ![pA, pB], by
      rw [Fin.sum_univ_two]; exact hΔA.symm⟩).trans (by simp [Fin.sum_univ_two])
  · exact (μ.conv_apply_repr ν ⟨Finset.univ (α := Fin 2), ![pA, pB], ![pB, pA], by
      rw [Fin.sum_univ_two]; exact hΔB.symm⟩).trans (by simp [Fin.sum_univ_two])

private lemma apply_pB_eq_zero_of_le_pA (hsplit : IsZ2GradedCStarHopfSplit pA pB)
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (hle : stateSupportProj hν ≤ pA) :
    ν pB = 0 := by
  obtain ⟨_, _, hpA_proj, _, _, _, _, hp_sum, _, _⟩ := hsplit
  have hpA1 : ν pA = 1 := (apply_eq_one_iff_stateSupportProj_le hν hpA_proj).mpr hle
  have hpB_eq : pB = 1 - pA := eq_sub_of_add_eq' hp_sum
  rw [hpB_eq, map_sub, TauCeti.map_one_of_mem_stateSpace hν, hpA1, sub_self]

private lemma apply_pA_eq_zero_of_le_pB (hsplit : IsZ2GradedCStarHopfSplit pA pB)
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (hle : stateSupportProj hν ≤ pB) :
    ν pA = 0 := by
  obtain ⟨_, _, _, hpB_proj, _, _, _, hp_sum, _, _⟩ := hsplit
  have hpB1 : ν pB = 1 := (apply_eq_one_iff_stateSupportProj_le hν hpB_proj).mpr hle
  have hpA_eq : pA = 1 - pB := eq_sub_of_add_eq hp_sum
  rw [hpA_eq, map_sub, TauCeti.map_one_of_mem_stateSpace hν, hpB1, sub_self]

private lemma haarState_apply_ne_zero_of_isStarProjection {p : A}
    (hp : IsStarProjection p) (hp_ne : p ≠ 0) :
    CStarHopfAlgebra.haarState A p ≠ 0 := by
  intro h0
  have hstar : CStarHopfAlgebra.haarState A (star p * p) = 0 := by
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, h0]
  exact hp_ne ((WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) p hstar)

/-- Any state $\nu \in M_p(G)$ supported under $p_A$ satisfies $p_{\nu^{\star k}} \le p_A$ and
$\nu^{\star k}(p_B) = 0$ for all $k \ge 1$, and drives a reducible, non-ergodic random walk. -/
theorem isReducibleWalk_and_not_ergodic_of_le_left
    (hsplit : IsZ2GradedCStarHopfSplit pA pB) {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (hle : stateSupportProj hν ≤ pA) :
    (∀ k : ℕ, 1 ≤ k →
        stateSupportProj (ν.convPow_mem_stateSpace hν k) ≤ pA ∧ ν.convPow k pB = 0) ∧
      IsReducibleWalk ν ∧ ¬ IsErgodicWalk ν := by
  have ⟨_, _, hpA_proj, hpB_proj, _, hpB_ne, _, hp_sum, _, _⟩ := hsplit
  have hglA := isGroupLikeProj_left hsplit
  have hpA1 : ν pA = 1 := (apply_eq_one_iff_stateSupportProj_le hν hpA_proj).mpr hle
  have hstep (k : ℕ) :
      stateSupportProj (ν.convPow_mem_stateSpace hν k) ≤ pA ∧ ν.convPow k pB = 0 := by
    have hkA : ν.convPow k pA = 1 :=
      (isSupportedOnQuasiSubgroup_iff.mp
        (IsSupportedOnQuasiSubgroup.convPow hν
          (isSupportedOnQuasiSubgroup_iff.mpr ⟨hglA, hpA1⟩) k)).2
    have hkle : stateSupportProj (ν.convPow_mem_stateSpace hν k) ≤ pA :=
      (apply_eq_one_iff_stateSupportProj_le _ hpA_proj).mp hkA
    exact ⟨hkle, apply_pB_eq_zero_of_le_pA hsplit (ν.convPow_mem_stateSpace hν k) hkle⟩
  have hpA_ne_one : pA ≠ 1 := fun h1 ↦ hpB_ne (by simpa [h1] using hp_sum)
  have hred : IsReducibleWalk ν :=
    (isReducibleWalk_iff_supportedOnProperQuasiSubgroup hν).mpr
      (isSupportedOnProperQuasiSubgroup_iff.mpr
        ⟨pA, hpA_ne_one, isSupportedOnQuasiSubgroup_iff.mpr ⟨hglA, hpA1⟩⟩)
  refine ⟨fun k _ ↦ hstep k, hred, fun herg ↦ ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ ν.convPow (k + 1) pB) atTop
      (𝓝 (CStarHopfAlgebra.haarState A pB)) :=
    ((WeakDual.eval_continuous pB).tendsto (CStarHopfAlgebra.haarState A)).comp
      (isErgodicWalk_iff.mp herg)
  have hzero : (fun k : ℕ ↦ ν.convPow (k + 1) pB) = fun _ ↦ (0 : ℂ) :=
    funext fun k ↦ (hstep (k + 1)).2
  rw [hzero] at hlim
  exact haarState_apply_ne_zero_of_isStarProjection hpB_proj hpB_ne
    (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Any state $\delta \in M_p(G)$ supported under $p_B$ alternates between $p_A$ at even steps
and $p_B$ at odd steps ($p_{\delta^{\star 2k}} \le p_A$ and $p_{\delta^{\star (2k+1)}} \le p_B$),
and therefore cannot drive an ergodic random walk. -/
theorem convPow_alternating_and_not_ergodic_of_le_right
    (hsplit : IsZ2GradedCStarHopfSplit pA pB) {δ : WeakDual ℂ A}
    (hδ : δ ∈ TauCeti.stateSpace A) (hle : stateSupportProj hδ ≤ pB) :
    (∀ k : ℕ,
        stateSupportProj (δ.convPow_mem_stateSpace hδ (2 * k)) ≤ pA ∧
        stateSupportProj (δ.convPow_mem_stateSpace hδ (2 * k + 1)) ≤ pB) ∧
      ¬ IsErgodicWalk δ := by
  have ⟨_, _, hpA_proj, hpB_proj, _, hpB_ne, _, _, _, _⟩ := hsplit
  have hglA := isGroupLikeProj_left hsplit
  have hδB1 : δ pB = 1 := (apply_eq_one_iff_stateSupportProj_le hδ hpB_proj).mpr hle
  have hδA0 : δ pA = 0 := apply_pA_eq_zero_of_le_pB hsplit hδ hle
  have halt : ∀ k : ℕ,
      stateSupportProj (δ.convPow_mem_stateSpace hδ (2 * k)) ≤ pA ∧
      stateSupportProj (δ.convPow_mem_stateSpace hδ (2 * k + 1)) ≤ pB := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_⟩
        · rw [← apply_eq_one_iff_stateSupportProj_le _ hpA_proj]
          simpa [WeakDual.convPow_zero, CStarHopfAlgebra.counitState_apply] using
            hglA.counit_eq_one
        · rw [← apply_eq_one_iff_stateSupportProj_le _ hpB_proj]
          simpa [WeakDual.convPow_one] using hδB1
    | succ k ih =>
        obtain ⟨heven, hodd⟩ := ih
        have hodd_B : δ.convPow (2 * k + 1) pB = 1 :=
          (apply_eq_one_iff_stateSupportProj_le _ hpB_proj).mpr hodd
        have hodd_A : δ.convPow (2 * k + 1) pA = 0 :=
          apply_pA_eq_zero_of_le_pB hsplit (δ.convPow_mem_stateSpace hδ (2 * k + 1)) hodd
        have heven_succ : stateSupportProj (δ.convPow_mem_stateSpace hδ (2 * (k + 1))) ≤ pA := by
          rw [← apply_eq_one_iff_stateSupportProj_le _ hpA_proj,
            show 2 * (k + 1) = (2 * k + 1) + 1 by omega, WeakDual.convPow_succ,
            (conv_apply_pA_pB hsplit _ _).1, hδA0, hodd_A, hδB1, hodd_B]
          norm_num
        have heven_succ_A : δ.convPow (2 * (k + 1)) pA = 1 :=
          (apply_eq_one_iff_stateSupportProj_le _ hpA_proj).mpr heven_succ
        have heven_succ_B : δ.convPow (2 * (k + 1)) pB = 0 :=
          apply_pB_eq_zero_of_le_pA hsplit (δ.convPow_mem_stateSpace hδ (2 * (k + 1))) heven_succ
        have hodd_succ :
            stateSupportProj (δ.convPow_mem_stateSpace hδ (2 * (k + 1) + 1)) ≤ pB := by
          rw [← apply_eq_one_iff_stateSupportProj_le _ hpB_proj, WeakDual.convPow_succ,
            (conv_apply_pA_pB hsplit _ _).2, hδA0, heven_succ_B, hδB1, heven_succ_A]
          norm_num
        exact ⟨heven_succ, hodd_succ⟩
  refine ⟨halt, fun herg ↦ ?_⟩
  have herg0 := isErgodicWalk_iff_tendsto_convPow.mp herg
  have hlim_even : Tendsto (fun k : ℕ ↦ δ.convPow (2 * k) pB) atTop
      (𝓝 (CStarHopfAlgebra.haarState A pB)) :=
    ((WeakDual.eval_continuous pB).tendsto (CStarHopfAlgebra.haarState A)).comp
      (herg0.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩))
  have hzero : (fun k : ℕ ↦ δ.convPow (2 * k) pB) = fun _ ↦ (0 : ℂ) := funext fun k ↦
    apply_pB_eq_zero_of_le_pA hsplit (δ.convPow_mem_stateSpace hδ (2 * k)) (halt k).1
  rw [hzero] at hlim_even
  exact haarState_apply_ne_zero_of_isStarProjection hpB_proj hpB_ne
    (tendsto_nhds_unique hlim_even tendsto_const_nhds)

/-- Every pure state $\omega \in \partial_e M_p(G)$ on a $\mathbb{Z}_2$-graded finite quantum
group satisfies $p_\omega \le p_A$ or $p_\omega \le p_B$, and hence never drives an ergodic
random walk. -/
theorem not_isErgodicWalk_of_mem_extremePoints
    (hsplit : IsZ2GradedCStarHopfSplit pA pB) {ω : WeakDual ℂ A}
    (hω_pure : ω ∈ Set.extremePoints ℝ (TauCeti.stateSpace A)) :
    (stateSupportProj hω_pure.1 ≤ pA ∨ stateSupportProj hω_pure.1 ≤ pB) ∧ ¬ IsErgodicWalk ω := by
  have ⟨hpA_center, hpB_center, hpA_proj, hpB_proj, _, _, hpAB, hp_sum, _, _⟩ := hsplit
  have hω := hω_pure.1
  have hω_pos := WeakDual.isPositive_of_mem_stateSpace hω
  have hpA_nonneg (a : A) (ha : 0 ≤ a) : 0 ≤ pA * a := by
    have hconj : pA * a = star pA * a * pA := by
      calc pA * a = (star pA * pA) * a := by
            rw [hpA_proj.isSelfAdjoint.star_eq, hpA_proj.isIdempotentElem.eq]
        _ = star pA * (pA * a) := mul_assoc _ _ _
        _ = star pA * (a * pA) := by rw [Subalgebra.mem_center_iff.mp hpA_center a]
        _ = star pA * a * pA := (mul_assoc _ _ _).symm
    rw [hconj]
    exact star_left_conjugate_nonneg ha pA
  have hpB_nonneg (a : A) (ha : 0 ≤ a) : 0 ≤ pB * a := by
    have hconj : pB * a = star pB * a * pB := by
      calc pB * a = (star pB * pB) * a := by
            rw [hpB_proj.isSelfAdjoint.star_eq, hpB_proj.isIdempotentElem.eq]
        _ = star pB * (pB * a) := mul_assoc _ _ _
        _ = star pB * (a * pB) := by rw [Subalgebra.mem_center_iff.mp hpB_center a]
        _ = star pB * a * pB := (mul_assoc _ _ _).symm
    rw [hconj]
    exact star_left_conjugate_nonneg ha pB
  let tA : ℝ := (ω pA).re
  let tB : ℝ := (ω pB).re
  have htA_nn : 0 ≤ tA := (Complex.nonneg_iff.mp (hω_pos pA hpA_proj.nonneg)).1
  have htB_nn : 0 ≤ tB := (Complex.nonneg_iff.mp (hω_pos pB hpB_proj.nonneg)).1
  have htA_im : (ω pA).im = 0 := (Complex.nonneg_iff.mp (hω_pos pA hpA_proj.nonneg)).2.symm
  have htB_im : (ω pB).im = 0 := (Complex.nonneg_iff.mp (hω_pos pB hpB_proj.nonneg)).2.symm
  have hω_sum : ω pA + ω pB = 1 := by
    rw [← map_add, hp_sum, TauCeti.map_one_of_mem_stateSpace hω]
  have ht_sum : tA + tB = 1 := by
    have := congrArg Complex.re hω_sum
    simpa [tA, tB] using this
  have hsupp_or : stateSupportProj hω ≤ pA ∨ stateSupportProj hω ≤ pB := by
    rcases eq_or_lt_of_le htA_nn with htA0 | htA_pos
    · right
      have hωpA0 : ω pA = 0 := Complex.ext htA0.symm htA_im
      have hωpB1 : ω pB = 1 := by linear_combination hω_sum - hωpA0
      exact (apply_eq_one_iff_stateSupportProj_le hω hpB_proj).mp hωpB1
    · rcases eq_or_lt_of_le htB_nn with htB0 | htB_pos
      · left
        have hωpB0 : ω pB = 0 := Complex.ext htB0.symm htB_im
        have hωpA1 : ω pA = 1 := by linear_combination hω_sum - hωpB0
        exact (apply_eq_one_iff_stateSupportProj_le hω hpA_proj).mp hωpA1
      · exfalso
        let ψA : WeakDual ℂ A := StrongDual.toWeakDual
          (((WeakDual.toStrongDual ω : A →ₗ[ℂ] ℂ).comp
            (LinearMap.mulLeft ℂ pA)).toContinuousLinearMap)
        let ψB : WeakDual ℂ A := StrongDual.toWeakDual
          (((WeakDual.toStrongDual ω : A →ₗ[ℂ] ℂ).comp
            (LinearMap.mulLeft ℂ pB)).toContinuousLinearMap)
        let ω₁ : WeakDual ℂ A := tA⁻¹ • ψA
        let ω₂ : WeakDual ℂ A := tB⁻¹ • ψB
        have hωpA_eq : ω pA = (tA : ℂ) := Complex.ext rfl htA_im
        have hωpB_eq : ω pB = (tB : ℂ) := Complex.ext rfl htB_im
        have hω₁_mem : ω₁ ∈ TauCeti.stateSpace A := by
          rw [TauCeti.mem_stateSpace_iff_map_one]
          refine ⟨fun a ha ↦ ?_, ?_⟩
          · change 0 ≤ tA⁻¹ • ω (pA * a)
            rw [Complex.real_smul]
            exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr htA_pos.le))
              (hω_pos (pA * a) (hpA_nonneg a ha))
          · change tA⁻¹ • ω (pA * 1) = 1
            rw [mul_one, hωpA_eq, Complex.real_smul, ← Complex.ofReal_mul,
              inv_mul_cancel₀ htA_pos.ne', Complex.ofReal_one]
        have hω₂_mem : ω₂ ∈ TauCeti.stateSpace A := by
          rw [TauCeti.mem_stateSpace_iff_map_one]
          refine ⟨fun a ha ↦ ?_, ?_⟩
          · change 0 ≤ tB⁻¹ • ω (pB * a)
            rw [Complex.real_smul]
            exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr htB_pos.le))
              (hω_pos (pB * a) (hpB_nonneg a ha))
          · change tB⁻¹ • ω (pB * 1) = 1
            rw [mul_one, hωpB_eq, Complex.real_smul, ← Complex.ofReal_mul,
              inv_mul_cancel₀ htB_pos.ne', Complex.ofReal_one]
        have hcomb : tA • ω₁ + tB • ω₂ = ω := by
          refine DFunLike.ext _ _ fun a ↦ ?_
          change tA • (tA⁻¹ • ω (pA * a)) + tB • (tB⁻¹ • ω (pB * a)) = ω a
          rw [smul_smul, mul_inv_cancel₀ htA_pos.ne', one_smul,
            smul_smul, mul_inv_cancel₀ htB_pos.ne', one_smul,
            ← map_add, ← add_mul, hp_sum, one_mul]
        have hω₁_eq : ω₁ = ω :=
          hω_pure.2 hω₁_mem hω₂_mem ⟨tA, tB, htA_pos, htB_pos, ht_sum, hcomb⟩
        have hωpB_zero : ω pB = 0 := by
          have hb := DFunLike.congr_fun hω₁_eq pB
          change tA⁻¹ • ω (pA * pB) = ω pB at hb
          rw [hpAB, map_zero, smul_zero] at hb
          exact hb.symm
        have htB_zero : tB = 0 := by simp [tB, hωpB_zero]
        linarith
  refine ⟨hsupp_or, ?_⟩
  rcases hsupp_or with hleA | hleB
  · exact (isReducibleWalk_and_not_ergodic_of_le_left hsplit hω hleA).2.2
  · exact (convPow_alternating_and_not_ergodic_of_le_right hsplit hω hleB).2

end Consequences

end IsZ2GradedCStarHopfSplit

section SekineTwoInstantiation

/-- The even central projection $p_A = \frac{1}{2}(\delta^1 + \delta^{r^2})$ in the Sekine
quantum group algebra $\mathbb{C}[D_4]$. -/
def sekineTwoProjA : MonoidAlgebra ℂ (DihedralGroup 4) :=
  (1 / 2 : ℂ) • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (DihedralGroup.r 2) 1)

/-- Definitional unfolding of `sekineTwoProjA`. -/
theorem sekineTwoProjA_def :
    sekineTwoProjA =
      (1 / 2 : ℂ) •
        (MonoidAlgebra.single 1 1 + MonoidAlgebra.single (DihedralGroup.r 2) 1) := by
  rfl

/-- The odd central projection $p_B = \frac{1}{2}(\delta^1 - \delta^{r^2})$ in the Sekine
quantum group algebra $\mathbb{C}[D_4]$. -/
def sekineTwoProjB : MonoidAlgebra ℂ (DihedralGroup 4) :=
  (1 / 2 : ℂ) • (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (DihedralGroup.r 2) 1)

/-- Definitional unfolding of `sekineTwoProjB`. -/
theorem sekineTwoProjB_def :
    sekineTwoProjB =
      (1 / 2 : ℂ) •
        (MonoidAlgebra.single 1 1 - MonoidAlgebra.single (DihedralGroup.r 2) 1) := by
  rfl

private lemma dihedralFourR2_mul_self :
    (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.r 2 = 1 := by decide

private lemma dihedralFourR2_inv :
    (DihedralGroup.r 2 : DihedralGroup 4)⁻¹ = DihedralGroup.r 2 := by decide

private lemma dihedralFourR2_comm (g : DihedralGroup 4) :
    (DihedralGroup.r 2 : DihedralGroup 4) * g = g * DihedralGroup.r 2 := by
  fin_cases g <;> decide

private lemma single_dihedralFourR2_mem_center :
    MonoidAlgebra.single (DihedralGroup.r 2 : DihedralGroup 4) (1 : ℂ) ∈
      Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup 4)) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single g c =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
        dihedralFourR2_comm]

/-- The Sekine quantum group algebra $F(Y_2) \cong \mathbb{C}[D_4]$ admits the canonical
$\mathbb{Z}_2$-graded $C^*$-Hopf algebra split
`IsZ2GradedCStarHopfSplit sekineTwoProjA sekineTwoProjB`. -/
theorem isZ2GradedCStarHopfSplit_sekineTwo :
    IsZ2GradedCStarHopfSplit sekineTwoProjA sekineTwoProjB := by
  have h1_mem : (MonoidAlgebra.single (1 : DihedralGroup 4) (1 : ℂ)) ∈
      Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup 4)) := by
    rw [← MonoidAlgebra.one_def]; exact Subalgebra.one_mem _
  have hpA_center : sekineTwoProjA ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup 4)) :=
    Subalgebra.smul_mem _ (Subalgebra.add_mem _ h1_mem single_dihedralFourR2_mem_center) _
  have hpB_center : sekineTwoProjB ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup 4)) :=
    Subalgebra.smul_mem _ (Subalgebra.sub_mem _ h1_mem single_dihedralFourR2_mem_center) _
  have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
  have hstar_r2 :
      star (MonoidAlgebra.single (DihedralGroup.r 2 : DihedralGroup 4) (1 : ℂ)) =
        MonoidAlgebra.single (DihedralGroup.r 2) 1 := by
    rw [MonoidAlgebra.star_single_group, star_one, dihedralFourR2_inv]
  have hstar_1 :
      star (MonoidAlgebra.single (1 : DihedralGroup 4) (1 : ℂ)) =
        MonoidAlgebra.single 1 1 := by
    rw [MonoidAlgebra.star_single_group, star_one, inv_one]
  have hpA_proj : IsStarProjection sekineTwoProjA := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, sekineTwoProjA_def, smul_mul_smul_comm, add_mul, mul_add, mul_add,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul (1 : ℂ), one_mul (1 : DihedralGroup 4), one_mul (DihedralGroup.r 2),
        mul_one (DihedralGroup.r 2), dihedralFourR2_mul_self,
        add_comm (MonoidAlgebra.single (DihedralGroup.r 2) 1), ← two_smul ℂ, smul_smul]
      norm_num
    · rw [IsSelfAdjoint, sekineTwoProjA_def, star_smul, star_add, hstar_half, hstar_1, hstar_r2]
  have hpB_proj : IsStarProjection sekineTwoProjB := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, sekineTwoProjB_def, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul (1 : ℂ), one_mul (1 : DihedralGroup 4), one_mul (DihedralGroup.r 2),
        mul_one (DihedralGroup.r 2), dihedralFourR2_mul_self,
        ← neg_sub (MonoidAlgebra.single 1 1), sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      norm_num
    · rw [IsSelfAdjoint, sekineTwoProjB_def, star_smul, star_sub, hstar_half, hstar_1, hstar_r2]
  have hr2_ne : (1 : DihedralGroup 4) ≠ DihedralGroup.r 2 := by decide
  have hpA_ne : sekineTwoProjA ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : MonoidAlgebra ℂ (DihedralGroup 4) ↦ x.coeff 1) h0
    simp [sekineTwoProjA_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hr2_ne] at hc
  have hpB_ne : sekineTwoProjB ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : MonoidAlgebra ℂ (DihedralGroup 4) ↦ x.coeff 1) h0
    simp [sekineTwoProjB_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hr2_ne] at hc
  have hpAB : sekineTwoProjA * sekineTwoProjB = 0 := by
    rw [sekineTwoProjA_def, sekineTwoProjB_def, smul_mul_smul_comm, add_mul, mul_sub, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul (1 : ℂ), one_mul (1 : DihedralGroup 4), one_mul (DihedralGroup.r 2),
      mul_one (DihedralGroup.r 2), dihedralFourR2_mul_self]
    abel_nf
    simp
  have hp_sum : sekineTwoProjA + sekineTwoProjB = 1 := by
    rw [sekineTwoProjA_def, sekineTwoProjB_def, ← smul_add, add_add_sub_cancel, ← two_smul ℂ,
      smul_smul, ← MonoidAlgebra.one_def]
    norm_num
  have hΔ1 : Coalgebra.comul (R := ℂ) (MonoidAlgebra.single (1 : DihedralGroup 4) (1 : ℂ)) =
      MonoidAlgebra.single 1 1 ⊗ₜ[ℂ] MonoidAlgebra.single 1 1 :=
    (monoidAlgebra_hopf_basis (1 : DihedralGroup 4) 1).2.2.1
  have hΔr2 : Coalgebra.comul (R := ℂ)
        (MonoidAlgebra.single (DihedralGroup.r 2 : DihedralGroup 4) (1 : ℂ)) =
      MonoidAlgebra.single (DihedralGroup.r 2) 1 ⊗ₜ[ℂ]
        MonoidAlgebra.single (DihedralGroup.r 2) 1 :=
    (monoidAlgebra_hopf_basis (DihedralGroup.r 2 : DihedralGroup 4) (DihedralGroup.r 2)).2.2.1
  let e1 : MonoidAlgebra ℂ (DihedralGroup 4) := MonoidAlgebra.single 1 1
  let er2 : MonoidAlgebra ℂ (DihedralGroup 4) := MonoidAlgebra.single (DihedralGroup.r 2) 1
  have hΔA : Coalgebra.comul (R := ℂ) sekineTwoProjA =
      sekineTwoProjA ⊗ₜ[ℂ] sekineTwoProjA + sekineTwoProjB ⊗ₜ[ℂ] sekineTwoProjB := by
    have htensorA :
        (e1 + er2) ⊗ₜ[ℂ] (e1 + er2) + (e1 - er2) ⊗ₜ[ℂ] (e1 - er2) =
          (2 : ℂ) • (e1 ⊗ₜ[ℂ] e1 + er2 ⊗ₜ[ℂ] er2) := by
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub, two_smul]
      abel
    rw [sekineTwoProjA_def, sekineTwoProjB_def, map_smul, map_add, hΔ1, hΔr2,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← smul_add,
      htensorA, smul_smul]
    norm_num
    rfl
  have hΔB : Coalgebra.comul (R := ℂ) sekineTwoProjB =
      sekineTwoProjA ⊗ₜ[ℂ] sekineTwoProjB + sekineTwoProjB ⊗ₜ[ℂ] sekineTwoProjA := by
    have htensorB :
        (e1 + er2) ⊗ₜ[ℂ] (e1 - er2) + (e1 - er2) ⊗ₜ[ℂ] (e1 + er2) =
          (2 : ℂ) • (e1 ⊗ₜ[ℂ] e1 - er2 ⊗ₜ[ℂ] er2) := by
      rw [TensorProduct.add_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
        TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, two_smul]
      abel
    rw [sekineTwoProjA_def, sekineTwoProjB_def, map_smul, map_sub, hΔ1, hΔr2,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← smul_add,
      htensorB, smul_smul]
    norm_num
    rfl
  exact ⟨hpA_center, hpB_center, hpA_proj, hpB_proj, hpA_ne, hpB_ne, hpAB, hp_sum, hΔA, hΔB⟩

/-- Structural verification for the Sekine quantum group algebra $\mathbb{C}[D_4]$:
$\mathbb{C}[D_4]$ is non-commutative, its $p_A$-corner $p_A \mathbb{C}[D_4]$ is commutative
(corresponding to the 4 one-dimensional factors $\mathbb{C}^4$), and its $p_B$-corner
$p_B \mathbb{C}[D_4]$ is non-commutative (corresponding to $M_2(\mathbb{C})$). -/
theorem sekineTwo_noncommutative_and_corners :
    (∃ a b : MonoidAlgebra ℂ (DihedralGroup 4), a * b ≠ b * a) ∧
    (∀ a b : MonoidAlgebra ℂ (DihedralGroup 4),
      (sekineTwoProjA * a) * (sekineTwoProjA * b) =
        (sekineTwoProjA * b) * (sekineTwoProjA * a)) ∧
    (∃ a b : MonoidAlgebra ℂ (DihedralGroup 4),
      (sekineTwoProjB * a) * (sekineTwoProjB * b) ≠
        (sekineTwoProjB * b) * (sekineTwoProjB * a)) := by
  obtain ⟨hpA_center, hpB_center, hpA_proj, hpB_proj, _, _, _, _, _, _⟩ :=
    isZ2GradedCStarHopfSplit_sekineTwo
  have hsingle_comm (g h : DihedralGroup 4) :
      sekineTwoProjA * MonoidAlgebra.single (g * h) (1 : ℂ) =
        sekineTwoProjA * MonoidAlgebra.single (h * g) 1 := by
    have hgh : g * h = h * g ∨ g * h = DihedralGroup.r 2 * (h * g) := by
      fin_cases g <;> fin_cases h <;> decide
    rcases hgh with heq | hinv
    · rw [heq]
    · have hr2_mul : MonoidAlgebra.single (DihedralGroup.r 2 * (h * g)) (1 : ℂ) =
          MonoidAlgebra.single (DihedralGroup.r 2) 1 * MonoidAlgebra.single (h * g) 1 := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [hinv, hr2_mul, ← mul_assoc]
      congr 1
      rw [sekineTwoProjA_def, smul_mul_assoc, add_mul, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul (1 : ℂ), one_mul (DihedralGroup.r 2),
        dihedralFourR2_mul_self, add_comm]
  have hreduceA (x y : MonoidAlgebra ℂ (DihedralGroup 4)) :
      (sekineTwoProjA * x) * (sekineTwoProjA * y) = sekineTwoProjA * (x * y) := by
    calc (sekineTwoProjA * x) * (sekineTwoProjA * y)
        = (sekineTwoProjA * sekineTwoProjA) * (x * y) := by
            rw [mul_assoc sekineTwoProjA x, ← mul_assoc x sekineTwoProjA,
              Subalgebra.mem_center_iff.mp hpA_center x,
              mul_assoc sekineTwoProjA x y, ← mul_assoc sekineTwoProjA sekineTwoProjA]
      _ = sekineTwoProjA * (x * y) := by rw [hpA_proj.isIdempotentElem.eq]
  have hreduceB (x y : MonoidAlgebra ℂ (DihedralGroup 4)) :
      (sekineTwoProjB * x) * (sekineTwoProjB * y) = sekineTwoProjB * (x * y) := by
    calc (sekineTwoProjB * x) * (sekineTwoProjB * y)
        = (sekineTwoProjB * sekineTwoProjB) * (x * y) := by
            rw [mul_assoc sekineTwoProjB x, ← mul_assoc x sekineTwoProjB,
              Subalgebra.mem_center_iff.mp hpB_center x,
              mul_assoc sekineTwoProjB x y, ← mul_assoc sekineTwoProjB sekineTwoProjB]
      _ = sekineTwoProjB * (x * y) := by rw [hpB_proj.isIdempotentElem.eq]
  have hcs (x : DihedralGroup 4) (z : ℂ) :
      MonoidAlgebra.single x z = z • MonoidAlgebra.single x (1 : ℂ) := by simp
  have hpA_comm (a b : MonoidAlgebra ℂ (DihedralGroup 4)) :
      (sekineTwoProjA * a) * (sekineTwoProjA * b) =
        (sekineTwoProjA * b) * (sekineTwoProjA * a) := by
    rw [hreduceA a b, hreduceA b a]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, mul_add, mul_add, mul_add, hx, hy]
    | single g c =>
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [mul_add, add_mul, mul_add, mul_add, hx, hy]
        | single h d =>
            rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_comm d c,
              hcs (g * h) (c * d), hcs (h * g) (c * d), mul_smul_comm, mul_smul_comm,
              hsingle_comm g h]
  let r1 : DihedralGroup 4 := DihedralGroup.r 1
  let sr0 : DihedralGroup 4 := DihedralGroup.sr 0
  have hnoncomm_B :
      (sekineTwoProjB * MonoidAlgebra.single r1 (1 : ℂ)) *
        (sekineTwoProjB * MonoidAlgebra.single sr0 1) ≠
      (sekineTwoProjB * MonoidAlgebra.single sr0 (1 : ℂ)) *
        (sekineTwoProjB * MonoidAlgebra.single r1 1) := by
    rw [hreduceB, hreduceB, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      one_mul]
    intro heq
    have hc := congrArg (fun x : MonoidAlgebra ℂ (DihedralGroup 4) ↦ x.coeff (r1 * sr0)) heq
    have heq3 : DihedralGroup.r 2 * (sr0 * r1) = r1 * sr0 := by decide
    have hne1 : r1 * sr0 ≠ DihedralGroup.r 2 * (r1 * sr0) := by decide
    have hne2 : r1 * sr0 ≠ sr0 * r1 := by decide
    rw [sekineTwoProjB_def, smul_mul_assoc, sub_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul (1 : ℂ), one_mul (r1 * sr0),
      smul_mul_assoc, sub_mul, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul (1 : ℂ), one_mul (sr0 * r1), heq3] at hc
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sub, Finsupp.smul_apply,
      Finsupp.sub_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2, smul_eq_mul] at hc
    norm_num at hc
  refine ⟨⟨MonoidAlgebra.single r1 1, MonoidAlgebra.single sr0 1, fun hcomm ↦ hnoncomm_B ?_⟩,
    hpA_comm, ⟨MonoidAlgebra.single r1 1, MonoidAlgebra.single sr0 1, hnoncomm_B⟩⟩
  rw [hreduceB, hreduceB, hcomm]

/-- On the non-commutative Sekine quantum group algebra $\mathbb{C}[D_4]$, no pure state
$\omega \in \partial_e M_p(Y_2)$ generates an ergodic random walk. -/
theorem not_isErgodicWalk_of_mem_extremePoints_sekineTwo
    {ω : WeakDual ℂ (MonoidAlgebra ℂ (DihedralGroup 4))}
    (hω_pure : ω ∈ Set.extremePoints ℝ (TauCeti.stateSpace (MonoidAlgebra ℂ (DihedralGroup 4)))) :
    ¬ IsErgodicWalk ω :=
  (IsZ2GradedCStarHopfSplit.not_isErgodicWalk_of_mem_extremePoints
    isZ2GradedCStarHopfSplit_sekineTwo hω_pure).2

end SekineTwoInstantiation

section SymmThreeMn1Counterexample

/-- The trivial-representation central projection
$e_{\mathrm{triv}} = \frac{1}{6}\sum_{\sigma \in S_3} \delta^\sigma = \chi_{S_3}$ in
$\mathbb{C}[S_3]$. -/
def symmThreeTrivProj : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  MonoidAlgebra.subgroupProj (⊤ : Subgroup (Equiv.Perm (Fin 3)))

theorem symmThreeTrivProj_def :
    symmThreeTrivProj = MonoidAlgebra.subgroupProj (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
  rfl

/-- The sign-representation central projection
$e_{\mathrm{sgn}} = \frac{1}{6}\sum_{\sigma \in S_3} \mathrm{sgn}(\sigma)\delta^\sigma$ in
$\mathbb{C}[S_3]$. -/
def symmThreeSgnProj : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ 1

theorem symmThreeSgnProj_def :
    symmThreeSgnProj = (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ 1 := by
  rfl

/-- The central projection $p_A = e_{\mathrm{triv}} + e_{\mathrm{sgn}}$ onto the two
one-dimensional factors of $\mathbb{C}[S_3]$. -/
def symmThreeAbelianProj : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  symmThreeTrivProj + symmThreeSgnProj

theorem symmThreeAbelianProj_def :
    symmThreeAbelianProj = symmThreeTrivProj + symmThreeSgnProj := by
  rfl

/-- The complementary central projection $p_B = 1 - p_A$ onto the single $M_2(\mathbb{C})$
factor of $\mathbb{C}[S_3]$. -/
def symmThreeMatrixProj : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  1 - symmThreeAbelianProj

theorem symmThreeMatrixProj_def :
    symmThreeMatrixProj = 1 - symmThreeAbelianProj := by
  rfl

private lemma single_mul_symmThreeSgnProj (τ : Equiv.Perm (Fin 3)) :
    MonoidAlgebra.single τ (1 : ℂ) * symmThreeSgnProj =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • symmThreeSgnProj := by
  rw [symmThreeSgnProj_def, mul_smul_comm, Finset.mul_sum, smul_comm]
  congr 1
  simp_rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
  calc ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single (τ * σ) (1 : ℂ)
      = ∑ ρ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign (τ⁻¹ * ρ) : ℤ) : ℂ) • MonoidAlgebra.single ρ (1 : ℂ) := by
          refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
          simp
    _ = ∑ ρ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
          (((Equiv.Perm.sign ρ : ℤ) : ℂ) • MonoidAlgebra.single ρ (1 : ℂ)) := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [smul_smul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
    _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) • ∑ ρ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) • MonoidAlgebra.single ρ (1 : ℂ) := by
          rw [← Finset.smul_sum]

private lemma symmThreeSgnProj_mul_single (τ : Equiv.Perm (Fin 3)) :
    symmThreeSgnProj * MonoidAlgebra.single τ (1 : ℂ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • symmThreeSgnProj := by
  rw [symmThreeSgnProj_def, smul_mul_assoc, Finset.sum_mul, smul_comm]
  congr 1
  simp_rw [smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
  calc ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single (σ * τ) (1 : ℂ)
      = ∑ ρ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign (ρ * τ⁻¹) : ℤ) : ℂ) • MonoidAlgebra.single ρ (1 : ℂ) := by
          refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
          simp
    _ = ∑ ρ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) •
          (((Equiv.Perm.sign ρ : ℤ) : ℂ) • MonoidAlgebra.single ρ (1 : ℂ)) := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [smul_smul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul,
            mul_comm]
    _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) • ∑ ρ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) • MonoidAlgebra.single ρ (1 : ℂ) := by
          rw [← Finset.smul_sum]

private lemma symmThreeSgnProj_props :
    symmThreeSgnProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      IsStarProjection symmThreeSgnProj ∧ symmThreeSgnProj ≠ 0 ∧
      symmThreeTrivProj * symmThreeSgnProj = 0 := by
  have hcenter :
      symmThreeSgnProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
    rw [Subalgebra.mem_center_iff]
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | single τ c =>
        have hcs : MonoidAlgebra.single τ c = c • MonoidAlgebra.single τ (1 : ℂ) := by simp
        rw [hcs, mul_smul_comm, smul_mul_assoc, single_mul_symmThreeSgnProj,
          symmThreeSgnProj_mul_single]
  have hidem : symmThreeSgnProj * symmThreeSgnProj = symmThreeSgnProj := by
    conv_lhs => arg 1; rw [symmThreeSgnProj_def]
    rw [smul_mul_assoc, Finset.sum_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)) * symmThreeSgnProj =
          symmThreeSgnProj := fun σ ↦ by
      rw [smul_mul_assoc, single_mul_symmThreeSgnProj, smul_smul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hsum_id : (∑ σ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)) * symmThreeSgnProj) =
        ∑ _ : Equiv.Perm (Fin 3), symmThreeSgnProj := Finset.sum_congr rfl fun σ _ ↦ hterm σ
    rw [hsum_id, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num [Nat.factorial]
  have hstar : star symmThreeSgnProj = symmThreeSgnProj := by
    rw [symmThreeSgnProj_def, star_smul, star_sum]
    have hstar6 : star (1 / 6 : ℂ) = (1 / 6 : ℂ) := by
      rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
    rw [hstar6]
    congr 1
    simp_rw [star_smul, MonoidAlgebra.star_single_group, star_one, Complex.star_def, map_intCast]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) _ _ fun σ ↦ ?_
    simp [Equiv.Perm.sign_inv]
  have hne : symmThreeSgnProj ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ x.coeff 1) h0
    rw [symmThreeSgnProj_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hc
    have hsum1 : (∑ σ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)).coeff 1) = 1 := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
      · simp
      · intro σ _ hσ
        rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hσ.symm, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hsum_eq : (∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)).coeff 1 =
        ∑ σ : Equiv.Perm (Fin 3),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)).coeff 1 := by
      induction (Finset.univ : Finset (Equiv.Perm (Fin 3))) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
            Finsupp.add_apply, ih]
    rw [hsum_eq, hsum1, mul_one] at hc
    norm_num at hc
  have horth : symmThreeTrivProj * symmThreeSgnProj = 0 := by
    rw [symmThreeSgnProj_def, mul_smul_comm, Finset.mul_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin 3),
        symmThreeTrivProj *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) • symmThreeTrivProj := fun σ ↦ by
      rw [mul_smul_comm, symmThreeTrivProj_def,
        MonoidAlgebra.subgroupProj_mul_single_of_mem (⊤ : Subgroup _) (Subgroup.mem_top _)]
    have hsum_mul : (∑ σ : Equiv.Perm (Fin 3), symmThreeTrivProj *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ))) =
        ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) • symmThreeTrivProj :=
      Finset.sum_congr rfl fun σ _ ↦ hterm σ
    rw [hsum_mul, ← Finset.sum_smul]
    have hz : (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ)) = 0 := by decide
    have hsign_sum : (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 0 := by
      rw [← Int.cast_sum, hz, Int.cast_zero]
    rw [hsign_sum, zero_smul, smul_zero]
  exact ⟨hcenter, ⟨hidem, hstar⟩, hne, horth⟩

private lemma symmThreeStdStarAlgHom_triv_and_sgn_eq_zero :
    symmThreeStdStarAlgHom symmThreeTrivProj = 0 ∧
      symmThreeStdStarAlgHom symmThreeSgnProj = 0 := by
  have hirr := isIrreducible_symmThreeStdStarAlgHom
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot] at hirr
  have hvanish (e : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
      (hc : e ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
      (hid : e * e = e)
      (hmul : MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℂ) * e = e ∨
        MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℂ) * e = -e) :
      symmThreeStdStarAlgHom e = 0 := by
    have hcomm : symmThreeStdStarAlgHom e ∈
        symmThreeStdStarAlgHom.toNonUnitalStarAlgHom.commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]
      intro a
      change symmThreeStdStarAlgHom e * symmThreeStdStarAlgHom a =
        symmThreeStdStarAlgHom a * symmThreeStdStarAlgHom e
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hc a]
    rw [hirr.2, VonNeumannAlgebra.mem_bot] at hcomm
    obtain ⟨c, hc_eq⟩ := hcomm
    have hc_idem : c * c = c := by
      have hid' := congrArg symmThreeStdStarAlgHom hid
      rw [map_mul, ← hc_eq, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, one_mul] at hid'
      exact smul_left_injective ℂ
        (one_ne_zero : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0) hid'
    have hc01 : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by linear_combination hc_idem
      exact (mul_eq_zero.mp this).imp id sub_eq_zero.mp
    rcases hc01 with rfl | rfl
    · rw [← hc_eq, map_zero]
    · exfalso
      have he1 : symmThreeStdStarAlgHom e = 1 := by rw [← hc_eq, map_one]
      let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hnorm : ‖symmThreeIrrepPureState (MonoidAlgebra.single τ (1 : ℂ))‖ = 1 := by
        rw [symmThreeIrrepPureState_apply]
        rcases hmul with hp | hn
        · have hτ : symmThreeStdStarAlgHom (MonoidAlgebra.single τ (1 : ℂ)) = 1 := by
            have := congrArg symmThreeStdStarAlgHom hp
            rwa [map_mul, he1, mul_one] at this
          rw [hτ, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq,
            inner_self_eq_norm_sq_to_K, norm_symmThreeXi]
          simp
        · have hτ : symmThreeStdStarAlgHom (MonoidAlgebra.single τ (1 : ℂ)) = -1 := by
            have := congrArg symmThreeStdStarAlgHom hn
            rwa [map_mul, map_neg, he1, mul_one] at this
          rw [hτ, neg_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq,
            inner_neg_right, inner_self_eq_norm_sq_to_K, norm_symmThreeXi]
          simp
      let u : Equiv.Perm (Fin 3) → ℂ := fun σ ↦ symmThreeIrrepPureState (MonoidAlgebra.single σ 1)
      have heq : symmThreeIrrepPureState = MonoidAlgebra.posDefFunctional u :=
        (MonoidAlgebra.posDefFunctional_basis_eval symmThreeIrrepPureState).symm
      have herg := isErgodicWalk_symmThreeIrrepPureState
      rw [heq,
        isErgodicWalk_posDefFunctional_iff (heq ▸ symmThreeIrrepPureState_mem_extremePoints.1)]
        at herg
      exact (by decide : τ ≠ 1) (herg τ hnorm)
  obtain ⟨hcsgn, hpsgn, _, _⟩ := symmThreeSgnProj_props
  refine ⟨hvanish symmThreeTrivProj ?_ ?_ (Or.inl ?_),
    hvanish symmThreeSgnProj hcsgn hpsgn.isIdempotentElem.eq (Or.inr ?_)⟩
  · exact (MonoidAlgebra.subgroupProj_mem_center_iff_normal _).mpr inferInstance
  · exact (MonoidAlgebra.isStarProjection_subgroupProj _).isIdempotentElem.eq
  · exact MonoidAlgebra.single_mul_subgroupProj_of_mem (⊤ : Subgroup _) (Subgroup.mem_top _)
  · rw [single_mul_symmThreeSgnProj, show (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) = -1
      by decide, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- **Section 5.1 Counterexample (`main.tex:751`)**: $F(\widehat{S_3}) = \mathbb{C}[S_3]$
decomposes orthogonally into $p_A \mathbb{C}[S_3]$ (spanned by $n_1 = 2$ one-dimensional central
projections $e_{\mathrm{triv}}, e_{\mathrm{sgn}}$) and $p_B \mathbb{C}[S_3] \cong M_2(\mathbb{C})
= M_{n_1}(\mathbb{C})$ (via `symmThreeStdStarAlgHom`), yet no $\mathbb{Z}_2$-graded $C^*$-Hopf
split exists on $\mathbb{C}[S_3]$ and `symmThreeIrrepPureState` is both pure and ergodic. -/
theorem erratum_single_factor_mn1_symmThree_counterexample :
    (IsStarProjection symmThreeTrivProj ∧ symmThreeTrivProj ≠ 0 ∧
      symmThreeTrivProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
    (IsStarProjection symmThreeSgnProj ∧ symmThreeSgnProj ≠ 0 ∧
      symmThreeSgnProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
    symmThreeTrivProj * symmThreeSgnProj = 0 ∧
    (symmThreeAbelianProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      symmThreeMatrixProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      IsStarProjection symmThreeAbelianProj ∧ IsStarProjection symmThreeMatrixProj ∧
      symmThreeAbelianProj ≠ 0 ∧ symmThreeMatrixProj ≠ 0 ∧
      symmThreeAbelianProj * symmThreeMatrixProj = 0 ∧
      symmThreeAbelianProj + symmThreeMatrixProj = 1) ∧
    (leftIdealCornerSubmodule symmThreeAbelianProj =
      Submodule.span ℂ ({symmThreeTrivProj, symmThreeSgnProj} :
        Set (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) ∧
    (∀ a b : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)),
      (symmThreeAbelianProj * a) * (symmThreeAbelianProj * b) =
        (symmThreeAbelianProj * b) * (symmThreeAbelianProj * a)) ∧
    (∀ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ∃! x ∈ leftIdealCornerSubmodule symmThreeMatrixProj, symmThreeStdStarAlgHom x = T) ∧
    (∀ qA qB : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)), ¬ IsZ2GradedCStarHopfSplit qA qB) ∧
    symmThreeIrrepPureState ∈
      Set.extremePoints ℝ (TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
    IsErgodicWalk symmThreeIrrepPureState := by
  obtain ⟨hcsgn, hpsgn, hnesgn, horth⟩ := symmThreeSgnProj_props
  have hctriv :
      symmThreeTrivProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
    (MonoidAlgebra.subgroupProj_mem_center_iff_normal _).mpr inferInstance
  have hptriv : IsStarProjection symmThreeTrivProj := MonoidAlgebra.isStarProjection_subgroupProj _
  have hnetriv : symmThreeTrivProj ≠ 0 :=
    (MonoidAlgebra.isGroupLikeProj_subgroupProj (⊤ : Subgroup (Equiv.Perm (Fin 3)))).ne_zero
  have horth_rev : symmThreeSgnProj * symmThreeTrivProj = 0 := by
    rw [Subalgebra.mem_center_iff.mp hctriv, horth]
  have hcA :
      symmThreeAbelianProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
    Subalgebra.add_mem _ hctriv hcsgn
  have hcB :
      symmThreeMatrixProj ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
    Subalgebra.sub_mem _ (Subalgebra.one_mem _) hcA
  have hpA : IsStarProjection symmThreeAbelianProj := by
    refine ⟨?_, hptriv.isSelfAdjoint.add hpsgn.isSelfAdjoint⟩
    rw [IsIdempotentElem, symmThreeAbelianProj_def, add_mul, mul_add, mul_add,
      hptriv.isIdempotentElem.eq, hpsgn.isIdempotentElem.eq, horth, horth_rev, add_zero, zero_add]
  have hpB : IsStarProjection symmThreeMatrixProj := hpA.one_sub
  have hneA : symmThreeAbelianProj ≠ 0 := fun h0 ↦ hnetriv <| by
    have hmul := congrArg (symmThreeTrivProj * ·) h0
    rw [symmThreeAbelianProj_def, mul_add, hptriv.isIdempotentElem.eq, horth, add_zero,
      mul_zero] at hmul
    exact hmul
  have hhom_zero : symmThreeStdStarAlgHom symmThreeAbelianProj = 0 := by
    rw [symmThreeAbelianProj_def, map_add, symmThreeStdStarAlgHom_triv_and_sgn_eq_zero.1,
      symmThreeStdStarAlgHom_triv_and_sgn_eq_zero.2, add_zero]
  have hhom_B : symmThreeStdStarAlgHom symmThreeMatrixProj = 1 := by
    rw [symmThreeMatrixProj_def, map_sub, map_one, hhom_zero, sub_zero]
  have hneB : symmThreeMatrixProj ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0) <| by
      simpa [h0] using hhom_B.symm
  have hAB : symmThreeAbelianProj * symmThreeMatrixProj = 0 := by
    rw [symmThreeMatrixProj_def, mul_sub, mul_one, hpA.isIdempotentElem.eq, sub_self]
  have hsum : symmThreeAbelianProj + symmThreeMatrixProj = 1 := by
    rw [symmThreeMatrixProj_def, add_sub_cancel]
  have hspan : leftIdealCornerSubmodule symmThreeAbelianProj =
      Submodule.span ℂ ({symmThreeTrivProj, symmThreeSgnProj} :
        Set (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      change (symmThreeAbelianProj * a) ∈ _
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | single σ c =>
          have hcs : MonoidAlgebra.single σ c = c • MonoidAlgebra.single σ (1 : ℂ) := by simp
          rw [hcs, mul_smul_comm, symmThreeAbelianProj_def, add_mul, symmThreeTrivProj_def,
            MonoidAlgebra.subgroupProj_mul_single_of_mem (⊤ : Subgroup _) (Subgroup.mem_top _),
            ← symmThreeTrivProj_def, symmThreeSgnProj_mul_single]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    · rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨symmThreeTrivProj, by
          change symmThreeAbelianProj * symmThreeTrivProj = symmThreeTrivProj
          rw [symmThreeAbelianProj_def, add_mul, hptriv.isIdempotentElem.eq, horth_rev, add_zero]⟩
      · exact ⟨symmThreeSgnProj, by
          change symmThreeAbelianProj * symmThreeSgnProj = symmThreeSgnProj
          rw [symmThreeAbelianProj_def, add_mul, horth, hpsgn.isIdempotentElem.eq, zero_add]⟩
  have hcomm_A : ∀ a b : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)),
      (symmThreeAbelianProj * a) * (symmThreeAbelianProj * b) =
        (symmThreeAbelianProj * b) * (symmThreeAbelianProj * a) := by
    intro a b
    have ha : symmThreeAbelianProj * a ∈
        Submodule.span ℂ ({symmThreeTrivProj, symmThreeSgnProj} :
          Set (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) := hspan ▸ ⟨a, rfl⟩
    have hmem_z : ∀ x ∈ Submodule.span ℂ ({symmThreeTrivProj, symmThreeSgnProj} :
        Set (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))),
        x ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
      intro x hx
      refine Submodule.span_induction ?_ (Subalgebra.zero_mem _)
        (fun _ _ _ _ hx hy ↦ Subalgebra.add_mem _ hx hy)
        (fun c _ _ hx ↦ Subalgebra.smul_mem _ hx c) hx
      intro y hy
      rcases hy with rfl | rfl
      · exact hctriv
      · exact hcsgn
    exact (Subalgebra.mem_center_iff.mp (hmem_z _ ha) (symmThreeAbelianProj * b)).symm
  have hbij : ∀ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ∃! x ∈ leftIdealCornerSubmodule symmThreeMatrixProj, symmThreeStdStarAlgHom x = T := by
    have hker_le : LinearMap.ker symmThreeStdStarAlgHom.toLinearMap ≤
        leftIdealCornerSubmodule symmThreeAbelianProj := by
      have hle_ker : leftIdealCornerSubmodule symmThreeAbelianProj ≤
          LinearMap.ker symmThreeStdStarAlgHom.toLinearMap := by
        rintro _ ⟨a, rfl⟩
        change symmThreeStdStarAlgHom (symmThreeAbelianProj * a) = 0
        rw [map_mul, hhom_zero, zero_mul]
      have hli : LinearIndependent ℂ ![symmThreeTrivProj, symmThreeSgnProj] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h0 : g 0 • symmThreeTrivProj + g 1 • symmThreeSgnProj = 0 := by
          simpa [Fin.sum_univ_two] using hg
        fin_cases i
        · have hm := congrArg (symmThreeTrivProj * ·) h0
          rw [mul_add, mul_smul_comm, mul_smul_comm, hptriv.isIdempotentElem.eq, horth,
            smul_zero, add_zero, mul_zero] at hm
          by_contra hc
          exact hnetriv ((smul_eq_zero.mp hm).resolve_left hc)
        · have hm := congrArg (symmThreeSgnProj * ·) h0
          rw [mul_add, mul_smul_comm, mul_smul_comm, horth_rev, hpsgn.isIdempotentElem.eq,
            smul_zero, zero_add, mul_zero] at hm
          by_contra hc
          exact hnesgn ((smul_eq_zero.mp hm).resolve_left hc)
      have h2_le : 2 ≤ Module.finrank ℂ (leftIdealCornerSubmodule symmThreeAbelianProj) := by
        have hspan2 : Submodule.span ℂ (Set.range ![symmThreeTrivProj, symmThreeSgnProj]) ≤
            leftIdealCornerSubmodule symmThreeAbelianProj := by
          rw [hspan]; refine Submodule.span_mono ?_
          intro x hx
          rcases hx with ⟨i, rfl⟩
          fin_cases i
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ rfl
        have hcard2 := finrank_span_eq_card hli
        rw [Fintype.card_fin] at hcard2
        exact hcard2.symm.trans_le (Submodule.finrank_mono hspan2)
      have hfin_dom : Module.finrank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) = 6 := by
        rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℂ)]
        decide
      have hfin_cod :
          Module.finrank ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 4 := by
        rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)).toAlgEquiv.toLinearEquiv.finrank_eq,
          Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
      have hrange : LinearMap.range symmThreeStdStarAlgHom.toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr surjective_symmThreeStdStarAlgHom
      have hrn := symmThreeStdStarAlgHom.toLinearMap.finrank_range_add_finrank_ker
      rw [hrange, finrank_top, hfin_cod, hfin_dom] at hrn
      have hker2 : Module.finrank ℂ (LinearMap.ker symmThreeStdStarAlgHom.toLinearMap) = 2 := by
        omega
      exact (Submodule.eq_of_le_of_finrank_le hle_ker (hker2.trans_le h2_le)).symm.le
    intro T
    obtain ⟨a, ha⟩ := surjective_symmThreeStdStarAlgHom T
    refine ⟨symmThreeMatrixProj * a, ⟨⟨a, rfl⟩, by rw [map_mul, hhom_B, one_mul, ha]⟩, ?_⟩
    rintro y ⟨⟨b, rfl⟩, hy⟩
    change symmThreeStdStarAlgHom (symmThreeMatrixProj * b) = T at hy
    have hdiff : symmThreeMatrixProj * b - symmThreeMatrixProj * a ∈
        LinearMap.ker symmThreeStdStarAlgHom.toLinearMap := by
      rw [LinearMap.mem_ker]; change symmThreeStdStarAlgHom _ = 0
      rw [map_sub, hy, map_mul, hhom_B, one_mul, ha, sub_self]
    obtain ⟨c, hc⟩ := hker_le hdiff
    change symmThreeAbelianProj * c = symmThreeMatrixProj * b - symmThreeMatrixProj * a at hc
    have hmul : symmThreeMatrixProj * (symmThreeMatrixProj * b - symmThreeMatrixProj * a) =
        symmThreeMatrixProj * b - symmThreeMatrixProj * a := by
      rw [← mul_sub, ← mul_assoc, hpB.isIdempotentElem.eq]
    have h0 : symmThreeMatrixProj * b - symmThreeMatrixProj * a = 0 := by
      calc symmThreeMatrixProj * b - symmThreeMatrixProj * a
          = symmThreeMatrixProj * (symmThreeMatrixProj * b - symmThreeMatrixProj * a) :=
              hmul.symm
        _ = symmThreeMatrixProj * (symmThreeAbelianProj * c) := by rw [← hc]
        _ = (symmThreeAbelianProj * symmThreeMatrixProj) * c := by
              rw [← mul_assoc, Subalgebra.mem_center_iff.mp hcA]
        _ = 0 := by rw [hAB, zero_mul]
    exact sub_eq_zero.mp h0
  refine ⟨⟨hptriv, hnetriv, hctriv⟩, ⟨hpsgn, hnesgn, hcsgn⟩, horth,
    ⟨hcA, hcB, hpA, hpB, hneA, hneB, hAB, hsum⟩, hspan, hcomm_A, hbij,
    fun qA qB hsplit ↦ (IsZ2GradedCStarHopfSplit.not_isErgodicWalk_of_mem_extremePoints
      hsplit symmThreeIrrepPureState_mem_extremePoints).2 isErgodicWalk_symmThreeIrrepPureState,
    symmThreeIrrepPureState_mem_extremePoints, isErgodicWalk_symmThreeIrrepPureState⟩

end SymmThreeMn1Counterexample

end Z2GradedQuantumGroups

end Papers.arxiv_2004_01234
