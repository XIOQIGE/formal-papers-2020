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
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.GroupRealizations
public import Papers.arxiv_2004_01234.Defs

import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Group Algebras and Spectral Analysis of Stochastic Operators on Finite Quantum Groups

This module formalizes Section 1.5 (*Group Algebras*) and Section 2.2 (*Spectral Analysis*) of
J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under standard Lean axioms.

Section 1.5 models the cocommutative dual quantum group algebra $F(\widehat{G}) = \mathbb{C}[G]$
of a finite group $G$ on `MonoidAlgebra ℂ G` (`MonoidAlgebra.instCStarHopfAlgebraMonoidAlgebra`),
covering basis Hopf $*$-algebra laws, subgroup projections $\chi_H$, positive-definite and unitary
matrix-coefficient characterizations of states (including GNS reconstruction), pointwise
convolution powers $\omega_u^{\star k} = \omega_{u^k}$, the dual ergodicity criterion
$|u(s)| = 1 \implies s = 1$, and the Riesz density formula
$\varphi_u = \sum_{t \in G} u(t^{-1}) \delta^t$. Section 2.2 formalizes Proposition 2.2
(unit-disk localization $\sigma(T_\nu) \subseteq \overline{\mathbb{D}}$, coincidence of algebraic
and geometric multiplicity at $1 \in \sigma(T_\nu)$, and the cyclic peripheral spectrum
isomorphism $\sigma(T_\nu) \cap \mathbb{T} \cong C_d$ under multiplicity-freeness of $1$),
together with supporting extensions proving the $L^2(A, \pi)$-symmetry criterion
$\nu \circ S = \nu$, the spectral characterization of ergodicity, and quantitative convergence
rates in terms of the second largest eigenvalue modulus $|\lambda_*|$ (exact
$\mathcal{O}(|\lambda_*|^k)$ when $\nu \circ S = \nu$ is self-adjoint, and $\mathcal{O}(r^k)$ for
every $r > |\lambda_*|$ for general ergodic walks where $T_\nu$ may have nontrivial Jordan blocks
at $\lambda_*$).

## Main declarations

- `Papers.arxiv_2004_01234.isGroupLikeProj_subgroupProj`,
  `Papers.arxiv_2004_01234.subgroupProj_bot_eq_one`,
  `Papers.arxiv_2004_01234.subgroupProj_top_eq_haarProjection`: subgroup $*$-projections
  $\chi_H \in 2^{\widehat{G}}$.
- `Papers.arxiv_2004_01234.posDefFunctional_mem_stateSpace_iff`,
  `Papers.arxiv_2004_01234.posDefFunctional_matrixCoeff_mem_stateSpace`,
  `Papers.arxiv_2004_01234.posDefFunctional_matrixCoeff_swap_mem_stateSpace`,
  `Papers.arxiv_2004_01234.isPositiveType_iff_exists_unitary_matrixCoeff`,
  `Papers.arxiv_2004_01234.exists_unitary_gns_of_mem_stateSpace`: positive-definite functions,
  unitary matrix-coefficient states, and GNS state realization on $\mathbb{C}[G]$.
- `Papers.arxiv_2004_01234.posDefFunctional_convPow`,
  `Papers.arxiv_2004_01234.haarState_monoidAlgebra_eq_posDefFunctional_dirac`,
  `Papers.arxiv_2004_01234.isErgodicWalk_posDefFunctional_iff`,
  `Papers.arxiv_2004_01234.rieszDensity_posDefFunctional_eq_sum`: convolution powers, Haar
  state, dual ergodicity criterion, and Riesz density on $\mathbb{C}[G]$.
- `Papers.arxiv_2004_01234.antipodePullback_eq_self_iff_haarState_adjoint`,
  `Papers.arxiv_2004_01234.isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow`,
  `Papers.arxiv_2004_01234.isErgodicWalk_iff_peripheral_spectrum_eq_one`,
  `Papers.arxiv_2004_01234.isErgodicWalk_spectral_tfae`: $L^2(\pi)$-symmetry and spectral
  ergodicity equivalences.
- `Papers.arxiv_2004_01234.secondEigenvalueNorm`,
  `Papers.arxiv_2004_01234.secondEigenvalueNorm_lt_one_of_isErgodicWalk`,
  `Papers.arxiv_2004_01234.exists_mem_spectrum_norm_eq_secondEigenvalueNorm`, and in
  `Papers.arxiv_2004_01234`:
  `stochasticOperator_pow_sub_haarState_le_mul_secondEigenvalueNorm_pow_of_antipodePullback`,
  `distanceToRandom_le_mul_secondEigenvalueNorm_pow_of_antipodePullback`,
  `exists_mem_spectrum_distanceToRandom_le_mul_norm_pow_of_antipodePullback`,
  `stochasticOperator_pow_sub_haarState_le_mul_pow_of_isErgodicWalk`,
  `distanceToRandom_le_mul_pow_of_isErgodicWalk`: quantitative $\mathcal{O}(|\lambda_*|^k)$ and
  spectral-radius $\mathcal{O}(r^k)$ convergence rates for ergodic walks.
- `Papers.arxiv_2004_01234.maxGenEigenspace_stochasticOperator_one`,
  `Papers.arxiv_2004_01234.finrank_ker_stochasticOperator_sub_id_eq_one_iff`,
  `Papers.arxiv_2004_01234.peripheralSpectrumSubmonoid`,
  `Papers.arxiv_2004_01234.peripheralSpectrumMulEquiv`,
  `Papers.arxiv_2004_01234.stochasticOperator_spectrum_and_cyclic_peripheral`: unit-disk
  spectral localization and cyclic peripheral spectrum $\sigma(T_\nu) \cap \mathbb{T} \cong C_d$.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`):
  - §1.5 (`main.tex:238-254`, Eqs. (8)--(9)): `monoidAlgebra_hopf_basis`,
    `subgroupProj_eq_card_inv_smul_sum`, `isStarProjection_and_ne_zero_subgroupProj`,
    `isGroupLikeProj_subgroupProj`, `subgroupProj_bot_eq_one`, `subgroupProj_top_eq_haarProjection`,
    `posDefFunctional_mem_stateSpace_iff`, `mem_stateSpace_monoidAlgebra_iff`,
    `isPositiveType_matrixCoeff_right`, `isPositiveType_matrixCoeff_left`,
    `posDefFunctional_matrixCoeff_mem_stateSpace`,
    `posDefFunctional_matrixCoeff_swap_mem_stateSpace`,
    `isPositiveType_iff_exists_unitary_matrixCoeff`, `continuous_leftMul_monoidAlgebra`,
    `exists_unitary_gns_of_mem_stateSpace`, `posDefFunctional_convPow`,
    `haarState_monoidAlgebra_apply_eq_coeff_one`,
    `haarState_monoidAlgebra_eq_posDefFunctional_dirac`,
    `haarState_monoidAlgebra_eq_posDefFunctional_single`, `isErgodicWalk_posDefFunctional_iff`,
    `posDefFunctional_eq_sum_coeff`, `rieszDensity_posDefFunctional_eq_sum`.
  - §2.2 (`main.tex:285-290`, Proposition 2.2 at `main.tex:287-289`) and supporting spectral-rate
    extensions: `antipodePullback_eq_self_iff_haarState_adjoint`,
    `antipodePullback_eq_self_iff_isSymmetric_faithfulStateL2`,
    `isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow`,
    `isErgodicWalk_iff_peripheral_spectrum_eq_one`, `isErgodicWalk_spectral_tfae`,
    `secondEigenvalueNorm`, `secondEigenvalueNorm_lt_one_of_isErgodicWalk`,
    `exists_mem_spectrum_norm_eq_secondEigenvalueNorm`,
    `stochasticOperator_pow_sub_haarState_le_mul_secondEigenvalueNorm_pow_of_antipodePullback`,
    `distanceToRandom_le_mul_secondEigenvalueNorm_pow_of_antipodePullback`,
    `exists_mem_spectrum_distanceToRandom_le_mul_norm_pow_of_antipodePullback`,
    `stochasticOperator_pow_sub_haarState_le_mul_pow_of_isErgodicWalk`,
    `distanceToRandom_le_mul_pow_of_isErgodicWalk`,
    `one_mem_spectrum_and_spectrum_subset_closedBall`, `maxGenEigenspace_stochasticOperator_one`,
    `finrank_ker_stochasticOperator_sub_id_eq_one_iff`,
    `finrank_maxGenEigenspace_stochasticOperator_one_eq_one_iff`, `peripheralSpectrumSubmonoid`,
    `peripheralSpectrumMulEquiv`, `peripheralSpectrum_cyclic_of_ker_eq`,
    `stochasticOperator_spectrum_and_cyclic_peripheral`.
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace MonoidAlgebra TensorProduct

section WeakDualTendstoHelper

private lemma tendsto_weakDual_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℕ → WeakDual ℂ E} {φ : WeakDual ℂ E} :
    Tendsto F atTop (𝓝 φ) ↔ ∀ y : E, Tendsto (fun k ↦ F k y) atTop (𝓝 (φ y)) :=
  _root_.tendsto_iff_forall_eval_tendsto_topDualPairing

private lemma tendsto_finset_sum_atTop {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end WeakDualTendstoHelper

/-! ### Section 1.5: Group Algebras $F(\widehat{G}) = \mathbb{C}[G]$ -/

section GroupAlgebras

universe u
variable {G : Type u} [Group G]

/-- Hopf $*$-algebra structure maps on the group basis $\{\delta^s\}_{s \in G}$ of
$\mathbb{C}[G]$. -/
theorem monoidAlgebra_hopf_basis (s t : G) :
    MonoidAlgebra.single s (1 : ℂ) * MonoidAlgebra.single t 1 =
        MonoidAlgebra.single (s * t) 1 ∧
      (1 : MonoidAlgebra ℂ G) = MonoidAlgebra.single 1 1 ∧
      Coalgebra.comul (R := ℂ) (MonoidAlgebra.single s (1 : ℂ)) =
        MonoidAlgebra.single s 1 ⊗ₜ[ℂ] MonoidAlgebra.single s 1 ∧
      Coalgebra.counit (R := ℂ) (MonoidAlgebra.single s (1 : ℂ)) = 1 ∧
      HopfAlgebra.antipode ℂ (MonoidAlgebra.single s (1 : ℂ)) =
        MonoidAlgebra.single s⁻¹ 1 ∧
      star (MonoidAlgebra.single s (1 : ℂ)) = MonoidAlgebra.single s⁻¹ 1 := by
  refine ⟨by rw [MonoidAlgebra.single_mul_single, one_mul], MonoidAlgebra.one_def, ?_,
    by simp, by simp [MonoidAlgebra.antipode_single],
    by rw [MonoidAlgebra.star_single_group, star_one]⟩
  rw [MonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, MonoidAlgebra.lsingle_apply]

/-- For any unitary representation $\rho : G \to^* (H \simeq_{\ell_i} H)$ and $\xi \in H$,
$s \mapsto \langle \xi, \rho(s)\xi \rangle_{\mathbb{C}}$ is of positive type on $G$. -/
theorem isPositiveType_matrixCoeff_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H) :
    Group.IsPositiveType (fun s : G ↦ ⟪ξ, ρ s ξ⟫_ℂ) := by
  rw [Group.isPositiveType_iff]; intro n g c
  have hterm (i j : Fin n) :
      c i * star (c j) * ⟪ξ, ρ ((g j)⁻¹ * g i) ξ⟫_ℂ =
        ⟪c j • ρ (g j) ξ, c i • ρ (g i) ξ⟫_ℂ := by
    have hiso : ⟪ξ, ρ ((g j)⁻¹ * g i) ξ⟫_ℂ = ⟪ρ (g j) ξ, ρ (g i) ξ⟫_ℂ := by
      calc ⟪ξ, ρ ((g j)⁻¹ * g i) ξ⟫_ℂ
          = ⟪ρ (g j) ξ, (ρ (g j) * ρ ((g j)⁻¹ * g i)) ξ⟫_ℂ :=
            ((ρ (g j)).inner_map_map _ _).symm
        _ = ⟪ρ (g j) ξ, ρ (g j * ((g j)⁻¹ * g i)) ξ⟫_ℂ := by rw [← map_mul]
        _ = ⟪ρ (g j) ξ, ρ (g i) ξ⟫_ℂ := by rw [mul_inv_cancel_left]
    rw [hiso, inner_smul_left, inner_smul_right, Complex.star_def]; ring
  have hsum : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * ⟪ξ, ρ ((g j)⁻¹ * g i) ξ⟫_ℂ) =
      (‖∑ i : Fin n, c i • ρ (g i) ξ‖ ^ 2 : ℂ) := by
    simp_rw [hterm, ← sum_inner Finset.univ (fun j ↦ c j • ρ (g j) ξ)]
    rw [← inner_sum Finset.univ (fun i ↦ c i • ρ (g i) ξ) (∑ j : Fin n, c j • ρ (g j) ξ)]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  rw [hsum]
  exact ⟨by norm_cast, by exact_mod_cast sq_nonneg ‖∑ i : Fin n, c i • ρ (g i) ξ‖⟩

/-- For any unitary representation $\rho : G \to^* (H \simeq_{\ell_i} H)$ and $\xi \in H$,
$s \mapsto \langle \rho(s)\xi, \xi \rangle_{\mathbb{C}}$ is of positive type on $G$. -/
theorem isPositiveType_matrixCoeff_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H) :
    Group.IsPositiveType (fun s : G ↦ ⟪ρ s ξ, ξ⟫_ℂ) := by
  rw [show (fun s : G ↦ ⟪ρ s ξ, ξ⟫_ℂ) = fun s : G ↦ star ⟪ξ, ρ s ξ⟫_ℂ from
    funext fun s ↦ (inner_conj_symm (ρ s ξ) ξ).symm]
  exact (isPositiveType_matrixCoeff_right ρ ξ).conj

/-- Functions of positive type on $G$ coincide with matrix coefficients
$s \mapsto \langle \rho(s)\xi, \xi \rangle_{\mathbb{C}}$ of unitary Hilbert-space
representations. -/
theorem isPositiveType_iff_exists_unitary_matrixCoeff {u : G → ℂ} :
    Group.IsPositiveType u ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H),
        ∀ s : G, u s = ⟪ρ s ξ, ξ⟫_ℂ := by
  refine ⟨fun hu ↦ ?_, fun ⟨_, _, _, _, ρ, ξ, hc⟩ ↦
    funext hc ▸ isPositiveType_matrixCoeff_left ρ ξ⟩
  obtain ⟨H, hN, hI, hC, π, ξ, hπ, hcoeff⟩ :=
    Group.isPositiveType_iff_exists_isUnitary.mp hu.conj
  let ρ : G →* (H ≃ₗᵢ[ℂ] H) :=
    Unitary.linearIsometryEquiv.toMonoidHom.comp
      { toFun := fun s ↦ ⟨π s, Unitary.mem_iff.mpr ⟨by
          change ContinuousLinearMap.adjoint (π s) ∘L π s = 1
          rw [hπ.adjoint_eq_inv, ← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel,
            map_one], by
          change π s ∘L ContinuousLinearMap.adjoint (π s) = 1
          rw [hπ.adjoint_eq_inv, ← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel,
            map_one]⟩⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun s t ↦ Subtype.ext (map_mul π s t) }
  refine ⟨H, hN, hI, hC, ρ, ξ, fun s ↦ ?_⟩
  calc u s = star (star (u s)) := (star_star (u s)).symm
    _ = star ⟪ξ, π s ξ⟫_ℂ := congrArg star (hcoeff s)
    _ = ⟪ρ s ξ, ξ⟫_ℂ := inner_conj_symm _ _

/-- Left multiplication by every element of $\mathbb{C}[G]$ acts continuously on the algebraic GNS
space of any positive $*$-functional on $\mathbb{C}[G]$. -/
theorem continuous_leftMul_monoidAlgebra
    (φ₀ : TauCeti.StarPositiveFunctional (MonoidAlgebra ℂ G)) (a : MonoidAlgebra ℂ G) :
    Continuous (φ₀.leftMul a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact φ₀.continuous_leftMul_zero
  | add x y hx hy => exact φ₀.continuous_leftMul_add hx hy
  | single s c =>
      rw [show (MonoidAlgebra.single s c : MonoidAlgebra ℂ G) =
        c • MonoidAlgebra.single s (1 : ℂ) by simp]
      refine φ₀.continuous_leftMul_smul c ?_
      rw [φ₀.continuous_leftMul_iff]
      refine ⟨1, zero_le_one, fun b ↦ ?_⟩
      have hunit : star (MonoidAlgebra.single s (1 : ℂ)) * MonoidAlgebra.single s 1 = 1 := by
        rw [MonoidAlgebra.star_single_group, star_one, MonoidAlgebra.single_mul_single,
          inv_mul_cancel, one_mul, MonoidAlgebra.one_def]
      have hmul : star b * star (MonoidAlgebra.single s (1 : ℂ)) *
          MonoidAlgebra.single s 1 * b = star b * b := by
        calc star b * star (MonoidAlgebra.single s (1 : ℂ)) * MonoidAlgebra.single s 1 * b
            = star b *
                (star (MonoidAlgebra.single s (1 : ℂ)) * MonoidAlgebra.single s 1) * b := by
              noncomm_ring
          _ = star b * b := by rw [hunit, mul_one]
      rw [hmul]; simp

private def unitaryRepOfStarAlgHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : MonoidAlgebra ℂ G →⋆ₐ[ℂ] (H →L[ℂ] H)) : G →* (H ≃ₗᵢ[ℂ] H) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp
    { toFun := fun s ↦ ⟨π (MonoidAlgebra.single s 1), by
        rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, MonoidAlgebra.star_single_group,
          star_one, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
          inv_mul_cancel, mul_inv_cancel, one_mul, ← MonoidAlgebra.one_def, map_one]
        exact ⟨rfl, rfl⟩⟩
      map_one' := Subtype.ext <| by
        change π (MonoidAlgebra.single 1 1) = 1
        rw [← MonoidAlgebra.one_def, map_one]
      map_mul' := fun s t ↦ Subtype.ext <| by
        change π (MonoidAlgebra.single (s * t) 1) =
          π (MonoidAlgebra.single s 1) * π (MonoidAlgebra.single t 1)
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul] }

section FiniteGroup

variable [Finite G]

/-- Explicit group-algebra formula $\chi_H = |H|^{-1} \sum_{h \in H} \delta^h$ for the subgroup
projection associated with $H \le G$. -/
theorem subgroupProj_eq_card_inv_smul_sum (H : Subgroup G) :
    MonoidAlgebra.subgroupProj H =
      (Nat.card H : ℂ)⁻¹ •
        ∑ h ∈ (Set.toFinite (H : Set G)).toFinset, MonoidAlgebra.single h (1 : ℂ) :=
  MonoidAlgebra.subgroupProj_def H

/-- Every subgroup $H \le G$ determines a nonzero $*$-projection $\chi_H \in \mathbb{C}[G]$. -/
theorem isStarProjection_and_ne_zero_subgroupProj (H : Subgroup G) :
    IsStarProjection (MonoidAlgebra.subgroupProj H) ∧ MonoidAlgebra.subgroupProj H ≠ 0 :=
  ⟨MonoidAlgebra.isStarProjection_subgroupProj H,
    (MonoidAlgebra.isGroupLikeProj_subgroupProj H).ne_zero⟩

/-- Every subgroup projection $\chi_H$ is a group-like $*$-projection in $\mathbb{C}[G]$. -/
theorem isGroupLikeProj_subgroupProj (H : Subgroup G) :
    CStarHopfAlgebra.IsGroupLikeProj (MonoidAlgebra.subgroupProj H) :=
  MonoidAlgebra.isGroupLikeProj_subgroupProj H

/-- On the trivial subgroup $\perp$, $\chi_{\{1\}} = \delta^1 = 1_{\mathbb{C}[G]}$. -/
theorem subgroupProj_bot_eq_one :
    MonoidAlgebra.subgroupProj (⊥ : Subgroup G) = 1 ∧
      MonoidAlgebra.subgroupProj (⊥ : Subgroup G) = MonoidAlgebra.single 1 1 :=
  ⟨MonoidAlgebra.subgroupProj_bot, MonoidAlgebra.subgroupProj_bot.trans MonoidAlgebra.one_def⟩

/-- On the full group $\top$, $\chi_G$ equals the Haar projection of $\mathbb{C}[G]$. -/
theorem subgroupProj_top_eq_haarProjection :
    MonoidAlgebra.subgroupProj (⊤ : Subgroup G) =
      CStarHopfAlgebra.haarProjection (MonoidAlgebra ℂ G) :=
  MonoidAlgebra.subgroupProj_top

/-- A function $u : G \to \mathbb{C}$ defines a state on $\mathbb{C}[G]$ if and only if $u$ is of
positive type and $u(1) = 1$. -/
theorem posDefFunctional_mem_stateSpace_iff (u : G → ℂ) :
    MonoidAlgebra.posDefFunctional u ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G) ↔
      Group.IsPositiveType u ∧ u 1 = 1 :=
  MonoidAlgebra.posDefFunctional_mem_stateSpace_iff u

/-- Bijective parameterization of the state space of $\mathbb{C}[G]$ by normalized functions of
positive type on $G$. -/
theorem mem_stateSpace_monoidAlgebra_iff (φ : WeakDual ℂ (MonoidAlgebra ℂ G)) :
    φ ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G) ↔
      ∃ u : G → ℂ, (Group.IsPositiveType u ∧ u 1 = 1) ∧ φ = MonoidAlgebra.posDefFunctional u := by
  refine ⟨fun hφ ↦ ⟨fun s ↦ φ (MonoidAlgebra.single s 1), ?_,
    (MonoidAlgebra.posDefFunctional_basis_eval φ).symm⟩,
    fun ⟨u, hu, hφ⟩ ↦ hφ ▸ (MonoidAlgebra.posDefFunctional_mem_stateSpace_iff u).mpr hu⟩
  rwa [← MonoidAlgebra.posDefFunctional_mem_stateSpace_iff,
    MonoidAlgebra.posDefFunctional_basis_eval]

/-- For a unitary representation $\rho : G \to^* (H \simeq_{\ell_i} H)$ and unit vector
$\xi \in H$, $s \mapsto \langle \xi, \rho(s)\xi \rangle_{\mathbb{C}}$ defines a state on
$\mathbb{C}[G]$. -/
theorem posDefFunctional_matrixCoeff_mem_stateSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    MonoidAlgebra.posDefFunctional (fun s : G ↦ ⟪ξ, ρ s ξ⟫_ℂ) ∈
      TauCeti.stateSpace (MonoidAlgebra ℂ G) := by
  rw [MonoidAlgebra.posDefFunctional_mem_stateSpace_iff]
  refine ⟨isPositiveType_matrixCoeff_right ρ ξ, ?_⟩
  rw [map_one, LinearIsometryEquiv.coe_one, id_eq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hξ]
  norm_num

/-- For a unitary representation $\rho : G \to^* (H \simeq_{\ell_i} H)$ and unit vector
$\xi \in H$, $s \mapsto \langle \rho(s)\xi, \xi \rangle_{\mathbb{C}}$ defines a state on
$\mathbb{C}[G]$. -/
theorem posDefFunctional_matrixCoeff_swap_mem_stateSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    MonoidAlgebra.posDefFunctional (fun s : G ↦ ⟪ρ s ξ, ξ⟫_ℂ) ∈
      TauCeti.stateSpace (MonoidAlgebra ℂ G) := by
  rw [MonoidAlgebra.posDefFunctional_mem_stateSpace_iff]
  refine ⟨isPositiveType_matrixCoeff_left ρ ξ, ?_⟩
  rw [map_one, LinearIsometryEquiv.coe_one, id_eq, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hξ]
  norm_num

/-- Every state $\varphi \in M_p(\widehat{G})$ on $\mathbb{C}[G]$ arises on its GNS Hilbert space
from its bounded GNS $*$-representation $\pi_{\mathrm{GNS}}$, the induced unitary group
representation $s \mapsto \pi_{\mathrm{GNS}}(\delta^s)$, and its cyclic unit vector $\xi$. -/
theorem exists_unitary_gns_of_mem_stateSpace {φ : WeakDual ℂ (MonoidAlgebra ℂ G)}
    (hφ : φ ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π_GNS : MonoidAlgebra ℂ G →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (ξ : H),
      ‖ξ‖ = 1 ∧
      DenseRange (fun a : MonoidAlgebra ℂ G ↦ π_GNS a ξ) ∧
      (∀ (s : G) (x : H), ρ s x = π_GNS (MonoidAlgebra.single s 1) x) ∧
      (∀ s : G, φ (MonoidAlgebra.single s 1) = ⟪ξ, π_GNS (MonoidAlgebra.single s 1) ξ⟫_ℂ) ∧
      φ = MonoidAlgebra.posDefFunctional (fun s : G ↦ ⟪ξ, ρ s ξ⟫_ℂ) := by
  let φ₀ : TauCeti.StarPositiveFunctional (MonoidAlgebra ℂ G) :=
    ⟨(WeakDual.toStrongDual φ : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ),
      fun a ↦ TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg a)⟩
  let hcont := continuous_leftMul_monoidAlgebra φ₀
  let π_GNS : MonoidAlgebra ℂ G →⋆ₐ[ℂ] (φ₀.HilbertGNS →L[ℂ] φ₀.HilbertGNS) :=
    φ₀.boundedRepresentation hcont
  let ρ : G →* (φ₀.HilbertGNS ≃ₗᵢ[ℂ] φ₀.HilbertGNS) := unitaryRepOfStarAlgHom π_GNS
  let ξ : φ₀.HilbertGNS := φ₀.hilbertCyclicVector
  have hρ_apply (s : G) (x : φ₀.HilbertGNS) : ρ s x = π_GNS (MonoidAlgebra.single s 1) x := rfl
  have hcoeff (s : G) :
      φ (MonoidAlgebra.single s 1) = ⟪ξ, π_GNS (MonoidAlgebra.single s 1) ξ⟫_ℂ := by
    dsimp only [ξ, π_GNS]
    rw [φ₀.boundedRepresentation_hilbertCyclicVector,
      φ₀.inner_hilbertCyclicVector_hilbertClassMap]
    rfl
  refine ⟨φ₀.HilbertGNS, inferInstance, inferInstance, inferInstance, π_GNS, ρ, ξ,
    φ₀.norm_hilbertCyclicVector (TauCeti.map_one_of_mem_stateSpace hφ),
    φ₀.denseRange_boundedRepresentation_hilbertCyclicVector hcont, hρ_apply, hcoeff, ?_⟩
  conv_lhs => rw [← MonoidAlgebra.posDefFunctional_basis_eval φ]
  exact congrArg MonoidAlgebra.posDefFunctional (funext fun s ↦ by rw [hcoeff s, hρ_apply])

/-- Convolution powers on $\mathbb{C}[G]$ equal pointwise powers:
$\omega_u^{\star k} = \omega_{u^k}$. -/
theorem posDefFunctional_convPow (u : G → ℂ) (k : ℕ) :
    (MonoidAlgebra.posDefFunctional u).convPow k = MonoidAlgebra.posDefFunctional (u ^ k) :=
  MonoidAlgebra.posDefFunctional_convPow u k

/-- The Haar state on $\mathbb{C}[G]$ extracts the identity coefficient $a_1$. -/
theorem haarState_monoidAlgebra_apply_eq_coeff_one (a : MonoidAlgebra ℂ G) :
    CStarHopfAlgebra.haarState (MonoidAlgebra ℂ G) a = a.coeff 1 :=
  CStarHopfAlgebra.haarState_monoidAlgebra_apply a

/-- The Haar state on $\mathbb{C}[G]$ corresponds to `Group.diracIndicator G` under
`MonoidAlgebra.posDefFunctional`. -/
theorem haarState_monoidAlgebra_eq_posDefFunctional_dirac :
    CStarHopfAlgebra.haarState (MonoidAlgebra ℂ G) =
      MonoidAlgebra.posDefFunctional (Group.diracIndicator G) := by
  apply (MonoidAlgebra.posDefFunctionalEquiv G).symm.injective; ext s; classical
  simp [MonoidAlgebra.posDefFunctionalEquiv_symm_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Group.diracIndicator_apply]

/-- Under `[DecidableEq G]`, the Haar state on $\mathbb{C}[G]$ equals
`MonoidAlgebra.posDefFunctional (Pi.single 1 1)`. -/
theorem haarState_monoidAlgebra_eq_posDefFunctional_single [DecidableEq G] :
    CStarHopfAlgebra.haarState (MonoidAlgebra ℂ G) =
      MonoidAlgebra.posDefFunctional (Pi.single 1 1) := by
  rw [haarState_monoidAlgebra_eq_posDefFunctional_dirac]
  exact congrArg MonoidAlgebra.posDefFunctional
    (funext fun s ↦ by rw [Group.diracIndicator_apply, Pi.single_apply])

/-- Ergodicity criterion on $\mathbb{C}[G]$: for a state $\omega_u \in M_p(\widehat{G})$, the walk
driven by $\omega_u$ is ergodic if and only if $|u(s)| = 1$ implies $s = 1$. -/
theorem isErgodicWalk_posDefFunctional_iff {u : G → ℂ}
    (hu : MonoidAlgebra.posDefFunctional u ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G)) :
    IsErgodicWalk (MonoidAlgebra.posDefFunctional u) ↔ ∀ s : G, ‖u s‖ = 1 → s = 1 := by
  obtain ⟨hu_pos, hu1⟩ := (MonoidAlgebra.posDefFunctional_mem_stateSpace_iff u).mp hu
  rw [isErgodicWalk_iff_tendsto_convPow, tendsto_weakDual_iff]
  refine ⟨fun hlim s hnorm ↦ ?_, fun hmod a ↦ ?_⟩
  · classical
    by_contra hs1
    have hs := hlim (MonoidAlgebra.single s 1)
    have hlhs (k : ℕ) :
        ((MonoidAlgebra.posDefFunctional u).convPow k) (MonoidAlgebra.single s 1) =
          (u s) ^ k := by
      rw [MonoidAlgebra.posDefFunctional_convPow, MonoidAlgebra.posDefFunctional_single,
        one_mul, Pi.pow_apply]
    have hrhs :
        CStarHopfAlgebra.haarState (MonoidAlgebra ℂ G) (MonoidAlgebra.single s 1) = 0 := by
      rw [CStarHopfAlgebra.haarState_monoidAlgebra_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (Ne.symm hs1)]
    simp_rw [hlhs, hrhs] at hs
    have hnorm0 : Tendsto (fun k : ℕ ↦ ‖(u s) ^ k‖) atTop (𝓝 ‖(0 : ℂ)‖) := hs.norm
    have hconst : (fun k : ℕ ↦ ‖(u s) ^ k‖) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ by rw [norm_pow, hnorm, one_pow]
    rw [hconst, norm_zero] at hnorm0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm0)
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using hx.add hy
    | single s c =>
        classical
        have hlhs (k : ℕ) :
            ((MonoidAlgebra.posDefFunctional u).convPow k) (MonoidAlgebra.single s c) =
              c * (u s) ^ k := by
          rw [MonoidAlgebra.posDefFunctional_convPow, MonoidAlgebra.posDefFunctional_single,
            Pi.pow_apply]
        simp_rw [hlhs, CStarHopfAlgebra.haarState_monoidAlgebra_apply, MonoidAlgebra.coeff_single]
        by_cases hs1 : s = 1
        · subst hs1; simp [hu1]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hs1)]
          have hlt : ‖u s‖ < 1 := lt_of_le_of_ne (hu_pos.norm_le_one hu1 s) (mt (hmod s) hs1)
          simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_mul c

end FiniteGroup

section FintypeGroup

variable [Fintype G]

/-- Basis pairing expansion $\omega_u(\mu) = \sum_{t \in G} u(t) \mu_t$ on $\mathbb{C}[G]$. -/
theorem posDefFunctional_eq_sum_coeff (u : G → ℂ) (a : MonoidAlgebra ℂ G) :
    MonoidAlgebra.posDefFunctional u a = ∑ t : G, u t * a.coeff t := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single s c =>
      classical
      rw [MonoidAlgebra.posDefFunctional_single, Finset.sum_eq_single s]
      · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_comm]
      · intro t _ hts; rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hts, mul_zero]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))

/-- Riesz density formula $\varphi_u = \sum_{t \in G} u(t^{-1}) \delta^t$ on $\mathbb{C}[G]$. -/
theorem rieszDensity_posDefFunctional_eq_sum (u : G → ℂ) :
    (MonoidAlgebra.posDefFunctional u).rieszDensity = ∑ t : G, MonoidAlgebra.single t (u t⁻¹) :=
  MonoidAlgebra.rieszDensity_posDefFunctional u

end FintypeGroup
end GroupAlgebras

/-! ### Section 2.2: Spectral Analysis of Stochastic Operators -/

section SpectralAnalysis

variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private lemma haarState_stochasticOperator {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (x : A) :
    CStarHopfAlgebra.haarState A (stochasticOperator ν x) = CStarHopfAlgebra.haarState A x := by
  rw [stochasticOperator_eq_markovSlice]
  exact CStarHopfAlgebra.haarState_markovSlice hν x

omit [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] in
private lemma range_algebraLinearMap_eq_span_one :
    LinearMap.range (Algebra.linearMap ℂ A) = Submodule.span ℂ {(1 : A)} := by
  ext x
  simp only [LinearMap.mem_range, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    Submodule.mem_span_singleton]

/-- Symmetry $\nu \circ S = \nu$ holds if and only if $T_\nu$ is self-adjoint with respect to the
Haar inner product $\langle a, b \rangle_{L^2(\pi)} = \pi(a^* b)$. -/
theorem antipodePullback_eq_self_iff_haarState_adjoint {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    ν.antipodePullback = ν ↔
      ∀ a b : A, CStarHopfAlgebra.haarState A (star (stochasticOperator ν a) * b) =
        CStarHopfAlgebra.haarState A (star a * stochasticOperator ν b) := by
  refine ⟨fun hsym a b ↦ ?_, fun hadj ↦ DFunLike.ext _ _ fun b ↦ ?_⟩
  · rw [stochasticOperator_eq_markovSlice,
      CStarHopfAlgebra.haarState_star_markovSlice_mul_of_mem_stateSpace hν, hsym]
  · have hadj' (x y : A) :
        CStarHopfAlgebra.haarState A (star (CStarHopfAlgebra.markovSlice ν x) * y) =
          CStarHopfAlgebra.haarState A (star x * CStarHopfAlgebra.markovSlice ν y) := by
      simpa only [stochasticOperator_eq_markovSlice] using hadj x y
    let d : A := CStarHopfAlgebra.markovSlice ν.antipodePullback b -
      CStarHopfAlgebra.markovSlice ν b
    have hd0 : CStarHopfAlgebra.haarState A (star d * d) = 0 := by
      dsimp only [d]
      rw [mul_sub, map_sub,
        ← CStarHopfAlgebra.haarState_star_markovSlice_mul_of_mem_stateSpace hν d b,
        hadj' d b, sub_self]
    have hslice_eq :
        CStarHopfAlgebra.markovSlice ν.antipodePullback b = CStarHopfAlgebra.markovSlice ν b :=
      sub_eq_zero.mp (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState d hd0)
    rw [← CStarHopfAlgebra.counit_markovSlice ν.antipodePullback b, hslice_eq,
      CStarHopfAlgebra.counit_markovSlice]

/-- Hilbert-space form of symmetry: $\nu \circ S = \nu$ holds if and only if $T_\nu$ induces a
symmetric linear operator on $L^2(A, \pi)$. -/
theorem antipodePullback_eq_self_iff_isSymmetric_faithfulStateL2 {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    let e := CStarAlgebra.toFaithfulStateL2 (CStarHopfAlgebra.haarState A)
      CStarHopfAlgebra.haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
    ν.antipodePullback = ν ↔
      ((e.toLinearMap.comp (stochasticOperator ν)).comp e.symm.toLinearMap).IsSymmetric := by
  intro e
  rw [antipodePullback_eq_self_iff_haarState_adjoint hν]
  have hsymm : ∀ w, e.symm w = CStarAlgebra.ofFaithfulStateL2 (CStarHopfAlgebra.haarState A)
      CStarHopfAlgebra.haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState) w :=
    fun w ↦ e.symm_apply_eq.mpr (CStarAlgebra.toFaithfulStateL2_ofFaithfulStateL2 _ _ _ w).symm
  refine ⟨fun h u v ↦ ?_, fun h a b ↦ ?_⟩
  · dsimp only [e]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2]
    rw [← hsymm u, ← hsymm v]; exact h (e.symm u) (e.symm v)
  · have huv := h (e a) (e b)
    dsimp only [e] at huv
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2,
      LinearEquiv.symm_apply_apply] using huv

/-- Equivalence between random-walk ergodicity $\nu^{\star k} \to \pi$ and pointwise convergence
$T_\nu^k(f) \to \pi(f) 1_A$ of iterates of the stochastic operator. -/
theorem isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow (ν : WeakDual ℂ A) :
    IsErgodicWalk ν ↔
      ∀ f : A, Tendsto (fun k : ℕ ↦ ((stochasticOperator ν) ^ k) f) atTop
        (𝓝 (CStarHopfAlgebra.haarState A f • (1 : A))) := by
  rw [isErgodicWalk_iff_tendsto_convPow]
  refine ⟨fun hconv f ↦ ?_, fun hop ↦ ?_⟩
  · let r := ℛ ℂ f
    have hsum : Tendsto (fun k : ℕ ↦ ∑ i ∈ r.index, ν.convPow k (r.left i) • r.right i)
        atTop (𝓝 (∑ i ∈ r.index, CStarHopfAlgebra.haarState A (r.left i) • r.right i)) :=
      tendsto_finset_sum_atTop r.index fun i _ ↦
        (((WeakDual.eval_continuous (r.left i)).tendsto _).comp hconv).smul_const (r.right i)
    rw [← CStarHopfAlgebra.markovSlice_apply_repr (CStarHopfAlgebra.haarState A) r,
      CStarHopfAlgebra.markovSlice_haarState] at hsum
    exact hsum.congr fun k ↦ by
      rw [← CStarHopfAlgebra.markovSlice_apply_repr (ν.convPow k) r,
        ← stochasticOperator_eq_markovSlice, ← stochasticOperator_pow_eq_convPow]
  · rw [tendsto_weakDual_iff]; intro f
    let εCLM : A →L[ℂ] ℂ := (Coalgebra.counit (R := ℂ)).toContinuousLinearMap
    have htend := (εCLM.continuous.tendsto _).comp (hop f)
    rw [show εCLM (CStarHopfAlgebra.haarState A f • (1 : A)) =
      CStarHopfAlgebra.haarState A f by simp [εCLM]] at htend
    refine htend.congr fun k ↦ ?_
    change Coalgebra.counit (R := ℂ) (((stochasticOperator ν) ^ k) f) = ν.convPow k f
    rw [stochasticOperator_pow_eq_convPow, stochasticOperator_eq_markovSlice,
      CStarHopfAlgebra.counit_markovSlice]

/-- Spectral characterization of ergodicity: $\nu^{\star k} \to \pi$ if and only if
$\sigma(T_\nu) \cap \mathbb{T} = \{1\}$ and $\ker(T_\nu - \mathrm{id}_A) = \mathbb{C} 1_A$. -/
theorem isErgodicWalk_iff_peripheral_spectrum_eq_one {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    IsErgodicWalk ν ↔
      spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 = {1} ∧
        LinearMap.ker (stochasticOperator ν - LinearMap.id) =
          LinearMap.range (Algebra.linearMap ℂ A) := by
  rw [isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow,
    (isSchwarzMap_stochasticOperator hν).forall_tendsto_pow_iff_peripheral_spectrum_eq_one
      CStarHopfAlgebra.haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
      (haarState_stochasticOperator hν),
    range_algebraLinearMap_eq_span_one]

/-- For every state $\nu \in M_p(G)$, $1 \in \sigma(T_\nu)$ and
$\sigma(T_\nu) \subseteq \overline{\mathbb{D}}$. -/
theorem one_mem_spectrum_and_spectrum_subset_closedBall {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    (1 : ℂ) ∈ spectrum ℂ (stochasticOperator ν) ∧
      spectrum ℂ (stochasticOperator ν) ⊆ Metric.closedBall (0 : ℂ) 1 := by
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · have heig : Module.End.HasEigenvector (stochasticOperator ν) (1 : ℂ) (1 : A) := by
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, one_smul]
      exact ⟨(stochasticOperator_unital_and_positive hν).1, one_ne_zero⟩
    exact (Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (isSchwarzMap_stochasticOperator hν).norm_le_one_of_mem_spectrum
      CStarHopfAlgebra.haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
      (haarState_stochasticOperator hν) hμ

/-- Semisimplicity of the eigenvalue $1 \in \sigma(T_\nu)$: its generalized eigenspace equals
$\ker(T_\nu - \mathrm{id}_A)$, so algebraic and geometric multiplicity at $1$ coincide. -/
theorem maxGenEigenspace_stochasticOperator_one {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    Module.End.maxGenEigenspace (stochasticOperator ν) 1 =
      LinearMap.ker (stochasticOperator ν - LinearMap.id) := by
  let L : Module.End ℂ A := stochasticOperator ν - LinearMap.id
  have hsq : LinearMap.ker (L ^ 2) = LinearMap.ker L := by
    simpa only [L, one_smul] using
      (isSchwarzMap_stochasticOperator hν).ker_sub_smul_sq_eq
        CStarHopfAlgebra.haarState_mem_stateSpace
        (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
        (haarState_stochasticOperator hν) (norm_one : ‖(1 : ℂ)‖ = 1)
  have hpow : ∀ k : ℕ, LinearMap.ker (L ^ k) ≤ LinearMap.ker L := by
    intro k; induction k with
    | zero =>
        intro x hx
        rw [pow_zero, Module.End.one_eq_id, LinearMap.mem_ker, LinearMap.id_apply] at hx
        rw [hx]; exact Submodule.zero_mem _
    | succ k ih =>
        rcases k.eq_zero_or_pos with rfl | _
        · simp
        · intro x hx
          rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp] at hx
          have hx1 : L x ∈ LinearMap.ker L := ih (LinearMap.mem_ker.mpr hx)
          have hx2 : x ∈ LinearMap.ker (L ^ 2) := by
            rw [LinearMap.mem_ker, sq, mul_apply_eq_comp]; exact LinearMap.mem_ker.mp hx1
          rwa [hsq] at hx2
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
    rw [one_smul, Module.End.one_eq_id] at hk; exact hpow k (LinearMap.mem_ker.mpr hk)
  · rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa only [L, pow_one, one_smul, Module.End.one_eq_id] using
      LinearMap.mem_ker.mp hx⟩

/-- Dimension-$1$ characterization of $\ker(T_\nu - \mathrm{id}_A) = \mathbb{C} 1_A$. -/
theorem finrank_ker_stochasticOperator_sub_id_eq_one_iff {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    Module.finrank ℂ (LinearMap.ker (stochasticOperator ν - LinearMap.id)) = 1 ↔
      LinearMap.ker (stochasticOperator ν - LinearMap.id) =
        LinearMap.range (Algebra.linearMap ℂ A) := by
  rw [range_algebraLinearMap_eq_span_one]
  have hle :
      Submodule.span ℂ {(1 : A)} ≤ LinearMap.ker (stochasticOperator ν - LinearMap.id) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, (stochasticOperator_unital_and_positive hν).1, sub_self]
  have hrank1 : Module.finrank ℂ (Submodule.span ℂ {(1 : A)}) = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : A) ≠ 0)
  exact ⟨fun hfin ↦ (Submodule.eq_of_le_of_finrank_eq hle (hrank1.trans hfin.symm)).symm,
    fun heq ↦ heq ▸ hrank1⟩

/-- Equivalence of algebraic multiplicity $1$ at $1 \in \sigma(T_\nu)$ and
$\ker(T_\nu - \mathrm{id}_A) = \mathbb{C} 1_A$. -/
theorem finrank_maxGenEigenspace_stochasticOperator_one_eq_one_iff {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (stochasticOperator ν) 1) = 1 ↔
      LinearMap.ker (stochasticOperator ν - LinearMap.id) =
        LinearMap.range (Algebra.linearMap ℂ A) := by
  rw [maxGenEigenspace_stochasticOperator_one hν,
    finrank_ker_stochasticOperator_sub_id_eq_one_iff hν]

/-- Bundled equivalence of random-walk ergodicity, operator convergence, and multiplicity-free
peripheral spectrum $\sigma(T_\nu) \cap \mathbb{T} = \{1\}$. -/
theorem isErgodicWalk_spectral_tfae {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    List.TFAE
      [IsErgodicWalk ν,
       ∀ f : A, Tendsto (fun k : ℕ ↦ ((stochasticOperator ν) ^ k) f) atTop
         (𝓝 (CStarHopfAlgebra.haarState A f • (1 : A))),
       ∀ f : A, Tendsto (fun k : ℕ ↦ ((stochasticOperator ν) ^ (k + 1)) f) atTop
         (𝓝 (CStarHopfAlgebra.haarState A f • (1 : A))),
       spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 = {1} ∧
         LinearMap.ker (stochasticOperator ν - LinearMap.id) =
           LinearMap.range (Algebra.linearMap ℂ A),
       spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 = {1} ∧
         Module.finrank ℂ (Module.End.maxGenEigenspace (stochasticOperator ν) 1) = 1] := by
  tfae_have 1 ↔ 2 := isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow ν
  tfae_have 2 ↔ 3 := forall_congr' fun _ ↦ (tendsto_add_atTop_iff_nat 1).symm
  tfae_have 1 ↔ 4 := isErgodicWalk_iff_peripheral_spectrum_eq_one hν
  tfae_have 4 ↔ 5 := and_congr_right'
    (finrank_maxGenEigenspace_stochasticOperator_one_eq_one_iff hν).symm
  tfae_finish

private lemma isHereditarilyIrreducible_of_ker_eq {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) :
    (stochasticOperator ν).IsHereditarilyIrreducible := by
  have hiff :=
    LinearMap.IsSchwarzMap.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap
      (isSchwarzMap_stochasticOperator hν)
      CStarHopfAlgebra.isFaithful_haarState (haarState_stochasticOperator hν)
  exact hiff.mpr hker

private lemma exp_two_pi_I_zmod_add {d : ℕ} [NeZero d] (j₁ j₂ : ZMod d) :
    Complex.exp (2 * Real.pi * Complex.I * ((j₁ + j₂).val : ℂ) / d) =
      Complex.exp (2 * Real.pi * Complex.I * (j₁.val : ℂ) / d) *
        Complex.exp (2 * Real.pi * Complex.I * (j₂.val : ℂ) / d) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let q : ℕ := (j₁.val + j₂.val) / d
  have hnat : (j₁.val : ℂ) + (j₂.val : ℂ) = (d : ℂ) * (q : ℂ) + ((j₁ + j₂).val : ℂ) := by
    rw [ZMod.val_add j₁ j₂]; exact_mod_cast (Nat.div_add_mod (j₁.val + j₂.val) d).symm
  have hexp : 2 * Real.pi * Complex.I * (j₁.val : ℂ) / d +
      2 * Real.pi * Complex.I * (j₂.val : ℂ) / d =
      (q : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((j₁ + j₂).val : ℂ) / d := by
    calc 2 * Real.pi * Complex.I * (j₁.val : ℂ) / d + 2 * Real.pi * Complex.I * (j₂.val : ℂ) / d
        = 2 * Real.pi * Complex.I * ((j₁.val : ℂ) + (j₂.val : ℂ)) / d := by ring
      _ = 2 * Real.pi * Complex.I * ((d : ℂ) * (q : ℂ) + ((j₁ + j₂).val : ℂ)) / d := by
          rw [hnat]
      _ = (d : ℂ) * ((q : ℂ) * (2 * Real.pi * Complex.I)) / d +
          2 * Real.pi * Complex.I * ((j₁ + j₂).val : ℂ) / d := by ring
      _ = (q : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * ((j₁ + j₂).val : ℂ) / d := by
          rw [mul_div_cancel_left₀ _ hd_ne]
  rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, one_mul]

/-- When $1 \in \sigma(T_\nu)$ is multiplicity-free, the peripheral spectrum
$\sigma(T_\nu) \cap \mathbb{T}$ forms a multiplicative submonoid of $\mathbb{C}$. -/
def peripheralSpectrumSubmonoid {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) : Submonoid ℂ where
  carrier := spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1
  one_mem' := ⟨(one_mem_spectrum_and_spectrum_subset_closedBall hν).1, by simp⟩
  mul_mem' {w₁ w₂} hw₁ hw₂ := by
    obtain ⟨hd_pos, _, hspec⟩ :=
      (isSchwarzMap_stochasticOperator hν).peripheralSpectrum_eq_range_exp
        CStarHopfAlgebra.haarState_mem_stateSpace CStarHopfAlgebra.isFaithful_haarState
        (haarState_stochasticOperator hν) (isHereditarilyIrreducible_of_ker_eq hν hker)
    have : NeZero (CStarAlgebra.peripheralPeriod (stochasticOperator ν)) := ⟨by omega⟩
    rw [hspec, Set.mem_range] at hw₁ hw₂ ⊢
    obtain ⟨j₁, rfl⟩ := hw₁; obtain ⟨j₂, rfl⟩ := hw₂
    exact ⟨j₁ + j₂, exp_two_pi_I_zmod_add j₁ j₂⟩

theorem peripheralSpectrumSubmonoid_def {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) :
    (peripheralSpectrumSubmonoid hν hker : Set ℂ) =
      spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 := by
  rfl

@[simp, grind =]
theorem coe_peripheralSpectrumSubmonoid {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) :
    (peripheralSpectrumSubmonoid hν hker : Set ℂ) =
      spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 := by
  rfl

@[simp, grind =]
theorem mem_peripheralSpectrumSubmonoid {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) {z : ℂ} :
    z ∈ peripheralSpectrumSubmonoid hν hker ↔
      z ∈ spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 := by
  rfl

/-- Canonical multiplicative isomorphism $C_d \simeq^* (\sigma(T_\nu) \cap \mathbb{T})$ from
`Multiplicative (ZMod d)` onto the peripheral spectrum of $T_\nu$ when $1 \in \sigma(T_\nu)$ is
multiplicity-free, with $d = |\sigma(T_\nu) \cap \mathbb{T}|$. -/
def peripheralSpectrumMulEquiv {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) :
    Multiplicative (ZMod (CStarAlgebra.peripheralPeriod (stochasticOperator ν))) ≃*
      peripheralSpectrumSubmonoid hν hker := by
  let d := CStarAlgebra.peripheralPeriod (stochasticOperator ν)
  obtain ⟨hd_pos, _, hspec⟩ :=
    (isSchwarzMap_stochasticOperator hν).peripheralSpectrum_eq_range_exp
      CStarHopfAlgebra.haarState_mem_stateSpace CStarHopfAlgebra.isFaithful_haarState
      (haarState_stochasticOperator hν) (isHereditarilyIrreducible_of_ker_eq hν hker)
  have : NeZero d := ⟨by omega⟩
  let f : Multiplicative (ZMod d) → peripheralSpectrumSubmonoid hν hker := fun g ↦
    ⟨Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd g).val : ℂ) / d), by
      rw [mem_peripheralSpectrumSubmonoid, hspec]; exact ⟨Multiplicative.toAdd g, rfl⟩⟩
  have hf_surj : Function.Surjective f := fun ⟨z, hz⟩ ↦ by
    rw [mem_peripheralSpectrumSubmonoid, hspec] at hz
    obtain ⟨j, rfl⟩ := hz; exact ⟨Multiplicative.ofAdd j, rfl⟩
  have hfin_cod : Finite (peripheralSpectrumSubmonoid hν hker) :=
    ((isSchwarzMap_stochasticOperator hν).finite_peripheralSpectrum.1).to_subtype
  have hcard :
      Nat.card (Multiplicative (ZMod d)) = Nat.card (peripheralSpectrumSubmonoid hν hker) :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod d)
  have hf_bij : Function.Bijective f := by
    have : Fintype (Multiplicative (ZMod d)) := Fintype.ofFinite _
    have : Fintype (peripheralSpectrumSubmonoid hν hker) := Fintype.ofFinite _
    exact Fintype.bijective_iff_surjective_and_card _ |>.mpr
      ⟨hf_surj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩
  exact
    { Equiv.ofBijective f hf_bij with
      map_mul' := fun g₁ g₂ ↦ Subtype.ext
        (exp_two_pi_I_zmod_add (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂)) }

theorem peripheralSpectrumMulEquiv_def {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) :
    (fun g ↦ (peripheralSpectrumMulEquiv hν hker g : ℂ)) = fun g ↦
      Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd g).val : ℂ) /
        (CStarAlgebra.peripheralPeriod (stochasticOperator ν) : ℂ)) := by
  rfl

@[simp, grind =]
theorem peripheralSpectrumMulEquiv_apply {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A))
    (j : ZMod (CStarAlgebra.peripheralPeriod (stochasticOperator ν))) :
    (peripheralSpectrumMulEquiv hν hker (Multiplicative.ofAdd j) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) /
        (CStarAlgebra.peripheralPeriod (stochasticOperator ν) : ℂ)) := by
  rfl

/-- Cyclic peripheral spectrum under $\ker(T_\nu - \mathrm{id}_A) = \mathbb{C} 1_A$: for
$d = |\sigma(T_\nu) \cap \mathbb{T}|$, we have $1 \le d$, $\sigma(T_\nu) \cap \mathbb{T}$ equals
the $d$-th roots of unity, and $C_d \simeq^* (\sigma(T_\nu) \cap \mathbb{T})$. -/
theorem peripheralSpectrum_cyclic_of_ker_eq {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) :
    let d := CStarAlgebra.peripheralPeriod (stochasticOperator ν)
    1 ≤ d ∧
      spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 =
        Set.range (fun j : ZMod d ↦
          Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ))) ∧
      Nonempty (Multiplicative (ZMod d) ≃* peripheralSpectrumSubmonoid hν hker) := by
  obtain ⟨hd_pos, _, hspec⟩ :=
    (isSchwarzMap_stochasticOperator hν).peripheralSpectrum_eq_range_exp
      CStarHopfAlgebra.haarState_mem_stateSpace CStarHopfAlgebra.isFaithful_haarState
      (haarState_stochasticOperator hν) (isHereditarilyIrreducible_of_ker_eq hν hker)
  exact ⟨hd_pos, hspec, ⟨peripheralSpectrumMulEquiv hν hker⟩⟩

/-- Spectral localization and cyclic peripheral group theorem for the stochastic operator $T_\nu$:
$\sigma(T_\nu) \subseteq \overline{\mathbb{D}}$ with $1 \in \sigma(T_\nu)$, and whenever
$1 \in \sigma(T_\nu)$ is multiplicity-free the peripheral spectrum $\sigma(T_\nu) \cap \mathbb{T}$
equals the $d$-th roots of unity ($d \ge 1$) and is multiplicatively isomorphic to $C_d$. -/
theorem stochasticOperator_spectrum_and_cyclic_peripheral {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    (1 : ℂ) ∈ spectrum ℂ (stochasticOperator ν) ∧
      spectrum ℂ (stochasticOperator ν) ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      ∀ hmult : Module.finrank ℂ (Module.End.maxGenEigenspace (stochasticOperator ν) 1) = 1,
        let d := CStarAlgebra.peripheralPeriod (stochasticOperator ν)
        let hker := (finrank_maxGenEigenspace_stochasticOperator_one_eq_one_iff hν).mp hmult
        1 ≤ d ∧
          spectrum ℂ (stochasticOperator ν) ∩ Metric.sphere (0 : ℂ) 1 =
            Set.range (fun j : ZMod d ↦
              Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ))) ∧
          Nonempty (Multiplicative (ZMod d) ≃* peripheralSpectrumSubmonoid hν hker) := by
  obtain ⟨h1, hball⟩ := one_mem_spectrum_and_spectrum_subset_closedBall hν
  exact ⟨h1, hball, fun hmult ↦ peripheralSpectrum_cyclic_of_ker_eq hν
    ((finrank_maxGenEigenspace_stochasticOperator_one_eq_one_iff hν).mp hmult)⟩

/-- The modulus $|\lambda_*|$ of the second largest eigenvalue in magnitude of the stochastic
operator $T_\nu$, defined as $\sup \{\|\mu\| : \mu \in \sigma(T_\nu) \setminus \{1\}\}$
(taking the value $0$ when $\sigma(T_\nu) \setminus \{1\} = \emptyset$). -/
def secondEigenvalueNorm (ν : WeakDual ℂ A) : ℝ :=
  sSup (norm '' (spectrum ℂ (stochasticOperator ν) \ {1}))

omit [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] in
theorem secondEigenvalueNorm_def (ν : WeakDual ℂ A) :
    secondEigenvalueNorm ν = sSup (norm '' (spectrum ℂ (stochasticOperator ν) \ {1})) := by
  rfl

omit [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] in
@[simp]
theorem secondEigenvalueNorm_nonneg (ν : WeakDual ℂ A) : 0 ≤ secondEigenvalueNorm ν := by
  rw [secondEigenvalueNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨μ, _, rfl⟩; exact norm_nonneg μ)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma bddAbove_image_norm_spectrum_diff_one (ν : WeakDual ℂ A) :
    BddAbove (norm '' (spectrum ℂ (stochasticOperator ν) \ {1})) :=
  ((Module.End.finite_spectrum (stochasticOperator ν)).sdiff.image norm).bddAbove

omit [PartialOrder A] [StarOrderedRing A] in
private lemma norm_le_secondEigenvalueNorm {ν : WeakDual ℂ A} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (stochasticOperator ν) \ {1}) :
    ‖μ‖ ≤ secondEigenvalueNorm ν := by
  rw [secondEigenvalueNorm_def]
  exact le_csSup (bddAbove_image_norm_spectrum_diff_one ν) ⟨μ, hμ, rfl⟩

private lemma norm_lt_one_of_mem_spectrum_diff_one_of_isErgodicWalk {ν : WeakDual ℂ A}
    (herg : IsErgodicWalk ν) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (stochasticOperator ν) \ {1}) :
    ‖μ‖ < 1 := by
  have hμ_spec : μ ∈ spectrum ℂ (stochasticOperator ν) := hμ.1
  have hμ_ne : μ ≠ 1 := by simpa using hμ.2
  obtain ⟨f, hf⟩ :=
    (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ_spec).exists_hasEigenvector
  have hf0 : f ≠ 0 := (Module.End.hasEigenvector_iff.mp hf).2
  have hpow (k : ℕ) : ((stochasticOperator ν) ^ k) f = (μ ^ k) • f := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hf.apply_eq_smul, smul_smul, ← pow_succ]
  have hlim :
      Tendsto (fun k : ℕ ↦ (μ ^ k) • f) atTop
        (𝓝 (CStarHopfAlgebra.haarState A f • (1 : A))) := by
    have hlim0 := (isErgodicWalk_iff_forall_tendsto_stochasticOperator_pow ν).mp herg f
    simpa only [hpow] using hlim0
  by_contra! hge
  have hnorm_ge (k : ℕ) : ‖f‖ ≤ ‖(μ ^ k) • f‖ := by
    rw [norm_smul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg f) (one_le_pow₀ hge)
  have hlim_ne : CStarHopfAlgebra.haarState A f • (1 : A) ≠ 0 := by
    intro h0
    have hlim_norm : Tendsto (fun k : ℕ ↦ ‖(μ ^ k) • f‖) atTop (𝓝 ‖(0 : A)‖) := by
      rw [← h0]; exact hlim.norm
    have hnorm0 : ‖f‖ ≤ ‖(0 : A)‖ :=
      ge_of_tendsto hlim_norm (Eventually.of_forall hnorm_ge)
    rw [norm_zero] at hnorm0
    exact hf0 (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg f)))
  have hlim_shift :
      Tendsto (fun k : ℕ ↦ μ • ((μ ^ k) • f)) atTop
        (𝓝 (CStarHopfAlgebra.haarState A f • (1 : A))) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr hlim).congr fun k ↦ ?_
    rw [pow_succ', smul_smul]
  have hlim_smul :
      Tendsto (fun k : ℕ ↦ μ • ((μ ^ k) • f)) atTop
        (𝓝 (μ • (CStarHopfAlgebra.haarState A f • (1 : A)))) :=
    hlim.const_smul μ
  have heq : μ • (CStarHopfAlgebra.haarState A f • (1 : A)) =
      CStarHopfAlgebra.haarState A f • (1 : A) :=
    tendsto_nhds_unique hlim_smul hlim_shift
  have hsub : (μ - 1) • (CStarHopfAlgebra.haarState A f • (1 : A)) = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  exact hμ_ne (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hlim_ne))

/-- For every ergodic random walk, the second largest eigenvalue modulus $|\lambda_*|$ satisfies
$|\lambda_*| < 1$. -/
theorem secondEigenvalueNorm_lt_one_of_isErgodicWalk {ν : WeakDual ℂ A}
    (herg : IsErgodicWalk ν) : secondEigenvalueNorm ν < 1 := by
  rw [secondEigenvalueNorm_def]
  set S : Set ℝ := norm '' (spectrum ℂ (stochasticOperator ν) \ {1})
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; exact zero_lt_one
  · have hfin : S.Finite :=
      (Module.End.finite_spectrum (stochasticOperator ν)).sdiff.image norm
    obtain ⟨μ, hμ, hsup⟩ := hfin.isCompact.sSup_mem hS
    rw [← hsup]
    exact norm_lt_one_of_mem_spectrum_diff_one_of_isErgodicWalk herg hμ

omit [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] in
private lemma stochasticOperator_sub_id_range_invariant (ν : WeakDual ℂ A) :
    ∀ x ∈ LinearMap.range (stochasticOperator ν - LinearMap.id),
      stochasticOperator ν x ∈ LinearMap.range (stochasticOperator ν - LinearMap.id) := by
  rintro x ⟨y, rfl⟩
  refine ⟨stochasticOperator ν y, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]

private lemma sub_haarState_smul_one_mem_range_of_ker_eq {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A)
    (hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A)) (f : A) :
    f - CStarHopfAlgebra.haarState A f • (1 : A) ∈
      LinearMap.range (stochasticOperator ν - LinearMap.id) := by
  have hsup : LinearMap.ker (stochasticOperator ν - LinearMap.id) ⊔
      LinearMap.range (stochasticOperator ν - LinearMap.id) = ⊤ := by
    simpa only [one_smul] using
      (isSchwarzMap_stochasticOperator hν).ker_sup_range_sub_smul_eq_top
        CStarHopfAlgebra.haarState_mem_stateSpace
        (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
        (haarState_stochasticOperator hν) norm_one
  have hf_mem : f ∈ LinearMap.ker (stochasticOperator ν - LinearMap.id) ⊔
      LinearMap.range (stochasticOperator ν - LinearMap.id) := by
    rw [hsup]; trivial
  rcases Submodule.mem_sup.mp hf_mem with ⟨k, hk, y, hy, rfl⟩
  rw [hker, range_algebraLinearMap_eq_span_one, Submodule.mem_span_singleton] at hk
  obtain ⟨c, rfl⟩ := hk
  rw [LinearMap.mem_range] at hy
  obtain ⟨z, rfl⟩ := hy
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  have hz_haar : CStarHopfAlgebra.haarState A (stochasticOperator ν z - z) = 0 := by
    rw [map_sub, haarState_stochasticOperator hν, sub_self]
  have hc_eq : CStarHopfAlgebra.haarState A (c • (1 : A) + (stochasticOperator ν z - z)) = c := by
    rw [map_add, map_smul, hz_haar, add_zero, smul_eq_mul,
      TauCeti.map_one_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace, mul_one]
  rw [hc_eq, add_sub_cancel_left]
  exact ⟨z, rfl⟩

private lemma spectrum_restrict_range_subset {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) :
    let R := LinearMap.range (stochasticOperator ν - LinearMap.id)
    let ΦR : Module.End ℂ R :=
      (stochasticOperator ν).restrict (stochasticOperator_sub_id_range_invariant ν)
    have : CompleteSpace R := FiniteDimensional.completeSpace ℂ R
    spectrum ℂ (LinearMap.toContinuousLinearMap ΦR) ⊆
      spectrum ℂ (stochasticOperator ν) \ {1} := by
  intro R ΦR _ μ hμ
  rw [ContinuousLinearMap.spectrum_eq] at hμ
  obtain ⟨⟨v, hvR⟩, hv⟩ :=
    (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
  have hv_ne : v ≠ 0 := fun h0 ↦ (Module.End.hasEigenvector_iff.mp hv).2 (Subtype.ext h0)
  have hv_apply : stochasticOperator ν v = μ • v := by
    simpa [ΦR] using congrArg Subtype.val hv.apply_eq_smul
  have hμ_spec : μ ∈ spectrum ℂ (stochasticOperator ν) :=
    (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr hv_apply, hv_ne⟩)).mem_spectrum
  refine ⟨hμ_spec, fun hμ1 ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hμ1
  have hv_ker : v ∈ LinearMap.ker (stochasticOperator ν - LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hv_apply, hμ1, one_smul,
      sub_self]
  have hdisj : Disjoint (LinearMap.ker (stochasticOperator ν - LinearMap.id)) R := by
    simpa only [one_smul] using
      (isSchwarzMap_stochasticOperator hν).disjoint_ker_range_sub_smul
        CStarHopfAlgebra.haarState_mem_stateSpace
        (WeakDual.isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState)
        (haarState_stochasticOperator hν) norm_one
  exact hv_ne ((Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨hv_ker, hvR⟩))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Whenever $\sigma(T_\nu) \setminus \{1\}$ is nonempty, there exists a second-largest eigenvalue
$\lambda_* \in \sigma(T_\nu) \setminus \{1\}$ attaining `secondEigenvalueNorm ν`. -/
theorem exists_mem_spectrum_norm_eq_secondEigenvalueNorm_of_nonempty {ν : WeakDual ℂ A}
    (hne : (spectrum ℂ (stochasticOperator ν) \ {1}).Nonempty) :
    ∃ lam ∈ spectrum ℂ (stochasticOperator ν) \ {1},
      ‖lam‖ = secondEigenvalueNorm ν ∧
      ∀ μ ∈ spectrum ℂ (stochasticOperator ν) \ {1}, ‖μ‖ ≤ ‖lam‖ := by
  have hfin : (norm '' (spectrum ℂ (stochasticOperator ν) \ {1})).Finite :=
    (Module.End.finite_spectrum (stochasticOperator ν)).sdiff.image norm
  obtain ⟨lam, hlam, hsup⟩ := hfin.isCompact.sSup_mem (hne.image norm)
  rw [← secondEigenvalueNorm_def] at hsup
  exact ⟨lam, hlam, hsup, fun μ hμ ↦ hsup ▸ norm_le_secondEigenvalueNorm hμ⟩

/-- When $\dim_{\mathbb{C}} A > 1$ and $\nu$ drives an ergodic random walk,
$\sigma(T_\nu) \setminus \{1\}$ is nonempty and attains its maximum modulus
`secondEigenvalueNorm ν` at some eigenvalue $\lambda_* \in \sigma(T_\nu) \setminus \{1\}$. -/
theorem exists_mem_spectrum_norm_eq_secondEigenvalueNorm
    (hdim : 1 < Module.finrank ℂ A) {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (herg : IsErgodicWalk ν) :
    ∃ lam ∈ spectrum ℂ (stochasticOperator ν) \ {1},
      ‖lam‖ = secondEigenvalueNorm ν ∧
      ∀ μ ∈ spectrum ℂ (stochasticOperator ν) \ {1}, ‖μ‖ ≤ ‖lam‖ := by
  let R := LinearMap.range (stochasticOperator ν - LinearMap.id)
  let ΦR : Module.End ℂ R :=
    (stochasticOperator ν).restrict (stochasticOperator_sub_id_range_invariant ν)
  have hcomplete : CompleteSpace R := FiniteDimensional.completeSpace ℂ R
  have hker_dim : Module.finrank ℂ (LinearMap.ker (stochasticOperator ν - LinearMap.id)) = 1 :=
    (finrank_ker_stochasticOperator_sub_id_eq_one_iff hν).mpr
      ((isErgodicWalk_iff_peripheral_spectrum_eq_one hν).mp herg).2
  have hsum := LinearMap.finrank_range_add_finrank_ker (stochasticOperator ν - LinearMap.id)
  have hR_pos : 0 < Module.finrank ℂ R := by dsimp [R]; omega
  have : Nontrivial R := Module.finrank_pos_iff.mp hR_pos
  obtain ⟨lam, hlam⟩ := spectrum.nonempty (LinearMap.toContinuousLinearMap ΦR)
  exact exists_mem_spectrum_norm_eq_secondEigenvalueNorm_of_nonempty
    ⟨lam, spectrum_restrict_range_subset hν hlam⟩

private lemma norm_toFaithfulStateL2_le (f : A) :
    let hfaith := WeakDual.isFaithful_iff.mp (CStarHopfAlgebra.isFaithful_haarState (A := A))
    ‖CStarAlgebra.toFaithfulStateL2 (CStarHopfAlgebra.haarState A)
      CStarHopfAlgebra.haarState_mem_stateSpace hfaith f‖ ≤ ‖f‖ := by
  intro hfaith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), CStarAlgebra.norm_sq_faithfulStateL2_eq,
    CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2]
  calc (CStarHopfAlgebra.haarState A (star f * f)).re
      ≤ ‖CStarHopfAlgebra.haarState A (star f * f)‖ := Complex.re_le_norm _
    _ = ‖WeakDual.toStrongDual (CStarHopfAlgebra.haarState A) (star f * f)‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual (CStarHopfAlgebra.haarState A)‖ * ‖star f * f‖ :=
        (WeakDual.toStrongDual (CStarHopfAlgebra.haarState A)).le_opNorm _
    _ = 1 * (‖f‖ * ‖f‖) := by
        rw [TauCeti.norm_toStrongDual_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace,
          CStarRing.norm_star_mul_self]
    _ = ‖f‖ ^ 2 := by ring

private lemma distanceToRandom_le_of_operator_bound {ν : WeakDual ℂ A}
    {r C : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hbound : ∀ (k : ℕ) (f : A),
      ‖((stochasticOperator ν) ^ k) f - CStarHopfAlgebra.haarState A f • (1 : A)‖ ≤
        C * ‖f‖ * r ^ k) (k : ℕ) :
    distanceToRandom ν k ≤ C * r ^ k := by
  rw [distanceToRandom_apply, WeakDual.projDist_def]
  refine csSup_le (WeakDual.nonempty_image_sub_isStarProjection _ _) ?_
  rintro _ ⟨p, hp, rfl⟩
  have hdiff : ν.convPow k p - CStarHopfAlgebra.haarState A p =
      CStarHopfAlgebra.counitStarAlgHom A
        (((stochasticOperator ν) ^ k) p - CStarHopfAlgebra.haarState A p • (1 : A)) := by
    rw [CStarHopfAlgebra.counitStarAlgHom_apply, map_sub, map_smul, smul_eq_mul,
      Bialgebra.counit_one, mul_one, stochasticOperator_pow_eq_convPow,
      stochasticOperator_eq_markovSlice, CStarHopfAlgebra.counit_markovSlice]
  calc ‖ν.convPow k p - CStarHopfAlgebra.haarState A p‖
      = ‖CStarHopfAlgebra.counitStarAlgHom A
          (((stochasticOperator ν) ^ k) p - CStarHopfAlgebra.haarState A p • (1 : A))‖ := by
          rw [hdiff]
    _ ≤ ‖((stochasticOperator ν) ^ k) p - CStarHopfAlgebra.haarState A p • (1 : A)‖ :=
        NonUnitalStarAlgHom.norm_apply_le (CStarHopfAlgebra.counitStarAlgHom A) _
    _ ≤ C * ‖p‖ * r ^ k := hbound k p
    _ ≤ C * 1 * r ^ k := by gcongr; exact hp.norm_le
    _ = C * r ^ k := by rw [mul_one]

/-- Self-adjoint operator convergence rate: when $\nu \circ S = \nu$ and the walk is ergodic,
$\|T_\nu^k(f) - \pi(f) 1_A\| \le C \|f\| |\lambda_*|^k$ for all $k \in \mathbb{N}$ and
$f \in F(G)$. -/
theorem stochasticOperator_pow_sub_haarState_le_mul_secondEigenvalueNorm_pow_of_antipodePullback
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (hsym : ν.antipodePullback = ν)
    (herg : IsErgodicWalk ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (f : A),
      ‖((stochasticOperator ν) ^ k) f - CStarHopfAlgebra.haarState A f • (1 : A)‖ ≤
        C * ‖f‖ * (secondEigenvalueNorm ν) ^ k := by
  let hfaith := WeakDual.isFaithful_iff.mp (CStarHopfAlgebra.isFaithful_haarState (A := A))
  let L2 := CStarAlgebra.FaithfulStateL2 (CStarHopfAlgebra.haarState A)
    CStarHopfAlgebra.haarState_mem_stateSpace hfaith
  let e : A ≃ₗ[ℂ] L2 := CStarAlgebra.toFaithfulStateL2 (CStarHopfAlgebra.haarState A)
    CStarHopfAlgebra.haarState_mem_stateSpace hfaith
  let T_L2 : L2 →ₗ[ℂ] L2 := (e.toLinearMap.comp (stochasticOperator ν)).comp e.symm.toLinearMap
  have hsym_L2 : T_L2.IsSymmetric :=
    (antipodePullback_eq_self_iff_isSymmetric_faithfulStateL2 hν).mp hsym
  let n : ℕ := Module.finrank ℂ L2
  let b : OrthonormalBasis (Fin n) ℂ L2 := hsym_L2.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hsym_L2.eigenvalues rfl
  have hb_eig (i : Fin n) : T_L2 (b i) = (μ i : ℂ) • b i :=
    hsym_L2.apply_eigenvectorBasis rfl i
  have hsymm (w : L2) :
      e.symm w = CStarAlgebra.ofFaithfulStateL2 (CStarHopfAlgebra.haarState A)
        CStarHopfAlgebra.haarState_mem_stateSpace hfaith w :=
    e.symm_apply_eq.mpr (CStarAlgebra.toFaithfulStateL2_ofFaithfulStateL2 _ _ _ w).symm
  have hT_L2_pow (k : ℕ) (w : L2) :
      ((stochasticOperator ν) ^ k) (e.symm w) = e.symm ((T_L2 ^ k) w) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
        exact congrArg (stochasticOperator ν) rfl
  have hbasis_pow (k : ℕ) (i : Fin n) :
      ((stochasticOperator ν) ^ k) (e.symm (b i)) = ((μ i : ℂ) ^ k) • e.symm (b i) := by
    have hL2_pow (m : ℕ) : (T_L2 ^ m) (b i) = ((μ i : ℂ) ^ m) • b i := by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hb_eig i, smul_smul, ← pow_succ]
    rw [hT_L2_pow k (b i), hL2_pow k, map_smul]
  have hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      Submodule.span ℂ {(1 : A)} := by
    rw [((isErgodicWalk_iff_peripheral_spectrum_eq_one hν).mp herg).2,
      range_algebraLinearMap_eq_span_one]
  have hterm_bound (k : ℕ) (i : Fin n) :
      ‖((stochasticOperator ν) ^ k) (e.symm (b i)) -
          CStarHopfAlgebra.haarState A (e.symm (b i)) • (1 : A)‖ ≤
        ‖e.symm (b i)‖ * (secondEigenvalueNorm ν) ^ k := by
    by_cases hi : μ i = 1
    · have hbi_fix : stochasticOperator ν (e.symm (b i)) = e.symm (b i) := by
        simpa [hi, pow_one] using hbasis_pow 1 i
      have hbi_span : e.symm (b i) ∈ Submodule.span ℂ {(1 : A)} := by
        rw [← hker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hbi_fix, sub_self]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hbi_span
      have hhaar : CStarHopfAlgebra.haarState A (e.symm (b i)) • (1 : A) = e.symm (b i) := by
        rw [← hc, map_smul, smul_eq_mul,
          TauCeti.map_one_of_mem_stateSpace CStarHopfAlgebra.haarState_mem_stateSpace, mul_one]
      rw [hbasis_pow k i, hi, Complex.ofReal_one, one_pow, one_smul, hhaar, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (secondEigenvalueNorm_nonneg ν) k)
    · have hT1 : T_L2 (e 1) = e 1 := by
        change e (stochasticOperator ν (e.symm (e 1))) = e 1
        rw [LinearEquiv.symm_apply_apply, (stochasticOperator_unital_and_positive hν).1]
      have hinner : ⟪e 1, b i⟫_ℂ = (μ i : ℂ) * ⟪e 1, b i⟫_ℂ := by
        calc ⟪e 1, b i⟫_ℂ = ⟪T_L2 (e 1), b i⟫_ℂ := by rw [hT1]
          _ = ⟪e 1, T_L2 (b i)⟫_ℂ := hsym_L2 (e 1) (b i)
          _ = ⟪e 1, (μ i : ℂ) • b i⟫_ℂ := by rw [hb_eig i]
          _ = (μ i : ℂ) * ⟪e 1, b i⟫_ℂ := inner_smul_right _ _ _
      have h1_sub_ne : (1 : ℂ) - (μ i : ℂ) ≠ 0 := by
        intro h0
        apply hi
        exact_mod_cast (sub_eq_zero.mp h0).symm
      have hinner0 : ⟪e 1, b i⟫_ℂ = 0 :=
        (mul_eq_zero.mp (by linear_combination hinner)).resolve_left h1_sub_ne
      have hhaar0 : CStarHopfAlgebra.haarState A (e.symm (b i)) = 0 := by
        rw [CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2,
          ← hsymm (b i), star_one, one_mul] at hinner0
        exact hinner0
      have hspec : (μ i : ℂ) ∈ spectrum ℂ (stochasticOperator ν) \ {1} := by
        have hbi_ne : e.symm (b i) ≠ 0 := fun h0 ↦
          (b.orthonormal.ne_zero i) (e.symm.injective (h0.trans (map_zero e.symm).symm))
        have hbi_eig : stochasticOperator ν (e.symm (b i)) = (μ i : ℂ) • e.symm (b i) := by
          simpa [pow_one] using hbasis_pow 1 i
        refine ⟨(Module.End.hasEigenvalue_of_hasEigenvector
          (Module.End.hasEigenvector_iff.mpr
            ⟨Module.End.mem_eigenspace_iff.mpr hbi_eig, hbi_ne⟩)).mem_spectrum, ?_⟩
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        exact hi (by exact_mod_cast hmem)
      have hle_eig : ‖(μ i : ℂ)‖ ≤ secondEigenvalueNorm ν :=
        norm_le_secondEigenvalueNorm hspec
      rw [hbasis_pow k i, hhaar0, zero_smul, sub_zero, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hle_eig k) (norm_nonneg _)
  refine ⟨∑ i : Fin n, ‖e.symm (b i)‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun k f ↦ ?_⟩
  have hf_eq : f = ∑ i : Fin n, ((b.repr (e f)).ofLp i) • e.symm (b i) := by
    have hsum := congrArg e.symm (b.sum_repr (e f))
    simpa only [LinearEquiv.symm_apply_apply, map_sum, map_smul] using hsum.symm
  have hdiff_eq :
      ((stochasticOperator ν) ^ k) f - CStarHopfAlgebra.haarState A f • (1 : A) =
        ∑ i : Fin n, ((b.repr (e f)).ofLp i) •
          (((stochasticOperator ν) ^ k) (e.symm (b i)) -
            CStarHopfAlgebra.haarState A (e.symm (b i)) • (1 : A)) := by
    conv_lhs => rw [hf_eq]
    rw [map_sum, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_sub, smul_smul]
  have hcoeff_le (i : Fin n) : ‖(b.repr (e f)).ofLp i‖ ≤ ‖f‖ := by
    calc ‖(b.repr (e f)).ofLp i‖ ≤ ‖b.repr (e f)‖ := PiLp.norm_apply_le (b.repr (e f)) i
      _ = ‖e f‖ := b.repr.norm_map (e f)
      _ ≤ ‖f‖ := norm_toFaithfulStateL2_le f
  rw [hdiff_eq]
  calc ‖∑ i : Fin n, ((b.repr (e f)).ofLp i) •
          (((stochasticOperator ν) ^ k) (e.symm (b i)) -
            CStarHopfAlgebra.haarState A (e.symm (b i)) • (1 : A))‖
      ≤ ∑ i : Fin n, ‖((b.repr (e f)).ofLp i) •
          (((stochasticOperator ν) ^ k) (e.symm (b i)) -
            CStarHopfAlgebra.haarState A (e.symm (b i)) • (1 : A))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖f‖ * (‖e.symm (b i)‖ * (secondEigenvalueNorm ν) ^ k) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul]
        exact mul_le_mul (hcoeff_le i) (hterm_bound k i) (norm_nonneg _) (norm_nonneg f)
    _ = (∑ i : Fin n, ‖e.symm (b i)‖) * ‖f‖ * (secondEigenvalueNorm ν) ^ k := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Self-adjoint distance-to-random convergence rate: when $\nu \circ S = \nu$ and the walk is
ergodic, $\|\nu^{\star k} - \pi\| \le C |\lambda_*|^k$ for all $k \in \mathbb{N}$. -/
theorem distanceToRandom_le_mul_secondEigenvalueNorm_pow_of_antipodePullback
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (hsym : ν.antipodePullback = ν)
    (herg : IsErgodicWalk ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, distanceToRandom ν k ≤ C * (secondEigenvalueNorm ν) ^ k := by
  obtain ⟨C, hC, hbound⟩ :=
    stochasticOperator_pow_sub_haarState_le_mul_secondEigenvalueNorm_pow_of_antipodePullback
      hν hsym herg
  exact ⟨C, hC, distanceToRandom_le_of_operator_bound hC (secondEigenvalueNorm_nonneg ν) hbound⟩

/-- Explicit second-largest eigenvalue form of the self-adjoint rate: when
$\dim_{\mathbb{C}} A > 1$, $\nu \circ S = \nu$, and the walk is ergodic, there exists
$\lambda_* \in \sigma(T_\nu) \setminus \{1\}$ maximizing modulus with $|\lambda_*| < 1$ and
$\|\nu^{\star k} - \pi\| \le C |\lambda_*|^k$ for all $k \in \mathbb{N}$. -/
theorem exists_mem_spectrum_distanceToRandom_le_mul_norm_pow_of_antipodePullback
    (hdim : 1 < Module.finrank ℂ A) {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (hsym : ν.antipodePullback = ν) (herg : IsErgodicWalk ν) :
    ∃ lam ∈ spectrum ℂ (stochasticOperator ν) \ {1},
      (∀ μ ∈ spectrum ℂ (stochasticOperator ν) \ {1}, ‖μ‖ ≤ ‖lam‖) ∧
      ‖lam‖ < 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, distanceToRandom ν k ≤ C * ‖lam‖ ^ k := by
  obtain ⟨lam, hlam, hnorm, hmax⟩ := exists_mem_spectrum_norm_eq_secondEigenvalueNorm hdim hν herg
  refine ⟨lam, hlam, hmax, hnorm ▸ secondEigenvalueNorm_lt_one_of_isErgodicWalk herg, ?_⟩
  simpa only [hnorm] using
    distanceToRandom_le_mul_secondEigenvalueNorm_pow_of_antipodePullback hν hsym herg

/-- General ergodic operator convergence rate: for any ergodic walk (without assuming
$\nu \circ S = \nu$) and any $r > |\lambda_*|$, there exists $C \ge 0$ such that
$\|T_\nu^k(f) - \pi(f) 1_A\| \le C \|f\| r^k$ for all $k \in \mathbb{N}$ and $f \in F(G)$. -/
theorem stochasticOperator_pow_sub_haarState_le_mul_pow_of_isErgodicWalk
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (herg : IsErgodicWalk ν)
    {r : ℝ} (hr : secondEigenvalueNorm ν < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (f : A),
      ‖((stochasticOperator ν) ^ k) f - CStarHopfAlgebra.haarState A f • (1 : A)‖ ≤
        C * ‖f‖ * r ^ k := by
  have hr_pos : 0 < r := (secondEigenvalueNorm_nonneg ν).trans_lt hr
  have hker : LinearMap.ker (stochasticOperator ν - LinearMap.id) =
      LinearMap.range (Algebra.linearMap ℂ A) :=
    ((isErgodicWalk_iff_peripheral_spectrum_eq_one hν).mp herg).2
  let R := LinearMap.range (stochasticOperator ν - LinearMap.id)
  have hmem (f : A) : f - CStarHopfAlgebra.haarState A f • (1 : A) ∈ R :=
    sub_haarState_smul_one_mem_range_of_ker_eq hν hker f
  have hpow_one (k : ℕ) (c : ℂ) :
      ((stochasticOperator ν) ^ k) (c • (1 : A)) = c • (1 : A) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
          (stochasticOperator_unital_and_positive hν).1]
  have hpow_sub (k : ℕ) (f : A) :
      ((stochasticOperator ν) ^ k) f - CStarHopfAlgebra.haarState A f • (1 : A) =
        ((stochasticOperator ν) ^ k) (f - CStarHopfAlgebra.haarState A f • (1 : A)) := by
    rw [map_sub, hpow_one k]
  rcases subsingleton_or_nontrivial R with _ | _
  · refine ⟨0, le_rfl, fun k f ↦ ?_⟩
    have hf0 : f - CStarHopfAlgebra.haarState A f • (1 : A) = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨_, hmem f⟩ : R) 0)
    rw [hpow_sub k f, hf0, map_zero, norm_zero]
    positivity
  · let ΦR : Module.End ℂ R :=
      (stochasticOperator ν).restrict (stochasticOperator_sub_id_range_invariant ν)
    have hcomplete : CompleteSpace R := FiniteDimensional.completeSpace ℂ R
    let T : R →L[ℂ] R := LinearMap.toContinuousLinearMap ΦR
    let r_nn : NNReal := ⟨r, hr_pos.le⟩
    have hspec_lt : ∀ μ ∈ spectrum ℂ T, ‖μ‖₊ < r_nn := fun μ hμ ↦
      (norm_le_secondEigenvalueNorm (spectrum_restrict_range_subset hν hμ)).trans_lt hr
    have hρ : spectralRadius ℂ T < r_nn := spectrum.spectralRadius_lt_of_forall_lt T hspec_lt
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
    have hg_lt : gelfandRadius T < r := by
      have hcoe : (r_nn : ENNReal) = ENNReal.ofReal r :=
        (ENNReal.ofReal_eq_coe_nnreal hr_pos.le).symm
      rw [hcoe] at hρ
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hρ
    obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hg_lt
    have hT_pow (k : ℕ) (v : R) :
        ((stochasticOperator ν) ^ k) (v : A) = (((T ^ k) v : R) : A) := by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
          rfl
    have hsub_norm (f : A) :
        ‖f - CStarHopfAlgebra.haarState A f • (1 : A)‖ ≤ 2 * ‖f‖ := by
      have hhaar : ‖CStarHopfAlgebra.haarState A f‖ ≤ ‖f‖ := by
        calc ‖CStarHopfAlgebra.haarState A f‖
            = ‖WeakDual.toStrongDual (CStarHopfAlgebra.haarState A) f‖ := rfl
          _ ≤ ‖WeakDual.toStrongDual (CStarHopfAlgebra.haarState A)‖ * ‖f‖ :=
              (WeakDual.toStrongDual (CStarHopfAlgebra.haarState A)).le_opNorm f
          _ = ‖f‖ := by
              rw [TauCeti.norm_toStrongDual_of_mem_stateSpace
                CStarHopfAlgebra.haarState_mem_stateSpace, one_mul]
      calc ‖f - CStarHopfAlgebra.haarState A f • (1 : A)‖
          ≤ ‖f‖ + ‖CStarHopfAlgebra.haarState A f • (1 : A)‖ := norm_sub_le _ _
        _ = ‖f‖ + ‖CStarHopfAlgebra.haarState A f‖ * ‖(1 : A)‖ := by rw [norm_smul]
        _ ≤ ‖f‖ + ‖f‖ * 1 := by rw [norm_one]; gcongr
        _ = 2 * ‖f‖ := by ring
    refine ⟨2 * C, by positivity, fun k f ↦ ?_⟩
    rw [hpow_sub k f, hT_pow k ⟨f - CStarHopfAlgebra.haarState A f • (1 : A), hmem f⟩]
    change ‖(T ^ k) ⟨f - CStarHopfAlgebra.haarState A f • (1 : A), hmem f⟩‖ ≤ _
    calc ‖(T ^ k) ⟨f - CStarHopfAlgebra.haarState A f • (1 : A), hmem f⟩‖
        ≤ ‖T ^ k‖ * ‖(⟨f - CStarHopfAlgebra.haarState A f • (1 : A), hmem f⟩ : R)‖ :=
            (T ^ k).le_opNorm _
      _ ≤ (C * r ^ k) * (2 * ‖f‖) :=
          mul_le_mul (hC k) (hsub_norm f) (norm_nonneg _) (by positivity)
      _ = (2 * C) * ‖f‖ * r ^ k := by ring

/-- General ergodic distance-to-random convergence rate: for any ergodic walk (without assuming
$\nu \circ S = \nu$) and any $r > |\lambda_*|$, there exists $C \ge 0$ such that
$\|\nu^{\star k} - \pi\| \le C r^k$ for all $k \in \mathbb{N}$. -/
theorem distanceToRandom_le_mul_pow_of_isErgodicWalk
    {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) (herg : IsErgodicWalk ν)
    {r : ℝ} (hr : secondEigenvalueNorm ν < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, distanceToRandom ν k ≤ C * r ^ k := by
  obtain ⟨C, hC, hbound⟩ :=
    stochasticOperator_pow_sub_haarState_le_mul_pow_of_isErgodicWalk hν herg hr
  exact ⟨C, hC, distanceToRandom_le_of_operator_bound hC
    ((secondEigenvalueNorm_nonneg ν).trans hr.le) hbound⟩

end SpectralAnalysis

end Papers.arxiv_2004_01234
