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

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2004_01234.CentralErgodic
public import Papers.arxiv_2004_01234.Periodicity

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

/-!
# Classical and Dual Ergodic Theorems on Finite Quantum Groups

This module formalizes the classical finite-group total-variation formula and ergodic theorem
(Introduction Theorem 0.1 and §4.3), Freslon's dual ergodic theorem (§5.3, Proposition 5.2), and
supporting extensions (including Steinberg's quotient-representation coset argument) of
J. P. McCarthy, *"The Ergodic Theorem for Random Walks on Finite Quantum Groups"*,
`arXiv:2004.01234v2` (Comm. Algebra 49:9, 2021, 3850--3871), under standard Lean axioms.

## Main declarations

- Classical (Theorem 0.1, §4.3, and extensions):
  `distanceToRandom_groupFunctionAlgebra_eq_iSup_subset`,
  `apply_indicatorProj_eq_one_iff_support_subset`,
  `cyclicPartition_quotientHom_of_groupFunctionAlgebra`, `support_convPow_subset_pow_smul_normal`,
  `isErgodicWalk_groupFunctionAlgebra_iff`, `isErgodicWalk_groupFunctionAlgebra_iff_indicatorProj`,
  `steinberg_quotient_unitary_coset_argument`.
- Dual (§5.3) & $S_3$ witnesses: `posDefFunctional_unitsHom_mem_stateSpace`, `zmodTwoSignFn`,
  `zmodTwoSignChar`, `erratum_freslon_proper_subgroup_counterexample`,
  `freslon_dual_ergodic_theorem`, `freslon_dual_ergodic_theorem_posDefFunctional`,
  `freslon_dual_ergodic_theorem_circle`, `uniformFinsetState`, `symmThreeLazyGenState`,
  `symmThreeOddCosetState`, `classical_and_dual_symmThree_witnesses`.

## Source correspondence

- `main.tex` (`arXiv:2004.01234v2`): Introduction (Theorem 0.1 at `main.tex:88-90`, Eq. (1) at
  `main.tex:80`), §4.3 (`main.tex:690-705`), and §5.3 (Proposition 5.2, `main.tex:809-838`),
  together with supporting coset/representation extensions
  (`steinberg_quotient_unitary_coset_argument`).

## Formalization notes

- Section 5.3, Proposition 5.2 (`main.tex:811-813`): prints strict subgroup inequality $H < G$
  instead of $H \le G$ ($H \neq \{e\}$). On $G = \mathrm{Multiplicative}\ (\mathrm{ZMod}\ 2)$, no
  subgroup satisfies $H \neq \perp$ and $H < \top$, yet the sign character $0 \mapsto 1$,
  $1 \mapsto -1$ defines a non-ergodic walk coinciding with a character on $H = \top$
  (`erratum_freslon_proper_subgroup_counterexample`).
-/

public section
noncomputable section

namespace Papers.arxiv_2004_01234

open Coalgebra Filter HopfAlgebra Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix MonoidAlgebra Pointwise TensorProduct

/-! ### Classical Total-Variation Distance and Ergodic Theorem on Finite Groups -/

section ClassicalErgodicTheorem

private lemma isProjPartitionOfUnity_of_isCyclicPartition {A : Type*} [CStarHopfAlgebra A]
    {ν : WeakDual ℂ A} {d : ℕ} [NeZero d] {p : ZMod d → A} (hp : IsCyclicPartition ν p) :
    CStarAlgebra.IsProjPartitionOfUnity p :=
  ((LinearMap.isCyclicProjPartition_iff _ _).mp (isCyclicPartition_iff.mp hp)).1

private lemma existsUnique_mem_of_isProjPartitionOfUnity {X : Type*} {d : ℕ} [NeZero d]
    {p : ZMod d → GroupFunctionAlgebra X} (hp : CStarAlgebra.IsProjPartitionOfUnity p) (g : X) :
    ∃! i : ZMod d, p i g = 1 := by
  have hex : ∃ i : ZMod d, p i g = 1 := by
    by_contra hall; push Not at hall
    have hall0 (i : ZMod d) : p i g = 0 :=
      (GroupFunctionAlgebra.apply_eq_zero_or_one_of_isStarProjection (hp.isStarProjection i)
        g).resolve_right (hall i)
    have hsum : (∑ i : ZMod d, p i) g = 1 := by rw [hp.sum_eq_one]; rfl
    rw [GroupFunctionAlgebra.sum_apply, Finset.sum_eq_zero fun i _ ↦ hall0 i] at hsum
    exact zero_ne_one hsum
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi ↦ by_contra fun hne ↦ ?_⟩
  have hmul : p i g * p i₀ g = 0 := by change (p i * p i₀) g = 0; rw [hp.mul_eq_zero hne]; rfl
  rw [hi, hi₀, one_mul] at hmul; exact one_ne_zero hmul

variable {G : Type*} [Group G] [Fintype G]

/-- Classical subset-supremum formula $\|\nu^{\star k} - \pi\| = \sup_{S \subseteq G}
|\nu^{\star k}(\mathds{1}_S) - \pi(\mathds{1}_S)|$ on `GroupFunctionAlgebra G`. -/
theorem distanceToRandom_groupFunctionAlgebra_eq_iSup_subset
    (ν : WeakDual ℂ (GroupFunctionAlgebra G)) (k : ℕ) :
    distanceToRandom ν k = ⨆ S : Set G, ‖ν.convPow k (GroupFunctionAlgebra.indicatorProj S) -
      CStarHopfAlgebra.haarState (GroupFunctionAlgebra G)
        (GroupFunctionAlgebra.indicatorProj S)‖ := by
  rw [distanceToRandom_apply, WeakDual.projDist_def]
  have hproj : {p : GroupFunctionAlgebra G | IsStarProjection p} =
      Set.range (GroupFunctionAlgebra.indicatorProj (G := G)) := by
    ext p; simp [GroupFunctionAlgebra.isStarProjection_iff_exists_indicatorProj, eq_comm]
  rw [hproj, ← Set.range_comp, sSup_range]; rfl

/-- On `GroupFunctionAlgebra G`, $\nu(\mathds{1}_S) = 1 \iff \mathrm{supp}\ \nu \subseteq S$. -/
theorem apply_indicatorProj_eq_one_iff_support_subset {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) (S : Set G) :
    ν (GroupFunctionAlgebra.indicatorProj S) = 1 ↔
      {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ S := by
  rw [apply_eq_one_iff_stateSupportProj_le hν
      (GroupFunctionAlgebra.isStarProjection_indicatorProj S),
    stateSupportProj_def, GroupFunctionAlgebra.supportProjection_eq_indicatorProj,
    GroupFunctionAlgebra.indicatorProj_le_indicatorProj_iff]

private lemma shift_mem_of_isCyclicPartition {d : ℕ} [NeZero d]
    {ν : WeakDual ℂ (GroupFunctionAlgebra G)} (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    {p : ZMod d → GroupFunctionAlgebra G} (hp : IsCyclicPartition ν p) {i : ZMod d} {x y : G}
    (hx : ν (GroupFunctionAlgebra.delta x) ≠ 0) (hy : p (i - 1) y = 1) : p i (x * y) = 1 := by
  have hp_part := isProjPartitionOfUnity_of_isCyclicPartition hp
  have heval : ∑ z : G, ν (GroupFunctionAlgebra.delta z) * p i (z * y) = 1 := by
    rw [← CStarHopfAlgebra.markovSlice_groupFunctionAlgebra_apply ν (p i) y,
      ← stochasticOperator_eq_markovSlice,
      (isCyclicPartition_iff_forall_stochasticOperator_eq hν hp_part).mp hp i, hy]
  have hre0 : ∑ z : G, (ν (GroupFunctionAlgebra.delta z) * (1 - p i (z * y))).re = 0 := by
    rw [← Complex.re_sum]
    have hd : ∑ z : G, ν (GroupFunctionAlgebra.delta z) * (1 - p i (z * y)) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib,
        GroupFunctionAlgebra.sum_apply_delta_of_mem_stateSpace hν, heval, sub_self]
    rw [hd, Complex.zero_re]
  have hterm_nn (z : G) : 0 ≤ (ν (GroupFunctionAlgebra.delta z) * (1 - p i (z * y))).re := by
    have hδ := Complex.nonneg_iff.mp
      (GroupFunctionAlgebra.apply_delta_nonneg_of_mem_stateSpace hν z)
    rcases GroupFunctionAlgebra.apply_eq_zero_or_one_of_isStarProjection
      (hp_part.isStarProjection i) (z * y) with hz0 | hz1
    · rw [hz0, sub_zero, mul_one]; exact hδ.1
    · rw [hz1, sub_self, mul_zero, Complex.zero_re]
  have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hterm_nn z).mp hre0 x (Finset.mem_univ x)
  rcases GroupFunctionAlgebra.apply_eq_zero_or_one_of_isStarProjection
    (hp_part.isStarProjection i) (x * y) with hxy0 | hxy1
  · rw [hxy0, sub_zero, mul_one] at hx0
    have hδ := Complex.nonneg_iff.mp
      (GroupFunctionAlgebra.apply_delta_nonneg_of_mem_stateSpace hν x)
    exact False.elim (hx (Complex.ext hx0 hδ.2.symm))
  · exact hxy1

/-- **McCarthy's Cyclic Quotient Homomorphism**: for an irreducible walk $\nu \in M_p(G)$ on
`GroupFunctionAlgebra G` with a $T_\nu$-cyclic partition of unity
$(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ ($d \ge 2$) normalized by $\varepsilon(p_0) = 1$, the cells
$S_i = \{g \mid p_i(g) = 1\}$ induce a surjective homomorphism
$\theta : G \to^* \mathrm{Multiplicative}\ (\mathrm{ZMod}\ d)$ with proper normal kernel
$N = \ker \theta$ ($p_0 = \mathds{1}_N$) and $\mathrm{supp}\ \nu \subseteq g_0 N$. -/
theorem cyclicPartition_quotientHom_of_groupFunctionAlgebra {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {ν : WeakDual ℂ (GroupFunctionAlgebra G)} (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G))
    (hIrr : IsIrreducibleWalk ν) {p : ZMod d → GroupFunctionAlgebra G} (hp : IsCyclicPartition ν p)
    (hε0 : Coalgebra.counit (R := ℂ) (p 0) = 1) :
    ∃ (N : Subgroup G) (θ : G →* Multiplicative (ZMod d)),
      p 0 = GroupFunctionAlgebra.indicatorProj (N : Set G) ∧ (N : Set G) = {g : G | p 0 g = 1} ∧
      N ≠ ⊤ ∧ N.Normal ∧ Function.Surjective θ ∧ θ.ker = N ∧
      (∀ (i : ZMod d) (g : G), p i g = 1 ↔ θ g = Multiplicative.ofAdd i) ∧ ν (p 1) = 1 ∧
      {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ θ ⁻¹' {Multiplicative.ofAdd 1} ∧
      ∃ g₀ : G, p 1 g₀ = 1 ∧ θ ⁻¹' {Multiplicative.ofAdd 1} = g₀ • (N : Set G) ∧
        {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ g₀ • (N : Set G) := by
  have hp_part := isProjPartitionOfUnity_of_isCyclicPartition hp
  let S : ZMod d → Set G := fun i ↦ {g : G | p i g = 1}
  let K : Set G := {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0}
  obtain ⟨N, hp0N⟩ := GroupFunctionAlgebra.isGroupLikeProj_iff_exists_subgroup.mp
    (isGroupLikeProj_zero_of_isCyclicPartition hν hIrr hp hε0)
  have hNS0 : (N : Set G) = S 0 := GroupFunctionAlgebra.indicatorProj_injective
    (hp0N.symm.trans (GroupFunctionAlgebra.eq_indicatorProj_of_isStarProjection
      (hp_part.isStarProjection 0)))
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ hp_part.ne_one_of_two_le hd 0 <| by
    rw [hp0N, htop, Subgroup.coe_top, GroupFunctionAlgebra.indicatorProj_univ]
  have huniq (g : G) : ∃! i : ZMod d, g ∈ S i :=
    existsUnique_mem_of_isProjPartitionOfUnity hp_part g
  let idx : G → ZMod d := fun g ↦ (huniq g).choose
  have hidx_mem (g : G) : g ∈ S (idx g) := (huniq g).choose_spec.1
  have hmem_iff_idx (i : ZMod d) (g : G) : g ∈ S i ↔ idx g = i :=
    ⟨fun hg ↦ ((huniq g).choose_spec.2 i hg).symm, fun h ↦ h ▸ hidx_mem g⟩
  have hpow_mul_subset (k : ℕ) : ∀ j : ZMod d, K ^ k * S j ⊆ S ((k : ZMod d) + j) := by
    induction k with
    | zero => intro j g hg; rw [pow_zero, one_mul] at hg; simpa using hg
    | succ k ih =>
        intro j g hg; rw [pow_succ', mul_assoc] at hg
        rcases Set.mem_mul.mp hg with ⟨x, hx, y, hy, rfl⟩
        have hsub : (((k + 1 : ℕ) : ZMod d) + j) - 1 = (k : ZMod d) + j := by
          rw [Nat.cast_add, Nat.cast_one]; ring
        exact shift_mem_of_isCyclicPartition hν hp hx (hsub.symm ▸ ih j hy)
  have h1_mem_S0 : (1 : G) ∈ S 0 := hNS0 ▸ N.one_mem
  have hreach (g : G) : ∃ k : ℕ, g ∈ K ^ k ∧ (k : ZMod d) = idx g := by
    have hδ_ne : GroupFunctionAlgebra.delta g ≠ 0 := fun h0 ↦
      one_ne_zero (α := ℂ) (by simpa using DFunLike.congr_fun h0 g)
    obtain ⟨k, -, hk⟩ := isIrreducibleWalk_iff.mp hIrr (GroupFunctionAlgebra.delta g)
      (GroupFunctionAlgebra.isStarProjection_delta g) hδ_ne
    have hgK : g ∈ K ^ k := (support_convPow_groupFunctionAlgebra hν k) ▸ hk
    have hgSk : g ∈ S (k : ZMod d) := by
      simpa using hpow_mul_subset k 0 (mul_one g ▸ Set.mul_mem_mul hgK h1_mem_S0)
    exact ⟨k, hgK, ((hmem_iff_idx (k : ZMod d) g).mp hgSk).symm⟩
  have hS_mul (i j : ZMod d) : S i * S j ⊆ S (i + j) := by
    rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩; obtain ⟨k, hkK, hk_idx⟩ := hreach g₁
    rw [← hk_idx.trans ((hmem_iff_idx i g₁).mp hg₁)]
    exact hpow_mul_subset k j (Set.mul_mem_mul hkK hg₂)
  let θ : G →* Multiplicative (ZMod d) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (idx g)
      map_one' := by rw [(hmem_iff_idx 0 (1 : G)).mp h1_mem_S0, ofAdd_zero]
      map_mul' := fun x y ↦ by
        rw [(hmem_iff_idx (idx x + idx y) (x * y)).mp
          (hS_mul (idx x) (idx y) (Set.mul_mem_mul (hidx_mem x) (hidx_mem y))), ofAdd_add] }
  have hθ_iff (i : ZMod d) (g : G) : p i g = 1 ↔ θ g = Multiplicative.ofAdd i :=
    (hmem_iff_idx i g).trans Multiplicative.ofAdd.injective.eq_iff.symm
  have hcell_nonempty (i : ZMod d) : (S i).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    refine hp_part.ne_zero i ?_
    rw [GroupFunctionAlgebra.eq_indicatorProj_of_isStarProjection (hp_part.isStarProjection i)]
    change GroupFunctionAlgebra.indicatorProj (S i) = 0
    rw [hemp, GroupFunctionAlgebra.indicatorProj_empty]
  have hsurj : Function.Surjective θ := fun m ↦
    let ⟨g, hg⟩ := hcell_nonempty (Multiplicative.toAdd m)
    ⟨g, by simpa using (hθ_iff (Multiplicative.toAdd m) g).mp hg⟩
  have hker : θ.ker = N := by
    ext g; rw [MonoidHom.mem_ker, ← (ofAdd_zero : Multiplicative.ofAdd (0 : ZMod d) = 1),
      ← hθ_iff 0 g]; change g ∈ S 0 ↔ g ∈ (N : Set G); rw [hNS0]
  have hν_p1 : ν (p 1) = 1 := by
    rw [← CStarHopfAlgebra.counit_markovSlice, ← stochasticOperator_eq_markovSlice,
      (isCyclicPartition_iff_forall_stochasticOperator_eq hν hp_part).mp hp 1, sub_self, hε0]
  have hsupp_S1 : K ⊆ θ ⁻¹' {Multiplicative.ofAdd 1} := fun x hx ↦ (hθ_iff 1 x).mp <|
    ((apply_indicatorProj_eq_one_iff_support_subset hν (S 1)).mp
      ((GroupFunctionAlgebra.eq_indicatorProj_of_isStarProjection (hp_part.isStarProjection 1)) ▸
        hν_p1)) hx
  obtain ⟨g₀, hg₀⟩ := hcell_nonempty 1
  have hcoset : θ ⁻¹' {Multiplicative.ofAdd 1} = g₀ • (N : Set G) := by
    have hθg₀ : θ g₀ = Multiplicative.ofAdd 1 := (hθ_iff 1 g₀).mp hg₀
    ext g; rw [Set.mem_preimage, Set.mem_singleton_iff, mem_leftCoset_iff, SetLike.mem_coe, ← hker,
      MonoidHom.mem_ker, map_mul, map_inv, hθg₀, inv_mul_eq_one, eq_comm]
  exact ⟨N, θ, hp0N, hNS0, hN_ne_top, hker ▸ θ.normal_ker, hsurj, hker, hθ_iff, hν_p1, hsupp_S1,
    g₀, hg₀, hcoset, hcoset ▸ hsupp_S1⟩

/-- If $\mathrm{supp}\ \nu \subseteq g N$ for $N \lhd G$, then $\mathrm{supp}(\nu^{\star k})
\subseteq g^k N$ for every $k \in \mathbb{N}$. -/
theorem support_convPow_subset_pow_smul_normal {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) {N : Subgroup G} [hN : N.Normal]
    {g : G} (hsupp : {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ g • (N : Set G)) (k : ℕ) :
    {x : G | (ν.convPow k) (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ (g ^ k) • (N : Set G) ∧
      (ν.convPow k) (GroupFunctionAlgebra.indicatorProj ((g ^ k) • (N : Set G))) = 1 := by
  have hsub : {x : G | (ν.convPow k) (GroupFunctionAlgebra.delta x) ≠ 0} ⊆
      (g ^ k) • (N : Set G) := by
    rw [support_convPow_groupFunctionAlgebra hν k]
    induction k with
    | zero =>
        intro x hx; rw [pow_zero, Set.mem_one] at hx; subst hx; rw [pow_zero, one_smul]
        exact N.one_mem
    | succ k ih =>
        rw [pow_succ']; rintro _ ⟨x, hx, y, hy, rfl⟩
        obtain ⟨n₁, hn₁, rfl⟩ := Set.mem_smul_set.mp (hsupp hx)
        obtain ⟨n₂, hn₂, rfl⟩ := Set.mem_smul_set.mp (ih hy)
        rw [pow_succ']
        refine Set.mem_smul_set.mpr ⟨((g ^ k)⁻¹ * n₁ * g ^ k) * n₂,
          N.mul_mem (by simpa using hN.conj_mem n₁ hn₁ (g ^ k)⁻¹) hn₂, ?_⟩
        change (g * g ^ k) * (((g ^ k)⁻¹ * n₁ * g ^ k) * n₂) = (g * n₁) * (g ^ k * n₂); group
  exact ⟨hsub, (apply_indicatorProj_eq_one_iff_support_subset
    (ν.convPow_mem_stateSpace hν k) _).mpr hsub⟩

private lemma haarState_delta_ne_zero (y : G) :
    CStarHopfAlgebra.haarState (GroupFunctionAlgebra G) (GroupFunctionAlgebra.delta y) ≠ 0 := by
  rw [CStarHopfAlgebra.haarState_groupFunctionAlgebra_apply]
  have hsum : (∑ x : G, GroupFunctionAlgebra.delta y x) = 1 := by
    classical simp [GroupFunctionAlgebra.delta_apply]
  rw [hsum, mul_one]; exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma not_isErgodicWalk_of_subseq_delta_zero {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    {m : ℕ} (hm : 0 < m) (y : G)
    (hzero : ∀ k : ℕ, (ν.convPow (m * k)) (GroupFunctionAlgebra.delta y) = 0) :
    ¬ IsErgodicWalk ν := fun hErg ↦ by
  have hsubseq : Tendsto (fun k : ℕ ↦ m * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
  have hlim : Tendsto (fun k : ℕ ↦ (ν.convPow (m * k)) (GroupFunctionAlgebra.delta y)) atTop
      (𝓝 (CStarHopfAlgebra.haarState (GroupFunctionAlgebra G) (GroupFunctionAlgebra.delta y))) :=
    ((WeakDual.eval_continuous (GroupFunctionAlgebra.delta y)).tendsto _).comp
      ((isErgodicWalk_iff_tendsto_convPow.mp hErg).comp hsubseq)
  simp_rw [hzero] at hlim
  exact haarState_delta_ne_zero y (tendsto_nhds_unique hlim tendsto_const_nhds)

omit [Fintype G] in
private lemma exists_notMem_of_ne_top {H : Subgroup G} (hH : H ≠ ⊤) : ∃ y : G, y ∉ (H : Set G) := by
  by_contra hall; push Not at hall; exact hH (Subgroup.coe_eq_univ.mp (Set.eq_univ_of_forall hall))

/-- **Ergodic Theorem for Random Walks on Finite Groups**: $\nu \in M_p(G)$ on
`GroupFunctionAlgebra G` is ergodic iff $\nu$ is concentrated neither on a proper subgroup $H < G$
nor on a left coset $g N$ of a proper normal subgroup $N \lhd G$. -/
theorem isErgodicWalk_groupFunctionAlgebra_iff {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) :
    IsErgodicWalk ν ↔
      (¬ ∃ H : Subgroup G, H ≠ ⊤ ∧ {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ (H : Set G)) ∧
      (¬ ∃ (N : Subgroup G) (_ : N.Normal) (g : G), N ≠ ⊤ ∧
        {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ g • (N : Set G)) := by
  refine ⟨fun hErg ↦ ⟨?_, ?_⟩, fun ⟨hNotSub, hNotCoset⟩ ↦ ?_⟩
  · rintro ⟨H, hH_ne, hsupp⟩; obtain ⟨y, hy⟩ := exists_notMem_of_ne_top hH_ne
    have hpow_H (k : ℕ) : {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ^ k ⊆ (H : Set G) := by
      induction k with
      | zero => intro x hx; rw [pow_zero, Set.mem_one] at hx; subst hx; exact H.one_mem
      | succ k ih =>
          rw [pow_succ']; rintro _ ⟨a, ha, b, hb, rfl⟩; exact H.mul_mem (hsupp ha) (ih hb)
    refine not_isErgodicWalk_of_subseq_delta_zero zero_lt_one y (fun k ↦ ?_) hErg
    rw [one_mul]; by_contra hne
    have hmem : y ∈ {x : G | (ν.convPow k) (GroupFunctionAlgebra.delta x) ≠ 0} := hne
    rw [support_convPow_groupFunctionAlgebra hν k] at hmem; exact hy (hpow_H k hmem)
  · rintro ⟨N, hN_norm, g, hN_ne, hsupp⟩; obtain ⟨y, hy⟩ := exists_notMem_of_ne_top hN_ne
    refine not_isErgodicWalk_of_subseq_delta_zero (Fintype.card_pos (α := G)) y (fun k ↦ ?_) hErg
    by_contra hne
    have hsub := (@support_convPow_subset_pow_smul_normal G _ _ ν hν N hN_norm g hsupp
      (Fintype.card G * k)).1
    have hgm : g ^ (Fintype.card G * k) = 1 := by rw [pow_mul, pow_card_eq_one, one_pow]
    rw [hgm, one_smul] at hsub; exact hy (hsub hne)
  · rw [isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset hν]
    have hNotQuasi : ¬ IsSupportedOnProperQuasiSubgroup ν := by
      simp only [isSupportedOnProperQuasiSubgroup_iff, isSupportedOnQuasiSubgroup_iff]
      rintro ⟨p, hp_ne, hp_gl, hνp⟩
      obtain ⟨H, rfl⟩ := GroupFunctionAlgebra.isGroupLikeProj_iff_exists_subgroup.mp hp_gl
      refine hNotSub ⟨H, fun htop ↦ hp_ne ?_,
        (apply_indicatorProj_eq_one_iff_support_subset hν _).mp hνp⟩
      rw [htop, Subgroup.coe_top, GroupFunctionAlgebra.indicatorProj_univ]
    refine ⟨hNotQuasi, fun hCycCoset ↦ ?_⟩
    have hIrr := (isIrreducibleWalk_iff_not_supportedOnProperQuasiSubgroup hν).mpr hNotQuasi
    have hPer : IsPeriodicWalk ν := ((isPeriodicWalk_iff_not_isErgodicWalk hν hIrr).1).mpr
      fun hErg ↦ ((isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset hν).mp
        hErg).2 hCycCoset
    obtain ⟨d, _, p, hd2, -, hp_cyc, -⟩ := exists_isCyclicPartition_of_isPeriodicWalk hν hIrr hPer
    obtain ⟨i₀, hq_cyc, hq_ε, -, -⟩ := exists_reindex_isCyclicPartition_counit_and_apply hν hp_cyc
    have hq_ε0 : Coalgebra.counit (R := ℂ) (p (0 + i₀)) = 1 := by simpa using hq_ε 0
    obtain ⟨N, _, _, _, hN_ne, hN_norm, _, _, _, _, _, g₀, _, _, hsupp_coset⟩ :=
      cyclicPartition_quotientHom_of_groupFunctionAlgebra hd2 hν hIrr hq_cyc hq_ε0
    exact hNotCoset ⟨N, hN_norm, g₀, hN_ne, hsupp_coset⟩

/-- Indicator-projection form of the Ergodic Theorem for Random Walks on Finite Groups. -/
theorem isErgodicWalk_groupFunctionAlgebra_iff_indicatorProj
    {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) :
    IsErgodicWalk ν ↔
      (¬ ∃ H : Subgroup G, H ≠ ⊤ ∧ ν (GroupFunctionAlgebra.indicatorProj (H : Set G)) = 1) ∧
      (¬ ∃ (N : Subgroup G) (_ : N.Normal) (g : G), N ≠ ⊤ ∧
        ν (GroupFunctionAlgebra.indicatorProj (g • (N : Set G))) = 1) := by
  rw [isErgodicWalk_groupFunctionAlgebra_iff hν]
  simp only [apply_indicatorProj_eq_one_iff_support_subset hν]

end ClassicalErgodicTheorem

/-! ### Steinberg's Quotient-Representation Coset Argument -/

section SteinbergQuotientArgument

variable {G : Type*} [Group G] [Fintype G]

/-- **Steinberg's Quotient-Representation Coset Argument**: if $\nu \in M_p(G)$ is concentrated on
$g_0 N$ ($N \lhd G$) and $\rho : G / N \to^* \mathrm{unitary}(M_d(\mathbb{C}))$, then
$M = \sum_{x \in G} \nu(\delta_x) \rho(xN)^* = \rho(g_0 N)^*$ is unitary and for $m = |G / N|$ and
all $k \in \mathbb{N}$ satisfies $M^{km} = 1$, $M^{km} (M^*)^{km} = 1$, and
$\mathrm{tr}(M^{km} (M^*)^{km}) = d$. -/
theorem steinberg_quotient_unitary_coset_argument {ν : WeakDual ℂ (GroupFunctionAlgebra G)}
    (hν : ν ∈ TauCeti.stateSpace (GroupFunctionAlgebra G)) {N : Subgroup G} [N.Normal] {g₀ : G}
    (hsupp : {x : G | ν (GroupFunctionAlgebra.delta x) ≠ 0} ⊆ g₀ • (N : Set G))
    {d : ℕ} (ρ : (G ⧸ N) →* unitary (Matrix (Fin d) (Fin d) ℂ)) :
    let M : Matrix (Fin d) (Fin d) ℂ :=
      ∑ x : G, ν (GroupFunctionAlgebra.delta x) • (ρ (x : G ⧸ N) : Matrix (Fin d) (Fin d) ℂ)ᴴ
    let m : ℕ := Nat.card (G ⧸ N)
    M = (ρ (g₀ : G ⧸ N) : Matrix (Fin d) (Fin d) ℂ)ᴴ ∧ M ∈ unitary (Matrix (Fin d) (Fin d) ℂ) ∧
      (∀ k : ℕ, M ^ (k * m) = 1) ∧ (∀ k : ℕ, (M ^ (k * m)) * ((Mᴴ) ^ (k * m)) = 1) ∧
      (∀ k : ℕ, Matrix.trace ((M ^ (k * m)) * ((Mᴴ) ^ (k * m))) = (d : ℂ)) := by
  intro M m
  have hterm (x : G) :
      ν (GroupFunctionAlgebra.delta x) • (ρ (x : G ⧸ N) : Matrix (Fin d) (Fin d) ℂ)ᴴ =
        ν (GroupFunctionAlgebra.delta x) • (ρ (g₀ : G ⧸ N) : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    by_cases hx0 : ν (GroupFunctionAlgebra.delta x) = 0
    · simp [hx0]
    · rw [(QuotientGroup.eq.mpr ((mem_leftCoset_iff g₀).mp (hsupp hx0))).symm]
  have hM : M = (ρ (g₀ : G ⧸ N) : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    dsimp only [M]; rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_smul,
      GroupFunctionAlgebra.sum_apply_delta_of_mem_stateSpace hν, one_smul]
  let u : unitary (Matrix (Fin d) (Fin d) ℂ) := (ρ (g₀ : G ⧸ N))⁻¹
  have hM_inv : M = (u : Matrix (Fin d) (Fin d) ℂ) := by
    rw [hM, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, Unitary.star_eq_inv]
  have hpow_m : M ^ m = 1 := by
    rw [hM_inv, ← SubmonoidClass.coe_pow]; dsimp only [u]
    rw [inv_pow, ← map_pow, pow_card_eq_one', map_one, inv_one, OneMemClass.coe_one]
  have hpow_km (k : ℕ) : M ^ (k * m) = 1 := by rw [mul_comm, pow_mul, hpow_m, one_pow]
  have hprod (k : ℕ) : (M ^ (k * m)) * ((Mᴴ) ^ (k * m)) = 1 := by
    rw [← Matrix.conjTranspose_pow, hpow_km k, Matrix.conjTranspose_one, mul_one]
  exact ⟨hM, hM_inv ▸ u.2, hpow_km, hprod,
    fun k ↦ by rw [hprod k, Matrix.trace_one, Fintype.card_fin]⟩

end SteinbergQuotientArgument

/-! ### Freslon's Ergodic Theorem for Random Walks on Duals -/

section FreslonDualErgodic

private lemma norm_unitsHom_eq_one_of_finite {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  have hpow : ((χ g : ℂ)) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos g).ne').mp
    (by rw [← norm_pow, hpow, norm_one])

/-- Every character $\chi : G \to^* \mathbb{C}^\times$ on a finite group $G$ has unit modulus and
defines a state on `MonoidAlgebra ℂ G`. -/
theorem posDefFunctional_unitsHom_mem_stateSpace {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) :
    (∀ g : G, ‖(χ g : ℂ)‖ = 1) ∧ MonoidAlgebra.posDefFunctional (fun g : G ↦ (χ g : ℂ)) ∈
      TauCeti.stateSpace (MonoidAlgebra ℂ G) := by
  have hnorm : ∀ g : G, ‖(χ g : ℂ)‖ = 1 := norm_unitsHom_eq_one_of_finite χ
  refine ⟨hnorm, (MonoidAlgebra.posDefFunctional_mem_stateSpace_iff _).mpr ⟨?_, ?_⟩⟩
  · rw [Group.isPositiveType_iff]; intro n g c
    have hinv (x : G) : (χ x⁻¹ : ℂ) = star (χ x : ℂ) := by
      have hmul : star (χ x : ℂ) * (χ x : ℂ) = 1 := by
        rw [RCLike.star_def, RCLike.conj_mul, hnorm x]; norm_num
      have hmul' : (χ x⁻¹ : ℂ) * (χ x : ℂ) = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      exact mul_right_cancel₀ (Units.ne_zero (χ x)) (hmul'.trans hmul.symm)
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * (χ ((g j)⁻¹ * g i) : ℂ)) =
        star (∑ j : Fin n, c j * (χ (g j) : ℂ)) * (∑ i : Fin n, c i * (χ (g i) : ℂ)) := by
      rw [star_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Units.val_mul, hinv (g j), star_mul]; ring
    have hnn := Complex.nonneg_iff.mp (star_mul_self_nonneg (∑ j : Fin n, c j * (χ (g j) : ℂ)))
    rw [hsum_eq]; exact ⟨hnn.2.symm, hnn.1⟩
  · rw [map_one, Units.val_one]

/-- The sign function on `Multiplicative (ZMod 2)` mapping `0 ↦ 1` and `1 ↦ -1`. -/
def zmodTwoSignFn (x : Multiplicative (ZMod 2)) : ℂ :=
  if Multiplicative.toAdd x = 0 then 1 else -1

theorem zmodTwoSignFn_def : zmodTwoSignFn = fun x : Multiplicative (ZMod 2) ↦
    if Multiplicative.toAdd x = 0 then (1 : ℂ) else -1 := by rfl

@[simp, grind =] theorem zmodTwoSignFn_apply (x : Multiplicative (ZMod 2)) :
    zmodTwoSignFn x = if Multiplicative.toAdd x = 0 then 1 else -1 := by rfl

/-- Group homomorphism packaging `zmodTwoSignFn` as `Multiplicative (ZMod 2) →* ℂˣ`. -/
def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
    { toFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else -1
      map_one' := rfl, map_mul' := by decide }

@[simp, grind =] theorem zmodTwoSignChar_coe (x : Multiplicative (ZMod 2)) :
    (zmodTwoSignChar x : ℂ) = zmodTwoSignFn x := by
  rw [zmodTwoSignFn_apply]
  change ((Units.map (Int.castRingHom ℂ).toMonoidHom
    (if Multiplicative.toAdd x = 0 then (1 : ℤˣ) else -1) : ℂˣ) : ℂ) = _
  split_ifs <;> simp

/-- **Dual Ergodic Subgroup-Strictness Counterexample**: on `Multiplicative (ZMod 2)`,
`zmodTwoSignFn` drives a non-ergodic dual random walk even though no proper subgroup satisfies
$H \neq \perp$ and $H < \top$; instead it coincides with `zmodTwoSignChar` on $H = \top$. -/
theorem erratum_freslon_proper_subgroup_counterexample :
    MonoidAlgebra.posDefFunctional zmodTwoSignFn ∈
        TauCeti.stateSpace (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) ∧
      ¬ IsErgodicWalk (MonoidAlgebra.posDefFunctional zmodTwoSignFn) ∧
      (¬ ∃ H : Subgroup (Multiplicative (ZMod 2)), H ≠ ⊥ ∧ H < ⊤) ∧
      ((⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊥ ∧
        ∀ h : (⊤ : Subgroup (Multiplicative (ZMod 2))),
          zmodTwoSignFn (h : Multiplicative (ZMod 2)) =
            (zmodTwoSignChar (h : Multiplicative (ZMod 2)) : ℂ)) := by
  have hfn_eq : zmodTwoSignFn = fun x : Multiplicative (ZMod 2) ↦ (zmodTwoSignChar x : ℂ) :=
    funext fun x ↦ (zmodTwoSignChar_coe x).symm
  have hmem : MonoidAlgebra.posDefFunctional zmodTwoSignFn ∈
      TauCeti.stateSpace (MonoidAlgebra ℂ (Multiplicative (ZMod 2))) :=
    hfn_eq ▸ (posDefFunctional_unitsHom_mem_stateSpace zmodTwoSignChar).2
  have hnot_erg : ¬ IsErgodicWalk (MonoidAlgebra.posDefFunctional zmodTwoSignFn) := by
    rw [isErgodicWalk_posDefFunctional_iff hmem]; push Not
    exact ⟨Multiplicative.ofAdd 1, by simp, fun h1 ↦ one_ne_zero (congrArg Multiplicative.toAdd h1)⟩
  have hno_proper : ¬ ∃ H : Subgroup (Multiplicative (ZMod 2)), H ≠ ⊥ ∧ H < ⊤ := by
    rintro ⟨H, hne_bot, hlt_top⟩
    have hcardG : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hdvd : Nat.card H ∣ 2 := by have h := H.card_subgroup_dvd_card; rwa [hcardG] at h
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hle2 : Nat.card H ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    interval_cases hcardH : Nat.card H
    · exact hne_bot (Subgroup.eq_bot_of_card_eq H hcardH)
    · exact hlt_top.ne (Subgroup.eq_top_of_card_eq H (hcardH.trans hcardG.symm))
  have htop_ne_bot : (⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊥ := fun htop ↦ by
    have hmem1 : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
      rw [← htop]; trivial
    exact one_ne_zero (congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem1))
  exact ⟨hmem, hnot_erg, hno_proper, htop_ne_bot, fun h ↦ (zmodTwoSignChar_coe h).symm⟩

private lemma coeff_markovSlice_posDefFunctional {G : Type*} [Group G] [Finite G]
    (v : G → ℂ) (a : MonoidAlgebra ℂ G) (g : G) :
    (CStarHopfAlgebra.markovSlice (MonoidAlgebra.posDefFunctional v) a).coeff g =
      a.coeff g * v g := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
      rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, hx, hy, add_mul]
  | single s c =>
      classical
      rw [MonoidAlgebra.markovSlice_posDefFunctional_single, MonoidAlgebra.coeff_single,
        MonoidAlgebra.coeff_single]; by_cases hsg : s = g <;> simp [hsg]

private lemma gns_eigenvector_of_norm_eq_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V ≃ₗᵢ[ℂ] V} {ξ : V} (hξ : ‖ξ‖ = 1)
    (hnorm : ‖⟪ξ, T ξ⟫_ℂ‖ = 1) : T ξ = ⟪ξ, T ξ⟫_ℂ • ξ := by
  set α : ℂ := ⟪ξ, T ξ⟫_ℂ
  have hTξ : ‖T ξ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hξ]
  have hα_conj : α * starRingEnd ℂ α = 1 := by rw [mul_comm, RCLike.conj_mul, hnorm]; norm_num
  have hinner0 : ⟪T ξ - α • ξ, T ξ - α • ξ⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hTξ, hξ, (inner_conj_symm (T ξ) ξ).symm]
    change (1 : ℂ) ^ 2 - α * (starRingEnd ℂ) α - ((starRingEnd ℂ) α * α -
      (starRingEnd ℂ) α * (α * (1 : ℂ) ^ 2)) = 0
    linear_combination -hα_conj
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)

/-- **Freslon's Ergodic Theorem for Random Walks on Finite Dual Groups**: a state
$\varphi \in M_p(\widehat{G})$ on `MonoidAlgebra ℂ G` drives an ergodic walk if and only if no
subgroup $H \neq \perp$ and character $\chi : H \to^* \mathbb{C}^\times$ satisfy
$\varphi(\delta^h) = \chi(h)$ for all $h \in H$. -/
theorem freslon_dual_ergodic_theorem {G : Type*} [Group G] [Finite G]
    {φ : WeakDual ℂ (MonoidAlgebra ℂ G)} (hφ : φ ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G)) :
    IsErgodicWalk φ ↔ ¬ ∃ (H : Subgroup G) (χ : H →* ℂˣ), H ≠ ⊥ ∧
      ∀ h : H, φ (MonoidAlgebra.single (h : G) 1) = (χ h : ℂ) := by
  let u : G → ℂ := fun s ↦ φ (MonoidAlgebra.single s 1)
  have hφ_eq : φ = MonoidAlgebra.posDefFunctional u :=
    (MonoidAlgebra.posDefFunctional_basis_eval φ).symm
  have hu_mem : MonoidAlgebra.posDefFunctional u ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G) :=
    hφ_eq ▸ hφ
  obtain ⟨V, _, _, _, _, ρ, ξ, hξ, -, -, -, hφ_gns⟩ := exists_unitary_gns_of_mem_stateSpace hφ
  have hu_gns (s : G) : u s = ⟪ξ, ρ s ξ⟫_ℂ := by
    simpa [u, MonoidAlgebra.posDefFunctional_single] using
      DFunLike.congr_fun hφ_gns (MonoidAlgebra.single s 1)
  have hu_norm_le (s : G) : ‖u s‖ ≤ 1 := by
    rw [hu_gns s]; calc ‖⟪ξ, ρ s ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖ρ s ξ‖ := norm_inner_le_norm ξ (ρ s ξ)
      _ = 1 := by rw [LinearIsometryEquiv.norm_map, hξ, mul_one]
  refine ⟨fun hErg ⟨H, χ, hH_ne, hagree⟩ ↦ ?_, fun hNoChar ↦ ?_⟩
  · obtain ⟨g, hgH, hg_ne1⟩ : ∃ g ∈ H, g ≠ 1 := by
      by_contra hall; push Not at hall; exact hH_ne ((Subgroup.eq_bot_iff_forall H).mpr hall)
    have hnorm1 : ‖u g‖ = 1 := by
      change ‖φ (MonoidAlgebra.single g 1)‖ = 1
      rw [hagree ⟨g, hgH⟩]; exact norm_unitsHom_eq_one_of_finite χ ⟨g, hgH⟩
    exact hg_ne1 ((isErgodicWalk_posDefFunctional_iff hu_mem).mp (hφ_eq ▸ hErg) g hnorm1)
  · by_contra hNotErg
    rw [isErgodicWalk_iff_not_supportedOnProperQuasiSubgroup_nor_cyclicCoset hφ] at hNotErg
    have hor : IsSupportedOnProperQuasiSubgroup φ ∨
        IsSupportedOnCyclicCosetOfProperQuasiSubgroup φ := by
      by_cases hsub : IsSupportedOnProperQuasiSubgroup φ
      · exact Or.inl hsub
      · exact Or.inr (by_contra fun hcyc ↦ hNotErg ⟨hsub, hcyc⟩)
    rw [isSupportedOnProperQuasiSubgroup_iff,
      isSupportedOnCyclicCosetOfProperQuasiSubgroup_iff] at hor
    rcases hor with ⟨p, hp_ne, hp_sub⟩ | ⟨p₀, p₁, _, hp₁, hne, _, hp₀_gl, hTp₁, d, hd1, hpow_d⟩
    · obtain ⟨hp_gl, hφp⟩ := isSupportedOnQuasiSubgroup_iff.mp hp_sub
      obtain ⟨H, rfl⟩ := MonoidAlgebra.isGroupLikeProj_monoidAlgebra_iff.mp hp_gl
      have hH_ne : H ≠ ⊥ := by rwa [Ne, ← MonoidAlgebra.subgroupProj_eq_one_iff]
      let S_H : Finset G := (Set.toFinite (H : Set G)).toFinset
      have hε_eq : MonoidAlgebra.posDefFunctional 1 (MonoidAlgebra.subgroupProj H) = 1 := by
        rw [← MonoidAlgebra.counitState_eq_posDefFunctional_one]; exact hp_gl.counit_eq_one
      have hdiff0 : (Nat.card H : ℂ)⁻¹ * ∑ g ∈ S_H, (1 - u g) = 0 := by
        have h1 : MonoidAlgebra.posDefFunctional 1 (MonoidAlgebra.subgroupProj H) -
            MonoidAlgebra.posDefFunctional u (MonoidAlgebra.subgroupProj H) = 0 := by
          rw [hε_eq, ← hφ_eq, hφp, sub_self]
        rw [MonoidAlgebra.subgroupProj_def, map_smul, map_smul, map_sum, map_sum] at h1
        simpa only [MonoidAlgebra.posDefFunctional_single, Pi.one_apply, one_mul, smul_eq_mul,
          ← mul_sub, ← Finset.sum_sub_distrib] using h1
      have hsum0 : ∑ g ∈ S_H, (1 - u g) = 0 := (mul_eq_zero.mp hdiff0).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      have hre_sum0 : ∑ g ∈ S_H, (1 - (u g).re) = 0 := by
        simpa [Complex.re_sum] using congrArg Complex.re hsum0
      have hre_nn (g : G) : 0 ≤ 1 - (u g).re := by linarith [Complex.re_le_norm (u g), hu_norm_le g]
      refine hNoChar ⟨H, 1, hH_ne, fun h ↦ ?_⟩
      have hre1 : (u (h : G)).re = 1 := by
        linarith [(Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ hre_nn g).mp hre_sum0
          (h : G) ((Set.Finite.mem_toFinset _).mpr h.2)]
      have hsq : (u (h : G)).re * (u (h : G)).re + (u (h : G)).im * (u (h : G)).im ≤ 1 := by
        have hn : Complex.normSq (u (h : G)) ≤ 1 := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [hu_norm_le (h : G), norm_nonneg (u (h : G))]
        simpa [Complex.normSq_apply] using hn
      have him0 : (u (h : G)).im = 0 := by nlinarith
      exact Complex.ext (by simpa using hre1) (by simpa using him0)
    · have hp₀_ne : p₀ ≠ 1 :=
        (isSupportedOnCyclicCosetOfProperQuasiSubgroup_witness_props hφ hp₁ hne hTp₁ hd1 hpow_d).1
      obtain ⟨H, rfl⟩ := MonoidAlgebra.isGroupLikeProj_monoidAlgebra_iff.mp hp₀_gl
      have hH_ne : H ≠ ⊥ := by rwa [Ne, ← MonoidAlgebra.subgroupProj_eq_one_iff]
      have hpow_p0 : ((stochasticOperator φ) ^ d) (MonoidAlgebra.subgroupProj H) =
          MonoidAlgebra.subgroupProj H := by
        rw [← hTp₁, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hpow_d]
      have hpow_u (h : H) : (u (h : G)) ^ d = 1 := by
        have hslice : CStarHopfAlgebra.markovSlice (MonoidAlgebra.posDefFunctional (u ^ d))
            (MonoidAlgebra.subgroupProj H) = MonoidAlgebra.subgroupProj H := by
          rw [← MonoidAlgebra.posDefFunctional_convPow, ← hφ_eq,
            ← stochasticOperator_eq_markovSlice, ← stochasticOperator_pow_eq_convPow]; exact hpow_p0
        have hc := congrArg (fun a : MonoidAlgebra ℂ G ↦ a.coeff (h : G)) hslice
        rw [coeff_markovSlice_posDefFunctional, MonoidAlgebra.coeff_subgroupProj_of_mem H h.2] at hc
        exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
          (by simpa [Pi.pow_apply] using hc)
      have hnorm_H (h : H) : ‖u (h : G)‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.one_le_iff_ne_zero.mp hd1)).mp
          (by rw [← norm_pow, hpow_u h, norm_one])
      have heig (h : H) : ρ (h : G) ξ = u (h : G) • ξ := by
        rw [hu_gns (h : G)]; exact gns_eigenvector_of_norm_eq_one hξ (hu_gns (h : G) ▸ hnorm_H h)
      have hu_mul (h₁ h₂ : H) : u ((h₁ * h₂ : H) : G) = u (h₁ : G) * u (h₂ : G) := by
        rw [Subgroup.coe_mul, hu_gns ((h₁ : G) * (h₂ : G)), map_mul]
        change ⟪ξ, ρ (h₁ : G) (ρ (h₂ : G) ξ)⟫_ℂ = _
        rw [heig h₂, map_smul, inner_smul_right, ← hu_gns (h₁ : G), mul_comm]
      have hu1 : u 1 = 1 := ((MonoidAlgebra.posDefFunctional_mem_stateSpace_iff u).mp hu_mem).2
      refine hNoChar ⟨H, { toFun := fun h ↦ Units.mk0 (u (h : G)) fun h0 ↦ ?_
                           map_one' := Units.ext hu1
                           map_mul' := fun h₁ h₂ ↦ Units.ext (hu_mul h₁ h₂) }, hH_ne, fun _ ↦ rfl⟩
      have hn := hnorm_H h; rw [h0, norm_zero] at hn; exact zero_ne_one hn

/-- Positive-definite function form of Freslon's Ergodic Theorem on `MonoidAlgebra ℂ G`. -/
theorem freslon_dual_ergodic_theorem_posDefFunctional {G : Type*} [Group G] [Finite G]
    {u : G → ℂ} (hu : MonoidAlgebra.posDefFunctional u ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G)) :
    IsErgodicWalk (MonoidAlgebra.posDefFunctional u) ↔
      ¬ ∃ (H : Subgroup G) (χ : H →* ℂˣ), H ≠ ⊥ ∧ ∀ h : H, u (h : G) = (χ h : ℂ) := by
  simpa [MonoidAlgebra.posDefFunctional_single] using freslon_dual_ergodic_theorem hu

/-- Unitary `Circle`-character formulation of Freslon's Ergodic Theorem on `MonoidAlgebra ℂ G`. -/
theorem freslon_dual_ergodic_theorem_circle {G : Type*} [Group G] [Finite G]
    {φ : WeakDual ℂ (MonoidAlgebra ℂ G)} (hφ : φ ∈ TauCeti.stateSpace (MonoidAlgebra ℂ G)) :
    IsErgodicWalk φ ↔ ¬ ∃ (H : Subgroup G) (χ : H →* Circle), H ≠ ⊥ ∧
      ∀ h : H, φ (MonoidAlgebra.single (h : G) 1) = (χ h : ℂ) := by
  rw [freslon_dual_ergodic_theorem hφ]
  refine not_congr ⟨fun ⟨H, χ, hH_ne, hagree⟩ ↦ ?_, fun ⟨H, χ, hH_ne, hagree⟩ ↦ ?_⟩
  · refine ⟨H, { toFun := fun h ↦ ⟨(χ h : ℂ), ?_⟩, map_one' := Subtype.ext (by simp)
                 map_mul' := fun a b ↦ Subtype.ext (by simp; rfl) }, hH_ne, hagree⟩
    change (χ h : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]; exact norm_unitsHom_eq_one_of_finite χ h
  · exact ⟨H, { toFun := fun h ↦ Units.mk0 (χ h : ℂ) (Circle.coe_ne_zero (χ h))
                map_one' := Units.ext (by simp)
                map_mul' := fun a b ↦ Units.ext (by simp [Circle.coe_mul]) }, hH_ne, hagree⟩
end FreslonDualErgodic

/-! ### Joint Classical and Dual Non-Abelian Instantiations on $S_3$ -/
section SymmThreeInstantiations

/-- The classical uniform functional $|S|^{-1} \sum_{x \in S} f(x)$ on `GroupFunctionAlgebra G`. -/
def uniformFinsetState {G : Type*} [Fintype G] (S : Finset G) :
    WeakDual ℂ (GroupFunctionAlgebra G) := StrongDual.toWeakDual
  (((S.card : ℂ)⁻¹ • ∑ x ∈ S, (GroupFunctionAlgebra.deltaBasis G).coord x).toContinuousLinearMap)

theorem uniformFinsetState_def {G : Type*} [Fintype G] (S : Finset G) :
    uniformFinsetState S = StrongDual.toWeakDual (((S.card : ℂ)⁻¹ •
      ∑ x ∈ S, (GroupFunctionAlgebra.deltaBasis G).coord x).toContinuousLinearMap) := by rfl

@[simp, grind =] theorem uniformFinsetState_apply {G : Type*} [Fintype G] (S : Finset G)
    (f : GroupFunctionAlgebra G) : uniformFinsetState S f = (S.card : ℂ)⁻¹ * ∑ x ∈ S, f x := by
  change ((S.card : ℂ)⁻¹ • ∑ x ∈ S, (GroupFunctionAlgebra.deltaBasis G).coord x) f = _; simp

/-- For nonempty `S : Finset G`, `uniformFinsetState S` is a state with support `(S : Set G)`. -/
theorem uniformFinsetState_mem_stateSpace_and_support {G : Type*} [Group G] [Fintype G]
    {S : Finset G} (hS : S.Nonempty) :
    uniformFinsetState S ∈ TauCeti.stateSpace (GroupFunctionAlgebra G) ∧
      {x : G | uniformFinsetState S (GroupFunctionAlgebra.delta x) ≠ 0} = (S : Set G) := by
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  refine ⟨TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun f hf ↦ ?_, ?_⟩, ?_⟩
  · rw [uniformFinsetState_apply]
    have hinv_nn : (0 : ℂ) ≤ (S.card : ℂ)⁻¹ := by
      have hc : (S.card : ℂ)⁻¹ = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.zero_le_real]; positivity
    exact mul_nonneg hinv_nn (Finset.sum_nonneg fun x _ ↦ GroupFunctionAlgebra.nonneg_iff.mp hf x)
  · rw [uniformFinsetState_apply]
    have hsum : (∑ x ∈ S, (1 : GroupFunctionAlgebra G) x) = (S.card : ℂ) := by simp
    rw [hsum, inv_mul_cancel₀ hcard_ne]
  · ext x; classical
    rw [Set.mem_ofPred_eq, uniformFinsetState_apply]
    have hsum : (∑ y ∈ S, GroupFunctionAlgebra.delta x y) = if x ∈ S then 1 else 0 := by
      simp [GroupFunctionAlgebra.delta_apply]
    rw [hsum]; by_cases hx : x ∈ S <;> simp [hx, hcard_ne]

/-- Lazy transposition-generating state on $S_3$ uniform on $\{1, (0\ 1), (1\ 2)\}$. -/
def symmThreeLazyGenState : WeakDual ℂ (GroupFunctionAlgebra (Equiv.Perm (Fin 3))) :=
  uniformFinsetState {1, Equiv.swap 0 1, Equiv.swap 1 2}
theorem symmThreeLazyGenState_def :
    symmThreeLazyGenState = uniformFinsetState {1, Equiv.swap 0 1, Equiv.swap 1 2} := by rfl

/-- Odd-transposition coset state on $S_3$ uniform on $\{(0\ 1), (1\ 2), (0\ 2)\} = (0\ 1) A_3$. -/
def symmThreeOddCosetState : WeakDual ℂ (GroupFunctionAlgebra (Equiv.Perm (Fin 3))) :=
  uniformFinsetState {Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2}
theorem symmThreeOddCosetState_def : symmThreeOddCosetState =
    uniformFinsetState {Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} := by rfl

private lemma perm_finThree_generated_by_adj_swaps (H : Subgroup (Equiv.Perm (Fin 3)))
    (h01 : Equiv.swap 0 1 ∈ H) (h12 : Equiv.swap 1 2 ∈ H) : H = ⊤ := by
  rw [Subgroup.eq_top_iff' H]; intro σ
  have h02 : Equiv.swap 0 2 ∈ H := by
    have heq : Equiv.swap (0 : Fin 3) 2 =
        Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) := by decide
    exact heq ▸ H.mul_mem h01 (H.mul_mem h12 h01)
  have hall : σ ∈ ({1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} :
        Finset (Equiv.Perm (Fin 3))) := by revert σ; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hall
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [H.one_mem, h01, h12, h02, H.mul_mem h01 h12, H.mul_mem h12 h01]

/-- **Joint Classical and Dual Non-Abelian Instantiations on $S_3$** exhibiting classical and dual
ergodic vs. periodic-coset / character-restricted non-ergodic states on `Equiv.Perm (Fin 3)`. -/
theorem classical_and_dual_symmThree_witnesses :
    (∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ) ∧
    (symmThreeLazyGenState ∈ TauCeti.stateSpace (GroupFunctionAlgebra (Equiv.Perm (Fin 3))) ∧
      symmThreeLazyGenState ≠
        CStarHopfAlgebra.haarState (GroupFunctionAlgebra (Equiv.Perm (Fin 3))) ∧
      IsErgodicWalk symmThreeLazyGenState) ∧
    (symmThreeOddCosetState ∈ TauCeti.stateSpace (GroupFunctionAlgebra (Equiv.Perm (Fin 3))) ∧
      IsIrreducibleWalk symmThreeOddCosetState ∧
      {x : Equiv.Perm (Fin 3) | symmThreeOddCosetState (GroupFunctionAlgebra.delta x) ≠ 0} ⊆
        Equiv.swap (0 : Fin 3) 1 • (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) ∧
      ¬ IsErgodicWalk symmThreeOddCosetState) ∧
    (permThreeHalfCounitHalfHaarState ∈
        TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      IsErgodicWalk permThreeHalfCounitHalfHaarState ∧
      ¬ ∃ (H : Subgroup (Equiv.Perm (Fin 3))) (χ : H →* ℂˣ), H ≠ ⊥ ∧
        ∀ h : H, permThreeHalfCounitHalfHaarState
          (MonoidAlgebra.single (h : Equiv.Perm (Fin 3)) 1) = (χ h : ℂ)) ∧
    (symmThreePermState ∈ TauCeti.stateSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      IsIrreducibleWalk symmThreePermState ∧ ¬ IsErgodicWalk symmThreePermState ∧
      ¬ symmThreeSwapSubgroup.Normal ∧
      ∃ χ : symmThreeSwapSubgroup →* ℂˣ, symmThreeSwapSubgroup ≠ ⊥ ∧ ∀ h : symmThreeSwapSubgroup,
        symmThreePermState (MonoidAlgebra.single (h : Equiv.Perm (Fin 3)) 1) = (χ h : ℂ)) := by
  obtain ⟨hlazy_mem, hlazy_supp⟩ := uniformFinsetState_mem_stateSpace_and_support
    (S := ({1, Equiv.swap 0 1, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3)))) (by simp)
  rw [← symmThreeLazyGenState_def] at hlazy_mem hlazy_supp
  have hlazy_ne_haar : symmThreeLazyGenState ≠
      CStarHopfAlgebra.haarState (GroupFunctionAlgebra (Equiv.Perm (Fin 3))) := fun heq ↦ by
    have h0 : symmThreeLazyGenState (GroupFunctionAlgebra.delta (Equiv.swap 0 2)) = 0 := by
      have hnot : Equiv.swap (0 : Fin 3) 2 ∉
          ({1, Equiv.swap 0 1, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) := by decide
      by_contra hne; have hm : Equiv.swap (0 : Fin 3) 2 ∈
        {x | symmThreeLazyGenState (GroupFunctionAlgebra.delta x) ≠ 0} := hne
      rw [hlazy_supp] at hm; exact hnot hm
    exact haarState_delta_ne_zero (Equiv.swap (0 : Fin 3) 2) (h0 ▸ (DFunLike.congr_fun heq _).symm)
  have hlazy_erg : IsErgodicWalk symmThreeLazyGenState := by
    rw [isErgodicWalk_groupFunctionAlgebra_iff hlazy_mem]
    refine ⟨fun ⟨H, hH_ne, hsub⟩ ↦ ?_, fun ⟨N, _, g, hN_ne, hsub⟩ ↦ ?_⟩
    · rw [hlazy_supp] at hsub
      exact hH_ne (perm_finThree_generated_by_adj_swaps H (hsub (by simp)) (hsub (by simp)))
    · rw [hlazy_supp] at hsub
      have h1_mem : (1 : Equiv.Perm (Fin 3)) ∈ g • (N : Set (Equiv.Perm (Fin 3))) := hsub (by simp)
      have hginv : g⁻¹ ∈ N := by simpa using (mem_leftCoset_iff g).mp h1_mem
      rw [leftCoset_mem_leftCoset N (inv_inv g ▸ N.inv_mem hginv)] at hsub
      exact hN_ne (perm_finThree_generated_by_adj_swaps N (hsub (by simp)) (hsub (by simp)))
  obtain ⟨hodd_mem, hodd_supp⟩ := uniformFinsetState_mem_stateSpace_and_support
    (S := ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))))
    (by simp)
  rw [← symmThreeOddCosetState_def] at hodd_mem hodd_supp
  have hodd_irr : IsIrreducibleWalk symmThreeOddCosetState := by
    rw [isIrreducibleWalk_groupFunctionAlgebra_iff_closure_eq_top hodd_mem, hodd_supp]
    exact perm_finThree_generated_by_adj_swaps _
      (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hodd_coset :
      {x : Equiv.Perm (Fin 3) | symmThreeOddCosetState (GroupFunctionAlgebra.delta x) ≠ 0} ⊆
        Equiv.swap (0 : Fin 3) 1 • (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
    rw [hodd_supp]; intro σ hσ
    rw [mem_leftCoset_iff, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]; revert σ hσ; decide
  have halt_ne_top : alternatingGroup (Fin 3) ≠ ⊤ := fun htop ↦ by
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := by rw [htop]; trivial
    rw [Equiv.Perm.mem_alternatingGroup] at hmem; revert hmem; decide
  have hodd_not_erg : ¬ IsErgodicWalk symmThreeOddCosetState := fun hErg ↦
    ((isErgodicWalk_groupFunctionAlgebra_iff hodd_mem).mp hErg).2
      ⟨alternatingGroup (Fin 3), inferInstance, Equiv.swap 0 1, halt_ne_top, hodd_coset⟩
  obtain ⟨-, hhalf_mem, -, -, hhalf_erg, -, -⟩ := permThreeHalfCounitHalfHaarState_witness
  have hswap_not_norm : ¬ symmThreeSwapSubgroup.Normal := by
    rw [← MonoidAlgebra.subgroupProj_mem_center_iff_normal, ← symmThreeNonCentralQuasiSubgroup_def]
    exact isGroupLikeProj_and_not_central_symmThreeNonCentralQuasiSubgroup.2.2.2
  have hswap_ne_bot : symmThreeSwapSubgroup ≠ ⊥ := fun hbot ↦ by
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
      rw [← hbot, symmThreeSwapSubgroup_def]; exact Subgroup.subset_closure rfl
    rw [Subgroup.mem_bot] at hmem; revert hmem; decide
  let χ_swap : symmThreeSwapSubgroup →* ℂˣ :=
    (Units.map (Int.castRingHom ℂ).toMonoidHom).comp
      (Equiv.Perm.sign.comp symmThreeSwapSubgroup.subtype)
  have hfix2 (σ : Equiv.Perm (Fin 3)) (hσ : σ 2 = 2) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    revert σ hσ; decide
  have hperm_char (h : symmThreeSwapSubgroup) :
      symmThreePermState (MonoidAlgebra.single (h : Equiv.Perm (Fin 3)) 1) = (χ_swap h : ℂ) := by
    have hle : symmThreeSwapSubgroup ≤ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
      rw [symmThreeSwapSubgroup_def, Subgroup.closure_le]; intro τ hτ
      rw [Set.mem_singleton_iff.mp hτ]; change Equiv.swap (0 : Fin 3) 1 2 = 2; decide
    rcases h with ⟨τ, hτ⟩; rcases hfix2 τ (hle hτ) with rfl | rfl
    · have h1 := symmThreePermState_apply_single 1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1; simpa [χ_swap] using h1
    · have hs := symmThreePermState_apply_single (Equiv.swap 0 1)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hs
      have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      simpa [χ_swap, hsign] using hs
  exact ⟨⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩, ⟨hlazy_mem, hlazy_ne_haar, hlazy_erg⟩,
    ⟨hodd_mem, hodd_irr, hodd_coset, hodd_not_erg⟩,
    ⟨hhalf_mem, hhalf_erg, (freslon_dual_ergodic_theorem hhalf_mem).mp hhalf_erg⟩,
    ⟨symmThreePermState_mem_stateSpace, isIrreducibleWalk_symmThreePermState.2,
      isCyclicPartition_symmThreeCyclicPartition.2.2.1, hswap_not_norm, χ_swap, hswap_ne_bot,
      hperm_char⟩⟩
end SymmThreeInstantiations
end Papers.arxiv_2004_01234
