module
/- Source paper attribution (adapted work):
   Authors: K. Mahesh Krishna, P. Sam Johnson.
   Title: "Factorable Weak Operator-Valued Frames", arXiv:2011.05875 (v1),
   https://arxiv.org/abs/2011.05875. Copyright (c) 2020 K. Mahesh Krishna, P. Sam Johnson.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Adaptation notice: this Lean 4 formalization is an AI-generated adaptation of the
   source preprint; no endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2011_05875.DiscreteGroups
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Frames and Group-Like Unitary Systems

Unitary systems and group-like unitary systems on Hilbert spaces, the corresponding phase and
representative mappings $f : \mathrm{group}(\mathcal{U}) \to \mathbb{T}$ and
$\sigma : \mathrm{group}(\mathcal{U}) \to \mathcal{U}$ and their cocycle, associativity, and
permutation properties, unitary representations of group-like unitary systems, left and right
regular representations on $\ell^2(\mathcal{U})$, and the line-804 counterexample for Section 5 of
`arXiv:2011.05875v1` (*Factorable Weak Operator-Valued Frames* by K. Mahesh Krishna and P. Sam
Johnson), formalized under standard Lean axioms. Group-like frame generators and Theorem 5.5 live in
`Papers.arxiv_2011_05875.GroupLikeFrames`, Corollary 5.6 lives in
`Papers.arxiv_2011_05875.GroupLikeCorollaries`, and Theorem 5.5 sharpness, the Corollary 5.6(ii)
counterexample, and the projective Weyl–Pauli witness live in
`Papers.arxiv_2011_05875.GroupLikeExamples`.

## Main declarations

- Unit scalar group and unitary systems: `mem_unitary_iff_norm_eq_one`, `circleEquivUnitary`,
  `IsUnitaryOperatorSystem`, `IsUnitarySystem`, `IsGroupLikeUnitarySystem`, `groupLikeIncl`,
  `groupLikeUnit`, `groupLikePhase`, `groupLikeRep`.
- Corresponding mappings API: `groupLikeMulLeftEquiv`, `groupLikeMulRightEquiv`,
  `groupLikeInvEquiv`, `groupLikeConjInvEquiv`, `groupLikePhase_cocycle`, `groupLikeRep_assoc`,
  `groupLikeRep_incl`, `groupLikePhase_incl`, `groupLikeRep_surjective_sets`,
  `groupLikeRep_injective_maps`, `hasSum_groupLikeRep_mul_iff`, `tsum_groupLikeRep_mul`.
- Unitary representations and regular representations: `IsGroupLikeUnitaryRep`,
  `IsGroupLikeUnitaryRep.map_unit`, `IsGroupLikeUnitaryRep.liftHom`,
  `IsGroupLikeUnitaryRep.isGroupLikeUnitarySystem_range_iff`, `groupLikeLeftRegularOp`,
  `groupLikeLeftRegular`, `isGroupLikeUnitaryRep_leftRegular`, `groupLikeRightRegularOp`,
  `groupLikeRightRegular`, `commute_groupLikeLeftRegularOp_groupLikeRightRegularOp`,
  `l804Counterexample_not_isGroupLike_range`.

## Source correspondence

From `FACTORABLE.tex` Section 5:

- Definition 5.1 and corresponding mappings $f, \sigma$: `IsUnitarySystem`,
  `IsGroupLikeUnitarySystem`, `groupLikePhase`, `groupLikeRep`.
- Proposition 5.2 and reindexing note (line 797): `groupLikePhase_cocycle`,
  `groupLikeRep_assoc`, `groupLikeRep_incl`, `groupLikePhase_incl`,
  `groupLikeRep_surjective_sets`, `groupLikeRep_injective_maps`, `hasSum_groupLikeRep_mul_iff`,
  `tsum_groupLikeRep_mul`.
- Definition 5.3, line 804 remark, and left/right regular representations $\lambda, \rho$:
  `IsGroupLikeUnitaryRep`, `IsGroupLikeUnitaryRep.isGroupLikeUnitarySystem_range_iff`,
  `groupLikeLeftRegular`, `isGroupLikeUnitaryRep_leftRegular`, `groupLikeRightRegular`,
  `l804Counterexample_not_isGroupLike_range`.

## Formalization notes

- Proposition 5.2(i),(iii): uniqueness of the scalar phase map
  $f : \mathrm{group}(\mathcal{U}) \to \mathbb{T}$ assumes `[Nontrivial K]`, since scalar
  phases are non-unique when $K = \{0\}$.
- In the remark following Definition 5.3 (`FACTORABLE.tex`, line 804), $\pi(\mathcal{U})$ is a
  group-like unitary system if and only if $\pi$ is projectively injective
  (`IsGroupLikeUnitaryRep.isGroupLikeUnitarySystem_range_iff`; see
  `l804Counterexample_not_isGroupLike_range`). See `README.md` for details.
-/

public section

namespace Papers.arxiv_2011_05875

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### 1. Unit Phase Group, Unitary Systems, and Corresponding Mappings `f, σ` -/

section UnitarySystems

variable {𝕜 K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- An element $\alpha \in \mathbb{K}$ belongs to `unitary 𝕜` if and only if $\|\alpha\| = 1$. -/
theorem mem_unitary_iff_norm_eq_one {α : 𝕜} : α ∈ unitary 𝕜 ↔ ‖α‖ = 1 := by
  rw [Unitary.mem_iff_star_mul_self, RCLike.star_def, mul_comm, RCLike.mul_conj]
  norm_cast
  exact ⟨fun h ↦ (sq_eq_one_iff.mp h).resolve_right fun hn ↦ by linarith [norm_nonneg α],
    fun h ↦ by rw [h, one_pow]⟩

/-- Every scalar $\alpha$ in `unitary 𝕜` has norm $1$. -/
@[grind =] theorem norm_coe_unitary (α : unitary 𝕜) : ‖(α : 𝕜)‖ = 1 :=
  mem_unitary_iff_norm_eq_one.mp α.2

/-- Canonical multiplicative isomorphism between `Circle` and `unitary ℂ`. -/
def circleEquivUnitary : Circle ≃* unitary ℂ where
  toFun z := ⟨(z : ℂ), mem_unitary_iff_norm_eq_one.mpr (Circle.norm_coe z)⟩
  invFun α := ⟨(α : ℂ), mem_sphere_zero_iff_norm.mpr (norm_coe_unitary α)⟩
  left_inv z := by ext; rfl
  right_inv α := by ext; rfl
  map_mul' z w := by ext; rfl

@[simp, grind =] theorem coe_circleEquivUnitary (z : Circle) :
    ((circleEquivUnitary z : unitary ℂ) : ℂ) = (z : ℂ) := by rfl

@[simp, grind =] theorem coe_circleEquivUnitary_symm (α : unitary ℂ) :
    ((circleEquivUnitary.symm α : Circle) : ℂ) = (α : ℂ) := by rfl

private lemma smul_mul_unitary {A : Type*} [Monoid A] [StarMul A] [MulAction 𝕜 A]
    [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] [StarModule 𝕜 A]
    (α : unitary 𝕜) (x y : unitary A) : (α • x) * y = α • (x * y) := by
  ext
  exact smul_mul_assoc (α : 𝕜) (x : A) (y : A)

private lemma mul_smul_unitary {A : Type*} [Monoid A] [StarMul A] [MulAction 𝕜 A]
    [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] [StarModule 𝕜 A]
    (α : unitary 𝕜) (x y : unitary A) : x * (α • y) = α • (x * y) := by
  ext
  exact mul_smul_comm (α : 𝕜) (x : A) (y : A)

private lemma inv_smul_unitary {A : Type*} [Monoid A] [StarMul A] [MulAction 𝕜 A]
    [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] [StarModule 𝕜 A]
    (α : unitary 𝕜) (x : unitary A) : (α • x)⁻¹ = α⁻¹ • x⁻¹ := by
  rw [← Unitary.star_eq_inv, star_smul, Unitary.star_eq_inv, Unitary.star_eq_inv]

private lemma one_smul_unitary {A : Type*} [Monoid A] [StarMul A] [MulAction 𝕜 A]
    [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] [StarModule 𝕜 A]
    (x : unitary A) : (1 : unitary 𝕜) • x = x := by
  ext
  exact one_smul 𝕜 (x : A)

private lemma mul_smul_action_unitary {A : Type*} [Monoid A] [StarMul A] [MulAction 𝕜 A]
    [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] [StarModule 𝕜 A]
    (α β : unitary 𝕜) (x : unitary A) : (α * β) • x = α • (β • x) := by
  ext
  exact mul_smul (α : 𝕜) (β : 𝕜) (x : A)

private lemma inv_smul_smul_unitary {A : Type*} [Monoid A] [StarMul A] [MulAction 𝕜 A]
    [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 A A] [StarModule 𝕜 A]
    (α : unitary 𝕜) (x : unitary A) : α⁻¹ • (α • x) = x := by
  rw [← mul_smul_action_unitary, inv_mul_cancel, one_smul_unitary]

private lemma smul_unitary_inj [Nontrivial K] {α β : unitary 𝕜} (v : unitary (K →L[𝕜] K))
    (h : α • v = β • v) : α = β := by
  obtain ⟨x, hx⟩ := exists_ne (0 : K)
  have hvx : (v : K →L[𝕜] K) x ≠ 0 := by
    intro h0
    have h1 : (↑(v⁻¹ * v) : K →L[𝕜] K) x = 0 := by
      change (↑(v⁻¹) : K →L[𝕜] K) ((v : K →L[𝕜] K) x) = 0
      rw [h0, map_zero]
    rw [inv_mul_cancel, OneMemClass.coe_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply] at h1
    exact hx h1
  have heq : (α : 𝕜) • (v : K →L[𝕜] K) x = (β : 𝕜) • (v : K →L[𝕜] K) x :=
    congrArg (fun u : unitary (K →L[𝕜] K) ↦ (u : K →L[𝕜] K) x) h
  have hsub : ((α : 𝕜) - (β : 𝕜)) • (v : K →L[𝕜] K) x = 0 := by
    rw [sub_smul, heq, sub_self]
  exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hvx))

/-- Unitary-system predicate on a subset $S \subseteq \mathcal{B}(K)$: $I_K \in S$ and every
operator in $S$ is unitary. -/
def IsUnitaryOperatorSystem (S : Set (K →L[𝕜] K)) : Prop :=
  ContinuousLinearMap.id 𝕜 K ∈ S ∧ S ⊆ (unitary (K →L[𝕜] K) : Set (K →L[𝕜] K))

/-- A subset $\mathcal{U} \subseteq \mathcal{U}(\mathcal{B}(K))$ is a **unitary system** if it
contains the identity operator $1 = I_K$. -/
def IsUnitarySystem (U : Set (unitary (K →L[𝕜] K))) : Prop :=
  (1 : unitary (K →L[𝕜] K)) ∈ U

/-- Definitional equation for `IsUnitarySystem`. -/
theorem isUnitarySystem_def (U : Set (unitary (K →L[𝕜] K))) :
    IsUnitarySystem U = ((1 : unitary (K →L[𝕜] K)) ∈ U) := by rfl

/-- Characterization of `IsUnitarySystem`. -/
@[simp, grind =] theorem isUnitarySystem_iff {U : Set (unitary (K →L[𝕜] K))} :
    IsUnitarySystem U ↔ (1 : unitary (K →L[𝕜] K)) ∈ U := by rfl

/-- Bridge between `IsUnitarySystem U` on `unitary (K →L[𝕜] K)` and `IsUnitaryOperatorSystem` on
its underlying operator image in `K →L[𝕜] K`. -/
theorem isUnitaryOperatorSystem_image_coe_iff {U : Set (unitary (K →L[𝕜] K))} :
    IsUnitaryOperatorSystem (((↑) : unitary (K →L[𝕜] K) → K →L[𝕜] K) '' U) ↔
      IsUnitarySystem U := by
  refine ⟨fun ⟨hid, _⟩ ↦ ?_, fun h1 ↦ ⟨⟨1, h1, rfl⟩, ?_⟩⟩
  · rcases hid with ⟨u, hu, hu_eq⟩
    have hu1 : u = 1 := Subtype.ext hu_eq
    exact isUnitarySystem_iff.mpr (hu1 ▸ hu)
  · rintro _ ⟨u, _, rfl⟩
    exact u.2

/-- A subset $\mathcal{U} \subseteq \mathcal{U}(\mathcal{B}(K))$ is a **group-like unitary system**
if $1 \in \mathcal{U}$, $\mathrm{group}(\mathcal{U}) \subseteq \mathbb{T}\mathcal{U} =
\{\alpha V : \alpha \in \mathbb{T}, V \in \mathcal{U}\}$, and distinct elements $U \ne V$ of
$\mathcal{U}$ have distinct phase orbits $\mathbb{T} U \ne \mathbb{T} V$. -/
def IsGroupLikeUnitarySystem (U : Set (unitary (K →L[𝕜] K))) : Prop :=
  IsUnitarySystem U ∧
    (∀ g ∈ Subgroup.closure U, ∃ α : unitary 𝕜, ∃ v ∈ U, g = α • v) ∧
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      {α • u | α : unitary 𝕜} ≠ {α • v | α : unitary 𝕜})

/-- Definitional equation for `IsGroupLikeUnitarySystem`. -/
theorem isGroupLikeUnitarySystem_def (U : Set (unitary (K →L[𝕜] K))) :
    IsGroupLikeUnitarySystem U =
      (IsUnitarySystem U ∧
        (∀ g ∈ Subgroup.closure U, ∃ α : unitary 𝕜, ∃ v ∈ U, g = α • v) ∧
        (∀ u ∈ U, ∀ v ∈ U, u ≠ v →
          {α • u | α : unitary 𝕜} ≠ {α • v | α : unitary 𝕜})) := by rfl

/-- Equivalent characterization of phase-orbit separation (`𝕋 u ≠ 𝕋 v` for `u ≠ v`) via
projective independence (`α • u = v → u = v` for `u, v ∈ U`). -/
theorem phaseOrbit_ne_iff_smul_eq_imp_eq {U : Set (unitary (K →L[𝕜] K))} :
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → {α • u | α : unitary 𝕜} ≠ {α • v | α : unitary 𝕜}) ↔
      (∀ u ∈ U, ∀ v ∈ U, ∀ α : unitary 𝕜, α • u = v → u = v) := by
  refine ⟨fun h u hu v hv α huv ↦ by_contra fun hne ↦ h u hu v hv hne ?_,
    fun h u hu v hv hne horb ↦ hne ?_⟩
  · ext w
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨β, rfl⟩
      exact ⟨β * α⁻¹, by rw [← huv, mul_smul_action_unitary, inv_smul_smul_unitary]⟩
    · rintro ⟨β, rfl⟩
      exact ⟨β * α, by rw [← huv, mul_smul_action_unitary]⟩
  · have hv_mem : v ∈ {α • v | α : unitary 𝕜} := ⟨1, one_smul_unitary v⟩
    rw [← horb] at hv_mem
    rcases hv_mem with ⟨α, hα⟩
    exact h u hu v hv α hα

/-- Characterization of `IsGroupLikeUnitarySystem` via `α • u = v → u = v` on `U`. -/
theorem isGroupLikeUnitarySystem_iff_smul_eq_imp {U : Set (unitary (K →L[𝕜] K))} :
    IsGroupLikeUnitarySystem U ↔
      IsUnitarySystem U ∧
        (∀ g ∈ Subgroup.closure U, ∃ α : unitary 𝕜, ∃ v ∈ U, g = α • v) ∧
        (∀ u ∈ U, ∀ v ∈ U, ∀ α : unitary 𝕜, α • u = v → u = v) := by
  rw [isGroupLikeUnitarySystem_def, phaseOrbit_ne_iff_smul_eq_imp_eq]

/-- If $\alpha \cdot u = v$ for $u, v \in \mathcal{U}$ in a group-like unitary system, then
$u = v$. -/
theorem IsGroupLikeUnitarySystem.eq_of_smul_eq {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) {u v : unitary (K →L[𝕜] K)} (hu : u ∈ U) (hv : v ∈ U)
    {α : unitary 𝕜} (h : α • u = v) : u = v :=
  (phaseOrbit_ne_iff_smul_eq_imp_eq.mp hU.2.2) u hu v hv α h

/-- Inclusion of $\mathcal{U}$ into the generated group $\mathrm{group}(\mathcal{U}) =
\mathrm{Subgroup.closure}(\mathcal{U})$. -/
def groupLikeIncl {U : Set (unitary (K →L[𝕜] K))} (u : ↥U) : Subgroup.closure U :=
  ⟨u.1, Subgroup.subset_closure u.2⟩

@[simp, grind =] theorem coe_groupLikeIncl {U : Set (unitary (K →L[𝕜] K))} (u : ↥U) :
    (groupLikeIncl u : unitary (K →L[𝕜] K)) = u.1 := by rfl

/-- The distinguished identity element $I \in \mathcal{U}$ of a group-like unitary system. -/
noncomputable def groupLikeUnit {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) : ↥U :=
  ⟨1, hU.1⟩

@[simp, grind =] theorem coe_groupLikeUnit {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) :
    (groupLikeUnit hU : unitary (K →L[𝕜] K)) = 1 := by rfl

@[simp, grind =] theorem groupLikeIncl_unit {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) :
    groupLikeIncl (groupLikeUnit hU) = 1 := by rfl

private lemma exists_decomp_of_isGroupLike {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) :
    ∃ p : unitary 𝕜 × ↥U, (g : unitary (K →L[𝕜] K)) = p.1 • (p.2 : unitary (K →L[𝕜] K)) := by
  obtain ⟨α, v, hv, hgv⟩ := hU.2.1 g.1 g.2
  exact ⟨(α, ⟨v, hv⟩), hgv⟩

private noncomputable def groupLikeDecompPair {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) : unitary 𝕜 × ↥U :=
  Classical.choose (exists_decomp_of_isGroupLike hU g)

/-- Corresponding phase mapping $f : \mathrm{group}(\mathcal{U}) \to \mathbb{T}$ (`unitary 𝕜`)
associated to a group-like unitary system $\mathcal{U}$, satisfying $g = f(g) \sigma(g)$. -/
noncomputable def groupLikePhase {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) : unitary 𝕜 :=
  (groupLikeDecompPair hU g).1

/-- Corresponding representative mapping $\sigma : \mathrm{group}(\mathcal{U}) \to \mathcal{U}$
associated to a group-like unitary system $\mathcal{U}$, satisfying $g = f(g) \sigma(g)$. -/
noncomputable def groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) : ↥U :=
  (groupLikeDecompPair hU g).2

/-- Fundamental factorization $g = f(g) \sigma(g)$ for every $g \in \mathrm{group}(\mathcal{U})$,
commuting the diagram $\mathrm{group}(\mathcal{U}) \to \mathbb{T} \times \mathcal{U} \to
\mathbb{T}\mathcal{U}$. -/
theorem groupLikePhase_smul_groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) :
    groupLikePhase hU g • (groupLikeRep hU g : unitary (K →L[𝕜] K)) =
      (g : unitary (K →L[𝕜] K)) :=
  (Classical.choose_spec (exists_decomp_of_isGroupLike hU g)).symm

/-- Uniqueness of the representative $\sigma(g) \in \mathcal{U}$ in any decomposition
$g = \alpha \cdot v$ with $\alpha \in \mathbb{T}$ and $v \in \mathcal{U}$. -/
theorem eq_groupLikeRep_of_eq_smul {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) {g : Subgroup.closure U} {α : unitary 𝕜} {v : ↥U}
    (hg : (g : unitary (K →L[𝕜] K)) = α • (v : unitary (K →L[𝕜] K))) :
    groupLikeRep hU g = v := by
  have h1 := (groupLikePhase_smul_groupLikeRep hU g).trans hg
  have h2 : (α⁻¹ * groupLikePhase hU g) • (groupLikeRep hU g : unitary (K →L[𝕜] K)) =
      (v : unitary (K →L[𝕜] K)) := by
    rw [mul_smul_action_unitary, h1, inv_smul_smul_unitary]
  exact Subtype.ext (hU.eq_of_smul_eq (groupLikeRep hU g).2 v.2 h2)

/-- Existence and uniqueness of $(\alpha, v) \in \mathbb{T} \times \mathcal{U}$ satisfying
$g = \alpha \cdot v$ on a nontrivial Hilbert space $K$. -/
theorem existsUnique_phase_and_rep [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) :
    ∃! p : unitary 𝕜 × ↥U, (g : unitary (K →L[𝕜] K)) = p.1 • (p.2 : unitary (K →L[𝕜] K)) := by
  refine ⟨(groupLikePhase hU g, groupLikeRep hU g),
    (groupLikePhase_smul_groupLikeRep hU g).symm, ?_⟩
  rintro ⟨α, v⟩ hgv
  have hv : groupLikeRep hU g = v := eq_groupLikeRep_of_eq_smul hU hgv
  subst hv
  have hα : α = groupLikePhase hU g :=
    smul_unitary_inj (groupLikeRep hU g : unitary (K →L[𝕜] K))
      (hgv.symm.trans (groupLikePhase_smul_groupLikeRep hU g).symm)
  exact Prod.ext hα rfl

/-- Joint uniqueness of both $f(g)$ and $\sigma(g)$ on a nontrivial Hilbert space $K$: if
$g = \alpha \cdot v$, then $f(g) = \alpha$ and $\sigma(g) = v$. -/
theorem eq_groupLikePhase_and_groupLikeRep_of_eq_smul [Nontrivial K]
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U)
    {g : Subgroup.closure U} {α : unitary 𝕜} {v : ↥U}
    (hg : (g : unitary (K →L[𝕜] K)) = α • (v : unitary (K →L[𝕜] K))) :
    groupLikePhase hU g = α ∧ groupLikeRep hU g = v := by
  have huniq : (groupLikePhase hU g, groupLikeRep hU g) = (α, v) :=
    (existsUnique_phase_and_rep hU g).unique
      (y₁ := (groupLikePhase hU g, groupLikeRep hU g)) (y₂ := (α, v))
      (groupLikePhase_smul_groupLikeRep hU g).symm hg
  exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩

/-- Injectivity of the combined corresponding-mappings pair $g \mapsto (f(g), \sigma(g))$. -/
theorem injective_groupLikePhase_prod_groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) :
    Function.Injective (fun g : Subgroup.closure U ↦ (groupLikePhase hU g, groupLikeRep hU g)) := by
  intro g₁ g₂ h
  dsimp only at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  apply Subtype.ext
  rw [← groupLikePhase_smul_groupLikeRep hU g₁, ← groupLikePhase_smul_groupLikeRep hU g₂, h1, h2]

/-! ### 2. Fundamental Properties of Corresponding Mappings `f, σ` -/

/-- On elements $u \in \mathcal{U}$, $\sigma(u) = u$. -/
@[simp, grind =] theorem groupLikeRep_incl {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    groupLikeRep hU (groupLikeIncl u) = u :=
  eq_groupLikeRep_of_eq_smul hU (α := 1) (by rw [coe_groupLikeIncl, one_smul_unitary])

/-- On elements $u \in \mathcal{U}$, $f(u) = 1$ when $K$ is nontrivial. -/
@[simp, grind =] theorem groupLikePhase_incl [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    groupLikePhase hU (groupLikeIncl u) = 1 :=
  (eq_groupLikePhase_and_groupLikeRep_of_eq_smul hU (α := 1) (v := u)
    (by rw [coe_groupLikeIncl, one_smul_unitary])).1

/-- Evaluation of $\sigma$ at $1 \in \mathrm{group}(\mathcal{U})$ returns `groupLikeUnit hU`. -/
@[simp, grind =] theorem groupLikeRep_one {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) :
    groupLikeRep hU 1 = groupLikeUnit hU := by
  rw [← groupLikeIncl_unit hU, groupLikeRep_incl]

/-- Evaluation of $f$ at $1 \in \mathrm{group}(\mathcal{U})$ is $1$ when $K$ is nontrivial. -/
@[simp, grind =] theorem groupLikePhase_one [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) :
    groupLikePhase hU 1 = 1 := by
  rw [← groupLikeIncl_unit hU, groupLikePhase_incl]

private lemma coe_incl_groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) :
    (groupLikeIncl (groupLikeRep hU g) : unitary (K →L[𝕜] K)) =
      (groupLikePhase hU g)⁻¹ • (g : unitary (K →L[𝕜] K)) := by
  rw [coe_groupLikeIncl, ← groupLikePhase_smul_groupLikeRep hU g, inv_smul_smul_unitary]

private lemma coe_mul_incl_groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u g : Subgroup.closure U) :
    ((u * groupLikeIncl (groupLikeRep hU g) : Subgroup.closure U) : unitary (K →L[𝕜] K)) =
      ((groupLikePhase hU g)⁻¹ * groupLikePhase hU (u * g)) •
        (groupLikeRep hU (u * g) : unitary (K →L[𝕜] K)) := by
  change (u : unitary (K →L[𝕜] K)) * (groupLikeIncl (groupLikeRep hU g) : unitary (K →L[𝕜] K)) = _
  rw [coe_incl_groupLikeRep, mul_smul_unitary]
  change (groupLikePhase hU g)⁻¹ • ((u * g : Subgroup.closure U) : unitary (K →L[𝕜] K)) = _
  rw [← groupLikePhase_smul_groupLikeRep hU (u * g), mul_smul_action_unitary]

private lemma coe_incl_groupLikeRep_mul {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g w : Subgroup.closure U) :
    ((groupLikeIncl (groupLikeRep hU g) * w : Subgroup.closure U) : unitary (K →L[𝕜] K)) =
      ((groupLikePhase hU g)⁻¹ * groupLikePhase hU (g * w)) •
        (groupLikeRep hU (g * w) : unitary (K →L[𝕜] K)) := by
  change (groupLikeIncl (groupLikeRep hU g) : unitary (K →L[𝕜] K)) * (w : unitary (K →L[𝕜] K)) = _
  rw [coe_incl_groupLikeRep, smul_mul_unitary]
  change (groupLikePhase hU g)⁻¹ • ((g * w : Subgroup.closure U) : unitary (K →L[𝕜] K)) = _
  rw [← groupLikePhase_smul_groupLikeRep hU (g * w), mul_smul_action_unitary]

private lemma coe_inv_incl_groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) :
    (((groupLikeIncl (groupLikeRep hU g))⁻¹ : Subgroup.closure U) : unitary (K →L[𝕜] K)) =
      (groupLikePhase hU g * groupLikePhase hU g⁻¹) •
        (groupLikeRep hU g⁻¹ : unitary (K →L[𝕜] K)) := by
  change ((groupLikeIncl (groupLikeRep hU g) : unitary (K →L[𝕜] K)))⁻¹ = _
  rw [coe_incl_groupLikeRep, inv_smul_unitary, inv_inv]
  change groupLikePhase hU g • ((g⁻¹ : Subgroup.closure U) : unitary (K →L[𝕜] K)) = _
  rw [← groupLikePhase_smul_groupLikeRep hU g⁻¹, mul_smul_action_unitary]

private lemma coe_mul_inv_incl_groupLikeRep_mul {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (w g v : Subgroup.closure U) :
    ((w * (groupLikeIncl (groupLikeRep hU g))⁻¹ * v : Subgroup.closure U) :
        unitary (K →L[𝕜] K)) =
      (groupLikePhase hU g * groupLikePhase hU (w * g⁻¹ * v)) •
        (groupLikeRep hU (w * g⁻¹ * v) : unitary (K →L[𝕜] K)) := by
  change (w : unitary (K →L[𝕜] K)) *
      ((groupLikeIncl (groupLikeRep hU g) : unitary (K →L[𝕜] K)))⁻¹ *
      (v : unitary (K →L[𝕜] K)) = _
  rw [coe_incl_groupLikeRep, inv_smul_unitary, inv_inv, mul_smul_unitary, smul_mul_unitary]
  change groupLikePhase hU g •
    ((w * g⁻¹ * v : Subgroup.closure U) : unitary (K →L[𝕜] K)) = _
  rw [← groupLikePhase_smul_groupLikeRep hU (w * g⁻¹ * v), mul_smul_action_unitary]

/-- Right-absorption identity $\sigma(u \sigma(g)) = \sigma(u g)$ for all
$u, g \in \mathrm{group}(\mathcal{U})$. -/
@[simp, grind =] theorem groupLikeRep_mul_incl_groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u g : Subgroup.closure U) :
    groupLikeRep hU (u * groupLikeIncl (groupLikeRep hU g)) = groupLikeRep hU (u * g) :=
  eq_groupLikeRep_of_eq_smul hU (coe_mul_incl_groupLikeRep hU u g)

/-- Left-absorption identity $\sigma(\sigma(g) w) = \sigma(g w)$ for all
$g, w \in \mathrm{group}(\mathcal{U})$. -/
@[simp, grind =] theorem groupLikeRep_incl_groupLikeRep_mul {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g w : Subgroup.closure U) :
    groupLikeRep hU (groupLikeIncl (groupLikeRep hU g) * w) = groupLikeRep hU (g * w) :=
  eq_groupLikeRep_of_eq_smul hU (coe_incl_groupLikeRep_mul hU g w)

/-- Inverse-absorption identity $\sigma(\sigma(g)^{-1}) = \sigma(g^{-1})$ for all
$g \in \mathrm{group}(\mathcal{U})$. -/
@[simp, grind =] theorem groupLikeRep_inv_incl_groupLikeRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) :
    groupLikeRep hU (groupLikeIncl (groupLikeRep hU g))⁻¹ = groupLikeRep hU g⁻¹ :=
  eq_groupLikeRep_of_eq_smul hU (coe_inv_incl_groupLikeRep hU g)

/-- Two-sided inverse-absorption identity $\sigma(w \sigma(g)^{-1} v) = \sigma(w g^{-1} v)$ for all
$w, g, v \in \mathrm{group}(\mathcal{U})$. -/
@[simp, grind =] theorem groupLikeRep_mul_inv_incl_groupLikeRep_mul {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (w g v : Subgroup.closure U) :
    groupLikeRep hU (w * (groupLikeIncl (groupLikeRep hU g))⁻¹ * v) =
      groupLikeRep hU (w * g⁻¹ * v) :=
  eq_groupLikeRep_of_eq_smul hU (coe_mul_inv_incl_groupLikeRep_mul hU w g v)

/-- Right-absorption cocycle identity $f(u \sigma(g)) f(g) = f(u g)$ on a nontrivial Hilbert
space $K$. -/
theorem groupLikePhase_mul_incl_groupLikeRep [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u g : Subgroup.closure U) :
    groupLikePhase hU (u * groupLikeIncl (groupLikeRep hU g)) * groupLikePhase hU g =
      groupLikePhase hU (u * g) := by
  have h := (eq_groupLikePhase_and_groupLikeRep_of_eq_smul hU (coe_mul_incl_groupLikeRep hU u g)).1
  rw [h, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Left-absorption cocycle identity $f(\sigma(g) w) f(g) = f(g w)$ on a nontrivial Hilbert
space $K$. -/
theorem groupLikePhase_incl_groupLikeRep_mul [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g w : Subgroup.closure U) :
    groupLikePhase hU (groupLikeIncl (groupLikeRep hU g) * w) * groupLikePhase hU g =
      groupLikePhase hU (g * w) := by
  have h := (eq_groupLikePhase_and_groupLikeRep_of_eq_smul hU (coe_incl_groupLikeRep_mul hU g w)).1
  rw [h, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Inverse phase identity $f(\sigma(g)^{-1}) = f(g) f(g^{-1})$ on a nontrivial Hilbert space
$K$. -/
theorem groupLikePhase_inv_incl_groupLikeRep [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (g : Subgroup.closure U) :
    groupLikePhase hU (groupLikeIncl (groupLikeRep hU g))⁻¹ =
      groupLikePhase hU g * groupLikePhase hU g⁻¹ :=
  (eq_groupLikePhase_and_groupLikeRep_of_eq_smul hU (coe_inv_incl_groupLikeRep hU g)).1

/-- Cocycle identity $f(u \sigma(v w)) f(v w) = f(\sigma(u v) w) f(u v)$ for all
$u, v, w \in \mathrm{group}(\mathcal{U})$ on a nontrivial Hilbert space $K$. -/
theorem groupLikePhase_cocycle [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u v w : Subgroup.closure U) :
    groupLikePhase hU (u * groupLikeIncl (groupLikeRep hU (v * w))) *
        groupLikePhase hU (v * w) =
      groupLikePhase hU (groupLikeIncl (groupLikeRep hU (u * v)) * w) *
        groupLikePhase hU (u * v) := by
  rw [groupLikePhase_mul_incl_groupLikeRep, groupLikePhase_incl_groupLikeRep_mul, mul_assoc]

/-- Associativity identity $\sigma(u \sigma(v w)) = \sigma(\sigma(u v) w)$ for all
$u, v, w \in \mathrm{group}(\mathcal{U})$. -/
theorem groupLikeRep_assoc {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u v w : Subgroup.closure U) :
    groupLikeRep hU (u * groupLikeIncl (groupLikeRep hU (v * w))) =
      groupLikeRep hU (groupLikeIncl (groupLikeRep hU (u * v)) * w) := by
  rw [groupLikeRep_mul_incl_groupLikeRep, groupLikeRep_incl_groupLikeRep_mul, mul_assoc]

/-- Left projective translation permutation $u \mapsto \sigma(v u)$ on $\mathcal{U}$ for
$v \in \mathrm{group}(\mathcal{U})$. -/
noncomputable def groupLikeMulLeftEquiv {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v : Subgroup.closure U) : Equiv.Perm ↥U where
  toFun u := groupLikeRep hU (v * groupLikeIncl u)
  invFun u := groupLikeRep hU (v⁻¹ * groupLikeIncl u)
  left_inv u := by simp
  right_inv u := by simp

@[simp, grind =] theorem groupLikeMulLeftEquiv_apply {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v : Subgroup.closure U) (u : ↥U) :
    groupLikeMulLeftEquiv hU v u = groupLikeRep hU (v * groupLikeIncl u) := by rfl

@[simp, grind =] theorem groupLikeMulLeftEquiv_symm_apply {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v : Subgroup.closure U) (u : ↥U) :
    (groupLikeMulLeftEquiv hU v).symm u = groupLikeRep hU (v⁻¹ * groupLikeIncl u) := by rfl

/-- Right projective translation permutation $u \mapsto \sigma(u v)$ on $\mathcal{U}$ for
$v \in \mathrm{group}(\mathcal{U})$. -/
noncomputable def groupLikeMulRightEquiv {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v : Subgroup.closure U) : Equiv.Perm ↥U where
  toFun u := groupLikeRep hU (groupLikeIncl u * v)
  invFun u := groupLikeRep hU (groupLikeIncl u * v⁻¹)
  left_inv u := by simp [mul_assoc]
  right_inv u := by simp [mul_assoc]

@[simp, grind =] theorem groupLikeMulRightEquiv_apply {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v : Subgroup.closure U) (u : ↥U) :
    groupLikeMulRightEquiv hU v u = groupLikeRep hU (groupLikeIncl u * v) := by rfl

@[simp, grind =] theorem groupLikeMulRightEquiv_symm_apply {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v : Subgroup.closure U) (u : ↥U) :
    (groupLikeMulRightEquiv hU v).symm u = groupLikeRep hU (groupLikeIncl u * v⁻¹) := by rfl

/-- Projective inversion permutation $u \mapsto \sigma(u^{-1})$ on $\mathcal{U}$. -/
noncomputable def groupLikeInvEquiv {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) : Equiv.Perm ↥U where
  toFun u := groupLikeRep hU (groupLikeIncl u)⁻¹
  invFun u := groupLikeRep hU (groupLikeIncl u)⁻¹
  left_inv u := by simp
  right_inv u := by simp

@[simp, grind =] theorem groupLikeInvEquiv_apply {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    groupLikeInvEquiv hU u = groupLikeRep hU (groupLikeIncl u)⁻¹ := by rfl

/-- Two-sided projective inversion permutation $u \mapsto \sigma(v u^{-1} w)$ on $\mathcal{U}$ for
$v, w \in \mathrm{group}(\mathcal{U})$. -/
noncomputable def groupLikeConjInvEquiv {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v w : Subgroup.closure U) : Equiv.Perm ↥U where
  toFun u := groupLikeRep hU (v * (groupLikeIncl u)⁻¹ * w)
  invFun u := groupLikeRep hU (w * (groupLikeIncl u)⁻¹ * v)
  left_inv u := by
    change groupLikeRep hU
      (w * (groupLikeIncl (groupLikeRep hU (v * (groupLikeIncl u)⁻¹ * w)))⁻¹ * v) = u
    rw [groupLikeRep_mul_inv_incl_groupLikeRep_mul]
    calc groupLikeRep hU (w * (v * (groupLikeIncl u)⁻¹ * w)⁻¹ * v)
        = groupLikeRep hU (groupLikeIncl u) := by
            congr 1
            group
      _ = u := groupLikeRep_incl hU u
  right_inv u := by
    change groupLikeRep hU
      (v * (groupLikeIncl (groupLikeRep hU (w * (groupLikeIncl u)⁻¹ * v)))⁻¹ * w) = u
    rw [groupLikeRep_mul_inv_incl_groupLikeRep_mul]
    calc groupLikeRep hU (v * (w * (groupLikeIncl u)⁻¹ * v)⁻¹ * w)
        = groupLikeRep hU (groupLikeIncl u) := by
            congr 1
            group
      _ = u := groupLikeRep_incl hU u

@[simp, grind =] theorem groupLikeConjInvEquiv_apply {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v w : Subgroup.closure U) (u : ↥U) :
    groupLikeConjInvEquiv hU v w u = groupLikeRep hU (v * (groupLikeIncl u)⁻¹ * w) := by rfl

/-- Surjectivity onto $\mathcal{U}$ of the projective translation and inversion families for fixed
$v, w \in \mathrm{group}(\mathcal{U})$. -/
theorem groupLikeRep_surjective_sets {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v w : Subgroup.closure U) :
    {groupLikeRep hU (groupLikeIncl u * v) | u : ↥U} = Set.univ ∧
      {groupLikeRep hU (v * (groupLikeIncl u)⁻¹) | u : ↥U} = Set.univ ∧
      {groupLikeRep hU (v * (groupLikeIncl u)⁻¹ * w) | u : ↥U} = Set.univ ∧
      {groupLikeRep hU (v⁻¹ * groupLikeIncl u) | u : ↥U} = Set.univ ∧
      {groupLikeRep hU (v * groupLikeIncl u) | u : ↥U} = Set.univ := by
  refine ⟨Set.range_eq_univ.mpr (groupLikeMulRightEquiv hU v).surjective, ?_,
    Set.range_eq_univ.mpr (groupLikeConjInvEquiv hU v w).surjective,
    Set.range_eq_univ.mpr (groupLikeMulLeftEquiv hU v⁻¹).surjective,
    Set.range_eq_univ.mpr (groupLikeMulLeftEquiv hU v).surjective⟩
  exact Set.range_eq_univ.mpr fun y ↦
    ⟨(groupLikeConjInvEquiv hU v 1).symm y, by
      have hy := (groupLikeConjInvEquiv hU v 1).apply_symm_apply y
      rwa [groupLikeConjInvEquiv_apply, mul_one] at hy⟩

/-- Injectivity of all seven projective translation and inversion self-maps of $\mathcal{U}$ for
fixed $v, w \in \mathcal{U}$. -/
theorem groupLikeRep_injective_maps {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (v w : ↥U) :
    Function.Injective (fun u : ↥U ↦ groupLikeRep hU (groupLikeIncl v * groupLikeIncl u)) ∧
      Function.Injective (fun u : ↥U ↦ groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) ∧
      Function.Injective
        (fun u : ↥U ↦ groupLikeRep hU (groupLikeIncl u * (groupLikeIncl v)⁻¹)) ∧
      Function.Injective
        (fun u : ↥U ↦ groupLikeRep hU ((groupLikeIncl v)⁻¹ * groupLikeIncl u)) ∧
      Function.Injective
        (fun u : ↥U ↦ groupLikeRep hU (groupLikeIncl v * (groupLikeIncl u)⁻¹)) ∧
      Function.Injective
        (fun u : ↥U ↦ groupLikeRep hU ((groupLikeIncl u)⁻¹ * groupLikeIncl v)) ∧
      Function.Injective (fun u : ↥U ↦
        groupLikeRep hU (groupLikeIncl v * (groupLikeIncl u)⁻¹ * groupLikeIncl w)) := by
  refine ⟨(groupLikeMulLeftEquiv hU (groupLikeIncl v)).injective,
    (groupLikeMulRightEquiv hU (groupLikeIncl v)).injective,
    (groupLikeMulRightEquiv hU (groupLikeIncl v)⁻¹).injective,
    (groupLikeMulLeftEquiv hU (groupLikeIncl v)⁻¹).injective,
    ?_, ?_, (groupLikeConjInvEquiv hU (groupLikeIncl v) (groupLikeIncl w)).injective⟩
  · intro u₁ u₂ h
    exact (groupLikeConjInvEquiv hU (groupLikeIncl v) 1).injective (by
      simpa only [groupLikeConjInvEquiv_apply, mul_one] using h)
  · intro u₁ u₂ h
    exact (groupLikeConjInvEquiv hU 1 (groupLikeIncl v)).injective (by
      simpa only [groupLikeConjInvEquiv_apply, one_mul] using h)

/-- Unconditional `HasSum` invariance under $u \mapsto \sigma(v u)$ for any
$v \in \mathrm{group}(\mathcal{U})$. -/
theorem hasSum_groupLikeRep_mul_iff {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U)
    (v : Subgroup.closure U) {x : ↥U → E} {s : E} :
    HasSum (fun u : ↥U ↦ x (groupLikeRep hU (v * groupLikeIncl u))) s ↔ HasSum x s :=
  (groupLikeMulLeftEquiv hU v).hasSum_iff

/-- Unconditional `tsum` invariance $\sum_{u \in \mathcal{U}} x_{\sigma(v u)} =
\sum_{u \in \mathcal{U}} x_u$ for any $v \in \mathrm{group}(\mathcal{U})$. -/
theorem tsum_groupLikeRep_mul {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U)
    (v : Subgroup.closure U) (x : ↥U → E) :
    (∑' u : ↥U, x (groupLikeRep hU (v * groupLikeIncl u))) = ∑' u : ↥U, x u :=
  Equiv.tsum_eq (groupLikeMulLeftEquiv hU v) x

end UnitarySystems

/-! ### 3. Unitary Representations and Regular Representations `λ, ρ` on `ℓ²(U)` -/

section UnitaryRepresentations

variable {𝕜 K H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A mapping $\pi : \mathcal{U} \to \mathcal{U}(\mathcal{B}(H))$ is a **unitary representation**
of a group-like unitary system $\mathcal{U}$ on $H$ if $\pi$ is injective and satisfies
$\pi(u) \pi(v) = f(u v) \pi(\sigma(u v))$ and $\pi(u)^{-1} = f(u^{-1}) \pi(\sigma(u^{-1}))$ for all
$u, v \in \mathcal{U}$. -/
def IsGroupLikeUnitaryRep {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (π : ↥U → unitary (H →L[𝕜] H)) : Prop :=
  Function.Injective π ∧
    (∀ u v : ↥U,
      π u * π v =
        groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) •
          π (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))) ∧
    (∀ u : ↥U,
      (π u)⁻¹ =
        groupLikePhase hU (groupLikeIncl u)⁻¹ •
          π (groupLikeRep hU (groupLikeIncl u)⁻¹))

/-- Definitional equation for `IsGroupLikeUnitaryRep`. -/
theorem isGroupLikeUnitaryRep_def {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (π : ↥U → unitary (H →L[𝕜] H)) :
    IsGroupLikeUnitaryRep hU π =
      (Function.Injective π ∧
        (∀ u v : ↥U,
          π u * π v =
            groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) •
              π (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))) ∧
        (∀ u : ↥U,
          (π u)⁻¹ =
            groupLikePhase hU (groupLikeIncl u)⁻¹ •
              π (groupLikeRep hU (groupLikeIncl u)⁻¹))) := by rfl

private lemma map_unit_of_mul_law [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) {π : ↥U → unitary (H →L[𝕜] H)}
    (hmul : ∀ u v : ↥U, π u * π v =
      groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) •
        π (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))) :
    π (groupLikeUnit hU) = 1 := by
  have h := hmul (groupLikeUnit hU) (groupLikeUnit hU)
  rw [groupLikeIncl_unit, mul_one, groupLikePhase_one, groupLikeRep_one, one_smul_unitary] at h
  exact mul_eq_left.mp h

/-- Constructor for `IsGroupLikeUnitaryRep` deducing the inverse identity automatically from the
multiplication identity on a nontrivial Hilbert space $K$. -/
theorem isGroupLikeUnitaryRep_of_mul [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) {π : ↥U → unitary (H →L[𝕜] H)}
    (hinj : Function.Injective π)
    (hmul : ∀ u v : ↥U, π u * π v =
      groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) •
        π (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))) :
    IsGroupLikeUnitaryRep hU π := by
  refine ⟨hinj, hmul, fun u ↦ ?_⟩
  have hunit := map_unit_of_mul_law hU hmul
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_smul_unitary, hmul, ← mul_smul_action_unitary,
    mul_comm (groupLikePhase hU (groupLikeIncl u)⁻¹),
    groupLikePhase_mul_incl_groupLikeRep, groupLikeRep_mul_incl_groupLikeRep, mul_inv_cancel,
    groupLikePhase_one, groupLikeRep_one, one_smul_unitary, hunit]

/-- Any unitary representation $\pi$ of a group-like unitary system on a nontrivial Hilbert space
$K$ maps the identity $I \in \mathcal{U}$ to $1 = I_H$. -/
theorem IsGroupLikeUnitaryRep.map_unit [Nontrivial K]
    {U : Set (unitary (K →L[𝕜] K))} {hU : IsGroupLikeUnitarySystem U}
    {π : ↥U → unitary (H →L[𝕜] H)} (hπ : IsGroupLikeUnitaryRep hU π) :
    π (groupLikeUnit hU) = 1 :=
  map_unit_of_mul_law hU hπ.2.1

/-- Canonical extension of a unitary representation
$\pi : \mathcal{U} \to \mathcal{U}(\mathcal{B}(H))$ to a group homomorphism
$\mathrm{group}(\mathcal{U}) \to \mathcal{U}(\mathcal{B}(H))$ sending
$g \mapsto f(g) \cdot \pi(\sigma(g))$. -/
noncomputable def IsGroupLikeUnitaryRep.liftHom [Nontrivial K]
    {U : Set (unitary (K →L[𝕜] K))} {hU : IsGroupLikeUnitarySystem U}
    {π : ↥U → unitary (H →L[𝕜] H)} (hπ : IsGroupLikeUnitaryRep hU π) :
    Subgroup.closure U →* unitary (H →L[𝕜] H) where
  toFun g := groupLikePhase hU g • π (groupLikeRep hU g)
  map_one' := by
    rw [groupLikePhase_one, groupLikeRep_one, hπ.map_unit, one_smul_unitary]
  map_mul' g k := by
    have hgk : ((g * k : Subgroup.closure U) : unitary (K →L[𝕜] K)) =
        (groupLikePhase hU g * groupLikePhase hU k *
          groupLikePhase hU
            (groupLikeIncl (groupLikeRep hU g) * groupLikeIncl (groupLikeRep hU k))) •
          (groupLikeRep hU
            (groupLikeIncl (groupLikeRep hU g) * groupLikeIncl (groupLikeRep hU k)) :
            unitary (K →L[𝕜] K)) := by
      change (g : unitary (K →L[𝕜] K)) * (k : unitary (K →L[𝕜] K)) = _
      rw [← groupLikePhase_smul_groupLikeRep hU g, ← groupLikePhase_smul_groupLikeRep hU k,
        smul_mul_unitary, mul_smul_unitary, ← mul_smul_action_unitary]
      change (groupLikePhase hU g * groupLikePhase hU k) •
        ((groupLikeIncl (groupLikeRep hU g) * groupLikeIncl (groupLikeRep hU k) :
          Subgroup.closure U) : unitary (K →L[𝕜] K)) = _
      rw [← groupLikePhase_smul_groupLikeRep hU, ← mul_smul_action_unitary]
    obtain ⟨hf, hσ⟩ := eq_groupLikePhase_and_groupLikeRep_of_eq_smul hU hgk
    rw [hf, hσ, smul_mul_unitary, mul_smul_unitary, hπ.2.1,
      ← mul_smul_action_unitary, ← mul_smul_action_unitary]

@[simp, grind =] theorem IsGroupLikeUnitaryRep.liftHom_incl [Nontrivial K]
    {U : Set (unitary (K →L[𝕜] K))} {hU : IsGroupLikeUnitarySystem U}
    {π : ↥U → unitary (H →L[𝕜] H)} (hπ : IsGroupLikeUnitaryRep hU π) (u : ↥U) :
    hπ.liftHom (groupLikeIncl u) = π u := by
  change groupLikePhase hU (groupLikeIncl u) • π (groupLikeRep hU (groupLikeIncl u)) = π u
  rw [groupLikePhase_incl, groupLikeRep_incl, one_smul_unitary]

/-- For a unitary representation $\pi$ of a group-like unitary system $\mathcal{U}$, the image
$\pi(\mathcal{U})$ is a group-like unitary system if and only if $\pi$ is projectively injective
($\alpha \cdot \pi(u) = \pi(v) \implies u = v$). -/
theorem IsGroupLikeUnitaryRep.isGroupLikeUnitarySystem_range_iff [Nontrivial K]
    {U : Set (unitary (K →L[𝕜] K))} {hU : IsGroupLikeUnitarySystem U}
    {π : ↥U → unitary (H →L[𝕜] H)} (hπ : IsGroupLikeUnitaryRep hU π) :
    IsGroupLikeUnitarySystem (Set.range π) ↔
      ∀ u v : ↥U, ∀ α : unitary 𝕜, α • π u = π v → u = v := by
  rw [isGroupLikeUnitarySystem_iff_smul_eq_imp]
  refine ⟨fun ⟨_, _, hsep⟩ u v α hα ↦ hπ.1 (hsep (π u) ⟨u, rfl⟩ (π v) ⟨v, rfl⟩ α hα),
    fun hproj ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [isUnitarySystem_iff]
    exact ⟨groupLikeUnit hU, hπ.map_unit⟩
  · have hcl : Subgroup.closure (Set.range π) ≤
        (⊤ : Subgroup (Subgroup.closure U)).map hπ.liftHom := by
      rw [Subgroup.closure_le]
      rintro w ⟨u, hu⟩
      exact ⟨groupLikeIncl u, Subgroup.mem_top _, hu ▸ hπ.liftHom_incl u⟩
    intro w hw
    rcases hcl hw with ⟨g, _, rfl⟩
    exact ⟨groupLikePhase hU g, π (groupLikeRep hU g), ⟨groupLikeRep hU g, rfl⟩, rfl⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ α hα
    exact congrArg π (hproj u v α hα)

end UnitaryRepresentations

section RegularRepresentations

section WeightedPermHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma memℓp_weightedPerm {ι : Type*} (e : ι ≃ ι) (ω : ι → 𝕜) (hω : ∀ i, ‖ω i‖ = 1)
    (ξ : lp (fun _ : ι ↦ 𝕜) 2) :
    Memℓp (fun j ↦ ω (e.symm j) * ξ (e.symm j)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have heq : (fun j ↦ ‖ω (e.symm j) * ξ (e.symm j)‖ ^ (2 : ℝ≥0∞).toReal) =
      fun j ↦ ‖ξ (e.symm j)‖ ^ (2 : ℝ≥0∞).toReal := by
    funext j
    rw [norm_mul, hω, one_mul]
  rw [heq]
  exact (e.symm.summable_iff (f := fun i ↦ ‖ξ i‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

private lemma star_coe_unitary_mul_self (α : unitary 𝕜) : star (α : 𝕜) * (α : 𝕜) = 1 :=
  Unitary.star_mul_self_of_mem α.2

private lemma coe_unitary_mul_star_self (α : unitary 𝕜) : (α : 𝕜) * star (α : 𝕜) = 1 :=
  Unitary.mul_star_self_of_mem α.2

private noncomputable def l2WeightedPerm {ι : Type*} (e : ι ≃ ι) (ω : ι → unitary 𝕜) :
    lp (fun _ : ι ↦ 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toFun ξ := ⟨fun j ↦ (ω (e.symm j) : 𝕜) * ξ (e.symm j),
    memℓp_weightedPerm e (fun i ↦ (ω i : 𝕜)) (fun i ↦ norm_coe_unitary (ω i)) ξ⟩
  invFun η := ⟨fun i ↦ star (ω i : 𝕜) * η (e i), by
    have hmem := memℓp_weightedPerm e.symm (fun j ↦ star (ω (e.symm j) : 𝕜))
      (fun j ↦ by rw [norm_star]; exact norm_coe_unitary _) η
    have heq : (fun j ↦ star (ω (e.symm (e.symm.symm j)) : 𝕜) * η (e.symm.symm j)) =
        fun i ↦ star (ω i : 𝕜) * η (e i) := by
      funext i
      rw [Equiv.symm_symm, e.symm_apply_apply]
    rwa [heq] at hmem⟩
  left_inv ξ := by
    ext i
    change star (ω i : 𝕜) * ((ω (e.symm (e i)) : 𝕜) * ξ (e.symm (e i))) = ξ i
    rw [e.symm_apply_apply, ← mul_assoc, star_coe_unitary_mul_self, one_mul]
  right_inv η := by
    ext j
    change (ω (e.symm j) : 𝕜) * (star (ω (e.symm j) : 𝕜) * η (e (e.symm j))) = η j
    rw [e.apply_symm_apply, ← mul_assoc, coe_unitary_mul_star_self, one_mul]
  map_add' ξ₁ ξ₂ := by
    ext j
    exact mul_add _ _ _
  map_smul' c ξ := by
    ext j
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' ξ := by
    let η : lp (fun _ : ι ↦ 𝕜) 2 := ⟨fun j ↦ (ω (e.symm j) : 𝕜) * ξ (e.symm j),
      memℓp_weightedPerm e (fun i ↦ (ω i : 𝕜)) (fun i ↦ norm_coe_unitary (ω i)) ξ⟩
    change ‖η‖ = ‖ξ‖
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hsq : ‖η‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
      have hterm : (fun j ↦ ‖η j‖ ^ (2 : ℝ≥0∞).toReal) =
          fun j ↦ ‖ξ (e.symm j)‖ ^ (2 : ℝ≥0∞).toReal := by
        funext j
        change ‖(ω (e.symm j) : 𝕜) * ξ (e.symm j)‖ ^ (2 : ℝ≥0∞).toReal = _
        rw [norm_mul, norm_coe_unitary, one_mul]
      rw [hterm]
      exact Equiv.tsum_eq e.symm (fun i ↦ ‖ξ i‖ ^ (2 : ℝ≥0∞).toReal)
    rw [h2] at hsq
    exact (sq_eq_sq₀ (norm_nonneg η) (norm_nonneg ξ)).mp (by simpa using hsq)

private lemma linearIsometryEquiv_mem_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (L : E ≃ₗᵢ[𝕜] E) :
    L.toLinearIsometry.toContinuousLinearMap ∈ unitary (E →L[𝕜] E) := by
  have hadj : L.toLinearIsometry.toContinuousLinearMap.adjoint =
      L.symm.toLinearIsometry.toContinuousLinearMap := by
    ext1 x
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h := L.inner_map_map (L.symm x) y
    simpa using h
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj]
  exact ⟨by ext x; simp, by ext x; simp⟩

private lemma l2WeightedPerm_l2BasisVec {ι : Type*} (e : ι ≃ ι) (ω : ι → unitary 𝕜) (i : ι) :
    l2WeightedPerm e ω (l2BasisVec 𝕜 i) = (ω i : 𝕜) • l2BasisVec 𝕜 (e i) := by
  classical
  ext j
  change (ω (e.symm j) : 𝕜) * l2BasisVec 𝕜 i (e.symm j) = (ω i : 𝕜) * l2BasisVec 𝕜 (e i) j
  rw [l2BasisVec_apply, l2BasisVec_apply]
  by_cases h : j = e i
  · subst h
    simp
  · have h' : e.symm j ≠ i := fun heq ↦ h (by rw [← heq, e.apply_symm_apply])
    simp [h, h']

private lemma ext_lp_l2BasisVec {ι F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [T2Space F] {T₁ T₂ : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] F}
    (h : ∀ i : ι, T₁ (l2BasisVec 𝕜 i) = T₂ (l2BasisVec 𝕜 i)) : T₁ = T₂ := by
  ext ξ
  have hs : HasSum (fun i : ι ↦ (ξ i) • l2BasisVec 𝕜 i) ξ := by
    classical
    have hsingle := lp.hasSum_single (E := fun _ : ι ↦ 𝕜) (p := 2) ENNReal.ofNat_ne_top ξ
    have heq : (fun i : ι ↦ lp.single 2 i (ξ i)) = fun i : ι ↦ (ξ i) • l2BasisVec 𝕜 i := by
      funext i
      rw [l2BasisVec_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]
    rwa [← heq]
  have hs1 := T₁.hasSum hs
  have hs2 := T₂.hasSum hs
  have hterm : (fun i : ι ↦ T₁ ((ξ i) • l2BasisVec 𝕜 i)) =
      fun i : ι ↦ T₂ ((ξ i) • l2BasisVec 𝕜 i) := by
    funext i
    rw [map_smul, map_smul, h i]
  rw [hterm] at hs1
  exact hs1.unique hs2

end WeightedPermHelpers

variable {𝕜 K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Left regular bounded linear operator $\lambda_u$ on $\ell^2(\mathcal{U}, \mathbb{K})$, acting
on standard basis vectors by $\lambda_u \chi_v = f(u v) \chi_{\sigma(u v)}$. -/
noncomputable def groupLikeLeftRegularOp {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2 :=
  (l2WeightedPerm (groupLikeMulLeftEquiv hU (groupLikeIncl u))
    (fun v ↦ groupLikePhase hU
      (groupLikeIncl u * groupLikeIncl v))).toLinearIsometry.toContinuousLinearMap

/-- Basis action $\lambda_u \chi_v = f(u v) \chi_{\sigma(u v)}$ of `groupLikeLeftRegularOp`. -/
@[simp, grind =] theorem groupLikeLeftRegularOp_l2BasisVec {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u v : ↥U) :
    groupLikeLeftRegularOp hU u (l2BasisVec 𝕜 v) =
      (groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) •
        l2BasisVec 𝕜 (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) := by
  exact l2WeightedPerm_l2BasisVec (groupLikeMulLeftEquiv hU (groupLikeIncl u))
    (fun w ↦ groupLikePhase hU (groupLikeIncl u * groupLikeIncl w)) v

/-- Bundled left regular representation $\lambda : \mathcal{U} \to
\mathcal{U}(\mathcal{B}(\ell^2(\mathcal{U}, \mathbb{K})))$. -/
noncomputable def groupLikeLeftRegular {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    unitary (lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2) :=
  ⟨groupLikeLeftRegularOp hU u, linearIsometryEquiv_mem_unitary _⟩

@[simp, grind =] theorem coe_groupLikeLeftRegular {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    (groupLikeLeftRegular hU u : lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2) =
      groupLikeLeftRegularOp hU u := by rfl

private lemma groupLikeLeftRegularOp_proj_injective [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) {u v : ↥U} {α : unitary 𝕜}
    (h : (α : 𝕜) • groupLikeLeftRegularOp (𝕜 := 𝕜) hU u =
      groupLikeLeftRegularOp (𝕜 := 𝕜) hU v) :
    u = v ∧ α = 1 := by
  have hL : ((α : 𝕜) • groupLikeLeftRegularOp (𝕜 := 𝕜) hU u)
      (l2BasisVec 𝕜 (groupLikeUnit hU)) =
      (α : 𝕜) • l2BasisVec 𝕜 u := by
    rw [smul_apply, groupLikeLeftRegularOp_l2BasisVec, groupLikeIncl_unit, mul_one,
      groupLikePhase_incl, groupLikeRep_incl]
    have h1 : (((1 : unitary 𝕜) : 𝕜) • l2BasisVec (ι := ↥U) 𝕜 u) = l2BasisVec 𝕜 u := by
      change (1 : 𝕜) • l2BasisVec 𝕜 u = l2BasisVec 𝕜 u
      exact one_smul 𝕜 _
    rw [h1]
  have hR : (groupLikeLeftRegularOp (𝕜 := 𝕜) hU v) (l2BasisVec 𝕜 (groupLikeUnit hU)) =
      l2BasisVec 𝕜 v := by
    rw [groupLikeLeftRegularOp_l2BasisVec, groupLikeIncl_unit, mul_one,
      groupLikePhase_incl, groupLikeRep_incl]
    change (1 : 𝕜) • l2BasisVec 𝕜 v = l2BasisVec 𝕜 v
    exact one_smul 𝕜 _
  have heq : (α : 𝕜) • l2BasisVec 𝕜 u = l2BasisVec 𝕜 v := by
    have h0 := congrArg (fun T : lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2 ↦
      T (l2BasisVec 𝕜 (groupLikeUnit hU))) h
    exact hL.symm.trans (h0.trans hR)
  have hpt : (α : 𝕜) * l2BasisVec 𝕜 u v = 1 := by
    have h0 := congrArg (fun ξ : lp (fun _ : ↥U ↦ 𝕜) 2 ↦ ξ v) heq
    have hs : ((α : 𝕜) • l2BasisVec (ι := ↥U) 𝕜 u) v = (α : 𝕜) * l2BasisVec 𝕜 u v :=
      rfl
    rw [hs, l2BasisVec_apply_self] at h0
    exact h0
  have huv : u = v := by
    by_contra hne
    rw [l2BasisVec_apply_ne 𝕜 (Ne.symm hne), mul_zero] at hpt
    exact zero_ne_one hpt
  subst huv
  rw [l2BasisVec_apply_self, mul_one] at hpt
  exact ⟨rfl, Subtype.ext hpt⟩

/-- Projective injectivity of the left regular representation $\lambda$: if
$\alpha \cdot \lambda_u = \lambda_v$, then $u = v$ and $\alpha = 1$. -/
theorem groupLikeLeftRegular_proj_injective [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) {u v : ↥U} {α : unitary 𝕜}
    (h : α • groupLikeLeftRegular (𝕜 := 𝕜) hU u = groupLikeLeftRegular (𝕜 := 𝕜) hU v) :
    u = v ∧ α = 1 := by
  have hc : (α : 𝕜) • groupLikeLeftRegularOp (𝕜 := 𝕜) hU u =
      groupLikeLeftRegularOp (𝕜 := 𝕜) hU v :=
    congrArg (fun w : unitary (lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2) ↦
      (w : lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2)) h
  exact groupLikeLeftRegularOp_proj_injective hU hc

private lemma groupLikeLeftRegularOp_mul_apply [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u v w : ↥U) :
    groupLikeLeftRegularOp (𝕜 := 𝕜) hU u (groupLikeLeftRegularOp (𝕜 := 𝕜) hU v (l2BasisVec 𝕜 w)) =
      (groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) •
        groupLikeLeftRegularOp (𝕜 := 𝕜) hU (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))
          (l2BasisVec 𝕜 w) := by
  rw [groupLikeLeftRegularOp_l2BasisVec, map_smul, groupLikeLeftRegularOp_l2BasisVec,
    groupLikeLeftRegularOp_l2BasisVec]
  have hsL : (groupLikePhase hU (groupLikeIncl v * groupLikeIncl w) : 𝕜) •
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
        (groupLikeIncl v * groupLikeIncl w))) : 𝕜) •
      l2BasisVec (ι := ↥U) 𝕜 (groupLikeRep hU (groupLikeIncl u *
        groupLikeIncl (groupLikeRep hU (groupLikeIncl v * groupLikeIncl w))))) =
      ((groupLikePhase hU (groupLikeIncl v * groupLikeIncl w) : 𝕜) *
        (groupLikePhase hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
          (groupLikeIncl v * groupLikeIncl w))) : 𝕜)) •
      l2BasisVec (ι := ↥U) 𝕜 (groupLikeRep hU (groupLikeIncl u *
        groupLikeIncl (groupLikeRep hU (groupLikeIncl v * groupLikeIncl w)))) :=
    smul_smul _ _ _
  have hsR : (groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) •
      ((groupLikePhase hU (groupLikeIncl (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) *
        groupLikeIncl w) : 𝕜) •
      l2BasisVec (ι := ↥U) 𝕜 (groupLikeRep hU (groupLikeIncl (groupLikeRep hU
        (groupLikeIncl u * groupLikeIncl v)) * groupLikeIncl w))) =
      ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
        (groupLikePhase hU (groupLikeIncl (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) *
          groupLikeIncl w) : 𝕜)) •
      l2BasisVec (ι := ↥U) 𝕜 (groupLikeRep hU (groupLikeIncl (groupLikeRep hU
        (groupLikeIncl u * groupLikeIncl v)) * groupLikeIncl w)) :=
    smul_smul _ _ _
  rw [hsL, hsR]
  have hrep : groupLikeRep hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
      (groupLikeIncl v * groupLikeIncl w))) =
      groupLikeRep hU (groupLikeIncl (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) *
        groupLikeIncl w) :=
    groupLikeRep_assoc hU (groupLikeIncl u) (groupLikeIncl v) (groupLikeIncl w)
  have hcoc := congrArg (fun z : unitary 𝕜 ↦ (z : 𝕜))
    (groupLikePhase_cocycle hU (groupLikeIncl u) (groupLikeIncl v) (groupLikeIncl w))
  have hph : (groupLikePhase hU (groupLikeIncl v * groupLikeIncl w) : 𝕜) *
      (groupLikePhase hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
        (groupLikeIncl v * groupLikeIncl w))) : 𝕜) =
      (groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
      (groupLikePhase hU (groupLikeIncl (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) *
        groupLikeIncl w) : 𝕜) := by
    calc (groupLikePhase hU (groupLikeIncl v * groupLikeIncl w) : 𝕜) *
          (groupLikePhase hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
            (groupLikeIncl v * groupLikeIncl w))) : 𝕜)
        = ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
              (groupLikeIncl v * groupLikeIncl w))) *
            groupLikePhase hU (groupLikeIncl v * groupLikeIncl w) : unitary 𝕜) : 𝕜) := by
              push_cast; ring
      _ = ((groupLikePhase hU (groupLikeIncl (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) *
              groupLikeIncl w) *
            groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : unitary 𝕜) : 𝕜) := hcoc
      _ = (groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) *
          (groupLikePhase hU (groupLikeIncl (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) *
            groupLikeIncl w) : 𝕜) := by push_cast; ring
  have hl2 : l2BasisVec (ι := ↥U) 𝕜 (groupLikeRep hU (groupLikeIncl u * groupLikeIncl
      (groupLikeRep hU (groupLikeIncl v * groupLikeIncl w)))) =
      l2BasisVec 𝕜 (groupLikeRep hU (groupLikeIncl (groupLikeRep hU
        (groupLikeIncl u * groupLikeIncl v)) * groupLikeIncl w)) :=
    congrArg (l2BasisVec 𝕜) hrep
  exact congrArg₂ (· • ·) hph hl2

/-- The left regular representation $\lambda$ is a unitary representation of $\mathcal{U}$ on
$\ell^2(\mathcal{U}, \mathbb{K})$, and its image $\lambda(\mathcal{U})$ is again a group-like
unitary system. -/
theorem isGroupLikeUnitaryRep_leftRegular [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) :
    IsGroupLikeUnitaryRep hU (groupLikeLeftRegular (𝕜 := 𝕜) hU) ∧
      IsGroupLikeUnitarySystem (Set.range (groupLikeLeftRegular (𝕜 := 𝕜) hU)) := by
  have hinj : Function.Injective (groupLikeLeftRegular (𝕜 := 𝕜) hU) := by
    intro u v h
    have hv : groupLikeLeftRegularOp (𝕜 := 𝕜) hU u = groupLikeLeftRegularOp (𝕜 := 𝕜) hU v :=
      congrArg Subtype.val h
    have h1 : (((1 : unitary 𝕜) : 𝕜) • groupLikeLeftRegularOp (𝕜 := 𝕜) hU u) =
        groupLikeLeftRegularOp (𝕜 := 𝕜) hU v := by
      change (1 : 𝕜) • groupLikeLeftRegularOp (𝕜 := 𝕜) hU u = _
      rw [one_smul 𝕜, hv]
    exact (groupLikeLeftRegularOp_proj_injective hU h1).1
  have hrep : IsGroupLikeUnitaryRep hU (groupLikeLeftRegular (𝕜 := 𝕜) hU) := by
    refine isGroupLikeUnitaryRep_of_mul hU hinj fun u v ↦ Subtype.ext ?_
    change groupLikeLeftRegularOp (𝕜 := 𝕜) hU u * groupLikeLeftRegularOp (𝕜 := 𝕜) hU v =
      (groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜) •
        groupLikeLeftRegularOp (𝕜 := 𝕜) hU (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v))
    exact ext_lp_l2BasisVec (groupLikeLeftRegularOp_mul_apply hU u v)
  refine ⟨hrep, hrep.isGroupLikeUnitarySystem_range_iff.mpr fun u v α h ↦ ?_⟩
  have hv : (α : 𝕜) • groupLikeLeftRegularOp (𝕜 := 𝕜) hU u =
      groupLikeLeftRegularOp (𝕜 := 𝕜) hU v :=
    congrArg Subtype.val h
  exact (groupLikeLeftRegularOp_proj_injective hU hv).1

/-- Right regular bounded linear operator $\rho_u$ on $\ell^2(\mathcal{U}, \mathbb{K})$, acting on
standard basis vectors by $\rho_u \chi_v = f(v u^{-1}) \chi_{\sigma(v u^{-1})}$. -/
noncomputable def groupLikeRightRegularOp {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2 :=
  (l2WeightedPerm (groupLikeMulRightEquiv hU (groupLikeIncl u)⁻¹)
    (fun v ↦ groupLikePhase hU
      (groupLikeIncl v * (groupLikeIncl u)⁻¹))).toLinearIsometry.toContinuousLinearMap

/-- Basis action $\rho_u \chi_v = f(v u^{-1}) \chi_{\sigma(v u^{-1})}$ of
`groupLikeRightRegularOp`. -/
@[simp, grind =] theorem groupLikeRightRegularOp_l2BasisVec {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u v : ↥U) :
    groupLikeRightRegularOp hU u (l2BasisVec 𝕜 v) =
      (groupLikePhase hU (groupLikeIncl v * (groupLikeIncl u)⁻¹) : 𝕜) •
        l2BasisVec 𝕜 (groupLikeRep hU (groupLikeIncl v * (groupLikeIncl u)⁻¹)) := by
  exact l2WeightedPerm_l2BasisVec (groupLikeMulRightEquiv hU (groupLikeIncl u)⁻¹)
    (fun w ↦ groupLikePhase hU (groupLikeIncl w * (groupLikeIncl u)⁻¹)) v

/-- Bundled right regular family $\rho : \mathcal{U} \to
\mathcal{U}(\mathcal{B}(\ell^2(\mathcal{U}, \mathbb{K})))$. -/
noncomputable def groupLikeRightRegular {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    unitary (lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2) :=
  ⟨groupLikeRightRegularOp hU u, linearIsometryEquiv_mem_unitary _⟩

@[simp, grind =] theorem coe_groupLikeRightRegular {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u : ↥U) :
    (groupLikeRightRegular hU u : lp (fun _ : ↥U ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ↥U ↦ 𝕜) 2) =
      groupLikeRightRegularOp hU u := by rfl

private lemma commute_groupLikeLeft_right_apply [Nontrivial K] {U : Set (unitary (K →L[𝕜] K))}
    (hU : IsGroupLikeUnitarySystem U) (u w v : ↥U) :
    groupLikeLeftRegularOp (𝕜 := 𝕜) hU u (groupLikeRightRegularOp (𝕜 := 𝕜) hU w (l2BasisVec 𝕜 v)) =
      groupLikeRightRegularOp (𝕜 := 𝕜) hU w
        (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u (l2BasisVec 𝕜 v)) := by
  let a₁ : 𝕜 := (groupLikePhase hU (groupLikeIncl v * (groupLikeIncl w)⁻¹) : 𝕜)
  let b₁ : 𝕜 := (groupLikePhase hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
    (groupLikeIncl v * (groupLikeIncl w)⁻¹))) : 𝕜)
  let r₁ : ↥U := groupLikeRep hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
    (groupLikeIncl v * (groupLikeIncl w)⁻¹)))
  let a₂ : 𝕜 := (groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : 𝕜)
  let b₂ : 𝕜 := (groupLikePhase hU (groupLikeIncl (groupLikeRep hU
    (groupLikeIncl u * groupLikeIncl v)) * (groupLikeIncl w)⁻¹) : 𝕜)
  let r₂ : ↥U := groupLikeRep hU (groupLikeIncl (groupLikeRep hU
    (groupLikeIncl u * groupLikeIncl v)) * (groupLikeIncl w)⁻¹)
  have hL : groupLikeLeftRegularOp (𝕜 := 𝕜) hU u
      (groupLikeRightRegularOp (𝕜 := 𝕜) hU w (l2BasisVec 𝕜 v)) =
      (a₁ * b₁) • l2BasisVec 𝕜 r₁ := by
    calc groupLikeLeftRegularOp (𝕜 := 𝕜) hU u
          (groupLikeRightRegularOp (𝕜 := 𝕜) hU w (l2BasisVec 𝕜 v))
        = groupLikeLeftRegularOp (𝕜 := 𝕜) hU u (a₁ • l2BasisVec 𝕜 (groupLikeRep hU
            (groupLikeIncl v * (groupLikeIncl w)⁻¹))) :=
          congrArg (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u)
            (groupLikeRightRegularOp_l2BasisVec hU w v)
      _ = a₁ • groupLikeLeftRegularOp (𝕜 := 𝕜) hU u (l2BasisVec 𝕜 (groupLikeRep hU
            (groupLikeIncl v * (groupLikeIncl w)⁻¹))) :=
          (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u).map_smul a₁ _
      _ = a₁ • (b₁ • l2BasisVec 𝕜 r₁) :=
          congrArg (a₁ • ·) (groupLikeLeftRegularOp_l2BasisVec hU u _)
      _ = (a₁ * b₁) • l2BasisVec 𝕜 r₁ := smul_smul a₁ b₁ _
  have hR : groupLikeRightRegularOp (𝕜 := 𝕜) hU w
      (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u (l2BasisVec 𝕜 v)) =
      (a₂ * b₂) • l2BasisVec 𝕜 r₂ := by
    calc groupLikeRightRegularOp (𝕜 := 𝕜) hU w
          (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u (l2BasisVec 𝕜 v))
        = groupLikeRightRegularOp (𝕜 := 𝕜) hU w (a₂ • l2BasisVec 𝕜 (groupLikeRep hU
            (groupLikeIncl u * groupLikeIncl v))) :=
          congrArg (groupLikeRightRegularOp (𝕜 := 𝕜) hU w)
            (groupLikeLeftRegularOp_l2BasisVec hU u v)
      _ = a₂ • groupLikeRightRegularOp (𝕜 := 𝕜) hU w (l2BasisVec 𝕜 (groupLikeRep hU
            (groupLikeIncl u * groupLikeIncl v))) :=
          (groupLikeRightRegularOp (𝕜 := 𝕜) hU w).map_smul a₂ _
      _ = a₂ • (b₂ • l2BasisVec 𝕜 r₂) :=
          congrArg (a₂ • ·) (groupLikeRightRegularOp_l2BasisVec hU w _)
      _ = (a₂ * b₂) • l2BasisVec 𝕜 r₂ := smul_smul a₂ b₂ _
  have hrep : r₁ = r₂ :=
    groupLikeRep_assoc hU (groupLikeIncl u) (groupLikeIncl v) (groupLikeIncl w)⁻¹
  have hcoc := congrArg (fun z : unitary 𝕜 ↦ (z : 𝕜))
    (groupLikePhase_cocycle hU (groupLikeIncl u) (groupLikeIncl v) (groupLikeIncl w)⁻¹)
  have hph : a₁ * b₁ = a₂ * b₂ := by
    calc a₁ * b₁
        = ((groupLikePhase hU (groupLikeIncl u * groupLikeIncl (groupLikeRep hU
              (groupLikeIncl v * (groupLikeIncl w)⁻¹))) *
            groupLikePhase hU (groupLikeIncl v * (groupLikeIncl w)⁻¹) : unitary 𝕜) : 𝕜) := by
              change a₁ * b₁ = b₁ * a₁
              ring
      _ = ((groupLikePhase hU (groupLikeIncl (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) *
              (groupLikeIncl w)⁻¹) *
            groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) : unitary 𝕜) : 𝕜) := hcoc
      _ = a₂ * b₂ := by
            change b₂ * a₂ = a₂ * b₂
            ring
  have hmid : (a₁ * b₁) • l2BasisVec (ι := ↥U) 𝕜 r₁ = (a₂ * b₂) • l2BasisVec 𝕜 r₂ :=
    congrArg₂ (· • ·) hph (congrArg (l2BasisVec 𝕜) hrep)
  exact hL.trans (hmid.trans hR.symm)

/-- Left and right regular operators commute on $\ell^2(\mathcal{U}, \mathbb{K})$ for every
$u, w \in \mathcal{U}$. -/
theorem commute_groupLikeLeftRegularOp_groupLikeRightRegularOp [Nontrivial K]
    {U : Set (unitary (K →L[𝕜] K))} (hU : IsGroupLikeUnitarySystem U) (u w : ↥U) :
    Commute (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u) (groupLikeRightRegularOp (𝕜 := 𝕜) hU w) := by
  rw [commute_iff_eq]
  change (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u).comp (groupLikeRightRegularOp (𝕜 := 𝕜) hU w) =
    (groupLikeRightRegularOp (𝕜 := 𝕜) hU w).comp (groupLikeLeftRegularOp (𝕜 := 𝕜) hU u)
  exact ext_lp_l2BasisVec (commute_groupLikeLeft_right_apply hU u w)

end RegularRepresentations

section L804Counterexample

open Complex

/-- Unitary reflection $\mathrm{diag}(1, -1)$ on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`). -/
noncomputable def l804CounterexampleZCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 else -x 1)
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [mul_neg] }

@[simp, grind =] theorem l804CounterexampleZCLM_apply (x : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) :
    l804CounterexampleZCLM x i = if i = 0 then x 0 else -x 1 := by
  rfl

private lemma l804CounterexampleZCLM_mem_unitary :
    l804CounterexampleZCLM ∈
      unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  have hadj : l804CounterexampleZCLM.adjoint = l804CounterexampleZCLM := by
    ext1 x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [l804CounterexampleZCLM_apply]
  have hsq : l804CounterexampleZCLM * l804CounterexampleZCLM = 1 := by
    ext x i
    fin_cases i <;>
      simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, hadj, hsq]
  exact ⟨rfl, rfl⟩

/-- Unitary element $\mathrm{diag}(1, -1) \in \mathcal{U}(\mathcal{B}(\mathbb{C}^2))$. -/
noncomputable def l804CounterexampleZOp :
    unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨l804CounterexampleZCLM, l804CounterexampleZCLM_mem_unitary⟩

@[simp, grind =] theorem coe_l804CounterexampleZOp :
    (l804CounterexampleZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      l804CounterexampleZCLM := by rfl

private lemma l804CounterexampleZOp_ne_one : l804CounterexampleZOp ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun (congrArg Subtype.val h) (EuclideanSpace.single 1 (1 : ℂ))
  have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h1
  simp [ContinuousLinearMap.one_def] at hval
  norm_num at hval

private lemma l804CounterexampleZOp_sq : l804CounterexampleZOp * l804CounterexampleZOp = 1 := by
  apply Subtype.ext
  ext x i
  fin_cases i <;>
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- Two-element group-like unitary system $\mathcal{U} = \{I, \mathrm{diag}(1, -1)\}$ on
$\mathbb{C}^2$. -/
noncomputable def l804CounterexampleSet :
    Set (unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  {1, l804CounterexampleZOp}

/-- Membership characterization for `l804CounterexampleSet`. -/
@[simp, grind =] theorem mem_l804CounterexampleSet_iff
    {u : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))} :
    u ∈ l804CounterexampleSet ↔ u = 1 ∨ u = l804CounterexampleZOp :=
  Iff.rfl

/-- Membership of `1` in `l804CounterexampleSet`. -/
theorem mem_l804CounterexampleSet_one :
    (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∈
      l804CounterexampleSet :=
  Set.mem_insert 1 _

/-- Membership of `l804CounterexampleZOp` in `l804CounterexampleSet`. -/
theorem mem_l804CounterexampleSet_zop :
    l804CounterexampleZOp ∈ l804CounterexampleSet :=
  Set.mem_insert_of_mem _ rfl

private lemma not_smul_zop_eq_one (α : unitary ℂ) :
    α • l804CounterexampleZOp ≠ (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ]
      EuclideanSpace ℂ (Fin 2))) := by
  intro hα
  have hc := congrArg (fun w : unitary _ ↦ (w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
    EuclideanSpace ℂ (Fin 2))) hα
  have hv0 : (α : ℂ) = 1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun hc (EuclideanSpace.single 0 (1 : ℂ)))
    change (α : ℂ) * l804CounterexampleZCLM (EuclideanSpace.single 0 (1 : ℂ)) 0 =
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℂ)) 0 at h0
    simpa [ContinuousLinearMap.one_def] using h0
  have hv1 : -(α : ℂ) = 1 := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℂ)))
    change (α : ℂ) * l804CounterexampleZCLM (EuclideanSpace.single 1 (1 : ℂ)) 1 =
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace.single 1 (1 : ℂ)) 1 at h1
    simpa [ContinuousLinearMap.one_def] using h1
  have h10 : (2 : ℂ) = 0 := by
    calc (2 : ℂ) = 1 + 1 := by norm_num
      _ = (α : ℂ) + -(α : ℂ) := congrArg₂ (· + ·) hv0.symm hv1.symm
      _ = 0 := add_neg_cancel _
  norm_num at h10

private lemma not_smul_one_eq_zop (α : unitary ℂ) :
    α • (1 : unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≠
      l804CounterexampleZOp := by
  intro hα
  have hc := congrArg (fun w : unitary _ ↦ (w : EuclideanSpace ℂ (Fin 2) →L[ℂ]
    EuclideanSpace ℂ (Fin 2))) hα
  have hv0 : (α : ℂ) = 1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun hc (EuclideanSpace.single 0 (1 : ℂ)))
    change (α : ℂ) * (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℂ)) 0 =
      l804CounterexampleZCLM (EuclideanSpace.single 0 (1 : ℂ)) 0 at h0
    simpa [ContinuousLinearMap.one_def] using h0
  have hv1 : (α : ℂ) = -1 := by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun hc (EuclideanSpace.single 1 (1 : ℂ)))
    change (α : ℂ) * (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace.single 1 (1 : ℂ)) 1 =
      l804CounterexampleZCLM (EuclideanSpace.single 1 (1 : ℂ)) 1 at h1
    simpa [ContinuousLinearMap.one_def] using h1
  have h10 : (1 : ℂ) = -1 := hv0.symm.trans hv1
  norm_num at h10

/-- `l804CounterexampleSet` is a genuine group-like unitary system on $\mathbb{C}^2$ (in fact a
two-element subgroup whose distinct elements have disjoint scalar orbits). -/
theorem isGroupLikeUnitarySystem_l804CounterexampleSet :
    IsGroupLikeUnitarySystem l804CounterexampleSet := by
  rw [isGroupLikeUnitarySystem_iff_smul_eq_imp]
  refine ⟨?_, ?_, ?_⟩
  · rw [isUnitarySystem_iff]
    exact Set.mem_insert 1 {l804CounterexampleZOp}
  · have hsub : ∀ g ∈ Subgroup.closure l804CounterexampleSet, g ∈ l804CounterexampleSet := by
      intro g hg
      have hle : Subgroup.closure l804CounterexampleSet ≤
          { carrier := l804CounterexampleSet
            mul_mem' := by
              rintro a b (rfl | rfl) (rfl | rfl)
              · exact Set.mem_insert 1 _
              · exact Set.mem_insert_of_mem _ rfl
              · exact Set.mem_insert_of_mem _ rfl
              · rw [l804CounterexampleZOp_sq]
                exact Set.mem_insert 1 _
            one_mem' := Set.mem_insert 1 _
            inv_mem' := by
              rintro a (rfl | rfl)
              · rw [inv_one]
                exact Set.mem_insert 1 _
              · have hinv : l804CounterexampleZOp⁻¹ = l804CounterexampleZOp :=
                  inv_eq_of_mul_eq_one_right l804CounterexampleZOp_sq
                rw [hinv]
                exact Set.mem_insert_of_mem _ rfl } := by
        rw [Subgroup.closure_le]
        exact fun x hx ↦ hx
      exact hle hg
    intro g hg
    exact ⟨1, g, hsub g hg, (one_smul_unitary g).symm⟩
  · rintro u (rfl | rfl) v (rfl | rfl) α hα
    · rfl
    · exact (not_smul_one_eq_zop α hα).elim
    · exact (not_smul_zop_eq_one α hα).elim
    · rfl

private lemma neg_one_mem_unitary_clm_complex :
    (-ContinuousLinearMap.id ℂ ℂ) ∈ unitary (ℂ →L[ℂ] ℂ) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, map_neg,
    ContinuousLinearMap.adjoint_id, neg_mul_neg]
  exact ⟨by ext; simp [ContinuousLinearMap.mul_def],
    by ext; simp [ContinuousLinearMap.mul_def]⟩

/-- Non-projective representation $\pi : \mathcal{U} \to \mathcal{U}(\mathcal{B}(\mathbb{C}))$
mapping $I \mapsto 1$ and $\mathrm{diag}(1, -1) \mapsto -1$. -/
noncomputable def l804CounterexamplePi :
    ↥l804CounterexampleSet → unitary (ℂ →L[ℂ] ℂ) := by
  classical
  exact fun u ↦ if u.1 = 1 then 1 else ⟨-ContinuousLinearMap.id ℂ ℂ,
    neg_one_mem_unitary_clm_complex⟩

/-- Counterexample to the remark following Definition 5.3 (line 804 of `FACTORABLE.tex`):
`l804CounterexamplePi` is an injective unitary representation of the group-like unitary system
`l804CounterexampleSet` on `ℂ`, yet its image `Set.range l804CounterexamplePi = {1, -1}` fails to
be a group-like unitary system because `(-1) • 1 = -1` violates $\mathbb{T} U \ne \mathbb{T} V$. -/
theorem l804Counterexample_not_isGroupLike_range :
    let hU := isGroupLikeUnitarySystem_l804CounterexampleSet
    IsGroupLikeUnitaryRep hU l804CounterexamplePi ∧
      ¬ IsGroupLikeUnitarySystem (Set.range l804CounterexamplePi) := by
  let hU := isGroupLikeUnitarySystem_l804CounterexampleSet
  let neg1 : unitary (ℂ →L[ℂ] ℂ) :=
    ⟨-ContinuousLinearMap.id ℂ ℂ, neg_one_mem_unitary_clm_complex⟩
  have hne_neg1 : neg1 ≠ 1 := by
    intro h
    have h1 := DFunLike.congr_fun (congrArg Subtype.val h) (1 : ℂ)
    simp [neg1, ContinuousLinearMap.one_def] at h1
    norm_num at h1
  have hpi_one : ∀ u : ↥l804CounterexampleSet, u.1 = 1 →
      l804CounterexamplePi u = 1 := fun u hu ↦ by
    classical
    change (if u.1 = 1 then 1 else neg1) = 1
    simp [hu]
  have hpi_z : ∀ u : ↥l804CounterexampleSet, u.1 = l804CounterexampleZOp →
      l804CounterexamplePi u = neg1 := fun u hu ↦ by
    classical
    have hne : u.1 ≠ 1 := hu ▸ l804CounterexampleZOp_ne_one
    change (if u.1 = 1 then 1 else neg1) = neg1
    simp [hne]
  have hneg1_sq : neg1 * neg1 = 1 := by
    apply Subtype.ext
    ext
    simp [neg1, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
  have hneg_phase : (-1 : unitary ℂ) • (1 : unitary (ℂ →L[ℂ] ℂ)) = neg1 := by
    apply Subtype.ext
    change (((-1 : unitary ℂ) : ℂ)) • (1 : ℂ →L[ℂ] ℂ) = (neg1 : ℂ →L[ℂ] ℂ)
    have hneg : ((-1 : unitary ℂ) : ℂ) = -1 := rfl
    rw [hneg, neg_one_smul, ContinuousLinearMap.one_def]
  have hinj : Function.Injective l804CounterexamplePi := by
    intro u v huv
    rcases u.2 with hu1 | huZ <;> rcases v.2 with hv1 | hvZ
    · exact Subtype.ext (hu1.trans hv1.symm)
    · rw [hpi_one u hu1, hpi_z v hvZ] at huv
      exact (hne_neg1 huv.symm).elim
    · rw [hpi_z u huZ, hpi_one v hv1] at huv
      exact (hne_neg1 huv).elim
    · exact Subtype.ext (huZ.trans hvZ.symm)
  have hmul : ∀ u v : ↥l804CounterexampleSet,
      l804CounterexamplePi u * l804CounterexamplePi v =
        groupLikePhase hU (groupLikeIncl u * groupLikeIncl v) •
          l804CounterexamplePi (groupLikeRep hU (groupLikeIncl u * groupLikeIncl v)) := by
    intro u v
    rcases u.2 with hu1 | huZ <;> rcases v.2 with hv1 | hvZ
    · have hprod : groupLikeIncl u * groupLikeIncl v = 1 := by
        apply Subtype.ext
        change u.1 * v.1 = 1
        rw [hu1, hv1, mul_one]
      rw [hprod, groupLikePhase_one, groupLikeRep_one, one_smul_unitary,
        hpi_one u hu1, hpi_one v hv1, hpi_one _ (coe_groupLikeUnit hU), mul_one]
    · have hprod : groupLikeIncl u * groupLikeIncl v = groupLikeIncl v := by
        apply Subtype.ext
        change u.1 * v.1 = v.1
        rw [hu1, one_mul]
      rw [hprod, groupLikePhase_incl, groupLikeRep_incl, one_smul_unitary,
        hpi_one u hu1, one_mul]
    · have hprod : groupLikeIncl u * groupLikeIncl v = groupLikeIncl u := by
        apply Subtype.ext
        change u.1 * v.1 = u.1
        rw [hv1, mul_one]
      rw [hprod, groupLikePhase_incl, groupLikeRep_incl, one_smul_unitary,
        hpi_one v hv1, mul_one]
    · have hprod : groupLikeIncl u * groupLikeIncl v = 1 := by
        apply Subtype.ext
        change u.1 * v.1 = 1
        rw [huZ, hvZ, l804CounterexampleZOp_sq]
      rw [hprod, groupLikePhase_one, groupLikeRep_one, one_smul_unitary,
        hpi_z u huZ, hpi_z v hvZ, hpi_one _ (coe_groupLikeUnit hU), hneg1_sq]
  have hrep : IsGroupLikeUnitaryRep hU l804CounterexamplePi :=
    isGroupLikeUnitaryRep_of_mul hU hinj hmul
  refine ⟨hrep, ?_⟩
  rw [hrep.isGroupLikeUnitarySystem_range_iff]
  push Not
  refine ⟨⟨1, Set.mem_insert 1 _⟩, ⟨l804CounterexampleZOp, Set.mem_insert_of_mem _ rfl⟩,
    (-1 : unitary ℂ), ?_, ?_⟩
  · rw [hpi_one _ rfl, hpi_z _ rfl, hneg_phase]
  · intro heq
    exact l804CounterexampleZOp_ne_one (congrArg Subtype.val heq).symm

end L804Counterexample

end Papers.arxiv_2011_05875
