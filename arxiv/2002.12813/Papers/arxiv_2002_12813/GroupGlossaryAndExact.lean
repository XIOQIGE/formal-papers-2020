module

public import PaperLib.GroupTheory.Automorphism.Outer
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.GroupExtension.Basic
public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import Mathlib.Tactic.Group

/-!
# Group Glossary, Inner Automorphisms, Exact Sequences, and Split Extensions

This module formalizes the group-theoretic glossary (`arXiv:2002.12813v1`, §3.1.1–§3.1.3) on top
of the canonical upstream carriers `MulAut.innerAut` (`PaperLib.GroupTheory.Automorphism.Outer`),
`GroupExtension` / `AddGroupExtension` / `GroupExtension.Splitting`
(`Mathlib.GroupTheory.GroupExtension.Basic`, `TauCeti.GroupTheory.GroupExtension.Of.Surjective`),
and `Function.MulExact` / `Function.Exact` (`Mathlib.Algebra.Exact.Basic`):
* §3.1.1: `MulAut.innerAut`, `MulAut.instNormalInnerAut`, `MulAut.mul_conj_mul_inv`,
  `MulAut.innerAut_eq_bot_of_commGroup`, `MulAut.ker_conj_eq_center`,
  `MulAut.quotientCenterMulEquivInnerAut`, together with `innerAut_eq_bot_iff`.
* §3.1.2: characterization of `GroupExtension` / `AddGroupExtension` by consecutive two-term
  exactness (`Function.MulExact` / `Function.Exact`) via `groupExtensionOfExact` and
  `groupExtension_exact_chain`, plus the non-exact trivial-composition witness
  `exists_comp_eq_one_not_mulExact`.
* §3.1.3: uniqueness `groupExtension_splitting_existsUnique_action` of the twisting homomorphism
  `s.conjAct : K →* MulAut H` associated to any splitting `s : S.Splitting` alongside the
  canonical semidirect product isomorphism `s.semidirectProductMulEquiv : H ⋊[s.conjAct] K ≃* G`
  and its converse `SemidirectProduct.toGroupExtension` / `SemidirectProduct.inr_splitting`.

## Main declarations

* `Papers.arxiv_2002_12813.innerAut_eq_bot_iff`: `MulAut.innerAut G = ⊥` if and only if `G` is
  abelian.
* `Papers.arxiv_2002_12813.exists_comp_eq_one_not_mulExact`: `ψ.comp φ = 1` does not imply
  `Function.MulExact φ ψ`.
* `Papers.arxiv_2002_12813.mulExact_one_left_iff`, `mulExact_one_right_iff`,
  `addExact_zero_left_iff`, `addExact_zero_right_iff`, `groupExtensionOfExact`,
  `addGroupExtensionOfExact`, `groupExtension_exact_chain`, `addGroupExtension_exact_chain`:
  equivalence between `GroupExtension` (`AddGroupExtension`) and consecutive two-term
  `Function.MulExact` (`Function.Exact`) conditions on `1 → H → G → K → 1` (`0 → H → G → K → 0`),
  including injectivity (`φ.ker = ⊥`) and surjectivity (`ψ.range = ⊤`).
* `Papers.arxiv_2002_12813.groupExtension_splitting_existsUnique_action`,
  `groupExtension_splitting_conjAct_unique`: existence and uniqueness of `s.conjAct : K →* MulAut H`
  for any splitting `s : S.Splitting` of `S : GroupExtension H G K`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2002.12813v1`):
* §3.1.1 (lines 181–208): `MulAut.innerAut` (`PaperLib.GroupTheory.Automorphism.Outer`) and
  `innerAut_eq_bot_iff`.
* §3.1.2 (lines 210–238): `exists_comp_eq_one_not_mulExact`, `mulExact_one_left_iff`,
  `mulExact_one_right_iff`, `addExact_zero_left_iff`, `addExact_zero_right_iff`,
  `groupExtensionOfExact`, `groupExtension_exact_chain`, and Mathlib's
  `GroupExtension.quotientRangeInlEquivRight`.
* §3.1.3 (lines 240–261): `groupExtension_splitting_existsUnique_action`,
  `groupExtension_splitting_conjAct_unique`, `GroupExtension.Splitting.semidirectProductMulEquiv`,
  `SemidirectProduct.toGroupExtension`, and `SemidirectProduct.inr_splitting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_12813

/-! ### 1. Inner automorphisms (`MulAut.innerAut`) -/

/-- The inner automorphism subgroup `MulAut.innerAut G` is trivial if and only if `G` is
commutative. -/
theorem innerAut_eq_bot_iff {G : Type*} [Group G] :
    MulAut.innerAut G = ⊥ ↔ ∀ a b : G, a * b = b * a := by
  rw [Subgroup.eq_bot_iff_forall]
  constructor
  · intro h a b
    have hconj : MulAut.conj a = 1 := h (MulAut.conj a) (MulAut.mem_innerAut_iff.mpr ⟨a, rfl⟩)
    have hb := DFunLike.congr_fun hconj b
    simp only [MulAut.conj_apply, MulAut.one_apply] at hb
    calc a * b = (a * b * a⁻¹) * a := by group
      _ = b * a := by rw [hb]
  · intro hcomm α hα
    obtain ⟨a, rfl⟩ := MulAut.mem_innerAut_iff.mp hα
    ext b
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [hcomm a b, mul_inv_cancel_right]

/-! ### 2. Exact sequences and `GroupExtension` -/

/-- Exactness of a two-term composition `H → G → K` is strictly stronger than having trivial
composition `ψ.comp φ = 1`. -/
theorem exists_comp_eq_one_not_mulExact :
    ∃ (H G K : Type) (_ : Group H) (_ : Group G) (_ : Group K) (φ : H →* G) (ψ : G →* K),
      ψ.comp φ = 1 ∧ ¬ Function.MulExact φ ψ := by
  refine ⟨PUnit, Multiplicative (ZMod 2), PUnit, inferInstance, inferInstance, inferInstance,
    1, 1, rfl, ?_⟩
  rw [MonoidHom.mulExact_iff]
  intro h
  have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (1 : Multiplicative (ZMod 2) →* PUnit).ker := rfl
  rw [h] at hmem
  obtain ⟨u, hu⟩ := hmem
  have h1 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := hu
  exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2)) h1

section ExactSequences

variable {H G K : Type*} [Group H] [Group G] [Group K]

/-- Two-term exactness of `1 → H → G` is equivalent to `φ.ker = ⊥` (injectivity of `φ`). -/
theorem mulExact_one_left_iff (φ : H →* G) :
    Function.MulExact (1 : PUnit →* H) φ ↔ φ.ker = ⊥ := by
  rw [MonoidHom.mulExact_iff, MonoidHom.range_eq_bot_iff.mpr rfl, eq_comm]

/-- Two-term exactness of `G → K → 1` is equivalent to `ψ.range = ⊤` (surjectivity of `ψ`). -/
theorem mulExact_one_right_iff (ψ : G →* K) :
    Function.MulExact ψ (1 : K →* PUnit) ↔ ψ.range = ⊤ := by
  rw [MonoidHom.mulExact_iff, MonoidHom.ker_one, eq_comm]

/-- Construct a `GroupExtension H G K` from consecutive two-term exactness of
`1 → H → G → K → 1`. -/
def groupExtensionOfExact {φ : H →* G} {ψ : G →* K}
    (h1 : Function.MulExact (1 : PUnit →* H) φ) (h2 : Function.MulExact φ ψ)
    (h3 : Function.MulExact ψ (1 : K →* PUnit)) : GroupExtension H G K where
  inl := φ
  rightHom := ψ
  inl_injective := (MonoidHom.ker_eq_bot_iff φ).mp ((mulExact_one_left_iff φ).mp h1)
  range_inl_eq_ker_rightHom := (MonoidHom.mulExact_iff.mp h2).symm
  rightHom_surjective := MonoidHom.range_eq_top.mp ((mulExact_one_right_iff ψ).mp h3)

/-- Every `GroupExtension H G K` satisfies the three consecutive two-term exactness conditions of
`1 → H → G → K → 1`. -/
theorem groupExtension_exact_chain (S : GroupExtension H G K) :
    Function.MulExact (1 : PUnit →* H) S.inl ∧
      Function.MulExact S.inl S.rightHom ∧
      Function.MulExact S.rightHom (1 : K →* PUnit) :=
  ⟨(mulExact_one_left_iff S.inl).mpr ((MonoidHom.ker_eq_bot_iff S.inl).mpr S.inl_injective),
    MonoidHom.mulExact_iff.mpr S.range_inl_eq_ker_rightHom.symm,
    (mulExact_one_right_iff S.rightHom).mpr (MonoidHom.range_eq_top.mpr S.rightHom_surjective)⟩

/-- Evaluation of `GroupExtension.quotientRangeInlEquivRight` on cosets of `S.inl.range`. -/
@[to_additive /-- Evaluation of `AddGroupExtension.quotientRangeInlEquivRight` on cosets of
`S.inl.range`. -/]
theorem groupExtension_quotientRangeInlEquivRight_mk (S : GroupExtension H G K) (g : G) :
    S.quotientRangeInlEquivRight (QuotientGroup.mk g) = S.rightHom g :=
  QuotientGroup.liftEquiv_mk S.inl.range S.rightHom_surjective S.range_inl_eq_ker_rightHom g

end ExactSequences

section AddExactSequences

variable {H G K : Type*} [AddGroup H] [AddGroup G] [AddGroup K]

/-- Two-term exactness of `0 → H → G` is equivalent to `φ.ker = ⊥` (injectivity of `φ`). -/
theorem addExact_zero_left_iff (φ : H →+ G) :
    Function.Exact (0 : PUnit →+ H) φ ↔ φ.ker = ⊥ := by
  rw [AddMonoidHom.exact_iff, AddMonoidHom.range_eq_bot_iff.mpr rfl, eq_comm]

/-- Two-term exactness of `G → K → 0` is equivalent to `ψ.range = ⊤` (surjectivity of `ψ`). -/
theorem addExact_zero_right_iff (ψ : G →+ K) :
    Function.Exact ψ (0 : K →+ PUnit) ↔ ψ.range = ⊤ := by
  rw [AddMonoidHom.exact_iff, AddMonoidHom.ker_zero, eq_comm]

/-- Construct an `AddGroupExtension H G K` from consecutive two-term exactness of
`0 → H → G → K → 0`. -/
def addGroupExtensionOfExact {φ : H →+ G} {ψ : G →+ K}
    (h1 : Function.Exact (0 : PUnit →+ H) φ) (h2 : Function.Exact φ ψ)
    (h3 : Function.Exact ψ (0 : K →+ PUnit)) : AddGroupExtension H G K where
  inl := φ
  rightHom := ψ
  inl_injective := (AddMonoidHom.ker_eq_bot_iff φ).mp ((addExact_zero_left_iff φ).mp h1)
  range_inl_eq_ker_rightHom := (AddMonoidHom.exact_iff.mp h2).symm
  rightHom_surjective := AddMonoidHom.range_eq_top.mp ((addExact_zero_right_iff ψ).mp h3)

/-- Every `AddGroupExtension H G K` satisfies the three consecutive two-term exactness conditions
of `0 → H → G → K → 0`. -/
theorem addGroupExtension_exact_chain (S : AddGroupExtension H G K) :
    Function.Exact (0 : PUnit →+ H) S.inl ∧
      Function.Exact S.inl S.rightHom ∧
      Function.Exact S.rightHom (0 : K →+ PUnit) :=
  ⟨(addExact_zero_left_iff S.inl).mpr ((AddMonoidHom.ker_eq_bot_iff S.inl).mpr S.inl_injective),
    AddMonoidHom.exact_iff.mpr S.range_inl_eq_ker_rightHom.symm,
    (addExact_zero_right_iff S.rightHom).mpr
      (AddMonoidHom.range_eq_top.mpr S.rightHom_surjective)⟩

end AddExactSequences

/-! ### 3. Split short exact sequences and uniqueness of the semidirect action -/

section SplitExact

variable {H G K : Type*} [Group H] [Group G] [Group K]

/-- Given a splitting `s : S.Splitting` of `S : GroupExtension H G K`, `s.conjAct : K →* MulAut H`
is the unique homomorphism satisfying `S.inl (ε k h₀) = s k * S.inl h₀ * (s k)⁻¹` for all
`k : K` and `h₀ : H` (with isomorphism `s.semidirectProductMulEquiv : H ⋊[s.conjAct] K ≃* G`). -/
theorem groupExtension_splitting_existsUnique_action (S : GroupExtension H G K) (s : S.Splitting) :
    ∃! ε : K →* MulAut H, ∀ (k : K) (h₀ : H), S.inl (ε k h₀) = s k * S.inl h₀ * (s k)⁻¹ := by
  refine ⟨s.conjAct, fun k h₀ ↦ S.inl_conjAct_comm, fun ε hε ↦ ?_⟩
  ext k h₀
  exact S.inl_injective ((hε k h₀).trans S.inl_conjAct_comm.symm)

/-- Uniqueness of `s.conjAct : K →* MulAut H` from the conjugation relation in `G`. -/
theorem groupExtension_splitting_conjAct_unique {S : GroupExtension H G K} (s : S.Splitting)
    {ε : K →* MulAut H}
    (hε : ∀ (k : K) (h₀ : H), S.inl (ε k h₀) = s k * S.inl h₀ * (s k)⁻¹) :
    ε = s.conjAct := by
  ext k h₀
  exact S.inl_injective ((hε k h₀).trans S.inl_conjAct_comm.symm)

/-- Evaluation of `s.semidirectProductMulEquiv` on `(h₀, k₀) : H ⋊[s.conjAct] K`. -/
theorem semidirectProductMulEquiv_apply {S : GroupExtension H G K} (s : S.Splitting)
    (x : H ⋊[s.conjAct] K) :
    s.semidirectProductMulEquiv x = S.inl x.left * s x.right :=
  (rfl)

end SplitExact

end Papers.arxiv_2002_12813
