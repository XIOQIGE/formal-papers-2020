module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03933.LieAlgebras
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic

import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovReduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum

/-!
# Nested Standard Model Subalgebras inside `e₇`

Formalizes the Lie centralizer construction, computable `E₇` root/coroot tables, general
root-span subalgebras `e7SpanSubalgebra`, and the nested Lie subalgebra sequence

`[g_SM, g_SM] ≤ g_SM ≤ sl₅ ≤ so₁₀ ≤ e₆ ≤ e₇`

from Section 6 of Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model
Particles* (`arXiv:2012.03933`), together with explicit complex Lie algebra isomorphisms to
`e₆`, `so₁₀`, `sl₅`, `sl₂`, `sl₃` (color and right-handed neutrino), and `sl₄`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped TensorProduct Matrix
open LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.Orthogonal
open TauCeti.DynkinType

section CentralizerAndE7Tables

/-- The Lie centralizer `{x : L | ∀ y ∈ S, ⁅y, x⁆ = 0}` of a subset `S ⊆ L`. -/
def lieCentralizer (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (S : Set L) : LieSubalgebra R L where
  carrier := {x | ∀ y ∈ S, ⁅y, x⁆ = 0}
  zero_mem' y _ := lie_zero y
  add_mem' hx hy y hyS := by rw [lie_add, hx y hyS, hy y hyS, add_zero]
  smul_mem' c _ hx y hyS := by rw [lie_smul, hx y hyS, smul_zero]
  lie_mem' hx hz y hyS := by
    rw [leibniz_lie, hx y hyS, hz y hyS, zero_lie, lie_zero, add_zero]

@[simp] theorem mem_lieCentralizer_iff (R : Type*) [CommRing R] {L : Type*} [LieRing L]
    [LieAlgebra R L] (S : Set L) (x : L) :
    x ∈ lieCentralizer R S ↔ ∀ y ∈ S, ⁅y, x⁆ = 0 := Iff.rfl

/-- Concrete `7 × 7` Bourbaki Cartan matrix of `E₇` over `ℤ`. -/
@[expose] def e7CartanConcrete : Matrix (Fin 7) (Fin 7) ℤ := !![
  2,  0, -1,  0,  0,  0,  0;
  0,  2,  0, -1,  0,  0,  0;
 -1,  0,  2, -1,  0,  0,  0;
  0, -1, -1,  2, -1,  0,  0;
  0,  0,  0, -1,  2, -1,  0;
  0,  0,  0,  0, -1,  2, -1;
  0,  0,  0,  0,  0, -1,  2]

theorem e7CartanConcrete_def : e7CartanConcrete = !![
  2,  0, -1,  0,  0,  0,  0;
  0,  2,  0, -1,  0,  0,  0;
 -1,  0,  2, -1,  0,  0,  0;
  0, -1, -1,  2, -1,  0,  0;
  0,  0,  0, -1,  2, -1,  0;
  0,  0,  0,  0, -1,  2, -1;
  0,  0,  0,  0,  0, -1,  2] := by unfold e7CartanConcrete; rfl

theorem e7CartanConcrete_eq : e7CartanConcrete = CartanMatrix.E 7 := by
  rw [CartanMatrix.E_seven_eq]; rfl

/-- Twice the inverse of `e7CartanConcrete` (`2 * C(E₇)⁻¹`). -/
@[expose] def e7TwiceInvTable : Matrix (Fin 7) (Fin 7) ℤ := !![
  4,  4,  6,  8,  6,  4,  2;
  4,  7,  8, 12,  9,  6,  3;
  6,  8, 12, 16, 12,  8,  4;
  8, 12, 16, 24, 18, 12,  6;
  6,  9, 12, 18, 15, 10,  5;
  4,  6,  8, 12, 10,  8,  4;
  2,  3,  4,  6,  5,  4,  3]

theorem e7TwiceInvTable_mul : e7TwiceInvTable * e7CartanConcrete = (2 : ℤ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Computable `7`-coordinate simple-coroot expansion of the `i`-th root of `E₇`. -/
@[expose] def e7CorootVec (i : Fin 126) : Fin 7 → ℤ :=
  if hi : (i : ℕ) < 63 then e7PositiveCoroot ⟨i, hi⟩
  else -e7PositiveCoroot ⟨(i : ℕ) - 63, by omega⟩

theorem e7CorootVec_eq (i : Fin 126) : e7CorootVec i = e7Coroot i := by
  rw [e7Coroot_apply]; rfl

/-- Computable `7`-coordinate Cartan pairing vector `e7CartanConcrete *ᵥ e7CorootVec i`. -/
@[expose] def e7RootVec (i : Fin 126) : Fin 7 → ℤ :=
  fun r ↦ ∑ c : Fin 7, e7CartanConcrete r c * e7CorootVec i c

theorem e7RootVec_def (i : Fin 126) :
    e7RootVec i = fun r ↦ ∑ c : Fin 7, e7CartanConcrete r c * e7CorootVec i c := by
  unfold e7RootVec; rfl

theorem e7RootVec_eq (i : Fin 126) : e7RootVec i = e7Root i := by
  rw [e7Root_eq_mulVec, ← e7CartanConcrete_eq]
  ext r; simp only [e7RootVec, Matrix.mulVec, dotProduct, e7CorootVec_eq]

/-- The `j`-th Chevalley Cartan basis element in `simpleLieAlgebra .E7 valid_E7`. -/
noncomputable def e7H (j : Fin 7) : simpleLieAlgebra .E7 valid_E7 :=
  chevalleyH .E7 valid_E7 j
theorem e7H_def (j : Fin 7) : e7H j = chevalleyH .E7 valid_E7 j := by unfold e7H; rfl

/-- The `γ`-th Chevalley root vector in `simpleLieAlgebra .E7 valid_E7`. -/
noncomputable def e7E (γ : Fin 126) : simpleLieAlgebra .E7 valid_E7 :=
  chevalleyE .E7 valid_E7 γ
theorem e7E_def (γ : Fin 126) : e7E γ = chevalleyE .E7 valid_E7 γ := by unfold e7E; rfl

/-- Opposite root permutation `γ ↦ -γ` on `Fin 126`. -/
noncomputable def e7ReflSelf (γ : Fin 126) : Fin 126 :=
  (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm γ γ

/-- Index of the `j`-th Bourbaki simple root (`0..6`) in `Fin 126`. -/
noncomputable def e7Simple (j : Fin 7) : Fin 126 :=
  TauCeti.DynkinType.E7.simpleIndex valid_E7 (finCongr TauCeti.DynkinType.rank_E7.symm j)

lemma e7Simple_eq (j : Fin 7) : e7Simple j = e7SimpleIndex j :=
  Fin.ext (by
    change (TauCeti.DynkinType.E7.simpleIndex valid_E7 _ : ℕ) = (e7SimpleIndex j : ℕ)
    rw [TauCeti.DynkinType.simpleIndex_val, e7SimpleIndex_val]; rfl)

/-- Index of the `j`-th Bourbaki negative simple root in `Fin 126`. -/
noncomputable def e7NegSimple (j : Fin 7) : Fin 126 :=
  TauCeti.DynkinType.E7.negSimpleIndex valid_E7 (finCongr TauCeti.DynkinType.rank_E7.symm j)

/-- The Chevalley basis of `simpleLieAlgebra .E7 valid_E7` indexed by `Fin 7 ⊕ Fin 126`. -/
noncomputable def e7Bas :
    Module.Basis (Fin 7 ⊕ Fin 126) ℂ (simpleLieAlgebra .E7 valid_E7) :=
  (TauCeti.PopovProof.chevalleyLieBasis .E7 valid_E7).baseChange ℂ

lemma e7Bas_inl (j : Fin 7) : e7Bas (.inl j) = e7H j := by
  let j' : Fin TauCeti.DynkinType.E7.rank := finCongr TauCeti.DynkinType.rank_E7.symm j
  have h := Module.Basis.baseChange_apply (S := ℂ)
    (TauCeti.PopovProof.chevalleyLieBasis .E7 valid_E7) (.inl j')
  rw [TauCeti.PopovProof.chevalleyLieBasis_inl, ← chevalleyH_apply] at h
  exact h

lemma e7Bas_inr (γ : Fin 126) : e7Bas (.inr γ) = e7E γ := by
  let γ' : Fin TauCeti.DynkinType.E7.numRoots := finCongr TauCeti.DynkinType.numRoots_E7.symm γ
  have h := Module.Basis.baseChange_apply (S := ℂ)
    (TauCeti.PopovProof.chevalleyLieBasis .E7 valid_E7) (.inr γ')
  rw [TauCeti.PopovProof.chevalleyLieBasis_inr, ← chevalleyE_apply] at h
  exact h

lemma simplyConnectedRootDatum_E7_coroot (γ : Fin TauCeti.DynkinType.E7.numRoots) :
    (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot γ = e7Coroot γ := by
  have h := e7SimplyConnectedRootDatum_coroot
  rw [← TauCeti.DynkinType.simplyConnectedRootDatum_E7 valid_E7] at h
  exact congrFun (congrArg DFunLike.coe h) γ

lemma simplyConnectedRootDatum_E7_root (γ : Fin TauCeti.DynkinType.E7.numRoots) :
    (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root γ = e7Root γ := by
  have h := e7SimplyConnectedRootDatum_root
  rw [← TauCeti.DynkinType.simplyConnectedRootDatum_E7 valid_E7] at h
  exact congrFun (congrArg DFunLike.coe h) γ

@[simp] theorem lie_e7H_e7H (i j : Fin 7) : ⁅e7H i, e7H j⁆ = 0 :=
  lie_chevalleyH_chevalleyH .E7 valid_E7 i j

@[simp] theorem lie_e7H_e7E (j : Fin 7) (γ : Fin 126) :
    ⁅e7H j, e7E γ⁆ = ((e7Root γ j : ℤ) : ℂ) • e7E γ := by
  have h := lie_chevalleyH_chevalleyE .E7 valid_E7
    (finCongr TauCeti.DynkinType.rank_E7.symm j)
    (finCongr TauCeti.DynkinType.numRoots_E7.symm γ)
  rw [simplyConnectedRootDatum_E7_root] at h
  exact h

theorem lie_e7E_neg (γ : Fin 126) :
    ⁅e7E γ, e7E (e7ReflSelf γ)⁆ = ∑ j : Fin 7, ((e7Coroot γ j : ℤ) : ℂ) • e7H j := by
  have h := lie_chevalleyE_neg .E7 valid_E7 (finCongr TauCeti.DynkinType.numRoots_E7.symm γ)
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [simplyConnectedRootDatum_E7_coroot]] at h
  exact h

theorem lie_e7E_neg_simple (j : Fin 7) :
    ⁅e7E (e7Simple j), e7E (e7NegSimple j)⁆ = e7H j := by
  have h := lie_chevalleyE_neg_simpleIndex .E7 valid_E7
    (finCongr TauCeti.DynkinType.rank_E7.symm j)
  rw [← TauCeti.DynkinType.negSimpleIndex_def] at h
  exact h

theorem lie_e7E_e7E_of_add {α β γ : Fin 126} (h : e7Root α + e7Root β = e7Root γ) :
    ⁅e7E α, e7E β⁆ = ((TauCeti.DynkinType.E7.structureConstant valid_E7 α β : ℤ) : ℂ) •
      e7E γ := by
  apply lie_chevalleyE_chevalleyE_of_add .E7 valid_E7
    (α := finCongr TauCeti.DynkinType.numRoots_E7.symm α)
    (β := finCongr TauCeti.DynkinType.numRoots_E7.symm β)
    (γ := finCongr TauCeti.DynkinType.numRoots_E7.symm γ)
  rw [simplyConnectedRootDatum_E7_root, simplyConnectedRootDatum_E7_root,
    simplyConnectedRootDatum_E7_root]
  exact h

theorem lie_e7E_e7E_eq_zero {α β : Fin 126}
    (h1 : e7Root α + e7Root β ∉ Set.range e7Root) (h2 : e7Root α + e7Root β ≠ 0) :
    ⁅e7E α, e7E β⁆ = 0 := by
  apply lie_chevalleyE_chevalleyE_eq_zero .E7 valid_E7
    (α := finCongr TauCeti.DynkinType.numRoots_E7.symm α)
    (β := finCongr TauCeti.DynkinType.numRoots_E7.symm β)
  · rintro ⟨δ, hδ⟩; apply h1; refine ⟨δ, ?_⟩
    rw [simplyConnectedRootDatum_E7_root, simplyConnectedRootDatum_E7_root,
      simplyConnectedRootDatum_E7_root] at hδ
    exact hδ
  · rw [simplyConnectedRootDatum_E7_root, simplyConnectedRootDatum_E7_root]; exact h2

theorem linearIndependent_e7H_sum_e7E : LinearIndependent ℂ (Sum.elim e7H e7E) :=
  linearIndependent_chevalleyH_sum_chevalleyE .E7 valid_E7

theorem e7Root_e7Simple (j : Fin 7) : e7Root (e7Simple j) = CartanMatrix.E 7 j := by
  rw [e7Simple_eq, root_e7SimpleIndex]

theorem e7Root_e7NegSimple (j : Fin 7) : e7Root (e7NegSimple j) = -e7Root (e7Simple j) := by
  let j' := finCongr TauCeti.DynkinType.rank_E7.symm j
  have h : (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root
      (TauCeti.DynkinType.E7.negSimpleIndex valid_E7 j') =
      -(TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root
        (TauCeti.DynkinType.E7.simpleIndex valid_E7 j') := by
    rw [TauCeti.DynkinType.negSimpleIndex_def, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self]
  rw [simplyConnectedRootDatum_E7_root, simplyConnectedRootDatum_E7_root] at h
  exact h

theorem e7Coroot_add_eq {α β γ : Fin 126} (h : e7Root α + e7Root β = e7Root γ) :
    e7Coroot α + e7Coroot β = e7Coroot γ := by
  have hmul : e7CartanConcrete *ᵥ (e7Coroot α + e7Coroot β) = e7CartanConcrete *ᵥ e7Coroot γ := by
    rw [Matrix.mulVec_add, e7CartanConcrete_eq, ← e7Root_eq_mulVec, ← e7Root_eq_mulVec,
      ← e7Root_eq_mulVec, h]
  have h2 := congrArg (e7TwiceInvTable *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e7TwiceInvTable_mul] at h2
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  ext j; have hj := congrFun h2 j; simp only [Pi.smul_apply, smul_eq_mul] at hj; omega

end CentralizerAndE7Tables

section RootSpanSubalgebras

/-- Root indices in `E₇` whose coroots are supported on the simple-node subset `Rsupp`. -/
@[expose] def e7SubRoots (Rsupp : Finset (Fin 7)) : Finset (Fin 126) :=
  Finset.univ.filter fun γ ↦ ∀ j : Fin 7, j ∉ Rsupp → e7CorootVec γ j = 0

theorem mem_e7SubRoots_iff (Rsupp : Finset (Fin 7)) (γ : Fin 126) :
    γ ∈ e7SubRoots Rsupp ↔ ∀ j : Fin 7, j ∉ Rsupp → e7Coroot γ j = 0 := by
  simp only [e7SubRoots, Finset.mem_filter, Finset.mem_univ, true_and, e7CorootVec_eq]

lemma e7SubRoots_mono {R₁ R₂ : Finset (Fin 7)} (hR : R₁ ⊆ R₂) :
    e7SubRoots R₁ ⊆ e7SubRoots R₂ := fun γ hγ ↦
  (mem_e7SubRoots_iff R₂ γ).mpr fun j hj ↦ (mem_e7SubRoots_iff R₁ γ).mp hγ j fun hm ↦ hj (hR hm)

/-- Generating set of `e7SpanSubalgebra Hidx Rsupp`. -/
@[expose] noncomputable def e7SpanGen (Hidx Rsupp : Finset (Fin 7)) :
    Set (simpleLieAlgebra .E7 valid_E7) :=
  (e7H '' (Hidx : Set (Fin 7))) ∪ (e7E '' (e7SubRoots Rsupp : Set (Fin 126)))

private lemma e7Root_e7ReflSelf_rank (γ : Fin TauCeti.DynkinType.E7.numRoots) :
    (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root
      ((TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).reflectionPerm γ γ) =
      -(TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root γ := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

theorem e7Root_e7ReflSelf (γ : Fin 126) : e7Root (e7ReflSelf γ) = -e7Root γ := by
  have h := e7Root_e7ReflSelf_rank (finCongr TauCeti.DynkinType.numRoots_E7.symm γ)
  rw [simplyConnectedRootDatum_E7_root, simplyConnectedRootDatum_E7_root] at h; exact h

private lemma lie_mem_e7SpanSubmodule {Hidx Rsupp : Finset (Fin 7)} (hRH : Rsupp ⊆ Hidx)
    {x y : simpleLieAlgebra .E7 valid_E7} (hx : x ∈ Submodule.span ℂ (e7SpanGen Hidx Rsupp))
    (hy : y ∈ Submodule.span ℂ (e7SpanGen Hidx Rsupp)) :
    ⁅x, y⁆ ∈ Submodule.span ℂ (e7SpanGen Hidx Rsupp) := by
  let S := Submodule.span ℂ (e7SpanGen Hidx Rsupp)
  have hgen : ∀ a ∈ e7SpanGen Hidx Rsupp, ∀ b ∈ e7SpanGen Hidx Rsupp, ⁅a, b⁆ ∈ S := by
    rintro a (⟨i, hi, rfl⟩ | ⟨α, hα, rfl⟩) b (⟨j, hj, rfl⟩ | ⟨β, hβ, rfl⟩)
    · rw [lie_e7H_e7H]; exact S.zero_mem
    · rw [lie_e7H_e7E]; exact S.smul_mem _ (Submodule.subset_span (.inr ⟨β, hβ, rfl⟩))
    · rw [← lie_skew, lie_e7H_e7E]
      exact S.neg_mem (S.smul_mem _ (Submodule.subset_span (.inr ⟨α, hα, rfl⟩)))
    · by_cases hmem : e7Root α + e7Root β ∈ Set.range e7Root
      · obtain ⟨γ, hγ⟩ := hmem; rw [lie_e7E_e7E_of_add hγ.symm]
        have hγr : γ ∈ e7SubRoots Rsupp := (mem_e7SubRoots_iff Rsupp γ).mpr fun j hj ↦ by
          have hc := congrFun (e7Coroot_add_eq hγ.symm) j
          simp only [Pi.add_apply, (mem_e7SubRoots_iff Rsupp α).mp hα j hj,
            (mem_e7SubRoots_iff Rsupp β).mp hβ j hj, add_zero] at hc
          exact hc.symm
        exact S.smul_mem _ (Submodule.subset_span (.inr ⟨γ, hγr, rfl⟩))
      · by_cases h0 : e7Root α + e7Root β = 0
        · have hβneg : β = e7ReflSelf α := e7Root.injective (by
            rw [e7Root_e7ReflSelf]; exact eq_neg_of_add_eq_zero_right h0)
          rw [hβneg, lie_e7E_neg]; refine S.sum_mem fun j _ ↦ ?_
          by_cases hj : j ∈ Hidx
          · exact S.smul_mem _ (Submodule.subset_span (.inl ⟨j, hj, rfl⟩))
          · simp [(mem_e7SubRoots_iff Rsupp α).mp hα j fun hm ↦ hj (hRH hm)]
        · rw [lie_e7E_e7E_eq_zero hmem h0]; exact S.zero_mem
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact hgen a ha b hb
    | zero => simp
    | add _ _ _ _ hb1 hb2 => rw [lie_add]; exact S.add_mem hb1 hb2
    | smul c _ _ hb => rw [lie_smul]; exact S.smul_mem c hb
  | zero => simp
  | add _ _ _ _ ha1 ha2 => rw [add_lie]; exact S.add_mem ha1 ha2
  | smul c _ _ ha => rw [smul_lie]; exact S.smul_mem c ha

/-- The Lie subalgebra of `simpleLieAlgebra .E7 valid_E7` spanned by `e7H j` (`j ∈ Hidx`) and
`e7E γ` (`γ ∈ e7SubRoots Rsupp`), for `Rsupp ⊆ Hidx`. -/
noncomputable def e7SpanSubalgebra (Hidx Rsupp : Finset (Fin 7)) (hRH : Rsupp ⊆ Hidx) :
    LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) where
  __ := Submodule.span ℂ (e7SpanGen Hidx Rsupp)
  lie_mem' hx hy := lie_mem_e7SpanSubmodule hRH hx hy

theorem mem_e7SpanSubalgebra_iff (Hidx Rsupp : Finset (Fin 7)) (hRH : Rsupp ⊆ Hidx)
    (x : simpleLieAlgebra .E7 valid_E7) :
    x ∈ e7SpanSubalgebra Hidx Rsupp hRH ↔ x ∈ Submodule.span ℂ (e7SpanGen Hidx Rsupp) :=
  Iff.rfl

theorem e7H_mem_e7SpanSubalgebra {Hidx Rsupp : Finset (Fin 7)} (hRH : Rsupp ⊆ Hidx)
    {j : Fin 7} (hj : j ∈ Hidx) : e7H j ∈ e7SpanSubalgebra Hidx Rsupp hRH :=
  Submodule.subset_span (.inl ⟨j, hj, rfl⟩)

theorem e7E_mem_e7SpanSubalgebra {Hidx Rsupp : Finset (Fin 7)} (hRH : Rsupp ⊆ Hidx)
    {γ : Fin 126} (hγ : γ ∈ e7SubRoots Rsupp) : e7E γ ∈ e7SpanSubalgebra Hidx Rsupp hRH :=
  Submodule.subset_span (.inr ⟨γ, hγ, rfl⟩)

theorem e7Simple_mem_e7SubRoots {Rsupp : Finset (Fin 7)} {j : Fin 7} (hj : j ∈ Rsupp) :
    e7Simple j ∈ e7SubRoots Rsupp := by
  rw [mem_e7SubRoots_iff]; intro m hm
  rw [e7Simple_eq, coroot_e7SimpleIndex, Pi.single_apply, ite_eq_right]
  exact fun h ↦ False.elim (hm (h ▸ hj))

theorem e7NegSimple_mem_e7SubRoots {Rsupp : Finset (Fin 7)} {j : Fin 7} (hj : j ∈ Rsupp) :
    e7NegSimple j ∈ e7SubRoots Rsupp := by
  rw [mem_e7SubRoots_iff]; intro m hm
  let j' := finCongr TauCeti.DynkinType.rank_E7.symm j
  have hc : (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot
      (TauCeti.DynkinType.E7.negSimpleIndex valid_E7 j') =
      -(TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot
        (TauCeti.DynkinType.E7.simpleIndex valid_E7 j') := by
    rw [TauCeti.DynkinType.negSimpleIndex_def, RootPairing.coroot_reflectionPerm,
      RootPairing.coreflection_apply_self]
  rw [simplyConnectedRootDatum_E7_coroot, simplyConnectedRootDatum_E7_coroot] at hc
  have hc' : e7Coroot (e7NegSimple j) m = -e7Coroot (e7Simple j) m := congrFun hc m
  rw [hc', neg_eq_zero]
  exact (mem_e7SubRoots_iff Rsupp (e7Simple j)).mp (e7Simple_mem_e7SubRoots hj) m hm

theorem e7SpanSubalgebra_mono {H₁ R₁ H₂ R₂ : Finset (Fin 7)}
    (h1 : R₁ ⊆ H₁) (h2 : R₂ ⊆ H₂) (hH : H₁ ⊆ H₂) (hR : R₁ ⊆ R₂) :
    e7SpanSubalgebra H₁ R₁ h1 ≤ e7SpanSubalgebra H₂ R₂ h2 := by
  intro x hx; rw [mem_e7SpanSubalgebra_iff] at hx ⊢
  refine Submodule.span_mono ?_ hx
  rintro y (⟨i, hi, rfl⟩ | ⟨γ, hγ, rfl⟩)
  · exact .inl ⟨i, hH hi, rfl⟩
  · exact .inr ⟨γ, e7SubRoots_mono hR hγ, rfl⟩

/-- Dimension of `e7SpanSubalgebra Hidx Rsupp hRH` equals `Hidx.card + (e7SubRoots Rsupp).card`.
-/
theorem finrank_e7SpanSubalgebra (Hidx Rsupp : Finset (Fin 7)) (hRH : Rsupp ⊆ Hidx) :
    Module.finrank ℂ (e7SpanSubalgebra Hidx Rsupp hRH) =
      Hidx.card + (e7SubRoots Rsupp).card := by
  classical
  let f : (Hidx ⊕ e7SubRoots Rsupp) → e7SpanSubalgebra Hidx Rsupp hRH := fun
    | .inl j => ⟨e7H j.1, e7H_mem_e7SpanSubalgebra hRH j.2⟩
    | .inr γ => ⟨e7E γ.1, e7E_mem_e7SpanSubalgebra hRH γ.2⟩
  let g : (Hidx ⊕ e7SubRoots Rsupp) → (Fin 7 ⊕ Fin 126) := Sum.map Subtype.val Subtype.val
  have hg : Function.Injective g := Sum.map_injective.mpr ⟨Subtype.val_injective,
    Subtype.val_injective⟩
  have hcomp : ((e7SpanSubalgebra Hidx Rsupp hRH).toSubmodule.subtype ∘ f) =
      (Sum.elim e7H e7E) ∘ g := by
    ext (⟨j, hj⟩ | ⟨γ, hγ⟩) <;> rfl
  have hli : LinearIndependent ℂ f :=
    LinearIndependent.of_comp (e7SpanSubalgebra Hidx Rsupp hRH).toSubmodule.subtype
      (by rw [hcomp]; exact linearIndependent_e7H_sum_e7E.comp g hg)
  have hsp_aux : ∀ x ∈ Submodule.span ℂ (e7SpanGen Hidx Rsupp),
      x ∈ (Submodule.span ℂ (Set.range f)).map
        (e7SpanSubalgebra Hidx Rsupp hRH).toSubmodule.subtype := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, hj, rfl⟩ | ⟨γ, hγ, rfl⟩
      · exact ⟨⟨e7H j, e7H_mem_e7SpanSubalgebra hRH hj⟩,
          Submodule.subset_span ⟨.inl ⟨j, hj⟩, rfl⟩, rfl⟩
      · exact ⟨⟨e7E γ, e7E_mem_e7SpanSubalgebra hRH hγ⟩,
          Submodule.subset_span ⟨.inr ⟨γ, hγ⟩, rfl⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => exact Submodule.smul_mem _ c ha
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rintro ⟨x, hx⟩ _; clear ‹_›
    rw [mem_e7SpanSubalgebra_iff] at hx
    rcases hsp_aux x hx with ⟨⟨y, hy⟩, hym, hxy⟩
    have hsub : (⟨y, hy⟩ : e7SpanSubalgebra Hidx Rsupp hRH) = ⟨x, hx⟩ := Subtype.ext hxy
    exact hsub ▸ hym
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_sum,
    Fintype.card_coe, Fintype.card_coe]

private lemma e7_P_root_eq_PR (x : Fin TauCeti.DynkinType.E7.numRoots)
    (m : Fin TauCeti.DynkinType.E7.rank) :
    ((TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root x m : ℚ) =
      (TauCeti.DynkinType.E7.rationalRootSystem valid_E7).root x m := by
  rw [TauCeti.DynkinType.root_rationalRootSystem]

private lemma ad_pow_e7_aux {α β : Fin TauCeti.DynkinType.E7.numRoots}
    (hne0 : ∀ k : ℕ, (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root β +
      ((k + 1 : ℕ) : ℤ) • (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root α ≠ 0)
    (k : ℕ) :
    (LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (chevalleyE .E7 valid_E7 α) ^ k)
        (chevalleyE .E7 valid_E7 β) = 0 ∨
      ∃ γ : Fin TauCeti.DynkinType.E7.numRoots,
        (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root γ =
          (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root β +
            (k : ℤ) • (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root α ∧
        (LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (chevalleyE .E7 valid_E7 α) ^ k)
          (chevalleyE .E7 valid_E7 β) ∈ Submodule.span ℂ {chevalleyE .E7 valid_E7 γ} := by
  let P := TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7
  induction k with
  | zero =>
    exact .inr ⟨β, by rw [Nat.cast_zero, zero_smul, add_zero],
      Submodule.subset_span (Set.mem_singleton _)⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    rcases ih with hk0 | ⟨γ, hγ, hmem⟩
    · exact .inl (by rw [hk0, lie_zero])
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      rw [← hc, lie_smul]
      by_cases hmemR : P.root α + P.root γ ∈ Set.range P.root
      · obtain ⟨δ, hδ⟩ := hmemR
        refine .inr ⟨δ, ?_, ?_⟩
        · have hδ' : P.root δ = P.root α + P.root γ := hδ
          change P.root δ = P.root β + ((k + 1 : ℕ) : ℤ) • P.root α
          rw [hδ', hγ]; push_cast; module
        · exact Submodule.smul_mem _ c (by
            rw [lie_chevalleyE_chevalleyE_of_add .E7 valid_E7 hδ.symm]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      · refine .inl ?_
        have hnz : P.root α + P.root γ ≠ 0 := by
          intro h0; apply hne0 k
          change P.root β + ((k + 1 : ℕ) : ℤ) • P.root α = 0
          rw [← h0, hγ]; push_cast; module
        rw [lie_chevalleyE_chevalleyE_eq_zero .E7 valid_E7 hmemR hnz, smul_zero]

private lemma e7_serre_aux (i j : Fin TauCeti.DynkinType.E7.rank) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (α β : Fin TauCeti.DynkinType.E7.numRoots)
    (hα : (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root α =
      s • (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root
        (TauCeti.DynkinType.E7.simpleIndex valid_E7 i))
    (hβ : (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root β =
      s • (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root
        (TauCeti.DynkinType.E7.simpleIndex valid_E7 j)) :
    (LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (chevalleyE .E7 valid_E7 α) ^
      ((-CartanMatrix.E 7 j i).toNat + 1)) (chevalleyE .E7 valid_E7 β) = 0 := by
  by_cases hij : i = j
  · subst hij
    have hαβ : α = β :=
      (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).root.injective (hα.trans hβ.symm)
    subst hαβ
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, lie_self, map_zero]
  · let P := TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7
    let PR := TauCeti.DynkinType.E7.rationalRootSystem valid_E7
    let bR := TauCeti.DynkinType.E7.rationalBase valid_E7
    have hne_idx : TauCeti.DynkinType.E7.simpleSupportEquiv valid_E7 i ≠
        TauCeti.DynkinType.E7.simpleSupportEquiv valid_E7 j :=
      fun heq ↦ hij ((TauCeti.DynkinType.E7.simpleSupportEquiv valid_E7).injective heq)
    have hli : LinearIndependent ℚ ![PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 i),
        PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 j)] := by
      rw [← TauCeti.DynkinType.coe_simpleSupportEquiv .E7 valid_E7 i,
        ← TauCeti.DynkinType.coe_simpleSupportEquiv .E7 valid_E7 j]
      exact bR.linearIndependent_pair_of_ne hne_idx
    have hne0 : ∀ k : ℕ, P.root β + ((k + 1 : ℕ) : ℤ) • P.root α ≠ 0 := by
      intro k hk
      have hq : (s * ((k + 1 : ℕ) : ℚ)) •
            PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 i) +
          (s : ℚ) • PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 j) = 0 := by
        ext m
        have hm := congrFun hk m
        have hαm := congrFun hα m
        have hβm := congrFun hβ m
        rw [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul] at hm
        rw [Pi.smul_apply, zsmul_eq_mul] at hαm hβm
        have hm' := congrArg (Int.cast (R := ℚ)) hm
        have hαm' := congrArg (Int.cast (R := ℚ)) hαm
        have hβm' := congrArg (Int.cast (R := ℚ)) hβm
        push_cast at hm' hαm' hβm'
        rw [e7_P_root_eq_PR, e7_P_root_eq_PR] at hm'
        rw [e7_P_root_eq_PR, e7_P_root_eq_PR] at hαm' hβm'
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, smul_eq_mul]
        push_cast
        rw [hαm', hβm'] at hm'; linear_combination hm'
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![(s * ((k + 1 : ℕ) : ℚ)), s]
        (by rw [Fin.sum_univ_two]; exact hq) 1
      rcases hs with rfl | rfl <;> norm_num at h0
    rcases ad_pow_e7_aux hne0 ((-CartanMatrix.E 7 j i).toNat + 1) with h0 | ⟨γ, hγ, _⟩
    · exact h0
    · exfalso
      have hrat0 : (s : ℤ) • (PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 j) +
          ((-CartanMatrix.E 7 j i).toNat + 1) •
            PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 i)) ∈ Set.range PR.root := by
        refine ⟨γ, ?_⟩; ext m
        have hm := congrFun hγ m
        have hαm := congrFun hα m
        have hβm := congrFun hβ m
        rw [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] at hm
        rw [Pi.smul_apply, zsmul_eq_mul] at hαm hβm
        have hm' := congrArg (Int.cast (R := ℚ)) hm
        have hαm' := congrArg (Int.cast (R := ℚ)) hαm
        have hβm' := congrArg (Int.cast (R := ℚ)) hβm
        push_cast at hm' hαm' hβm'
        rw [e7_P_root_eq_PR, e7_P_root_eq_PR, e7_P_root_eq_PR] at hm'
        rw [e7_P_root_eq_PR, e7_P_root_eq_PR] at hαm' hβm'
        rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul]
        push_cast
        rw [hαm', hβm'] at hm'; linear_combination hm'
      have hrat : PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 j) +
          ((-CartanMatrix.E 7 j i).toNat + 1) •
            PR.root (TauCeti.DynkinType.E7.simpleIndex valid_E7 i) ∈ Set.range PR.root := by
        rcases hs with rfl | rfl
        · rwa [one_zsmul] at hrat0
        · rwa [neg_one_zsmul, PR.neg_mem_range_root_iff] at hrat0
      have hle : ((-CartanMatrix.E 7 j i).toNat + 1 : ℤ) ≤
          PR.chainTopCoeff (TauCeti.DynkinType.E7.simpleIndex valid_E7 i)
            (TauCeti.DynkinType.E7.simpleIndex valid_E7 j) :=
        Int.ofNat_le.mpr ((PR.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).mp hrat)
      have htop := RootPairing.Base.chainTopCoeff_eq_of_ne (b := bR) hne_idx
      rw [TauCeti.DynkinType.coe_simpleSupportEquiv .E7 valid_E7 i,
        TauCeti.DynkinType.coe_simpleSupportEquiv .E7 valid_E7 j] at htop
      have hp : PR.pairingIn ℤ (TauCeti.DynkinType.E7.simpleIndex valid_E7 j)
          (TauCeti.DynkinType.E7.simpleIndex valid_E7 i) = CartanMatrix.E 7 j i := by
        rw [TauCeti.DynkinType.pairingIn_rationalRootSystem,
          TauCeti.DynkinType.pairingIn_simpleIndex, TauCeti.DynkinType.cartanMatrix_E7]
      rw [hp] at htop
      have hle0 : CartanMatrix.E 7 j i ≤ 0 := by
        rw [← TauCeti.DynkinType.cartanMatrix_E7]
        exact TauCeti.DynkinType.cartanMatrix_apply_le_zero_of_ne (t := .E7) (Ne.symm hij)
      omega

private lemma e7_serre_pos7 (i j : Fin 7) :
    (LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (e7E (e7Simple i)) ^
      ((-CartanMatrix.E 7 j i).toNat + 1)) (e7E (e7Simple j)) = 0 :=
  e7_serre_aux (finCongr TauCeti.DynkinType.rank_E7.symm i)
    (finCongr TauCeti.DynkinType.rank_E7.symm j) 1 (.inl rfl) _ _ (one_smul _ _).symm
    (one_smul _ _).symm

private lemma e7_serre_neg_rank (i j : Fin TauCeti.DynkinType.E7.rank) :
    (LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7)
      (chevalleyE .E7 valid_E7 (TauCeti.DynkinType.E7.negSimpleIndex valid_E7 i)) ^
      ((-CartanMatrix.E 7 j i).toNat + 1))
      (chevalleyE .E7 valid_E7 (TauCeti.DynkinType.E7.negSimpleIndex valid_E7 j)) = 0 :=
  e7_serre_aux i j (-1) (.inr rfl) _ _
    (by rw [TauCeti.DynkinType.negSimpleIndex_def, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, neg_one_smul])
    (by rw [TauCeti.DynkinType.negSimpleIndex_def, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, neg_one_smul])

private lemma e7_serre_neg7 (i j : Fin 7) :
    (LieAlgebra.ad ℂ (simpleLieAlgebra .E7 valid_E7) (e7E (e7NegSimple i)) ^
      ((-CartanMatrix.E 7 j i).toNat + 1)) (e7E (e7NegSimple j)) = 0 :=
  e7_serre_neg_rank (finCongr TauCeti.DynkinType.rank_E7.symm i)
    (finCongr TauCeti.DynkinType.rank_E7.symm j)

private lemma subalg_ad_pow_lie_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (S : LieSubalgebra ℂ L) (n : ℕ) (x y : S)
    (h : (LieAlgebra.ad ℂ L (x : L) ^ (n + 1)) (y : L) = 0) :
    (LieAlgebra.ad ℂ S x ^ n) ⁅x, y⁆ = 0 := by
  have hcoe : ∀ k (z : S),
      ((LieAlgebra.ad ℂ S x ^ k) z : L) = (LieAlgebra.ad ℂ L (x : L) ^ k) (z : L) := fun k ↦ by
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ih]
  apply Subtype.ext
  change ((LieAlgebra.ad ℂ S x ^ n) ⁅x, y⁆ : L) = 0
  rw [hcoe n ⁅x, y⁆]
  have hpow : (LieAlgebra.ad ℂ L (x : L) ^ n) ((⁅x, y⁆ : S) : L) =
      (LieAlgebra.ad ℂ L (x : L) ^ (n + 1)) (y : L) := by
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply]; rfl
  rw [hpow, h]

/-- Canonical isomorphism `simpleLieAlgebra T htT ≃ₗ⁅ℂ⁆ e7SpanSubalgebra Hidx Rsupp hRH`
induced by any simple-root diagram embedding `ι : Fin T.rank ↪ Fin 7`. -/
noncomputable def lieEquiv_e7SpanSubalgebra {T : TauCeti.DynkinType} (htT : T.Valid)
    {Hidx Rsupp : Finset (Fin 7)} (hRH : Rsupp ⊆ Hidx) (ι : Fin T.rank ↪ Fin 7)
    (hιR : ∀ a, ι a ∈ Rsupp)
    (hCartan : ∀ a b, CartanMatrix.E 7 (ι b) (ι a) = T.cartanMatrix.transpose a b)
    (hdim : Hidx.card + (e7SubRoots Rsupp).card = T.rank + T.numRoots) :
    simpleLieAlgebra T htT ≃ₗ⁅ℂ⁆ e7SpanSubalgebra Hidx Rsupp hRH := by
  let _ : FiniteDimensional ℂ (simpleLieAlgebra .E7 valid_E7) := Module.Finite.of_basis e7Bas
  let S := e7SpanSubalgebra Hidx Rsupp hRH
  let _ : FiniteDimensional ℂ S := inferInstance
  let H : Fin T.rank → S := fun a ↦
    ⟨e7H (ι a), e7H_mem_e7SpanSubalgebra hRH (hRH (hιR a))⟩
  let E : Fin T.rank → S := fun a ↦
    ⟨e7E (e7Simple (ι a)), e7E_mem_e7SpanSubalgebra hRH (e7Simple_mem_e7SubRoots (hιR a))⟩
  let F : Fin T.rank → S := fun a ↦
    ⟨e7E (e7NegSimple (ι a)), e7E_mem_e7SpanSubalgebra hRH (e7NegSimple_mem_e7SubRoots (hιR a))⟩
  have hS : TauCeti.IsSerreSystem ℂ T.cartanMatrix.transpose H E F := by
    refine ⟨fun a b ↦ Subtype.ext (lie_e7H_e7H (ι a) (ι b)),
      fun a ↦ Subtype.ext (lie_e7E_neg_simple (ι a)), fun a b hab ↦ ?_,
      fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · apply Subtype.ext
      change ⁅(E a : simpleLieAlgebra .E7 valid_E7), (F b : simpleLieAlgebra .E7 valid_E7)⁆ = 0
      let bR := TauCeti.DynkinType.E7.rationalBase valid_E7
      have hiS := TauCeti.DynkinType.simpleIndex_mem_support (t := .E7) (ht := valid_E7)
        (finCongr TauCeti.DynkinType.rank_E7.symm (ι a))
      have hjS := TauCeti.DynkinType.simpleIndex_mem_support (t := .E7) (ht := valid_E7)
        (finCongr TauCeti.DynkinType.rank_E7.symm (ι b))
      have hneg : e7Root (e7NegSimple (ι b)) = -e7Root (e7Simple (ι b)) :=
        e7Root_e7NegSimple (ι b)
      have hnot : e7Root (e7Simple (ι a)) + e7Root (e7NegSimple (ι b)) ∉ Set.range e7Root := by
        rw [hneg, ← sub_eq_add_neg]; rintro ⟨γ, hγ⟩
        exact bR.sub_notMem_range_root hiS hjS ⟨finCongr TauCeti.DynkinType.numRoots_E7.symm γ, by
          ext m; have hm := congrFun hγ (finCongr TauCeti.DynkinType.rank_E7 m)
          simp only [TauCeti.DynkinType.root_rationalRootSystem,
            simplyConnectedRootDatum_E7_root, Pi.sub_apply] at hm ⊢
          exact_mod_cast hm⟩
      have hnz : e7Root (e7Simple (ι a)) + e7Root (e7NegSimple (ι b)) ≠ 0 := by
        rw [hneg, ← sub_eq_add_neg, sub_ne_zero]; intro heq
        have heq_idx := e7Root.injective heq
        rw [e7Simple_eq, e7Simple_eq] at heq_idx
        exact hab (ι.injective (Fin.ext (by
          simpa only [e7SimpleIndex_val] using congrArg Fin.val heq_idx)))
      exact lie_e7E_e7E_eq_zero hnot hnz
    · apply Subtype.ext
      change ⁅e7H (ι a), e7E (e7Simple (ι b))⁆ =
        (T.cartanMatrix.transpose a b) • e7E (e7Simple (ι b))
      rw [lie_e7H_e7E, e7Root_e7Simple, hCartan a b, Int.cast_smul_eq_zsmul]
    · apply Subtype.ext
      change ⁅e7H (ι a), e7E (e7NegSimple (ι b))⁆ =
        -(T.cartanMatrix.transpose a b • e7E (e7NegSimple (ι b)))
      rw [lie_e7H_e7E, e7Root_e7NegSimple, e7Root_e7Simple, Pi.neg_apply, hCartan a b,
        Int.cast_neg, neg_smul, Int.cast_smul_eq_zsmul]
    · exact subalg_ad_pow_lie_eq_zero S (-T.cartanMatrix.transpose a b).toNat (E a) (E b)
        (by rw [← hCartan a b]; exact e7_serre_pos7 (ι a) (ι b))
    · exact subalg_ad_pow_lie_eq_zero S (-T.cartanMatrix.transpose a b).toNat (F a) (F b)
        (by rw [← hCartan a b]; exact e7_serre_neg7 (ι a) (ι b))
  have hE0 : E ⟨0, T.rank_pos htT⟩ ≠ 0 := fun h0 ↦ by
    have hv : (Sum.elim e7H e7E) (.inr (e7Simple (ι ⟨0, T.rank_pos htT⟩))) = 0 :=
      congrArg Subtype.val h0
    exact linearIndependent_e7H_sum_e7E.ne_zero (.inr (e7Simple (ι ⟨0, T.rank_pos htT⟩))) hv
  have hfin : Module.finrank ℂ S = T.rank + T.numRoots := by
    rw [finrank_e7SpanSubalgebra]; exact hdim
  exact TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem ℂ hS hE0 hfin

theorem lieEquiv_e7SpanSubalgebra_h {T : TauCeti.DynkinType} (htT : T.Valid)
    {Hidx Rsupp : Finset (Fin 7)} (hRH : Rsupp ⊆ Hidx) (ι : Fin T.rank ↪ Fin 7)
    (hιR : ∀ a, ι a ∈ Rsupp)
    (hCartan : ∀ a b, CartanMatrix.E 7 (ι b) (ι a) = T.cartanMatrix.transpose a b)
    (hdim : Hidx.card + (e7SubRoots Rsupp).card = T.rank + T.numRoots) (a : Fin T.rank) :
    (lieEquiv_e7SpanSubalgebra htT hRH ι hιR hCartan hdim (chevalleyH T htT a) :
      simpleLieAlgebra .E7 valid_E7) = e7H (ι a) := by
  rw [lieEquiv_e7SpanSubalgebra, chevalleyH_apply]
  exact congrArg Subtype.val (TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem_h ℂ _ _ _ a)

end RootSpanSubalgebras

section NestedStandardModelSequence

/-- Bourbaki simple-node subset `{0, 1, 2, 3, 4, 5}` cutting out `e₆ ⊂ e₇`. -/
@[expose] def e6NodeSet : Finset (Fin 7) := {0, 1, 2, 3, 4, 5}
/-- Bourbaki simple-node subset `{0, 1, 2, 3, 4}` cutting out `so₁₀ ⊂ e₇`. -/
@[expose] def so10NodeSet : Finset (Fin 7) := {0, 1, 2, 3, 4}
/-- Bourbaki simple-node subset `{0, 1, 2, 3}` cutting out `sl₅ ⊂ e₇`. -/
@[expose] def sl5NodeSet : Finset (Fin 7) := {0, 1, 2, 3}
/-- Bourbaki simple-node subset `{0, 1, 2}` cutting out `[g_SM, g_SM] = sl₂ × sl₃ ⊂ e₇`. -/
@[expose] def smRootSet : Finset (Fin 7) := {0, 1, 2}
/-- Bourbaki simple-node singleton `{1}` cutting out the weak `sl₂` component. -/
@[expose] def sl2RootSet : Finset (Fin 7) := {1}
/-- Bourbaki simple-node pair `{0, 2}` cutting out the colour `sl₃` component. -/
@[expose] def sl3ColorRootSet : Finset (Fin 7) := {0, 2}
/-- Bourbaki simple-node pair `{5, 6}` cutting out the right-handed neutrino `sl₃` in `C(g_SM)`. -/
@[expose] def nuRRootSet : Finset (Fin 7) := {5, 6}
/-- Bourbaki simple-node triple `{4, 5, 6}` cutting out `sl₄` inside `C([g_SM, g_SM])`. -/
@[expose] def sl4CentralRootSet : Finset (Fin 7) := {4, 5, 6}

theorem e6NodeSet_def : e6NodeSet = ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) := by
  unfold e6NodeSet; rfl
theorem so10NodeSet_def : so10NodeSet = ({0, 1, 2, 3, 4} : Finset (Fin 7)) := by
  unfold so10NodeSet; rfl
theorem sl5NodeSet_def : sl5NodeSet = ({0, 1, 2, 3} : Finset (Fin 7)) := by
  unfold sl5NodeSet; rfl
theorem smRootSet_def : smRootSet = ({0, 1, 2} : Finset (Fin 7)) := by
  unfold smRootSet; rfl
theorem sl2RootSet_def : sl2RootSet = ({1} : Finset (Fin 7)) := by
  unfold sl2RootSet; rfl
theorem sl3ColorRootSet_def : sl3ColorRootSet = ({0, 2} : Finset (Fin 7)) := by
  unfold sl3ColorRootSet; rfl
theorem nuRRootSet_def : nuRRootSet = ({5, 6} : Finset (Fin 7)) := by
  unfold nuRRootSet; rfl
theorem sl4CentralRootSet_def : sl4CentralRootSet = ({4, 5, 6} : Finset (Fin 7)) := by
  unfold sl4CentralRootSet; rfl

/-- The `78`-dimensional `e₆` subalgebra inside `e₇` (orthogonal to `ω₇`). -/
noncomputable def e6InE7 : LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) :=
  e7SpanSubalgebra e6NodeSet e6NodeSet Finset.Subset.rfl
theorem e6InE7_def : e6InE7 = e7SpanSubalgebra e6NodeSet e6NodeSet Finset.Subset.rfl := by
  unfold e6InE7; rfl
/-- The `45`-dimensional `so₁₀` (`D₅`) subalgebra inside `e₆ ⊂ e₇`. -/
noncomputable def so10InE7 : LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) :=
  e7SpanSubalgebra so10NodeSet so10NodeSet Finset.Subset.rfl
theorem so10InE7_def :
    so10InE7 = e7SpanSubalgebra so10NodeSet so10NodeSet Finset.Subset.rfl := by
  unfold so10InE7; rfl
/-- The `24`-dimensional `sl₅` (`A₄`) subalgebra inside `so₁₀ ⊂ e₆ ⊂ e₇`. -/
noncomputable def sl5InE7 : LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) :=
  e7SpanSubalgebra sl5NodeSet sl5NodeSet Finset.Subset.rfl
theorem sl5InE7_def : sl5InE7 = e7SpanSubalgebra sl5NodeSet sl5NodeSet Finset.Subset.rfl := by
  unfold sl5InE7; rfl
/-- The `12`-dimensional Standard Model Lie subalgebra `g_SM = ℂ ⊕ sl₂ ⊕ sl₃` inside `sl₅`. -/
noncomputable def smInE7 : LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) :=
  e7SpanSubalgebra sl5NodeSet smRootSet (by decide)
theorem smInE7_def : ∀ h : smRootSet ⊆ sl5NodeSet,
    smInE7 = e7SpanSubalgebra sl5NodeSet smRootSet h := fun _ ↦ by unfold smInE7; rfl
/-- The `11`-dimensional semisimple derived subalgebra `[g_SM, g_SM] = sl₂ ⊕ sl₃`. -/
noncomputable def smDerivedInE7 : LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) :=
  e7SpanSubalgebra smRootSet smRootSet Finset.Subset.rfl
theorem smDerivedInE7_def :
    smDerivedInE7 = e7SpanSubalgebra smRootSet smRootSet Finset.Subset.rfl := by
  unfold smDerivedInE7; rfl
/-- The `sl₂` (`A₁`) weak-isospin subalgebra inside `g_SM`. -/
noncomputable def sl2InSm : LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) :=
  e7SpanSubalgebra sl2RootSet sl2RootSet Finset.Subset.rfl
theorem sl2InSm_def : sl2InSm = e7SpanSubalgebra sl2RootSet sl2RootSet Finset.Subset.rfl := by
  unfold sl2InSm; rfl
/-- The `sl₃` (`A₂`) color gluon subalgebra inside `g_SM`. -/
noncomputable def sl3ColorInSm : LieSubalgebra ℂ (simpleLieAlgebra .E7 valid_E7) :=
  e7SpanSubalgebra sl3ColorRootSet sl3ColorRootSet Finset.Subset.rfl
theorem sl3ColorInSm_def :
    sl3ColorInSm = e7SpanSubalgebra sl3ColorRootSet sl3ColorRootSet Finset.Subset.rfl := by
  unfold sl3ColorInSm; rfl

/-- Nested inclusion chain `smDerivedInE7 ≤ smInE7 ≤ sl5InE7 ≤ so10InE7 ≤ e6InE7 ≤ ⊤`. -/
theorem nested_sequence_le :
    smDerivedInE7 ≤ smInE7 ∧ smInE7 ≤ sl5InE7 ∧ sl5InE7 ≤ so10InE7 ∧
      so10InE7 ≤ e6InE7 ∧ e6InE7 ≤ ⊤ :=
  ⟨e7SpanSubalgebra_mono Finset.Subset.rfl (by decide) (by decide) Finset.Subset.rfl,
   e7SpanSubalgebra_mono (by decide) Finset.Subset.rfl Finset.Subset.rfl (by decide),
   e7SpanSubalgebra_mono Finset.Subset.rfl Finset.Subset.rfl (by decide) (by decide),
   e7SpanSubalgebra_mono Finset.Subset.rfl Finset.Subset.rfl (by decide) (by decide), le_top⟩

/-- Dimensions along the nested sequence: `(78, 45, 24, 12, 11)`. -/
theorem nested_sequence_finranks :
    Module.finrank ℂ e6InE7 = 78 ∧ Module.finrank ℂ so10InE7 = 45 ∧
      Module.finrank ℂ sl5InE7 = 24 ∧ Module.finrank ℂ smInE7 = 12 ∧
      Module.finrank ℂ smDerivedInE7 = 11 := by
  have hsub : (e7SubRoots e6NodeSet).card = 72 ∧ (e7SubRoots so10NodeSet).card = 40 ∧
      (e7SubRoots sl5NodeSet).card = 20 ∧ (e7SubRoots smRootSet).card = 8 := by decide
  have hcards : e6NodeSet.card = 6 ∧ so10NodeSet.card = 5 ∧ sl5NodeSet.card = 4 ∧
      smRootSet.card = 3 := by decide
  rw [e6InE7, so10InE7, sl5InE7, smInE7, smDerivedInE7,
    finrank_e7SpanSubalgebra, finrank_e7SpanSubalgebra, finrank_e7SpanSubalgebra,
    finrank_e7SpanSubalgebra, finrank_e7SpanSubalgebra,
    hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2, hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def lieEquiv_e7Sub {T : TauCeti.DynkinType} (htT : T.Valid) {r : ℕ}
    (hT : T.rank = r) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ a b : Fin T.rank, T.cartanMatrix b a = M (finCongr hT b) (finCongr hT a))
    {Hidx Rsupp : Finset (Fin 7)} (hRH : Rsupp ⊆ Hidx) (v : Fin r → Fin 7)
    (hv : Function.Injective v) (hvR : ∀ x : Fin r, v x ∈ Rsupp)
    (hC : ∀ x y : Fin r, e7CartanConcrete (v y) (v x) = M y x)
    (hdim : Hidx.card + (e7SubRoots Rsupp).card = r + T.numRoots) :
    simpleLieAlgebra T htT ≃ₗ⁅ℂ⁆ e7SpanSubalgebra Hidx Rsupp hRH :=
  let ι : Fin T.rank ↪ Fin 7 :=
    ⟨fun a ↦ v (finCongr hT a), fun _ _ h ↦ (finCongr hT).injective (hv h)⟩
  lieEquiv_e7SpanSubalgebra htT hRH ι (fun a ↦ hvR (finCongr hT a))
    (fun a b ↦ by
      change CartanMatrix.E 7 (ι b) (ι a) = T.cartanMatrix b a
      rw [← e7CartanConcrete_eq, hM a b]
      exact hC (finCongr hT a) (finCongr hT b))
    (hdim.trans (by rw [hT]))

/-- Explicit isomorphism `e6InE7 ≃ₗ⁅ℂ⁆ simpleLieAlgebra .E6 valid_E6`. -/
noncomputable def e6InE7_equiv :
    e6InE7 ≃ₗ⁅ℂ⁆ simpleLieAlgebra .E6 valid_E6 :=
  (lieEquiv_e7Sub valid_E6 TauCeti.DynkinType.rank_E6 (CartanMatrix.E 6)
    (fun a b ↦ by rw [TauCeti.DynkinType.cartanMatrix_E6]; rfl)
    Finset.Subset.rfl (fun x ↦ ⟨x.1, by omega⟩)
    (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (by decide) (by rw [CartanMatrix.E_six_eq]; decide)
    (by rw [TauCeti.DynkinType.numRoots_E6]; decide)).symm

/-- Explicit isomorphism `so10InE7 ≃ₗ⁅ℂ⁆ so (Fin 5 ⊕ Fin 5) ℂ`. -/
noncomputable def so10InE7_equiv :
    so10InE7 ≃ₗ⁅ℂ⁆ so (Fin 5 ⊕ Fin 5) ℂ :=
  (lieEquiv_e7Sub (valid_D.mpr (by decide)) (TauCeti.DynkinType.rank_D 5) (CartanMatrix.D 5)
    (fun a b ↦ by rw [TauCeti.DynkinType.cartanMatrix_D]; rfl)
    Finset.Subset.rfl ![0, 2, 3, 1, 4] (by decide) (by decide) (by decide)
    (by rw [TauCeti.DynkinType.numRoots_D]; decide)).symm.trans (lieEquiv_D_so 5 (by decide))

/-- Canonical isomorphism `simpleLieAlgebra (.A 4) _ ≃ₗ⁅ℂ⁆ sl5InE7` along `![1, 3, 2, 0]`. -/
noncomputable def a4ToSl5InE7Equiv :
    simpleLieAlgebra (.A 4) (valid_A.mpr (by decide)) ≃ₗ⁅ℂ⁆ sl5InE7 :=
  lieEquiv_e7Sub (valid_A.mpr (by decide)) (TauCeti.DynkinType.rank_A 4) (CartanMatrix.A 4)
    (fun a b ↦ by rw [TauCeti.DynkinType.cartanMatrix_A]; rfl)
    Finset.Subset.rfl ![1, 3, 2, 0] (by decide) (by decide) (by decide)
    (by rw [TauCeti.DynkinType.numRoots_A]; decide)

theorem a4ToSl5InE7Equiv_h (a : Fin (TauCeti.DynkinType.A 4).rank) :
    (a4ToSl5InE7Equiv (chevalleyH (.A 4) (valid_A.mpr (by decide)) a) :
      simpleLieAlgebra .E7 valid_E7) =
      e7H (![1, 3, 2, 0] (finCongr (TauCeti.DynkinType.rank_A 4) a)) := by
  rw [a4ToSl5InE7Equiv, lieEquiv_e7Sub]
  exact lieEquiv_e7SpanSubalgebra_h _ _ _ _ _ _ a

/-- Explicit isomorphism `sl5InE7 ≃ₗ⁅ℂ⁆ sl (Fin 5) ℂ`. -/
noncomputable def sl5InE7_equiv : sl5InE7 ≃ₗ⁅ℂ⁆ sl (Fin 5) ℂ :=
  a4ToSl5InE7Equiv.symm.trans (lieEquiv_A_sl 4 (by decide))

/-- Explicit isomorphism `sl2InSm ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ`. -/
noncomputable def sl2InSm_equiv : sl2InSm ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ :=
  (lieEquiv_e7Sub (valid_A.mpr (by decide)) (TauCeti.DynkinType.rank_A 1) (CartanMatrix.A 1)
    (fun a b ↦ by rw [TauCeti.DynkinType.cartanMatrix_A]; rfl)
    Finset.Subset.rfl ![1] (by decide) (by decide) (by decide)
    (by rw [TauCeti.DynkinType.numRoots_A]; decide)).symm.trans (lieEquiv_A_sl 1 (by decide))

/-- Explicit isomorphism `sl3ColorInSm ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ`. -/
noncomputable def sl3ColorInSm_equiv : sl3ColorInSm ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ :=
  (lieEquiv_e7Sub (valid_A.mpr (by decide)) (TauCeti.DynkinType.rank_A 2) (CartanMatrix.A 2)
    (fun a b ↦ by rw [TauCeti.DynkinType.cartanMatrix_A]; rfl)
    Finset.Subset.rfl ![0, 2] (by decide) (by decide) (by decide)
    (by rw [TauCeti.DynkinType.numRoots_A]; decide)).symm.trans (lieEquiv_A_sl 2 (by decide))

/-- Explicit isomorphism `e7SpanSubalgebra {5,6} {5,6} ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ` (`ν_R` `sl₃`). -/
noncomputable def nuRSubalgebra_equiv :
    e7SpanSubalgebra nuRRootSet nuRRootSet Finset.Subset.rfl ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ :=
  (lieEquiv_e7Sub (valid_A.mpr (by decide)) (TauCeti.DynkinType.rank_A 2) (CartanMatrix.A 2)
    (fun a b ↦ by rw [TauCeti.DynkinType.cartanMatrix_A]; rfl)
    Finset.Subset.rfl ![5, 6] (by decide) (by decide) (by decide)
    (by rw [TauCeti.DynkinType.numRoots_A]; decide)).symm.trans (lieEquiv_A_sl 2 (by decide))

/-- Explicit isomorphism `e7SpanSubalgebra {4,5,6} {4,5,6} ≃ₗ⁅ℂ⁆ sl (Fin 4) ℂ`. -/
noncomputable def sl4CentralSubalgebra_equiv :
    e7SpanSubalgebra sl4CentralRootSet sl4CentralRootSet Finset.Subset.rfl ≃ₗ⁅ℂ⁆ sl (Fin 4) ℂ :=
  (lieEquiv_e7Sub (valid_A.mpr (by decide)) (TauCeti.DynkinType.rank_A 3) (CartanMatrix.A 3)
    (fun a b ↦ by rw [TauCeti.DynkinType.cartanMatrix_A]; rfl)
    Finset.Subset.rfl ![4, 5, 6] (by decide) (by decide) (by decide)
    (by rw [TauCeti.DynkinType.numRoots_A]; decide)).symm.trans (lieEquiv_A_sl 3 (by decide))

end NestedStandardModelSequence

end Papers.arxiv_2012_03933
