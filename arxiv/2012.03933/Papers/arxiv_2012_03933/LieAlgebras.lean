module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicLie
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovReduction
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Finrank
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.NumberOfRoots
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Vector

import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
import PaperLib.AlgebraicGeometry.SphericalFlagVariety.CominusculePeel
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.Orthogonal.TypeD.Serre.Presentation
import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

/-!
# Complex Simple Lie Algebras and Figure 3 Classification

Formalizes Theorem 5.1 and Figure 3 of Section 5 of Benjamin Nasmith's *An Exceptional
Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933`):

* Theorem 5.1 (`\label{rootsandLiealgebras}`): existence (`simpleLieAlgebra`,
  `isSimple_simpleLieAlgebra`, `finrank_simpleLieAlgebra`), Chevalley basis generators and
  relations (`chevalleyH`, `chevalleyE`, `lie_chevalleyH_chevalleyH`, `lie_chevalleyH_chevalleyE`,
  `lie_chevalleyE_neg`, `lie_chevalleyE_neg_simpleIndex`, `lie_chevalleyCoroot_chevalleyE`,
  `lie_chevalleyE_chevalleyE_of_add`, `lie_chevalleyE_chevalleyE_eq_zero`), Cartan grading
  (`cartanGrading_isInternal`), and uniqueness up to Lie algebra isomorphism
  (`IsChevalleyBasis`, `HasChevalleyPresentation`, `nonempty_lieEquiv_of_hasChevalleyPresentation`).
* Figure 3 (`\label{simpleLieAlgebras}`): explicit Lie algebra isomorphisms `lieEquiv_A_sl`
  (`Aₙ ≃ slₙ₊₁`, `dim = n(n+2)`), `lieEquiv_D_so` (`Dₙ ≃ so₂ₙ`, `dim = n(2n-1)`), and dimensions
  of `E₆`, `E₇`, and `E₈` (`E6_lieAlgebra_dims`, `E7_lieAlgebra_dims`, `E8_lieAlgebra_dims`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped TensorProduct
open LieAlgebra

section Theorem51

/-- The canonical complex simple Lie algebra `ℂ ⊗[ℚ] t.lieAlgebra ht` attached to a valid
Dynkin type `t`. -/
abbrev simpleLieAlgebra (t : TauCeti.DynkinType) (ht : t.Valid) : Type :=
  ℂ ⊗[ℚ] t.lieAlgebra ht

/-- Theorem 5.1 (simplicity): `simpleLieAlgebra t ht` is a simple Lie algebra over `ℂ`. -/
theorem isSimple_simpleLieAlgebra (t : TauCeti.DynkinType) (ht : t.Valid) :
    LieAlgebra.IsSimple ℂ (simpleLieAlgebra t ht) :=
  TauCeti.PopovProof.isSimple_lieAlgebra_baseChange ℂ

/-- Dimension formula for `simpleLieAlgebra t ht`: `rank + numRoots`. -/
theorem finrank_simpleLieAlgebra (t : TauCeti.DynkinType) (ht : t.Valid) :
    Module.finrank ℂ (simpleLieAlgebra t ht) = t.rank + t.numRoots :=
  TauCeti.PopovProof.finrank_lieAlgebra_baseChange ℂ

/-- The `i`-th Chevalley Cartan basis element `h_i` in `simpleLieAlgebra t ht`. -/
noncomputable def chevalleyH (t : TauCeti.DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    simpleLieAlgebra t ht :=
  (1 : ℂ) ⊗ₜ[ℚ] (t.lieBasis ht).h i

theorem chevalleyH_def (t : TauCeti.DynkinType) (ht : t.Valid) :
    chevalleyH t ht = fun i : Fin t.rank ↦ (1 : ℂ) ⊗ₜ[ℚ] (t.lieBasis ht).h i := (rfl)

theorem chevalleyH_apply (t : TauCeti.DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    chevalleyH t ht i = (1 : ℂ) ⊗ₜ[ℚ] (t.lieBasis ht).h i := (rfl)

/-- The `γ`-th Chevalley root vector `e_γ` in `simpleLieAlgebra t ht`. -/
noncomputable def chevalleyE (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    simpleLieAlgebra t ht :=
  (1 : ℂ) ⊗ₜ[ℚ] t.chevalleySystem ht γ

theorem chevalleyE_def (t : TauCeti.DynkinType) (ht : t.Valid) :
    chevalleyE t ht = fun γ : Fin t.numRoots ↦ (1 : ℂ) ⊗ₜ[ℚ] t.chevalleySystem ht γ := (rfl)

theorem chevalleyE_apply (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    chevalleyE t ht γ = (1 : ℂ) ⊗ₜ[ℚ] t.chevalleySystem ht γ := (rfl)

/-- The Cartan generators pairwise commute: `[h_i, h_j] = 0`. -/
@[simp] theorem lie_chevalleyH_chevalleyH (t : TauCeti.DynkinType) (ht : t.Valid)
    (i j : Fin t.rank) : ⁅chevalleyH t ht i, chevalleyH t ht j⁆ = 0 := by
  rw [chevalleyH_apply, chevalleyH_apply, LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  have h0 : ⁅(t.lieBasis ht).h i, (t.lieBasis ht).h j⁆ = 0 := by
    rw [← t.coe_cartanBasis ht i, ← t.coe_cartanBasis ht j, ← LieSubalgebra.coe_bracket,
      trivial_lie_zero, ZeroMemClass.coe_zero]
  rw [h0, TensorProduct.tmul_zero]

/-- The Cartan subalgebra spanned by `chevalleyH t ht`. -/
noncomputable def chevalleyCartanSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid) :
    LieSubalgebra ℂ (simpleLieAlgebra t ht) where
  __ := Submodule.span ℂ (Set.range (chevalleyH t ht))
  lie_mem' {x y} hx hy := by
    change x ∈ Submodule.span ℂ (Set.range (chevalleyH t ht)) at hx
    change y ∈ Submodule.span ℂ (Set.range (chevalleyH t ht)) at hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j, rfl⟩ := hb
        rw [lie_chevalleyH_chevalleyH]; exact Submodule.zero_mem _
      | zero => simp
      | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
    | zero => simp
    | add _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [smul_lie]; exact Submodule.smul_mem _ c ha

theorem mem_chevalleyCartanSubalgebra_iff (t : TauCeti.DynkinType) (ht : t.Valid)
    (x : simpleLieAlgebra t ht) :
    x ∈ chevalleyCartanSubalgebra t ht ↔ x ∈ Submodule.span ℂ (Set.range (chevalleyH t ht)) :=
  Iff.rfl

instance instIsLieAbelianChevalleyCartanSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid) :
    IsLieAbelian (chevalleyCartanSubalgebra t ht) := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
  apply Subtype.ext; change ⁅x, y⁆ = 0
  rw [mem_chevalleyCartanSubalgebra_iff] at hx hy
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb => obtain ⟨j, rfl⟩ := hb; exact lie_chevalleyH_chevalleyH t ht i j
    | zero => simp
    | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul c _ _ ha => rw [lie_smul, ha, smul_zero]
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
  | smul c _ _ ha => rw [smul_lie, ha, smul_zero]⟩

theorem linearIndependent_chevalleyH_sum_chevalleyE (t : TauCeti.DynkinType) (ht : t.Valid) :
    LinearIndependent ℂ (Sum.elim (chevalleyH t ht) (chevalleyE t ht)) := by
  have h : Sum.elim (chevalleyH t ht) (chevalleyE t ht) = ⇑(t.chevalleyBasisK ht ℂ) := by
    ext (i | γ) <;> simp [chevalleyH_apply, chevalleyE_apply]
  rw [h]; exact (t.chevalleyBasisK ht ℂ).linearIndependent

theorem span_chevalleyH_sum_chevalleyE_eq_top (t : TauCeti.DynkinType) (ht : t.Valid) :
    Submodule.span ℂ (Set.range (Sum.elim (chevalleyH t ht) (chevalleyE t ht))) = ⊤ := by
  have h : Sum.elim (chevalleyH t ht) (chevalleyE t ht) = ⇑(t.chevalleyBasisK ht ℂ) := by
    ext (i | γ) <;> simp [chevalleyH_apply, chevalleyE_apply]
  rw [h]; exact (t.chevalleyBasisK ht ℂ).span_eq

theorem finrank_chevalleyCartanSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid) :
    Module.finrank ℂ (chevalleyCartanSubalgebra t ht) = t.rank := by
  have hli : LinearIndependent ℂ (fun i : Fin t.rank ↦
      (⟨chevalleyH t ht i, Submodule.subset_span ⟨i, rfl⟩⟩ : chevalleyCartanSubalgebra t ht)) :=
    LinearIndependent.of_comp (chevalleyCartanSubalgebra t ht).toSubmodule.subtype
      ((linearIndependent_chevalleyH_sum_chevalleyE t ht).comp Sum.inl Sum.inl_injective)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin t.rank ↦
      (⟨chevalleyH t ht i, Submodule.subset_span ⟨i, rfl⟩⟩ : chevalleyCartanSubalgebra t ht)) := by
    intro ⟨x, hx⟩ htop
    clear htop
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => exact Submodule.smul_mem _ c ha
  let b := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private lemma tmul_intCast_rat_smul (t : TauCeti.DynkinType) (ht : t.Valid) (z : ℤ)
    (v : t.lieAlgebra ht) :
    (1 : ℂ) ⊗ₜ[ℚ] (((z : ℤ) : ℚ) • v) = ((z : ℤ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
  have h1 : (((z : ℤ) : ℂ) • (1 : ℂ)) ⊗ₜ[ℚ] v = ((z : ℤ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v) :=
    TensorProduct.smul_tmul' _ _ _
  rw [smul_eq_mul, mul_one] at h1
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, map_intCast, h1]

/-- Bracket of Cartan generator `h_j` and root vector `e_γ`. -/
theorem lie_chevalleyH_chevalleyE (t : TauCeti.DynkinType) (ht : t.Valid)
    (j : Fin t.rank) (γ : Fin t.numRoots) :
    ⁅chevalleyH t ht j, chevalleyE t ht γ⁆ =
      (((t.simplyConnectedRootDatum ht).root γ j : ℤ) : ℂ) • chevalleyE t ht γ := by
  rw [chevalleyH_apply, chevalleyE_apply, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
    t.lie_lieBasis_h_chevalleySystem ht γ j]
  exact tmul_intCast_rat_smul t ht _ _

/-- Bracket of general opposite root vectors: `[e_γ, e_{-γ}] = ∑ j, coroot γ j • h_j`. -/
theorem lie_chevalleyE_neg (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    ⁅chevalleyE t ht γ,
      chevalleyE t ht ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)⁆ =
      ∑ j : Fin t.rank,
        (((t.simplyConnectedRootDatum ht).coroot γ j : ℤ) : ℂ) • chevalleyH t ht j := by
  rw [chevalleyE_apply, chevalleyE_apply, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
    t.lie_chevalleySystem_reflectionPerm_self ht γ, t.coroot_rootEquiv_eq_sum_h ht γ,
    TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact tmul_intCast_rat_smul t ht _ _

/-- Bracket of opposite simple root vectors: `[e_{α_i}, e_{-α_i}] = h_i`. -/
theorem lie_chevalleyE_neg_simpleIndex (t : TauCeti.DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    ⁅chevalleyE t ht (t.simpleIndex ht i),
      chevalleyE t ht ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
        (t.simpleIndex ht i))⁆ = chevalleyH t ht i := by
  rw [lie_chevalleyE_neg, Finset.sum_eq_single i]
  · simp [t.coroot_simpleIndex ht i]
  · intro j _ hji; simp [t.coroot_simpleIndex ht i, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Action of the coroot `[e_γ, e_{-γ}]` on `e_δ`. -/
theorem lie_chevalleyCoroot_chevalleyE (t : TauCeti.DynkinType) (ht : t.Valid)
    (γ δ : Fin t.numRoots) :
    ⁅∑ j : Fin t.rank,
        (((t.simplyConnectedRootDatum ht).coroot γ j : ℤ) : ℂ) • chevalleyH t ht j,
      chevalleyE t ht δ⁆ =
      (((t.simplyConnectedRootDatum ht).pairingIn ℤ δ γ : ℤ) : ℂ) • chevalleyE t ht δ := by
  simp only [sum_lie, smul_lie, lie_chevalleyH_chevalleyE, smul_smul, ← Finset.sum_smul]
  congr 1
  have hp : (t.simplyConnectedRootDatum ht).pairingIn ℤ δ γ =
      ∑ j : Fin t.rank, (t.simplyConnectedRootDatum ht).root δ j *
        (t.simplyConnectedRootDatum ht).coroot γ j := by
    have ha := (t.simplyConnectedRootDatum ht).algebraMap_pairingIn ℤ δ γ
    rw [← RootPairing.root_coroot_eq_pairing, t.toLinearMap_simplyConnectedRootDatum ht,
      dotProduct] at ha
    simpa using ha
  rw [hp, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

/-- Bracket of root vectors whose sum is a root: `[e_α, e_β] = N_{α,β} e_γ`. -/
theorem lie_chevalleyE_chevalleyE_of_add (t : TauCeti.DynkinType) (ht : t.Valid)
    {α β γ : Fin t.numRoots}
    (h : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β =
      (t.simplyConnectedRootDatum ht).root γ) :
    ⁅chevalleyE t ht α, chevalleyE t ht β⁆ =
      ((t.structureConstant ht α β : ℤ) : ℂ) • chevalleyE t ht γ := by
  rw [chevalleyE_apply, chevalleyE_apply, chevalleyE_apply,
    LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
    t.lie_chevalleySystem_eq_structureConstant_zsmul h.symm, ← Int.cast_smul_eq_zsmul ℚ]
  simp [TensorProduct.smul_tmul', Algebra.smul_def]

/-- Bracket of root vectors vanishes when `α + β` is neither a root nor `0`. -/
theorem lie_chevalleyE_chevalleyE_eq_zero (t : TauCeti.DynkinType) (ht : t.Valid)
    {α β : Fin t.numRoots}
    (h1 : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root)
    (h2 : (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0) :
    ⁅chevalleyE t ht α, chevalleyE t ht β⁆ = 0 := by
  rw [chevalleyE_apply, chevalleyE_apply, LieAlgebra.ExtendScalars.bracket_tmul, mul_one,
    t.lie_chevalleySystem_eq_zero h1 h2, TensorProduct.tmul_zero]

/-- The 1-dimensional root space `𝔤_γ = ℂ • e_γ`. -/
noncomputable def rootSpaceSubmodule (t : TauCeti.DynkinType) (ht : t.Valid)
    (γ : Fin t.numRoots) : Submodule ℂ (simpleLieAlgebra t ht) :=
  Submodule.span ℂ {chevalleyE t ht γ}

theorem rootSpaceSubmodule_def (t : TauCeti.DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    rootSpaceSubmodule t ht γ = Submodule.span ℂ {chevalleyE t ht γ} := (rfl)

theorem finrank_rootSpaceSubmodule (t : TauCeti.DynkinType) (ht : t.Valid)
    (γ : Fin t.numRoots) : Module.finrank ℂ (rootSpaceSubmodule t ht γ) = 1 := by
  have hne : chevalleyE t ht γ ≠ 0 := by
    simpa using (linearIndependent_chevalleyH_sum_chevalleyE t ht).ne_zero (.inr γ)
  exact finrank_span_singleton hne

/-- The Cartan grading `𝔤 = 𝔥 ⊕ ⨁_{γ ∈ Φ} 𝔤_γ`. -/
theorem cartanGrading_isInternal (t : TauCeti.DynkinType) (ht : t.Valid) :
    DirectSum.IsInternal (Option.elim · (chevalleyCartanSubalgebra t ht).toSubmodule
      (rootSpaceSubmodule t ht)) := by
  classical
  let w : Fin t.rank ⊕ Fin t.numRoots → Option (Fin t.numRoots) :=
    Sum.elim (fun _ ↦ none) some
  have hw : ∀ c : Option (Fin t.numRoots),
      Submodule.span ℂ (⇑(t.chevalleyBasisK ht ℂ) '' {i | w i = c}) =
        c.elim (chevalleyCartanSubalgebra t ht).toSubmodule (rootSpaceSubmodule t ht) := by
    rintro (_ | γ)
    · change Submodule.span ℂ _ = Submodule.span ℂ (Set.range (chevalleyH t ht))
      congr 1; ext x; simp [w, chevalleyH_apply]
    · simp only [Option.elim_some, rootSpaceSubmodule_def, chevalleyE_apply]
      congr 1; ext x; simp [w, eq_comm]
  simpa only [hw] using (t.chevalleyBasisK ht ℂ).isInternal_span_image_fiber w

/-- Chevalley basis conditions for an arbitrary complex Lie algebra `L` of Dynkin type `t`. -/
structure IsChevalleyBasis (t : TauCeti.DynkinType) (ht : t.Valid) {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (h : Fin t.rank → L) (e : Fin t.numRoots → L) : Prop where
  linearIndependent : LinearIndependent ℂ (Sum.elim h e)
  span_eq_top : Submodule.span ℂ (Set.range (Sum.elim h e)) = ⊤
  lie_h_h : ∀ i j : Fin t.rank, ⁅h i, h j⁆ = 0
  lie_h_e : ∀ (j : Fin t.rank) (γ : Fin t.numRoots),
    ⁅h j, e γ⁆ = (((t.simplyConnectedRootDatum ht).root γ j : ℤ) : ℂ) • e γ
  lie_e_neg_simple : ∀ i : Fin t.rank,
    ⁅e (t.simpleIndex ht i),
      e ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
        (t.simpleIndex ht i))⁆ = h i
  lie_e_e_mem_span : ∀ {α β γ : Fin t.numRoots},
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β =
      (t.simplyConnectedRootDatum ht).root γ →
    ⁅e α, e β⁆ ∈ Submodule.span ℂ {e γ}
  lie_e_e_eq_zero : ∀ {α β : Fin t.numRoots},
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
      Set.range (t.simplyConnectedRootDatum ht).root →
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ≠ 0 →
    ⁅e α, e β⁆ = 0

/-- Existence of a Chevalley basis of Dynkin type `t` on a complex Lie algebra `L`. -/
def HasChevalleyPresentation (t : TauCeti.DynkinType) (ht : t.Valid) (L : Type*)
    [LieRing L] [LieAlgebra ℂ L] : Prop :=
  ∃ (h : Fin t.rank → L) (e : Fin t.numRoots → L), IsChevalleyBasis t ht h e

theorem hasChevalleyPresentation_def (t : TauCeti.DynkinType) (ht : t.Valid) (L : Type*)
    [LieRing L] [LieAlgebra ℂ L] :
    HasChevalleyPresentation t ht L ↔
      ∃ (h : Fin t.rank → L) (e : Fin t.numRoots → L), IsChevalleyBasis t ht h e := Iff.rfl

/-- `simpleLieAlgebra t ht` admits a Chevalley presentation. -/
theorem hasChevalleyPresentation_simpleLieAlgebra (t : TauCeti.DynkinType) (ht : t.Valid) :
    HasChevalleyPresentation t ht (simpleLieAlgebra t ht) :=
  ⟨chevalleyH t ht, chevalleyE t ht,
    { linearIndependent := linearIndependent_chevalleyH_sum_chevalleyE t ht
      span_eq_top := span_chevalleyH_sum_chevalleyE_eq_top t ht
      lie_h_h := lie_chevalleyH_chevalleyH t ht
      lie_h_e := lie_chevalleyH_chevalleyE t ht
      lie_e_neg_simple := lie_chevalleyE_neg_simpleIndex t ht
      lie_e_e_mem_span := fun hadd ↦ by
        rw [lie_chevalleyE_chevalleyE_of_add t ht hadd]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      lie_e_e_eq_zero := lie_chevalleyE_chevalleyE_eq_zero t ht }⟩

private lemma ad_pow_chevalley_aux (t : TauCeti.DynkinType) (ht : t.Valid)
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] {h : Fin t.rank → L} {e : Fin t.numRoots → L}
    (hc : IsChevalleyBasis t ht h e) {α β : Fin t.numRoots}
    (hne0 : ∀ k : ℕ, (t.simplyConnectedRootDatum ht).root β +
      ((k + 1 : ℕ) : ℤ) • (t.simplyConnectedRootDatum ht).root α ≠ 0) :
    ∀ k : ℕ, (LieAlgebra.ad ℂ L (e α) ^ k) (e β) = 0 ∨
      ∃ γ : Fin t.numRoots,
        (t.simplyConnectedRootDatum ht).root γ =
          (t.simplyConnectedRootDatum ht).root β + (k : ℤ) •
            (t.simplyConnectedRootDatum ht).root α ∧
        (LieAlgebra.ad ℂ L (e α) ^ k) (e β) ∈ Submodule.span ℂ {e γ} := by
  let P := t.simplyConnectedRootDatum ht
  intro k
  induction k with
  | zero =>
    right; refine ⟨β, by simp, Submodule.subset_span (Set.mem_singleton _)⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    rcases ih with hk0 | ⟨γ, hγ, hmem⟩
    · left; rw [hk0, lie_zero]
    · obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp hmem
      rw [← hc_eq, lie_smul]
      by_cases hmemR : P.root α + P.root γ ∈ Set.range P.root
      · obtain ⟨δ, hδ⟩ := hmemR
        right; refine ⟨δ, ?_, ?_⟩
        · have hδ' : P.root δ = P.root α + P.root γ := hδ
          change P.root δ = P.root β + ((k + 1 : ℕ) : ℤ) • P.root α
          rw [hδ', hγ]; push_cast; module
        · exact Submodule.smul_mem _ c (hc.lie_e_e_mem_span hδ.symm)
      · left
        have hnz : P.root α + P.root γ ≠ 0 := by
          intro h0; apply hne0 k
          change P.root β + ((k + 1 : ℕ) : ℤ) • P.root α = 0
          rw [← h0, hγ]; push_cast; module
        rw [hc.lie_e_e_eq_zero hmemR hnz, smul_zero]

/-- Theorem 5.1 (uniqueness): any complex Lie algebra with a Chevalley presentation of type `t`
is Lie-algebra isomorphic to `simpleLieAlgebra t ht`. -/
theorem nonempty_lieEquiv_of_hasChevalleyPresentation {t : TauCeti.DynkinType} (ht : t.Valid)
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] (hL : HasChevalleyPresentation t ht L) :
    Nonempty (simpleLieAlgebra t ht ≃ₗ⁅ℂ⁆ L) := by
  classical
  obtain ⟨h, e, hc⟩ := hL
  let bas : Module.Basis (Fin t.rank ⊕ Fin t.numRoots) ℂ L :=
    Module.Basis.mk hc.linearIndependent hc.span_eq_top.ge
  let _ : FiniteDimensional ℂ L := Module.Finite.of_basis bas
  have hdim : Module.finrank ℂ L = t.rank + t.numRoots := by
    rw [Module.finrank_eq_card_basis bas, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let P := t.simplyConnectedRootDatum ht
  let PR := t.rationalRootSystem ht
  let bR := t.rationalBase ht
  let neg : Fin t.numRoots → Fin t.numRoots := fun γ ↦ P.reflectionPerm γ γ
  let H : Fin t.rank → L := h
  let E : Fin t.rank → L := fun i ↦ e (t.simpleIndex ht i)
  let F : Fin t.rank → L := fun i ↦ e (neg (t.simpleIndex ht i))
  have hneg_r (a : Fin t.rank) : P.root (neg (t.simpleIndex ht a)) =
      -P.root (t.simpleIndex ht a) := by
    change P.root (P.reflectionPerm (t.simpleIndex ht a) (t.simpleIndex ht a)) = _
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hS : TauCeti.IsSerreSystem ℂ t.cartanMatrix.transpose H E F := by
    refine ⟨hc.lie_h_h, hc.lie_e_neg_simple, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hiS : t.simpleIndex ht i ∈ bR.support := t.simpleIndex_mem_support i
      have hjS : t.simpleIndex ht j ∈ bR.support := t.simpleIndex_mem_support j
      have hnot : P.root (t.simpleIndex ht i) + P.root (neg (t.simpleIndex ht j)) ∉
          Set.range P.root := by
        rw [hneg_r j, ← sub_eq_add_neg]
        rintro ⟨γ, hγ⟩
        have hrat : PR.root γ = PR.root (t.simpleIndex ht i) - PR.root (t.simpleIndex ht j) := by
          ext m; have hm := congrFun hγ m
          simp only [PR, t.root_rationalRootSystem ht, Pi.sub_apply] at hm ⊢
          exact_mod_cast hm
        exact bR.sub_notMem_range_root hiS hjS ⟨γ, hrat⟩
      have hnz : P.root (t.simpleIndex ht i) + P.root (neg (t.simpleIndex ht j)) ≠ 0 := by
        rw [hneg_r j, ← sub_eq_add_neg, sub_ne_zero]
        intro heq
        have heq_idx : t.simpleIndex ht i = t.simpleIndex ht j := P.root.injective heq
        exact hij (Fin.ext (by
          have hv := congrArg Fin.val heq_idx
          rwa [t.simpleIndex_val ht i, t.simpleIndex_val ht j] at hv))
      exact hc.lie_e_e_eq_zero hnot hnz
    · intro i j
      rw [hc.lie_h_e, t.root_simpleIndex ht j, Matrix.transpose_apply, Int.cast_smul_eq_zsmul]
    · intro i j
      have hneg : P.root (neg (t.simpleIndex ht j)) i = -t.cartanMatrix j i := by
        rw [hneg_r j, Pi.neg_apply, t.root_simpleIndex ht j]
      rw [hc.lie_h_e, hneg, Matrix.transpose_apply, Int.cast_neg, neg_smul,
        Int.cast_smul_eq_zsmul]
    · intro i j
      by_cases hij : i = j
      · subst hij; simp [E]
      · have hne_idx : t.simpleSupportEquiv ht i ≠ t.simpleSupportEquiv ht j := fun heq ↦
          hij ((t.simpleSupportEquiv ht).injective heq)
        have hli : LinearIndependent ℚ ![PR.root (t.simpleIndex ht i),
            PR.root (t.simpleIndex ht j)] := by
          simpa [t.coe_simpleSupportEquiv] using bR.linearIndependent_pair_of_ne hne_idx
        have hne0 : ∀ k : ℕ, P.root (t.simpleIndex ht j) +
            ((k + 1 : ℕ) : ℤ) • P.root (t.simpleIndex ht i) ≠ 0 := by
          intro k hk
          have hq : ((k + 1 : ℕ) : ℚ) • PR.root (t.simpleIndex ht i) +
              (1 : ℚ) • PR.root (t.simpleIndex ht j) = 0 := by
            ext m
            have hm := congrFun hk m
            simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hm
            rw [zsmul_eq_mul] at hm
            have hm' := congrArg (Int.cast (R := ℚ)) hm
            push_cast at hm'
            simp only [PR, t.root_rationalRootSystem ht, Pi.add_apply, Pi.smul_apply,
              Pi.zero_apply, smul_eq_mul, one_mul]
            push_cast
            dsimp only [P] at hm'
            linarith
          have h0 := (Fintype.linearIndependent_iff.mp hli) ![(k + 1 : ℕ), 1] (by
            simpa [Fin.sum_univ_two] using hq) 1
          norm_num at h0
        have hm : (LieAlgebra.ad ℂ L (E i) ^
            ((-t.cartanMatrix.transpose i j).toNat + 1)) (E j) = 0 := by
          rcases ad_pow_chevalley_aux t ht hc hne0
              ((-t.cartanMatrix.transpose i j).toNat + 1) with
            h0 | ⟨γ, hγ, _⟩
          · exact h0
          · exfalso
            have hrat : PR.root (t.simpleIndex ht j) +
                ((-t.cartanMatrix.transpose i j).toNat + 1) • PR.root (t.simpleIndex ht i) ∈
                Set.range PR.root := by
              refine ⟨γ, ?_⟩
              ext m
              have hm := congrFun hγ m
              simp only [Pi.add_apply, Pi.smul_apply] at hm
              rw [zsmul_eq_mul] at hm
              have hm' := congrArg (Int.cast (R := ℚ)) hm
              push_cast at hm'
              simp only [PR, t.root_rationalRootSystem ht, Pi.add_apply, Pi.smul_apply]
              rw [nsmul_eq_mul]; push_cast; linarith
            have hle : ((-t.cartanMatrix.transpose i j).toNat + 1 : ℤ) ≤
                PR.chainTopCoeff (t.simpleIndex ht i) (t.simpleIndex ht j) :=
              Int.ofNat_le.mpr ((PR.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).mp hrat)
            have htop := RootPairing.Base.chainTopCoeff_eq_of_ne (b := bR) hne_idx
            rw [t.coe_simpleSupportEquiv, t.coe_simpleSupportEquiv] at htop
            have hp : PR.pairingIn ℤ (t.simpleIndex ht j) (t.simpleIndex ht i) =
                t.cartanMatrix j i := by
              rw [t.pairingIn_rationalRootSystem ht, t.pairingIn_simpleIndex ht]
            rw [hp] at htop
            have hle0 : t.cartanMatrix j i ≤ 0 :=
              t.cartanMatrix_apply_le_zero_of_ne (Ne.symm hij)
            have htrans : t.cartanMatrix.transpose i j = t.cartanMatrix j i := rfl
            omega
        simpa [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply] using hm
    · intro i j
      by_cases hij : i = j
      · subst hij; simp [F]
      · have hne_idx : t.simpleSupportEquiv ht i ≠ t.simpleSupportEquiv ht j := fun heq ↦
          hij ((t.simpleSupportEquiv ht).injective heq)
        have hli : LinearIndependent ℚ ![PR.root (t.simpleIndex ht i),
            PR.root (t.simpleIndex ht j)] := by
          simpa [t.coe_simpleSupportEquiv] using bR.linearIndependent_pair_of_ne hne_idx
        have hne0 : ∀ k : ℕ, P.root (neg (t.simpleIndex ht j)) +
            ((k + 1 : ℕ) : ℤ) • P.root (neg (t.simpleIndex ht i)) ≠ 0 := by
          intro k hk
          have hq : ((k + 1 : ℕ) : ℚ) • PR.root (t.simpleIndex ht i) +
              (1 : ℚ) • PR.root (t.simpleIndex ht j) = 0 := by
            ext m
            have hm := congrFun hk m
            simp only [hneg_r, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply] at hm
            rw [zsmul_eq_mul] at hm
            have hm' := congrArg (Int.cast (R := ℚ)) hm
            push_cast at hm'
            simp only [PR, t.root_rationalRootSystem ht, Pi.add_apply, Pi.smul_apply,
              Pi.zero_apply, smul_eq_mul, one_mul]
            push_cast
            dsimp only [P] at hm'
            linarith
          have h0 := (Fintype.linearIndependent_iff.mp hli) ![(k + 1 : ℕ), 1] (by
            simpa [Fin.sum_univ_two] using hq) 1
          norm_num at h0
        have hm : (LieAlgebra.ad ℂ L (F i) ^
            ((-t.cartanMatrix.transpose i j).toNat + 1)) (F j) = 0 := by
          rcases ad_pow_chevalley_aux t ht hc hne0
              ((-t.cartanMatrix.transpose i j).toNat + 1) with
            h0 | ⟨γ, hγ, _⟩
          · exact h0
          · exfalso
            have hrat : -(PR.root (t.simpleIndex ht j) +
                ((-t.cartanMatrix.transpose i j).toNat + 1) • PR.root (t.simpleIndex ht i)) ∈
                Set.range PR.root := by
              refine ⟨γ, ?_⟩
              ext m
              have hm := congrFun hγ m
              change P.root γ m = (P.root (neg (t.simpleIndex ht j)) +
                (((-t.cartanMatrix.transpose i j).toNat + 1 : ℕ) : ℤ) •
                  P.root (neg (t.simpleIndex ht i))) m at hm
              simp only [hneg_r, Pi.add_apply, Pi.smul_apply, Pi.neg_apply] at hm
              rw [zsmul_eq_mul] at hm
              have hm' := congrArg (Int.cast (R := ℚ)) hm
              push_cast at hm'
              simp only [PR, t.root_rationalRootSystem ht, Pi.neg_apply, Pi.add_apply,
                Pi.smul_apply]
              rw [nsmul_eq_mul]; push_cast; dsimp only [P] at hm'; linarith
            rw [PR.neg_mem_range_root_iff] at hrat
            have hle : ((-t.cartanMatrix.transpose i j).toNat + 1 : ℤ) ≤
                PR.chainTopCoeff (t.simpleIndex ht i) (t.simpleIndex ht j) :=
              Int.ofNat_le.mpr ((PR.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli).mp hrat)
            have htop := RootPairing.Base.chainTopCoeff_eq_of_ne (b := bR) hne_idx
            rw [t.coe_simpleSupportEquiv, t.coe_simpleSupportEquiv] at htop
            have hp : PR.pairingIn ℤ (t.simpleIndex ht j) (t.simpleIndex ht i) =
                t.cartanMatrix j i := by
              rw [t.pairingIn_rationalRootSystem ht, t.pairingIn_simpleIndex ht]
            rw [hp] at htop
            have hle0 : t.cartanMatrix j i ≤ 0 :=
              t.cartanMatrix_apply_le_zero_of_ne (Ne.symm hij)
            have htrans : t.cartanMatrix.transpose i j = t.cartanMatrix j i := rfl
            omega
        simpa [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply] using hm
  have hE0 : E ⟨0, t.rank_pos ht⟩ ≠ 0 := by
    simpa [E] using hc.linearIndependent.ne_zero (.inr (t.simpleIndex ht ⟨0, t.rank_pos ht⟩))
  exact ⟨TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem ℂ hS hE0 hdim⟩

end Theorem51

section Figure3

open LieAlgebra.SpecialLinear LieAlgebra.Orthogonal

private lemma sl_single_mul_single {n : ℕ} (a b c d : Fin (n + 1)) (hab : a ≠ b) (hcd : c ≠ d)
    (r s : ℂ) :
    (single a b hab r).val * (single c d hcd s).val =
      if b = c then Matrix.single a d (r * s) else 0 := by
  rw [val_single, val_single]
  split_ifs with hbc
  · subst hbc; exact Matrix.single_mul_single_same r a b d s
  · exact Matrix.single_mul_single_of_ne r a b c hbc s

private noncomputable def slSerreH (n : ℕ) :
    Fin (TauCeti.DynkinType.A n).rank → sl (Fin (n + 1)) ℂ :=
  fun i ↦ singleSubSingle (Fin.cast (TauCeti.DynkinType.rank_A n) i).castSucc
    (Fin.cast (TauCeti.DynkinType.rank_A n) i).succ 1

private noncomputable def slSerreE (n : ℕ) :
    Fin (TauCeti.DynkinType.A n).rank → sl (Fin (n + 1)) ℂ :=
  fun i ↦
    let j := Fin.cast (TauCeti.DynkinType.rank_A n) i
    single j.castSucc j.succ (Fin.castSucc_lt_succ : j.castSucc < j.succ).ne 1

private noncomputable def slSerreF (n : ℕ) :
    Fin (TauCeti.DynkinType.A n).rank → sl (Fin (n + 1)) ℂ :=
  fun i ↦
    let j := Fin.cast (TauCeti.DynkinType.rank_A n) i
    single j.succ j.castSucc (Fin.castSucc_lt_succ : j.castSucc < j.succ).ne.symm 1

private lemma slSerre_isSerreSystem (n : ℕ) :
    TauCeti.IsSerreSystem ℂ (TauCeti.DynkinType.A n).cartanMatrix.transpose
      (slSerreH n) (slSerreE n) (slSerreF n) := by
  let H : Fin n → sl (Fin (n + 1)) ℂ := fun i ↦ singleSubSingle i.castSucc i.succ 1
  let E : Fin n → sl (Fin (n + 1)) ℂ := fun i ↦
    single i.castSucc i.succ (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne 1
  let F : Fin n → sl (Fin (n + 1)) ℂ := fun i ↦
    single i.succ i.castSucc (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne.symm 1
  have hS0 : TauCeti.IsSerreSystem ℂ (CartanMatrix.A n) H E F := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
      fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa [H] using TauCeti.lie_specialLinearCoroot_eq_zero n ℂ i j
    · apply Subtype.ext
      rw [sl_bracket, val_singleSubSingle, sl_single_mul_single, sl_single_mul_single]
      simp
    · apply Subtype.ext
      rw [sl_bracket, sl_single_mul_single, sl_single_mul_single]
      have h1 : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
      have h2 : j.castSucc ≠ i.castSucc := fun h ↦ hij.symm (Fin.castSucc_injective _ h)
      simp [h1, h2]
    · have hdiag : (H i : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).IsDiag :=
        (TauCeti.mem_specialLinearDiagonal_iff n ℂ _).mp
          (TauCeti.singleSubSingle_mem_specialLinearDiagonal n ℂ i.castSucc i.succ 1)
      rw [lie_single_of_isDiag hdiag, val_singleSubSingle, ← Int.cast_smul_eq_zsmul ℂ]
      congr 1
      simp only [Matrix.sub_apply, Matrix.single_apply, CartanMatrix.A, Matrix.of_apply,
        and_self, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      by_cases hij : i.1 = j.1
      · simp [hij]; norm_num
      · by_cases h1 : i.1 + 1 = j.1
        · simp [hij, h1, show i.1 ≠ j.1 + 1 by omega]
        · by_cases h2 : j.1 + 1 = i.1
          · rw [← h2]; simp [show j.1 + 1 + 1 ≠ j.1 by omega]
          · simp [hij, h1, h2, Ne.symm h2]
    · have hdiag : (H i : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).IsDiag :=
        (TauCeti.mem_specialLinearDiagonal_iff n ℂ _).mp
          (TauCeti.singleSubSingle_mem_specialLinearDiagonal n ℂ i.castSucc i.succ 1)
      rw [lie_single_of_isDiag hdiag, val_singleSubSingle, ← neg_zsmul,
        ← Int.cast_smul_eq_zsmul ℂ]
      congr 1
      rw [Int.cast_neg]
      simp only [Matrix.sub_apply, Matrix.single_apply, CartanMatrix.A, Matrix.of_apply,
        and_self, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      by_cases hij : i.1 = j.1
      · simp [hij]; norm_num
      · by_cases h1 : i.1 + 1 = j.1
        · simp [hij, h1, show i.1 ≠ j.1 + 1 by omega]
        · by_cases h2 : j.1 + 1 = i.1
          · rw [← h2]; simp [show j.1 + 1 + 1 ≠ j.1 by omega]
          · simp [hij, h1, h2, Ne.symm h2]
    · by_cases hij : i = j
      · subst hij; simp
      · by_cases h1 : i.1 + 1 = j.1
        · have hA : CartanMatrix.A n i j = -1 := by simp [CartanMatrix.A, hij, h1]
          rw [hA]; norm_num; apply Subtype.ext
          rw [sl_bracket, sl_bracket, sl_single_mul_single, sl_single_mul_single]
          have hcs : i.succ = j.castSucc := Fin.ext h1
          have hsc : j.succ ≠ i.castSucc := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [hcs, ↓reduceIte, hsc, mul_one, sub_zero, ZeroMemClass.coe_zero]
          have hne_i : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne.symm
          dsimp only [E]; rw [val_single]
          rw [Matrix.single_mul_single_of_ne _ _ _ _ hne_i,
            Matrix.single_mul_single_of_ne _ _ _ _ hsc, sub_zero]
        · by_cases h2 : j.1 + 1 = i.1
          · have hA : CartanMatrix.A n i j = -1 := by simp [CartanMatrix.A, hij, h2]
            rw [hA]; norm_num; apply Subtype.ext
            rw [sl_bracket, sl_bracket, sl_single_mul_single, sl_single_mul_single]
            have hcs : i.succ ≠ j.castSucc := Fin.ne_of_val_ne (by dsimp; omega)
            have hsc : j.succ = i.castSucc := Fin.ext h2
            simp only [hcs, ↓reduceIte, hsc, mul_one, zero_sub, neg_mul, mul_neg,
              ZeroMemClass.coe_zero]
            have hne_i : i.succ ≠ i.castSucc :=
              (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne.symm
            dsimp only [E]; rw [val_single]
            rw [Matrix.single_mul_single_of_ne _ _ _ _ hcs,
              Matrix.single_mul_single_of_ne _ _ _ _ hne_i, neg_zero, sub_self]
          · have hA : CartanMatrix.A n i j = 0 := by simp [CartanMatrix.A, hij, h1, h2]
            rw [hA]; norm_num; apply Subtype.ext
            rw [sl_bracket, sl_single_mul_single, sl_single_mul_single]
            have hcs : i.succ ≠ j.castSucc := Fin.ne_of_val_ne (by dsimp; omega)
            have hsc : j.succ ≠ i.castSucc := Fin.ne_of_val_ne (by dsimp; omega)
            simp [hcs, hsc]
    · by_cases hij : i = j
      · subst hij; simp
      · by_cases h1 : i.1 + 1 = j.1
        · have hA : CartanMatrix.A n i j = -1 := by simp [CartanMatrix.A, hij, h1]
          rw [hA]; norm_num; apply Subtype.ext
          rw [sl_bracket, sl_bracket, sl_single_mul_single, sl_single_mul_single]
          have hcs : i.castSucc ≠ j.succ := Fin.ne_of_val_ne (by dsimp; omega)
          have hsc : j.castSucc = i.succ := Fin.ext h1.symm
          simp only [hcs, ↓reduceIte, hsc, mul_one, zero_sub, neg_mul, mul_neg,
            ZeroMemClass.coe_zero]
          have hne_i : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne
          dsimp only [F]; rw [val_single]
          rw [Matrix.single_mul_single_of_ne _ _ _ _ hcs,
            Matrix.single_mul_single_of_ne _ _ _ _ hne_i, neg_zero, sub_self]
        · by_cases h2 : j.1 + 1 = i.1
          · have hA : CartanMatrix.A n i j = -1 := by simp [CartanMatrix.A, hij, h2]
            rw [hA]; norm_num; apply Subtype.ext
            rw [sl_bracket, sl_bracket, sl_single_mul_single, sl_single_mul_single]
            have hcs : i.castSucc = j.succ := Fin.ext h2.symm
            have hsc : j.castSucc ≠ i.succ := Fin.ne_of_val_ne (by dsimp; omega)
            simp only [hcs, ↓reduceIte, hsc, mul_one, sub_zero, ZeroMemClass.coe_zero]
            have hne_i : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne
            dsimp only [F]; rw [val_single]
            rw [Matrix.single_mul_single_of_ne _ _ _ _ hne_i,
              Matrix.single_mul_single_of_ne _ _ _ _ hsc, sub_zero]
          · have hA : CartanMatrix.A n i j = 0 := by simp [CartanMatrix.A, hij, h1, h2]
            rw [hA]; norm_num; apply Subtype.ext
            rw [sl_bracket, sl_single_mul_single, sl_single_mul_single]
            have hcs : i.castSucc ≠ j.succ := Fin.ne_of_val_ne (by dsimp; omega)
            have hsc : j.castSucc ≠ i.succ := Fin.ne_of_val_ne (by dsimp; omega)
            simp [hcs, hsc]
  have hS : TauCeti.IsSerreSystem ℂ (TauCeti.DynkinType.A n).cartanMatrix.transpose H E F := by
    simpa [TauCeti.DynkinType.cartanMatrix_A, CartanMatrix.A_transpose] using hS0
  exact hS

private lemma slSerre_E0 (n : ℕ) (hn : 1 ≤ n) :
    slSerreE n ⟨0, (TauCeti.DynkinType.A n).rank_pos (TauCeti.DynkinType.valid_A.mpr hn)⟩ ≠ 0 :=
  fun h0 ↦ by
    have hv := congrArg (fun x : sl (Fin (n + 1)) ℂ ↦ x.val ⟨0, by omega⟩ ⟨1, by omega⟩) h0
    simp only [slSerreE, val_single, Matrix.single_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply] at hv
    simp [Fin.ext_iff] at hv

private lemma slSerre_dim (n : ℕ) :
    Module.finrank ℂ (sl (Fin (n + 1)) ℂ) =
      (TauCeti.DynkinType.A n).rank + (TauCeti.DynkinType.A n).numRoots := by
  have hsub : (n + 1) ^ 2 - 1 = n * (n + 2) := by
    calc (n + 1) ^ 2 - 1 = (n * (n + 2) + 1) - 1 := by ring_nf
    _ = n * (n + 2) := Nat.add_sub_cancel _ 1
  rw [TauCeti.finrank_sl, Fintype.card_fin, hsub, TauCeti.DynkinType.rank_A,
    TauCeti.DynkinType.numRoots_A]
  ring

/-- Figure 3, type `Aₙ` (`n ≥ 1`): `simpleLieAlgebra (.A n) ht ≃ₗ⁅ℂ⁆ sl (Fin (n + 1)) ℂ`. -/
noncomputable def lieEquiv_A_sl (n : ℕ) (hn : 1 ≤ n) :
    simpleLieAlgebra (.A n) (TauCeti.DynkinType.valid_A.mpr hn) ≃ₗ⁅ℂ⁆
      sl (Fin (n + 1)) ℂ :=
  TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem ℂ
    (slSerre_isSerreSystem n) (slSerre_E0 n hn) (slSerre_dim n)

@[simp] theorem lieEquiv_A_sl_chevalleyH (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (TauCeti.DynkinType.A n).rank) :
    lieEquiv_A_sl n hn (chevalleyH (.A n) (TauCeti.DynkinType.valid_A.mpr hn) i) =
      singleSubSingle (Fin.cast (TauCeti.DynkinType.rank_A n) i).castSucc
        (Fin.cast (TauCeti.DynkinType.rank_A n) i).succ 1 := by
  rw [lieEquiv_A_sl, chevalleyH_apply]
  exact TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem_h ℂ
    (slSerre_isSerreSystem n) (slSerre_E0 n hn) (slSerre_dim n) i

@[simp] theorem lieEquiv_A_sl_chevalleyE_simpleIndex (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (TauCeti.DynkinType.A n).rank) :
    lieEquiv_A_sl n hn
        (chevalleyE (.A n) (TauCeti.DynkinType.valid_A.mpr hn)
          ((TauCeti.DynkinType.A n).simpleIndex (TauCeti.DynkinType.valid_A.mpr hn) i)) =
      let j := Fin.cast (TauCeti.DynkinType.rank_A n) i
      single j.castSucc j.succ (Fin.castSucc_lt_succ : j.castSucc < j.succ).ne 1 := by
  rw [lieEquiv_A_sl, chevalleyE_apply, TauCeti.DynkinType.chevalleySystem_simpleIndex]
  exact TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem_e ℂ
    (slSerre_isSerreSystem n) (slSerre_E0 n hn) (slSerre_dim n) i

@[simp] theorem lieEquiv_A_sl_chevalleyE_negSimpleIndex (n : ℕ) (hn : 1 ≤ n)
    (i : Fin (TauCeti.DynkinType.A n).rank) :
    lieEquiv_A_sl n hn
        (chevalleyE (.A n) (TauCeti.DynkinType.valid_A.mpr hn)
          ((TauCeti.DynkinType.A n).negSimpleIndex (TauCeti.DynkinType.valid_A.mpr hn) i)) =
      let j := Fin.cast (TauCeti.DynkinType.rank_A n) i
      single j.succ j.castSucc (Fin.castSucc_lt_succ : j.castSucc < j.succ).ne.symm 1 := by
  rw [lieEquiv_A_sl, chevalleyE_apply, TauCeti.DynkinType.negSimpleIndex_def,
    TauCeti.DynkinType.chevalleySystem_reflectionPerm_simpleIndex]
  exact TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem_f ℂ
    (slSerre_isSerreSystem n) (slSerre_E0 n hn) (slSerre_dim n) i

theorem finrank_sl_eq (n : ℕ) :
    Module.finrank ℂ (sl (Fin (n + 1)) ℂ) = n * (n + 2) ∧
      (TauCeti.DynkinType.A n).rank = n ∧
      (TauCeti.DynkinType.A n).numRoots = n * (n + 1) := by
  refine ⟨?_, TauCeti.DynkinType.rank_A n, TauCeti.DynkinType.numRoots_A n⟩
  have hsub : (n + 1) ^ 2 - 1 = n * (n + 2) := by
    calc (n + 1) ^ 2 - 1 = (n * (n + 2) + 1) - 1 := by ring_nf
    _ = n * (n + 2) := Nat.add_sub_cancel _ 1
  rw [TauCeti.finrank_sl, Fintype.card_fin, hsub]

/-- Figure 3, type `Dₙ` (`n ≥ 4`): `simpleLieAlgebra (.D n) ht ≃ₗ⁅ℂ⁆ so (Fin n ⊕ Fin n) ℂ`. -/
noncomputable def lieEquiv_D_so (n : ℕ) (hn : 4 ≤ n) :
    simpleLieAlgebra (.D n) (TauCeti.DynkinType.valid_D.mpr hn) ≃ₗ⁅ℂ⁆
      so (Fin n ⊕ Fin n) ℂ := by
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let eD : typeD (Fin n) ℂ ≃ₗ⁅ℂ⁆ so (Fin n ⊕ Fin n) ℂ :=
    (typeDEquivSo' (Fin n) ℂ).trans (soIndefiniteEquiv (Fin n) (Fin n) ℂ Complex.I_mul_I)
  let _ : FiniteDimensional ℂ (so (Fin n ⊕ Fin n) ℂ) :=
    PaperLib.LieAlgebra.Orthogonal.finite_so_of_isUnit_two (n := Fin n ⊕ Fin n) (R := ℂ)
      (by norm_num)
  have hS0 := TauCeti.TypeDStd.isSerreSystem_rootGenerator (K := ℂ) n hn
  have hS1 : TauCeti.IsSerreSystem ℂ (CartanMatrix.D n)
      (fun i ↦ eD (TauCeti.TypeDStd.cartanGenerator n hn i))
      (fun i ↦ eD (TauCeti.TypeDStd.rootGenerator n hn (.inl i)))
      (fun i ↦ eD (TauCeti.TypeDStd.rootGenerator n hn (.inr i))) :=
    hS0.map eD.toLieHom
  have hS : TauCeti.IsSerreSystem ℂ (TauCeti.DynkinType.D n).cartanMatrix.transpose
      (fun i ↦ eD (TauCeti.TypeDStd.cartanGenerator n hn i))
      (fun i ↦ eD (TauCeti.TypeDStd.rootGenerator n hn (.inl i)))
      (fun i ↦ eD (TauCeti.TypeDStd.rootGenerator n hn (.inr i))) := by
    simpa [TauCeti.DynkinType.cartanMatrix_D, CartanMatrix.D_transpose] using hS1
  have hE0 : eD (TauCeti.TypeDStd.rootGenerator (K := ℂ) n hn (.inl ⟨0, by omega⟩)) ≠ 0 :=
    fun h0 ↦ (TauCeti.TypeDStd.isSl2Triple_rootGenerator (K := ℂ) n hn ⟨0, by omega⟩).e_ne_zero
      (eD.injective (h0.trans (map_zero eD).symm))
  have hdim : Module.finrank ℂ (so (Fin n ⊕ Fin n) ℂ) =
      (TauCeti.DynkinType.D n).rank + (TauCeti.DynkinType.D n).numRoots := by
    rw [PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two (by norm_num), Fintype.card_sum,
      Fintype.card_fin, TauCeti.DynkinType.rank_D, TauCeti.DynkinType.numRoots_D]
    have hch : (n + n).choose 2 = n * (2 * n - 1) := by
      rw [Nat.choose_two_right, show n + n = 2 * n by omega,
        show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [hch]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h2, Nat.add_sub_cancel]; ring
  exact TauCeti.PopovProof.lieEquivBaseChangeOfIsSerreSystem ℂ hS hE0 hdim

theorem finrank_so_eq (n : ℕ) :
    Module.finrank ℂ (so (Fin n ⊕ Fin n) ℂ) = n * (2 * n - 1) ∧
      (TauCeti.DynkinType.D n).rank = n ∧
      (TauCeti.DynkinType.D n).numRoots = 2 * n * (n - 1) := by
  refine ⟨?_, TauCeti.DynkinType.rank_D n, TauCeti.DynkinType.numRoots_D n⟩
  rw [PaperLib.LieAlgebra.Orthogonal.finrank_so_of_isUnit_two (by norm_num), Fintype.card_sum,
    Fintype.card_fin, Nat.choose_two_right, show n + n = 2 * n by omega,
    show 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) by ring, Nat.mul_div_right _ (by decide)]

/-- Figure 3, type `E₆`: simple, dimension `78`, rank `6`, `72` roots. -/
theorem E6_lieAlgebra_dims :
    LieAlgebra.IsSimple ℂ (simpleLieAlgebra .E6 TauCeti.DynkinType.valid_E6) ∧
      Module.finrank ℂ (simpleLieAlgebra .E6 TauCeti.DynkinType.valid_E6) = 78 ∧
      TauCeti.DynkinType.E6.rank = 6 ∧ TauCeti.DynkinType.E6.numRoots = 72 := by
  refine ⟨isSimple_simpleLieAlgebra .E6 _, ?_, TauCeti.DynkinType.rank_E6,
    TauCeti.DynkinType.numRoots_E6⟩
  rw [finrank_simpleLieAlgebra, TauCeti.DynkinType.rank_E6, TauCeti.DynkinType.numRoots_E6]

/-- Figure 3, type `E₇`: simple, dimension `133`, rank `7`, `126` roots. -/
theorem E7_lieAlgebra_dims :
    LieAlgebra.IsSimple ℂ (simpleLieAlgebra .E7 TauCeti.DynkinType.valid_E7) ∧
      Module.finrank ℂ (simpleLieAlgebra .E7 TauCeti.DynkinType.valid_E7) = 133 ∧
      TauCeti.DynkinType.E7.rank = 7 ∧ TauCeti.DynkinType.E7.numRoots = 126 := by
  refine ⟨isSimple_simpleLieAlgebra .E7 _, ?_, TauCeti.DynkinType.rank_E7,
    TauCeti.DynkinType.numRoots_E7⟩
  rw [finrank_simpleLieAlgebra, TauCeti.DynkinType.rank_E7, TauCeti.DynkinType.numRoots_E7]

/-- Figure 3, type `E₈`: simple, dimension `248`, rank `8`, `240` roots. -/
theorem E8_lieAlgebra_dims :
    LieAlgebra.IsSimple ℂ (simpleLieAlgebra .E8 TauCeti.DynkinType.valid_E8) ∧
      Module.finrank ℂ (simpleLieAlgebra .E8 TauCeti.DynkinType.valid_E8) = 248 ∧
      TauCeti.DynkinType.E8.rank = 8 ∧ TauCeti.DynkinType.E8.numRoots = 240 := by
  refine ⟨isSimple_simpleLieAlgebra .E8 _, ?_, TauCeti.DynkinType.rank_E8,
    TauCeti.DynkinType.numRoots_E8⟩
  rw [finrank_simpleLieAlgebra, TauCeti.DynkinType.rank_E8, TauCeti.DynkinType.numRoots_E8]

end Figure3

end Papers.arxiv_2012_03933
