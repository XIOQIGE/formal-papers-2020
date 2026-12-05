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

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovGrading
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovLieAlgebra
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Papers.arxiv_2012_03933.HighestRootMarks
public import Papers.arxiv_2012_03933.LieAlgebras
public import Papers.arxiv_2012_03933.ThreeGradings
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Papers.arxiv_2012_03933.ThreeGradingClassification
import TauCeti.Algebra.DirectSum.Internal

/-!
# Lie Algebra 3-Gradings and Levi Splitting

Formalizes the Lie-algebraic cominuscule `3`-grading and Levi splitting from Section 5 of
Benjamin Nasmith's *An Exceptional Combinatorial Sequence and Standard Model Particles*
(`arXiv:2012.03933`):

* Cominuscule `3`-gradings (`abs_rootCoord_le_one_of_isCominusculeNode`,
  `threeGrading_isInternal`, `eq_sum_gradeProj`, `gradePosSubalgebra`, `gradeNegSubalgebra`,
  `instIsLieAbelianGradePosSubalgebra`, `instIsLieAbelianGradeNegSubalgebra`,
  `lie_levi_grade_mem`, `finrank_gradePos_and_gradeNeg`).
* Levi splitting (`leviCentralElement`, `coroot_eq_zero_of_rootCoord_eq_zero`,
  `fundamentalCoweight_self_pos`, `mem_derivedSeries_leviSubalgebra_iff`,
  `leviSubalgebra_equiv_prod_derived`, `finrank_derivedSeries_leviSubalgebra`).

For the concrete `sl₅(0) ≃ₗ⁅ℂ⁆ ℂ × sl₂ × sl₃` Standard Model reduction, see
`Sl5StandardModelGrading.lean`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped TensorProduct
open LieAlgebra

/-- Scoped abelian Lie ring structure on `ℂ` via its commutative associative ring structure. -/
scoped instance instLieRingComplex : LieRing ℂ := LieRing.ofAssociativeRing

section CominusculeGrading

/-- The `k`-th root coordinate agrees with the simple-root coefficient in `t.rationalBase ht`. -/
theorem rootCoord_eq_rootCoefficients (t : TauCeti.DynkinType) (ht : t.Valid)
    (γ : Fin t.numRoots) (k : Fin t.rank) :
    TauCeti.PopovProof.rootCoord t ht γ k =
      (t.rationalBase ht).rootCoefficients γ (t.simpleSupportEquiv ht k) := by
  let b := t.rationalBase ht
  let PR := t.rationalRootSystem ht
  have hsum : PR.root γ = ∑ i : Fin t.rank,
      ((b.rootCoefficients γ (t.simpleSupportEquiv ht i) : ℤ) : ℚ) •
        PR.root (t.simpleIndex ht i) := by
    refine (b.sum_rootCoefficients_smul_root γ).symm.trans ?_
    refine Fintype.sum_equiv (t.simpleSupportEquiv ht).symm _ _ fun s ↦ ?_
    dsimp only [PR, b]
    rw [Int.cast_smul_eq_zsmul, ← t.coe_simpleSupportEquiv ht, Equiv.apply_symm_apply]
  exact TauCeti.PopovProof.rootCoord_eq_of_root_eq_sum t ht hsum k

/-- For a cominuscule node `k`, every root coordinate `rootCoord t ht γ k` lies in
`{-1, 0, 1}`. -/
theorem rootCoord_eq_neg_one_or_zero_or_one {t : TauCeti.DynkinType} (ht : t.Valid)
    {k : Fin t.rank} (hcom : IsCominusculeNode t k) (γ : Fin t.numRoots) :
    TauCeti.PopovProof.rootCoord t ht γ k = -1 ∨
      TauCeti.PopovProof.rootCoord t ht γ k = 0 ∨
      TauCeti.PopovProof.rootCoord t ht γ k = 1 := by
  let b := t.rationalBase ht
  have : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  have he : ∀ i j, b.cartanMatrix i j =
      t.cartanMatrix ((t.simpleSupportEquiv ht).symm i) ((t.simpleSupportEquiv ht).symm j) :=
    fun i j ↦ by
      rw [← t.cartanMatrix_rationalBase ht ((t.simpleSupportEquiv ht).symm i)
        ((t.simpleSupportEquiv ht).symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hnode : IsCominusculeNode t ((t.simpleSupportEquiv ht).symm (t.simpleSupportEquiv ht k)) :=
    by simpa using hcom
  have hmin := (isThreeGrading_fundamentalCoweight_of_isCominusculeNode b ht
    (t.simpleSupportEquiv ht).symm he (t.simpleSupportEquiv ht k) hnode).1
  have hγ := (isMinusculeCoweight_iff _ _).mp hmin γ
  rw [toLinearMap_root_fundamentalCoweight, ← rootCoord_eq_rootCoefficients] at hγ
  rcases hγ with h | h | h
  · exact .inl (Int.cast_injective (α := ℚ) (by simpa using h))
  · exact .inr (.inl (Int.cast_injective (α := ℚ) (by simpa using h)))
  · exact .inr (.inr (Int.cast_injective (α := ℚ) (by simpa using h)))

/-- For a cominuscule node `k`, `|rootCoord t ht γ k| ≤ 1` for every root `γ`. -/
theorem abs_rootCoord_le_one_of_isCominusculeNode {t : TauCeti.DynkinType} (ht : t.Valid)
    {k : Fin t.rank} (hcom : IsCominusculeNode t k) (γ : Fin t.numRoots) :
    |TauCeti.PopovProof.rootCoord t ht γ k| ≤ 1 := by
  rcases rootCoord_eq_neg_one_or_zero_or_one ht hcom γ with h | h | h <;> simp [h]

/-- All graded pieces outside `{-1, 0, 1}` vanish for a cominuscule node `k`. -/
theorem gradeSubmodule_eq_bot_of_not_mem_three {t : TauCeti.DynkinType} {ht : t.Valid}
    {k : Fin t.rank} (hcom : IsCominusculeNode t k) {a : ℤ} (ha : a ∉ ({-1, 0, 1} : Set ℤ)) :
    TauCeti.PopovProof.gradeSubmodule t ht k a ℂ = ⊥ := by
  refine TauCeti.PopovProof.gradeSubmodule_eq_bot_of_forall_ne ℂ (fun h ↦ ha (by simp [h]))
    fun γ hγ ↦ ?_
  rcases rootCoord_eq_neg_one_or_zero_or_one ht hcom γ with h | h | h <;>
    exact ha (by simp [← hγ, h])

private lemma gradeSubmodule_eq_span_chevalleyLieBasis (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (a : ℤ) :
    TauCeti.PopovProof.gradeSubmodule t ht k a ℂ =
      Submodule.span ℂ (⇑((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ) ''
        {idx | TauCeti.PopovProof.gradePred t ht k a idx}) := by
  let S := TauCeti.PopovProof.gradeSubmodule t ht k a ℂ
  have hmap := congrArg (Submodule.map S.subtype)
    (TauCeti.PopovProof.gradeBasis (t := t) (ht := ht) ℂ k a).span_eq
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
  change S = _; rw [← hmap]; congr 1; ext x
  constructor
  · rintro ⟨_, ⟨idx, rfl⟩, rfl⟩
    exact ⟨idx.1, idx.2, (TauCeti.PopovProof.gradeBasis_apply_val ℂ k a idx).symm⟩
  · rintro ⟨idx, hidx, heq⟩
    refine ⟨TauCeti.PopovProof.gradeBasis ℂ k a ⟨idx, hidx⟩, ⟨⟨idx, hidx⟩, rfl⟩, ?_⟩
    rw [← heq]; exact TauCeti.PopovProof.gradeBasis_apply_val ℂ k a ⟨idx, hidx⟩

/-- Every cominuscule node induces a `3`-grading `𝔤 = 𝔤(-1) ⊕ 𝔤(0) ⊕ 𝔤(1)`. -/
theorem threeGrading_isInternal {t : TauCeti.DynkinType} {ht : t.Valid} {k : Fin t.rank}
    (hcom : IsCominusculeNode t k) :
    DirectSum.IsInternal
      (fun i : Fin 3 ↦ TauCeti.PopovProof.gradeSubmodule t ht k (![-1, 0, 1] i) ℂ) := by
  classical
  let w : Fin t.rank ⊕ Fin t.numRoots → Fin 3 := fun
    | .inl _ => 1
    | .inr γ => if TauCeti.PopovProof.rootCoord t ht γ k = -1 then 0
      else if TauCeti.PopovProof.rootCoord t ht γ k = 0 then 1 else 2
  have hw : ∀ i : Fin 3,
      Submodule.span ℂ (⇑((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ) ''
        {idx | w idx = i}) =
        TauCeti.PopovProof.gradeSubmodule t ht k (![-1, 0, 1] i) ℂ := fun i ↦ by
    rw [gradeSubmodule_eq_span_chevalleyLieBasis]; congr 2; ext idx
    fin_cases i <;> cases idx with
    | inl j => simp [w]
    | inr γ =>
      rcases rootCoord_eq_neg_one_or_zero_or_one ht hcom γ with h | h | h <;> simp [w, h]
  simpa only [hw] using
    ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).isInternal_span_image_fiber w

/-- Canonical `3`-part decomposition `x = x_{-1} + x_0 + x_1` via `gradeProj`. -/
theorem eq_sum_gradeProj {t : TauCeti.DynkinType} {ht : t.Valid} {k : Fin t.rank}
    (hcom : IsCominusculeNode t k) (x : simpleLieAlgebra t ht) :
    x = (TauCeti.PopovProof.gradeProj t ht k (-1) ℂ x).1 +
      (TauCeti.PopovProof.gradeProj t ht k 0 ℂ x).1 +
      (TauCeti.PopovProof.gradeProj t ht k 1 ℂ x).1 := by
  apply ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).repr.injective
  ext idx
  simp only [map_add, Finsupp.coe_add, Pi.add_apply, TauCeti.PopovProof.gradeProj_repr_apply]
  cases idx with
  | inl j => simp
  | inr γ => rcases rootCoord_eq_neg_one_or_zero_or_one ht hcom γ with h | h | h <;> simp [h]

/-- The positive `1`-graded Lie subalgebra `𝔤(1)` for a cominuscule node `k`. -/
noncomputable def gradePosSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank)
    (hcom : IsCominusculeNode t k) : LieSubalgebra ℂ (simpleLieAlgebra t ht) where
  __ := TauCeti.PopovProof.gradeSubmodule t ht k 1 ℂ
  lie_mem' {x y} hx hy := by
    have hmem : ⁅x, y⁆ ∈ TauCeti.PopovProof.gradeSubmodule t ht k (1 + 1) ℂ :=
      TauCeti.PopovProof.lie_gradeSubmodule_mem ℂ k hx hy
    rw [gradeSubmodule_eq_bot_of_not_mem_three hcom (by decide), Submodule.mem_bot] at hmem
    change ⁅x, y⁆ ∈ TauCeti.PopovProof.gradeSubmodule t ht k 1 ℂ
    rw [hmem]; exact Submodule.zero_mem _

@[simp] theorem mem_gradePosSubalgebra_iff (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (hcom : IsCominusculeNode t k) (x : simpleLieAlgebra t ht) :
    x ∈ gradePosSubalgebra t ht k hcom ↔ x ∈ TauCeti.PopovProof.gradeSubmodule t ht k 1 ℂ :=
  Iff.rfl

/-- The negative `-1`-graded Lie subalgebra `𝔤(-1)` for a cominuscule node `k`. -/
noncomputable def gradeNegSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank)
    (hcom : IsCominusculeNode t k) : LieSubalgebra ℂ (simpleLieAlgebra t ht) where
  __ := TauCeti.PopovProof.gradeSubmodule t ht k (-1) ℂ
  lie_mem' {x y} hx hy := by
    have hmem : ⁅x, y⁆ ∈ TauCeti.PopovProof.gradeSubmodule t ht k (-1 + -1) ℂ :=
      TauCeti.PopovProof.lie_gradeSubmodule_mem ℂ k hx hy
    rw [gradeSubmodule_eq_bot_of_not_mem_three hcom (by decide), Submodule.mem_bot] at hmem
    change ⁅x, y⁆ ∈ TauCeti.PopovProof.gradeSubmodule t ht k (-1) ℂ
    rw [hmem]; exact Submodule.zero_mem _

@[simp] theorem mem_gradeNegSubalgebra_iff (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (hcom : IsCominusculeNode t k) (x : simpleLieAlgebra t ht) :
    x ∈ gradeNegSubalgebra t ht k hcom ↔ x ∈ TauCeti.PopovProof.gradeSubmodule t ht k (-1) ℂ :=
  Iff.rfl

instance instIsLieAbelianGradePosSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (hcom : IsCominusculeNode t k) :
    IsLieAbelian (gradePosSubalgebra t ht k hcom) := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
  apply Subtype.ext; change ⁅x, y⁆ = 0
  have hmem := TauCeti.PopovProof.lie_gradeSubmodule_mem ℂ k
    ((mem_gradePosSubalgebra_iff t ht k hcom x).mp hx)
    ((mem_gradePosSubalgebra_iff t ht k hcom y).mp hy)
  rwa [gradeSubmodule_eq_bot_of_not_mem_three hcom (by decide), Submodule.mem_bot] at hmem⟩

instance instIsLieAbelianGradeNegSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (hcom : IsCominusculeNode t k) :
    IsLieAbelian (gradeNegSubalgebra t ht k hcom) := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
  apply Subtype.ext; change ⁅x, y⁆ = 0
  have hmem := TauCeti.PopovProof.lie_gradeSubmodule_mem ℂ k
    ((mem_gradeNegSubalgebra_iff t ht k hcom x).mp hx)
    ((mem_gradeNegSubalgebra_iff t ht k hcom y).mp hy)
  rwa [gradeSubmodule_eq_bot_of_not_mem_three hcom (by decide), Submodule.mem_bot] at hmem⟩

/-- The Levi subalgebra `𝔤(0)` preserves each graded piece `𝔤(a)`: `[𝔤(0), 𝔤(a)] ⊆ 𝔤(a)`. -/
theorem lie_levi_grade_mem (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank) (a : ℤ)
    {x y : simpleLieAlgebra t ht} (hx : x ∈ TauCeti.PopovProof.leviSubalgebra t ht k ℂ)
    (hy : y ∈ TauCeti.PopovProof.gradeSubmodule t ht k a ℂ) :
    ⁅x, y⁆ ∈ TauCeti.PopovProof.gradeSubmodule t ht k a ℂ := by
  rw [TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero] at hx
  simpa only [zero_add] using TauCeti.PopovProof.lie_gradeSubmodule_mem ℂ k hx hy

/-- Opposite pieces `𝔤(1)` and `𝔤(-1)` bracket into `𝔤(0)`. -/
theorem lie_gradePos_gradeNeg_mem_levi {t : TauCeti.DynkinType} {ht : t.Valid} {k : Fin t.rank}
    (hcom : IsCominusculeNode t k) {x y : simpleLieAlgebra t ht}
    (hx : x ∈ gradePosSubalgebra t ht k hcom) (hy : y ∈ gradeNegSubalgebra t ht k hcom) :
    ⁅x, y⁆ ∈ TauCeti.PopovProof.leviSubalgebra t ht k ℂ := by
  rw [TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero]
  simpa only [add_neg_cancel] using TauCeti.PopovProof.lie_gradeSubmodule_mem ℂ k
    ((mem_gradePosSubalgebra_iff t ht k hcom x).mp hx)
    ((mem_gradeNegSubalgebra_iff t ht k hcom y).mp hy)

/-- Both abelian pieces `𝔤(1)` and `𝔤(-1)` have dimension `|Φ₁|`. -/
theorem finrank_gradePos_and_gradeNeg {t : TauCeti.DynkinType} {ht : t.Valid} {k : Fin t.rank}
    (hcom : IsCominusculeNode t k) :
    Module.finrank ℂ (gradePosSubalgebra t ht k hcom) =
        (threeGradingOfCoweight (t.rationalRootSystem ht)
          (fundamentalCoweight (t.rationalBase ht) (t.simpleSupportEquiv ht k))).2.2.ncard ∧
      Module.finrank ℂ (gradeNegSubalgebra t ht k hcom) =
        Module.finrank ℂ (gradePosSubalgebra t ht k hcom) := by
  classical
  let q := fundamentalCoweight (t.rationalBase ht) (t.simpleSupportEquiv ht k)
  let Φpos := (threeGradingOfCoweight (t.rationalRootSystem ht) q).2.2
  have hdim1 : Module.finrank ℂ (gradePosSubalgebra t ht k hcom) =
      Fintype.card (TauCeti.PopovProof.GradeIdx t ht k 1) := by
    change Module.finrank ℂ (TauCeti.PopovProof.gradeSubmodule t ht k 1 ℂ) = _
    exact Module.finrank_eq_card_basis (TauCeti.PopovProof.gradeBasis ℂ k 1)
  have hdim_neg : Module.finrank ℂ (gradeNegSubalgebra t ht k hcom) =
      Fintype.card (TauCeti.PopovProof.GradeIdx t ht k (-1)) := by
    change Module.finrank ℂ (TauCeti.PopovProof.gradeSubmodule t ht k (-1) ℂ) = _
    exact Module.finrank_eq_card_basis (TauCeti.PopovProof.gradeBasis ℂ k (-1))
  let heqv_pos : TauCeti.PopovProof.GradeIdx t ht k 1 ≃ Φpos :=
    { toFun := fun
        | ⟨.inl j, h⟩ => absurd ((TauCeti.PopovProof.gradePred_inl t ht k 1 j).mp h) (by decide)
        | ⟨.inr γ, h⟩ => ⟨γ, by
            dsimp only [Φpos]
            rw [threeGradingOfCoweight_snd_snd, Set.mem_ofPred_eq,
              toLinearMap_root_fundamentalCoweight, ← rootCoord_eq_rootCoefficients,
              (TauCeti.PopovProof.gradePred_inr t ht k 1 γ).mp h, Int.cast_one]⟩
      invFun := fun ⟨γ, hγ⟩ ↦ ⟨.inr γ, (TauCeti.PopovProof.gradePred_inr t ht k 1 γ).mpr <| by
        dsimp only [Φpos] at hγ
        rw [threeGradingOfCoweight_snd_snd, Set.mem_ofPred_eq,
          toLinearMap_root_fundamentalCoweight, ← rootCoord_eq_rootCoefficients] at hγ
        exact Int.cast_injective (α := ℚ) (by simpa using hγ)⟩
      left_inv := fun
        | ⟨.inl j, h⟩ => absurd ((TauCeti.PopovProof.gradePred_inl t ht k 1 j).mp h) (by decide)
        | ⟨.inr _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard1 : Fintype.card (TauCeti.PopovProof.GradeIdx t ht k 1) = Φpos.ncard :=
    (Fintype.card_congr heqv_pos).trans
      (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq Φpos))
  have hcard_neg := Fintype.card_congr (TauCeti.PopovProof.gradeIdxNegEquiv t ht k 1).symm
  exact ⟨hdim1.trans hcard1, hdim_neg.trans (hcard_neg.trans hdim1.symm)⟩

end CominusculeGrading

section LeviSplitting

/-- The central Cartan element `z₀ = ∑ j, q_j h_j` associated to the fundamental coweight at
`k`. -/
noncomputable def leviCentralElement (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank) :
    simpleLieAlgebra t ht :=
  let q := fundamentalCoweight (t.rationalBase ht) (t.simpleSupportEquiv ht k)
  ∑ j : Fin t.rank, (q j : ℂ) • chevalleyH t ht j

theorem leviCentralElement_def (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank) :
    leviCentralElement t ht k =
      let q := fundamentalCoweight (t.rationalBase ht) (t.simpleSupportEquiv ht k)
      ∑ j : Fin t.rank, (q j : ℂ) • chevalleyH t ht j := (rfl)

theorem leviCentralElement_mem_leviSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) :
    leviCentralElement t ht k ∈ TauCeti.PopovProof.leviSubalgebra t ht k ℂ := by
  rw [TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, leviCentralElement_def]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [chevalleyH_apply]; exact TauCeti.PopovProof.one_tmul_h_mem_gradeSubmodule_zero ℂ k j

@[simp] theorem lie_leviCentralElement_chevalleyH (t : TauCeti.DynkinType) (ht : t.Valid)
    (k j : Fin t.rank) : ⁅leviCentralElement t ht k, chevalleyH t ht j⁆ = 0 := by
  rw [leviCentralElement_def, sum_lie]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [smul_lie, lie_chevalleyH_chevalleyH, smul_zero]

@[simp] theorem lie_leviCentralElement_chevalleyE (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (γ : Fin t.numRoots) :
    ⁅leviCentralElement t ht k, chevalleyE t ht γ⁆ =
      (TauCeti.PopovProof.rootCoord t ht γ k : ℂ) • chevalleyE t ht γ := by
  let b := t.rationalBase ht; let PR := t.rationalRootSystem ht
  let q := fundamentalCoweight b (t.simpleSupportEquiv ht k)
  rw [leviCentralElement_def, sum_lie]
  simp only [smul_lie, lie_chevalleyH_chevalleyE, smul_smul, ← Finset.sum_smul]
  congr 1
  have hpair : PR.toLinearMap (PR.root γ) q =
      ∑ j : Fin t.rank, q j * ((t.simplyConnectedRootDatum ht).root γ j : ℚ) := by
    rw [t.toLinearMap_rationalRootSystem ht, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [t.root_rationalRootSystem ht, mul_comm]
  have hval : ∑ j : Fin t.rank, q j * ((t.simplyConnectedRootDatum ht).root γ j : ℚ) =
      (TauCeti.PopovProof.rootCoord t ht γ k : ℚ) := by
    rw [← hpair, toLinearMap_root_fundamentalCoweight, ← rootCoord_eq_rootCoefficients]
  simpa using congrArg (Rat.cast (K := ℂ)) hval

theorem lie_leviCentralElement_eq_zero_of_mem_levi (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) {x : simpleLieAlgebra t ht}
    (hx : x ∈ TauCeti.PopovProof.leviSubalgebra t ht k ℂ) :
    ⁅leviCentralElement t ht k, x⁆ = 0 := by
  rw [TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero] at hx
  have hxsum := congrArg Subtype.val ((TauCeti.PopovProof.gradeBasis ℂ k 0).sum_repr ⟨x, hx⟩)
  rw [Submodule.coe_sum] at hxsum; change _ = x at hxsum; conv_lhs => rw [← hxsum]
  rw [lie_sum]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, lie_smul, TauCeti.PopovProof.gradeBasis_apply_val,
    Module.Basis.baseChange_apply]
  rcases idx with ⟨j | γ, hidx⟩
  · rw [TauCeti.PopovProof.chevalleyLieBasis_inl, ← chevalleyH_apply,
      lie_leviCentralElement_chevalleyH, smul_zero]
  · rw [TauCeti.PopovProof.gradePred_inr] at hidx
    rw [TauCeti.PopovProof.chevalleyLieBasis_inr, ← chevalleyE_apply,
      lie_leviCentralElement_chevalleyE, hidx, Int.cast_zero, zero_smul, smul_zero]

private lemma chevalleyBasis_repr_bracket_leviCentralElement (t : TauCeti.DynkinType)
    (ht : t.Valid) (k : Fin t.rank)
    (b : Module.Basis (Fin t.rank ⊕ Fin t.numRoots) ℂ (simpleLieAlgebra t ht))
    (deg : Fin t.rank ⊕ Fin t.numRoots → ℤ)
    (hbracket : ∀ idx, ⁅leviCentralElement t ht k, b idx⁆ = (deg idx : ℂ) • b idx)
    (x : simpleLieAlgebra t ht) (idx : Fin t.rank ⊕ Fin t.numRoots) :
    b.repr ⁅leviCentralElement t ht k, x⁆ idx = b.repr x idx * (deg idx : ℂ) := by
  have hsum : ∑ i, b.repr x i • b i = x := b.sum_repr x
  conv_lhs => rw [← hsum]
  rw [lie_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single idx]
  · rw [lie_smul, hbracket, map_smul, Finsupp.smul_apply, smul_eq_mul, map_smul,
      Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one, mul_comm]
  · intro idx' _ hne
    rw [lie_smul, hbracket, map_smul, Finsupp.smul_apply, smul_eq_mul, map_smul,
      Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero,
      mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ idx) hnot

private lemma mem_gradeSubmodule_of_bracket_leviCentralElement (t : TauCeti.DynkinType)
    (ht : t.Valid) (k : Fin t.rank) (a : ℤ) (x : simpleLieAlgebra t ht)
    (b : Module.Basis (Fin t.rank ⊕ Fin t.numRoots) ℂ (simpleLieAlgebra t ht))
    (hb : b = (TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ)
    (deg : Fin t.rank ⊕ Fin t.numRoots → ℤ)
    (hdeg : deg = Sum.elim (fun _ ↦ 0) (fun γ ↦ TauCeti.PopovProof.rootCoord t ht γ k))
    (hbracket : ∀ idx, ⁅leviCentralElement t ht k, b idx⁆ = (deg idx : ℂ) • b idx)
    (hbr : ⁅leviCentralElement t ht k, x⁆ = (a : ℂ) • x) :
    x ∈ TauCeti.PopovProof.gradeSubmodule t ht k a ℂ := by
  have hcoeff : ∀ idx, b.repr x idx * (deg idx : ℂ) = (a : ℂ) * b.repr x idx := fun idx ↦ by
    have h1 := chevalleyBasis_repr_bracket_leviCentralElement t ht k b deg hbracket x idx
    have h2 := congrArg (fun v ↦ b.repr v idx) hbr
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    exact h2
  have hinl : ∀ j, deg (.inl j) ≠ a → b.repr x (.inl j) = 0 := fun j hj ↦ by
    have hsub : b.repr x (.inl j) * ((deg (.inl j) : ℂ) - (a : ℂ)) = 0 := by
      linear_combination hcoeff (.inl j)
    exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (Int.cast_injective.ne hj))
  have hinr : ∀ γ, deg (.inr γ) ≠ a → b.repr x (.inr γ) = 0 := fun γ hγ ↦ by
    have hsub : b.repr x (.inr γ) * ((deg (.inr γ) : ℂ) - (a : ℂ)) = 0 := by
      linear_combination hcoeff (.inr γ)
    exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (Int.cast_injective.ne hγ))
  subst hb; subst hdeg
  rw [TauCeti.PopovProof.mem_gradeSubmodule_iff]
  exact ⟨fun ha j ↦ hinl j (by simpa using ha.symm), fun γ hγ ↦ hinr γ hγ⟩

/-- An element `x` lies in the `a`-th graded piece `𝔤(a)` iff `[z₀, x] = a • x`. -/
theorem mem_gradeSubmodule_iff_bracket_leviCentralElement (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (a : ℤ) (x : simpleLieAlgebra t ht) :
    x ∈ TauCeti.PopovProof.gradeSubmodule t ht k a ℂ ↔
      ⁅leviCentralElement t ht k, x⁆ = (a : ℂ) • x := by
  let b := (TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ
  let deg : Fin t.rank ⊕ Fin t.numRoots → ℤ :=
    Sum.elim (fun _ ↦ 0) (fun γ ↦ TauCeti.PopovProof.rootCoord t ht γ k)
  have hbracket : ∀ idx, ⁅leviCentralElement t ht k, b idx⁆ = (deg idx : ℂ) • b idx := fun
    | .inl j => by simp [b, deg, Module.Basis.baseChange_apply,
        TauCeti.PopovProof.chevalleyLieBasis_inl, ← chevalleyH_apply]
    | .inr γ => by simp [b, deg, Module.Basis.baseChange_apply,
        TauCeti.PopovProof.chevalleyLieBasis_inr, ← chevalleyE_apply]
  constructor
  · intro hx
    have hxsum := congrArg Subtype.val ((TauCeti.PopovProof.gradeBasis ℂ k a).sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at hxsum; change _ = x at hxsum
    conv_lhs => rw [← hxsum]
    conv_rhs => rw [← hxsum]
    rw [lie_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, lie_smul, TauCeti.PopovProof.gradeBasis_apply_val]
    change _ • ⁅leviCentralElement t ht k, b idx.1⁆ = _; rw [hbracket idx.1]
    have hdeg : deg idx.1 = a := by
      rcases idx with ⟨j | γ, hidx⟩
      · simp [deg, (TauCeti.PopovProof.gradePred_inl t ht k a j).mp hidx]
      · exact (TauCeti.PopovProof.gradePred_inr t ht k a γ).mp hidx
    rw [hdeg, smul_comm]
  · exact mem_gradeSubmodule_of_bracket_leviCentralElement t ht k a x b rfl deg rfl hbracket

/-- Any root `γ` in the `0`-grade has vanishing `k`-th coroot entry `coroot γ k = 0`. -/
theorem coroot_eq_zero_of_rootCoord_eq_zero (t : TauCeti.DynkinType) (ht : t.Valid)
    {k : Fin t.rank} {γ : Fin t.numRoots} (hγ : TauCeti.PopovProof.rootCoord t ht γ k = 0) :
    (t.simplyConnectedRootDatum ht).coroot γ k = 0 := by
  let PR := t.rationalRootSystem ht
  have hpol := congrArg PR.Polarization (TauCeti.PopovProof.root_eq_sum_rootCoord t ht γ)
  rw [map_sum] at hpol
  have hmul_sum : 2 • PR.Polarization (PR.root γ) =
      ∑ i : Fin t.rank, ((TauCeti.PopovProof.rootCoord t ht γ i : ℤ) : ℚ) •
        (PR.RootForm (PR.root (t.simpleIndex ht i)) (PR.root (t.simpleIndex ht i)) •
          PR.coroot (t.simpleIndex ht i)) := by
    rw [hpol, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_comm 2, ← PR.rootForm_self_smul_coroot (t.simpleIndex ht i)]
  rw [← PR.rootForm_self_smul_coroot γ] at hmul_sum
  have hk := congrFun hmul_sum k
  simp only [PR, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, t.coroot_rationalRootSystem ht,
    t.coroot_simpleIndex ht, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero] at hk
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm]) (by simp)] at hk
  rw [hγ, Int.cast_zero, zero_mul] at hk
  have hpos : 0 < PR.RootForm (PR.root γ) (PR.root γ) := by
    rw [PR.rootForm_root_self]
    have h4 : (4 : ℚ) ≤ PR.pairing γ γ * PR.pairing γ γ := by rw [PR.pairing_same]; norm_num
    have hle : PR.pairing γ γ * PR.pairing γ γ ≤
        ∑ i : Fin t.numRoots, PR.pairing γ i * PR.pairing γ i :=
      Finset.single_le_sum (f := fun i ↦ PR.pairing γ i * PR.pairing γ i)
        (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ γ)
    linarith
  exact Int.cast_injective (α := ℚ)
    (by simpa using (mul_eq_zero.mp hk).resolve_left (ne_of_gt hpos))

/-- The `k`-th entry of the fundamental coweight at `k` is strictly positive. -/
theorem fundamentalCoweight_self_pos (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank) :
    0 < fundamentalCoweight (t.rationalBase ht) (t.simpleSupportEquiv ht k) k := by
  let b := t.rationalBase ht; let PR := t.rationalRootSystem ht
  let q := fundamentalCoweight b (t.simpleSupportEquiv ht k)
  have hq_exp : q = ∑ j : Fin t.rank, q j • PR.coroot (t.simpleIndex ht j) := by
    ext m; simp [PR, Pi.single_apply]
  have hk1 : PR.toLinearMap (PR.root (t.simpleIndex ht k)) q = 1 := by
    rw [← t.coe_simpleSupportEquiv ht k]
    exact toLinearMap_root_fundamentalCoweight_self b (t.simpleSupportEquiv ht k)
  have hform_ge : (1 : ℚ) ≤ PR.CorootForm q q := by
    rw [PR.corootForm_apply_apply]
    have hle : PR.root' (t.simpleIndex ht k) q * PR.root' (t.simpleIndex ht k) q ≤
        ∑ i : Fin t.numRoots, PR.root' i q * PR.root' i q :=
      Finset.single_le_sum (f := fun i ↦ PR.root' i q * PR.root' i q)
        (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ (t.simpleIndex ht k))
    change (PR.toLinearMap (PR.root (t.simpleIndex ht k)) q) *
      (PR.toLinearMap (PR.root (t.simpleIndex ht k)) q) ≤ _ at hle
    rw [hk1, mul_one] at hle; exact hle
  have h2 : 2 * PR.CorootForm q q =
      q k * PR.CorootForm (PR.coroot (t.simpleIndex ht k)) (PR.coroot (t.simpleIndex ht k)) := by
    nth_rewrite 1 [hq_exp]
    rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
    have hterm : ∀ j : Fin t.rank,
        2 * (q j * PR.CorootForm (PR.coroot (t.simpleIndex ht j)) q) =
          q j * (PR.CorootForm (PR.coroot (t.simpleIndex ht j))
            (PR.coroot (t.simpleIndex ht j)) *
            PR.toLinearMap (PR.root (t.simpleIndex ht j)) q) := fun j ↦ by
      conv_lhs => rw [← PR.toLinearMap_apply_CoPolarization (PR.coroot (t.simpleIndex ht j))]
      have hcop := congrArg (fun v ↦ PR.toLinearMap v q)
        (PR.corootForm_self_smul_root (t.simpleIndex ht j))
      rw [two_smul, map_add, LinearMap.add_apply, ← two_mul, map_smul, LinearMap.smul_apply,
        smul_eq_mul] at hcop
      linear_combination (q j) * hcop.symm
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hterm]
    rw [Finset.sum_eq_single k]
    · rw [hk1, mul_one]
    · intro j _ hjk
      have hj0 : PR.toLinearMap (PR.root (t.simpleIndex ht j)) q = 0 := by
        rw [← t.coe_simpleSupportEquiv ht j]
        exact toLinearMap_root_fundamentalCoweight_of_ne b
          (fun h ↦ hjk ((t.simpleSupportEquiv ht).injective h))
      rw [hj0, mul_zero, mul_zero]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  have hc_pos : 0 < PR.CorootForm (PR.coroot (t.simpleIndex ht k))
      (PR.coroot (t.simpleIndex ht k)) := by
    rw [PR.corootForm_apply_apply]
    have hp : PR.root' (t.simpleIndex ht k) (PR.coroot (t.simpleIndex ht k)) = 2 := by
      change PR.toLinearMap (PR.root (t.simpleIndex ht k)) (PR.coroot (t.simpleIndex ht k)) = 2
      rw [RootPairing.root_coroot_eq_pairing, PR.pairing_same]
    have hle : PR.root' (t.simpleIndex ht k) (PR.coroot (t.simpleIndex ht k)) *
        PR.root' (t.simpleIndex ht k) (PR.coroot (t.simpleIndex ht k)) ≤
        ∑ i : Fin t.numRoots, PR.root' i (PR.coroot (t.simpleIndex ht k)) *
          PR.root' i (PR.coroot (t.simpleIndex ht k)) :=
      Finset.single_le_sum (f := fun i ↦ PR.root' i (PR.coroot (t.simpleIndex ht k)) *
          PR.root' i (PR.coroot (t.simpleIndex ht k)))
        (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ (t.simpleIndex ht k))
    rw [hp] at hle; linarith
  nlinarith

/-- The central element `leviCentralElement t ht k` viewed in `leviSubalgebra t ht k ℂ`. -/
noncomputable def leviCentralGen (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank) :
    TauCeti.PopovProof.leviSubalgebra t ht k ℂ :=
  ⟨leviCentralElement t ht k, leviCentralElement_mem_leviSubalgebra t ht k⟩

theorem chevalleyH_mem_levi (t : TauCeti.DynkinType) (ht : t.Valid) (k j : Fin t.rank) :
    chevalleyH t ht j ∈ TauCeti.PopovProof.leviSubalgebra t ht k ℂ := by
  rw [TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, chevalleyH_apply]
  exact TauCeti.PopovProof.one_tmul_h_mem_gradeSubmodule_zero ℂ k j

theorem chevalleyE_mem_levi (t : TauCeti.DynkinType) (ht : t.Valid) (k : Fin t.rank)
    {γ : Fin t.numRoots} (hγ : TauCeti.PopovProof.rootCoord t ht γ k = 0) :
    chevalleyE t ht γ ∈ TauCeti.PopovProof.leviSubalgebra t ht k ℂ := by
  rw [TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero, chevalleyE_apply]
  exact TauCeti.PopovProof.one_tmul_chevalleySystem_mem_gradeSubmodule ℂ hγ

private lemma chevalleyH_ne_k_mem_derived (t : TauCeti.DynkinType) (ht : t.Valid)
    {k j : Fin t.rank} (hjk : j ≠ k) :
    (⟨chevalleyH t ht j, chevalleyH_mem_levi t ht k j⟩ :
        TauCeti.PopovProof.leviSubalgebra t ht k ℂ) ∈
      LieAlgebra.derivedSeries ℂ (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 := by
  have hpos : TauCeti.PopovProof.rootCoord t ht (t.simpleIndex ht j) k = 0 := by
    rw [TauCeti.PopovProof.rootCoord_simpleIndex]; simp [hjk]
  have hneg : TauCeti.PopovProof.rootCoord t ht
      ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht j)
        (t.simpleIndex ht j)) k = 0 := by
    rw [TauCeti.PopovProof.rootCoord_reflectionPerm_self, hpos, neg_zero]
  let ep : TauCeti.PopovProof.leviSubalgebra t ht k ℂ :=
    ⟨chevalleyE t ht (t.simpleIndex ht j), chevalleyE_mem_levi t ht k hpos⟩
  let en : TauCeti.PopovProof.leviSubalgebra t ht k ℂ :=
    ⟨chevalleyE t ht ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht j)
      (t.simpleIndex ht j)), chevalleyE_mem_levi t ht k hneg⟩
  have heq : (⟨chevalleyH t ht j, chevalleyH_mem_levi t ht k j⟩ :
      TauCeti.PopovProof.leviSubalgebra t ht k ℂ) = ⁅ep, en⁆ :=
    Subtype.ext (lie_chevalleyE_neg_simpleIndex t ht j).symm
  suffices hmem : ⁅ep, en⁆ ∈ (LieAlgebra.derivedSeries ℂ
      (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 : Submodule ℂ _) by
    rw [← heq] at hmem; exact hmem
  rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨ep, en, rfl⟩

private lemma chevalleyE_mem_derived (t : TauCeti.DynkinType) (ht : t.Valid)
    {k : Fin t.rank} {γ : Fin t.numRoots} (hγ : TauCeti.PopovProof.rootCoord t ht γ k = 0) :
    (⟨chevalleyE t ht γ, chevalleyE_mem_levi t ht k hγ⟩ :
        TauCeti.PopovProof.leviSubalgebra t ht k ℂ) ∈
      LieAlgebra.derivedSeries ℂ (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 := by
  let PR := t.rationalRootSystem ht
  have hcor0 : PR.coroot γ k = 0 := by
    rw [t.coroot_rationalRootSystem ht, coroot_eq_zero_of_rootCoord_eq_zero t ht hγ, Int.cast_zero]
  have hsum2 : ∑ j : Fin t.rank, PR.root γ j * PR.coroot γ j = 2 := by
    rw [← dotProduct, ← t.toLinearMap_rationalRootSystem ht,
      RootPairing.root_coroot_eq_pairing, PR.pairing_same]
  have hex : ∃ j : Fin t.rank, j ≠ k ∧ (t.simplyConnectedRootDatum ht).root γ j ≠ 0 := by
    by_contra! hall
    have h0 : ∑ j : Fin t.rank, PR.root γ j * PR.coroot γ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hjk : j = k
        · subst hjk; simp [hcor0]
        · simp [PR, t.root_rationalRootSystem ht, hall j hjk]
    linarith
  obtain ⟨j, _, hjr⟩ := hex
  have hc0 : (((t.simplyConnectedRootDatum ht).root γ j : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr hjr
  let hj : TauCeti.PopovProof.leviSubalgebra t ht k ℂ :=
    ⟨chevalleyH t ht j, chevalleyH_mem_levi t ht k j⟩
  let eγ : TauCeti.PopovProof.leviSubalgebra t ht k ℂ :=
    ⟨chevalleyE t ht γ, chevalleyE_mem_levi t ht k hγ⟩
  have hbr : ⁅hj, eγ⁆ = (((t.simplyConnectedRootDatum ht).root γ j : ℤ) : ℂ) • eγ :=
    Subtype.ext (lie_chevalleyH_chevalleyE t ht j γ)
  have hmem : ⁅hj, eγ⁆ ∈ (LieAlgebra.derivedSeries ℂ
      (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 : Submodule ℂ _) := by
    rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨hj, eγ, rfl⟩
  have hsm := Submodule.smul_mem _
    ((((t.simplyConnectedRootDatum ht).root γ j : ℤ) : ℂ)⁻¹) hmem
  rwa [hbr, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm

private lemma chevalleyCoord_inl_bracket_E_E (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) {α β : Fin t.numRoots}
    (h₁ : TauCeti.PopovProof.rootCoord t ht α k = 0) :
    ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).repr
      ⁅chevalleyE t ht α, chevalleyE t ht β⁆ (.inl k) = 0 := by
  let b := (TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ
  let P := t.simplyConnectedRootDatum ht
  by_cases hmem : P.root α + P.root β ∈ Set.range P.root
  · obtain ⟨γ, hγ⟩ := hmem
    rw [lie_chevalleyE_chevalleyE_of_add t ht hγ.symm, map_smul, Finsupp.smul_apply,
      chevalleyE_apply, ← TauCeti.PopovProof.chevalleyLieBasis_inr,
      ← Module.Basis.baseChange_apply, b.repr_self, Finsupp.single_eq_of_ne Sum.inl_ne_inr,
      smul_zero]
  · by_cases hsum0 : P.root α + P.root β = 0
    · have hβ : β = P.reflectionPerm α α := P.root.injective (by
        rw [P.root_reflectionPerm, P.reflection_apply_self]
        exact eq_neg_of_add_eq_zero_right hsum0)
      rw [hβ, lie_chevalleyE_neg, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finset.sum_eq_single k]
      · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, chevalleyH_apply,
          ← TauCeti.PopovProof.chevalleyLieBasis_inl, ← Module.Basis.baseChange_apply,
          b.repr_self, Finsupp.single_eq_same, mul_one,
          coroot_eq_zero_of_rootCoord_eq_zero t ht h₁, Int.cast_zero]
      · intro j _ hjk
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, chevalleyH_apply,
          ← TauCeti.PopovProof.chevalleyLieBasis_inl, ← Module.Basis.baseChange_apply,
          b.repr_self, Finsupp.single_eq_of_ne (fun h ↦ hjk (Sum.inl.inj h.symm)), mul_zero]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    · rw [lie_chevalleyE_chevalleyE_eq_zero t ht hmem hsum0, map_zero, Finsupp.zero_apply]

private lemma chevalleyCoord_inl_bracket_gradeBasis (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (idx₁ idx₂ : TauCeti.PopovProof.GradeIdx t ht k 0) :
    ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).repr
      ⁅(TauCeti.PopovProof.gradeBasis ℂ k 0 idx₁).1,
        (TauCeti.PopovProof.gradeBasis ℂ k 0 idx₂).1⁆ (.inl k) = 0 := by
  let b := (TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ
  rw [TauCeti.PopovProof.gradeBasis_apply_val, TauCeti.PopovProof.gradeBasis_apply_val,
    Module.Basis.baseChange_apply, Module.Basis.baseChange_apply]
  rcases idx₁ with ⟨i₁ | α, h₁⟩ <;> rcases idx₂ with ⟨i₂ | β, h₂⟩
  · simp [TauCeti.PopovProof.chevalleyLieBasis_inl, ← chevalleyH_apply]
  · rw [TauCeti.PopovProof.chevalleyLieBasis_inl, TauCeti.PopovProof.chevalleyLieBasis_inr,
      ← chevalleyH_apply, ← chevalleyE_apply, lie_chevalleyH_chevalleyE, map_smul,
      Finsupp.smul_apply, chevalleyE_apply, ← TauCeti.PopovProof.chevalleyLieBasis_inr,
      ← Module.Basis.baseChange_apply, b.repr_self, Finsupp.single_eq_of_ne Sum.inl_ne_inr,
      smul_zero]
  · rw [TauCeti.PopovProof.chevalleyLieBasis_inr, TauCeti.PopovProof.chevalleyLieBasis_inl,
      ← chevalleyE_apply, ← chevalleyH_apply, ← lie_skew, lie_chevalleyH_chevalleyE, map_neg,
      Finsupp.neg_apply, map_smul, Finsupp.smul_apply, chevalleyE_apply,
      ← TauCeti.PopovProof.chevalleyLieBasis_inr, ← Module.Basis.baseChange_apply, b.repr_self,
      Finsupp.single_eq_of_ne Sum.inl_ne_inr, smul_zero, neg_zero]
  · rw [TauCeti.PopovProof.gradePred_inr] at h₁
    rw [TauCeti.PopovProof.chevalleyLieBasis_inr, TauCeti.PopovProof.chevalleyLieBasis_inr,
      ← chevalleyE_apply, ← chevalleyE_apply]
    exact chevalleyCoord_inl_bracket_E_E t ht k h₁

private lemma chevalleyCoord_inl_bracket_eq_zero (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (x y : TauCeti.PopovProof.leviSubalgebra t ht k ℂ) :
    ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).repr ⁅x.1, y.1⁆ (.inl k) = 0 := by
  let S : Set (simpleLieAlgebra t ht) :=
    Set.range fun idx : TauCeti.PopovProof.GradeIdx t ht k 0 ↦
      (TauCeti.PopovProof.gradeBasis ℂ k 0 idx).1
  have hmem_span : ∀ z ∈ TauCeti.PopovProof.leviSubalgebra t ht k ℂ,
      z ∈ Submodule.span ℂ S := fun z hz ↦ by
    have hz' := (TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero ℂ k z).mp hz
    have hsum := congrArg Subtype.val ((TauCeti.PopovProof.gradeBasis ℂ k 0).sum_repr ⟨z, hz'⟩)
    dsimp only at hsum
    rw [← hsum, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun idx _ ↦ by
      rw [Submodule.coe_smul_of_tower]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)
  have hmain : ∀ u ∈ Submodule.span ℂ S, ∀ v ∈ Submodule.span ℂ S,
      ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).repr ⁅u, v⁆ (.inl k) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u' hu' =>
      obtain ⟨idx₁, rfl⟩ := hu'
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v' hv' =>
        obtain ⟨idx₂, rfl⟩ := hv'
        exact chevalleyCoord_inl_bracket_gradeBasis t ht k idx₁ idx₂
      | zero => simp
      | add _ _ _ _ ha hb => rw [lie_add, map_add, Finsupp.add_apply, ha, hb, add_zero]
      | smul c _ _ ha => rw [lie_smul, map_smul, Finsupp.smul_apply, ha, smul_zero]
    | zero => intro _ _; simp
    | add _ _ _ _ ha hb => intro v hv; simp [add_lie, map_add, ha v hv, hb v hv]
    | smul c _ _ ha => intro v hv; simp [smul_lie, map_smul, ha v hv]
  exact hmain x.1 (hmem_span x.1 x.2) y.1 (hmem_span y.1 y.2)

/-- An element of `leviSubalgebra t ht k ℂ` lies in `[𝔤(0), 𝔤(0)]` iff its `h_k` Chevalley
coordinate vanishes. -/
theorem mem_derivedSeries_leviSubalgebra_iff (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) (x : TauCeti.PopovProof.leviSubalgebra t ht k ℂ) :
    x ∈ LieAlgebra.derivedSeries ℂ (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 ↔
      ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).repr x.1 (.inl k) = 0 := by
  let b := (TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ
  constructor
  · intro hx
    change x ∈ (LieAlgebra.derivedSeries ℂ
      (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 : Submodule ℂ _) at hx
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hx
    induction hx using Submodule.span_induction with
    | mem z hz => obtain ⟨a, c, rfl⟩ := hz; exact chevalleyCoord_inl_bracket_eq_zero t ht k a c
    | zero => simp
    | add _ _ _ _ ha hb => simp [map_add, ha, hb]
    | smul r _ _ ha => simp [map_smul, ha]
  · intro hx0
    have hx := (TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero ℂ k x.1).mp x.2
    have hxsum : x = ∑ idx : TauCeti.PopovProof.GradeIdx t ht k 0,
        (TauCeti.PopovProof.gradeBasis ℂ k 0).repr ⟨x.1, hx⟩ idx •
          ⟨(TauCeti.PopovProof.gradeBasis ℂ k 0 idx).1,
            (TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero ℂ k _).mpr
              (TauCeti.PopovProof.gradeBasis ℂ k 0 idx).2⟩ := by
      apply Subtype.ext
      have h := congrArg Subtype.val ((TauCeti.PopovProof.gradeBasis ℂ k 0).sum_repr ⟨x.1, hx⟩)
      simpa using h.symm
    have hsum_mem : ∀ (f : TauCeti.PopovProof.GradeIdx t ht k 0 →
        TauCeti.PopovProof.leviSubalgebra t ht k ℂ),
        (∀ idx, f idx ∈ LieAlgebra.derivedSeries ℂ
          (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1) →
        ∑ idx, f idx ∈ LieAlgebra.derivedSeries ℂ
          (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 := fun f hf ↦
      Finset.sum_induction f (· ∈ LieAlgebra.derivedSeries ℂ _ 1)
        (fun _ _ ha hb ↦ AddMemClass.add_mem ha hb) (ZeroMemClass.zero_mem _) fun i _ ↦ hf i
    rw [hxsum]; refine hsum_mem _ fun idx ↦ ?_
    rcases idx with ⟨j | γ, hidx⟩
    · by_cases hjk : j = k
      · subst hjk
        have hcz : (TauCeti.PopovProof.gradeBasis ℂ j 0).repr ⟨x.1, hx⟩ ⟨.inl j, hidx⟩ = 0 := by
          rw [TauCeti.PopovProof.gradeBasis_repr_apply]; exact hx0
        rw [hcz, zero_smul]; exact ZeroMemClass.zero_mem _
      · refine SMulMemClass.smul_mem _ ?_
        have heq : (⟨(TauCeti.PopovProof.gradeBasis ℂ k 0 ⟨.inl j, hidx⟩).1,
            (TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero ℂ k _).mpr
              (TauCeti.PopovProof.gradeBasis ℂ k 0 ⟨.inl j, hidx⟩).2⟩ :
              TauCeti.PopovProof.leviSubalgebra t ht k ℂ) =
            ⟨chevalleyH t ht j, chevalleyH_mem_levi t ht k j⟩ := Subtype.ext <| by
          rw [TauCeti.PopovProof.gradeBasis_apply_val, Module.Basis.baseChange_apply,
            TauCeti.PopovProof.chevalleyLieBasis_inl, ← chevalleyH_apply]
        rw [heq]; exact chevalleyH_ne_k_mem_derived t ht hjk
    · refine SMulMemClass.smul_mem _ ?_
      have hγ : TauCeti.PopovProof.rootCoord t ht γ k = 0 :=
        (TauCeti.PopovProof.gradePred_inr t ht k 0 γ).mp hidx
      have heq : (⟨(TauCeti.PopovProof.gradeBasis ℂ k 0 ⟨.inr γ, hidx⟩).1,
          (TauCeti.PopovProof.mem_leviSubalgebra_iff_mem_gradeSubmodule_zero ℂ k _).mpr
            (TauCeti.PopovProof.gradeBasis ℂ k 0 ⟨.inr γ, hidx⟩).2⟩ :
            TauCeti.PopovProof.leviSubalgebra t ht k ℂ) =
          ⟨chevalleyE t ht γ, chevalleyE_mem_levi t ht k hγ⟩ := Subtype.ext <| by
        rw [TauCeti.PopovProof.gradeBasis_apply_val, Module.Basis.baseChange_apply,
          TauCeti.PopovProof.chevalleyLieBasis_inr, ← chevalleyE_apply]
      rw [heq]; exact chevalleyE_mem_derived t ht hγ

/-- The Cartan subalgebra `chevalleyCartanSubalgebra t ht` lies in `leviSubalgebra t ht k ℂ`. -/
theorem chevalleyCartanSubalgebra_le_leviSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) :
    chevalleyCartanSubalgebra t ht ≤ TauCeti.PopovProof.leviSubalgebra t ht k ℂ := by
  intro x hx; rw [mem_chevalleyCartanSubalgebra_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact chevalleyH_mem_levi t ht k j
  | zero => exact LieSubalgebra.zero_mem _
  | add _ _ _ _ ha hb => exact LieSubalgebra.add_mem _ ha hb
  | smul c _ _ ha => exact LieSubalgebra.smul_mem _ c ha

theorem not_chevalleyH_k_mem_derivedSeries (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) :
    (⟨chevalleyH t ht k, chevalleyH_mem_levi t ht k k⟩ :
        TauCeti.PopovProof.leviSubalgebra t ht k ℂ) ∉
      LieAlgebra.derivedSeries ℂ (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 := by
  rw [mem_derivedSeries_leviSubalgebra_iff]
  change ((TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ).repr
    (chevalleyH t ht k) (.inl k) ≠ 0
  rw [chevalleyH_apply, ← TauCeti.PopovProof.chevalleyLieBasis_inl,
    ← Module.Basis.baseChange_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  exact one_ne_zero

private noncomputable def lieEquivProdDerivedAux {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (z₀ : L) (α : L →ₗ⁅ℂ⁆ ℂ) (hαz : α z₀ = 1) (hz : ∀ x : L, ⁅z₀, x⁆ = 0)
    (hmem : ∀ x : L, x - α x • z₀ ∈ LieAlgebra.derivedSeries ℂ L 1)
    (hder : ∀ y ∈ LieAlgebra.derivedSeries ℂ L 1, α y = 0) :
    L ≃ₗ⁅ℂ⁆ ℂ × LieAlgebra.derivedSeries ℂ L 1 :=
  let hz_r : ∀ x : L, ⁅x, z₀⁆ = 0 := fun x ↦ by rw [← lie_skew, hz x, neg_zero]
  let β : L →ₗ⁅ℂ⁆ LieAlgebra.derivedSeries ℂ L 1 :=
    { toFun := fun x ↦ ⟨x - α x • z₀, hmem x⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (x + y - α (x + y) • z₀) = (x - α x • z₀) + (y - α y • z₀)
        rw [map_add α, add_smul]; abel)
      map_smul' := fun c x ↦ Subtype.ext (by
        change (c • x - α (c • x) • z₀) = c • (x - α x • z₀)
        rw [map_smul α, smul_eq_mul, smul_sub, smul_smul])
      map_lie' := fun {x y} ↦ Subtype.ext (by
        change ⁅x, y⁆ - α ⁅x, y⁆ • z₀ = ⁅x - α x • z₀, y - α y • z₀⁆
        have hxy : ⁅x - α x • z₀, y - α y • z₀⁆ = ⁅x, y⁆ := by
          rw [sub_lie, lie_sub, lie_sub, smul_lie, lie_smul, lie_smul, hz, hz_r, hz_r]
          simp
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, mul_comm, sub_self, zero_smul,
          sub_zero, hxy]) }
  { toLieHom := α.prod β
    invFun := fun p ↦ p.1 • z₀ + p.2.1
    left_inv := fun x ↦ by change α x • z₀ + (x - α x • z₀) = x; exact add_sub_cancel _ _
    right_inv := fun ⟨c, ⟨y, hy⟩⟩ ↦ by
      have hαy : α y = 0 := hder y hy
      have hαsum : α (c • z₀ + y) = c := by
        rw [map_add α, map_smul α, smul_eq_mul, hαz, hαy, mul_one, add_zero]
      apply Prod.ext hαsum (Subtype.ext ?_)
      change (c • z₀ + y) - α (c • z₀ + y) • z₀ = y
      rw [hαsum, add_sub_cancel_left] }

/-- **Levi splitting**: `𝔤(0) ≃ₗ⁅ℂ⁆ ℂ × [𝔤(0), 𝔤(0)]` as complex Lie algebras. -/
noncomputable def leviSubalgebra_equiv_prod_derived (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) :
    TauCeti.PopovProof.leviSubalgebra t ht k ℂ ≃ₗ⁅ℂ⁆
      ℂ × LieAlgebra.derivedSeries ℂ (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1 := by
  let L0 := TauCeti.PopovProof.leviSubalgebra t ht k ℂ
  let b := (TauCeti.PopovProof.chevalleyLieBasis t ht).baseChange ℂ
  let q := fundamentalCoweight (t.rationalBase ht) (t.simpleSupportEquiv ht k)
  have hqk0 : (q k : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (ne_of_gt (fundamentalCoweight_self_pos t ht k))
  let z₀ : L0 := leviCentralGen t ht k
  have hz_coord : b.repr z₀.1 (.inl k) = (q k : ℂ) := by
    change b.repr (∑ j : Fin t.rank, (q j : ℂ) • chevalleyH t ht j) (.inl k) = (q k : ℂ)
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, chevalleyH_apply,
        ← TauCeti.PopovProof.chevalleyLieBasis_inl, ← Module.Basis.baseChange_apply,
        b.repr_self, Finsupp.single_eq_same, mul_one]
    · intro j _ hjk
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, chevalleyH_apply,
        ← TauCeti.PopovProof.chevalleyLieBasis_inl, ← Module.Basis.baseChange_apply,
        b.repr_self, Finsupp.single_eq_of_ne (fun h ↦ hjk (Sum.inl.inj h.symm)), mul_zero]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  let α : L0 →ₗ⁅ℂ⁆ ℂ :=
    { toFun := fun x ↦ (q k : ℂ)⁻¹ * b.repr x.1 (.inl k)
      map_add' := fun x y ↦ by simp [map_add, mul_add]
      map_smul' := fun c x ↦ by simp [map_smul, smul_eq_mul]; ring
      map_lie' := fun {x y} ↦ by
        rw [LieSubalgebra.coe_bracket, chevalleyCoord_inl_bracket_eq_zero t ht k x y, mul_zero,
          LieRing.of_associative_ring_bracket, mul_comm, sub_self] }
  refine lieEquivProdDerivedAux z₀ α ?_ ?_ ?_ ?_
  · change (q k : ℂ)⁻¹ * b.repr z₀.1 (.inl k) = 1; rw [hz_coord, inv_mul_cancel₀ hqk0]
  · exact fun x ↦ Subtype.ext (lie_leviCentralElement_eq_zero_of_mem_levi t ht k x.2)
  · intro x; rw [mem_derivedSeries_leviSubalgebra_iff]
    change b.repr (x.1 - α x • z₀.1) (.inl k) = 0
    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hz_coord]
    change b.repr x.1 (.inl k) - ((q k : ℂ)⁻¹ * b.repr x.1 (.inl k)) * (q k : ℂ) = 0
    rw [mul_assoc, mul_comm (b.repr x.1 (.inl k)) (q k : ℂ), ← mul_assoc,
      inv_mul_cancel₀ hqk0, one_mul, sub_self]
  · intro y hy; change (q k : ℂ)⁻¹ * b.repr y.1 (.inl k) = 0
    rw [(mem_derivedSeries_leviSubalgebra_iff t ht k y).mp hy, mul_zero]

theorem finrank_derivedSeries_leviSubalgebra (t : TauCeti.DynkinType) (ht : t.Valid)
    (k : Fin t.rank) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ
        (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) 1) + 1 =
      Module.finrank ℂ (TauCeti.PopovProof.leviSubalgebra t ht k ℂ) := by
  have h := (leviSubalgebra_equiv_prod_derived t ht k).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

end LeviSplitting

end Papers.arxiv_2012_03933
