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

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovLieAlgebra
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2012_03933.BinaryDecompGraphs
public import Papers.arxiv_2012_03933.StronglyRegularModels
public import Papers.arxiv_2012_03933.ThreeGradingClassification
public import Papers.arxiv_2012_03933.ThreeGradings
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import PaperLib.LinearAlgebra.RootSystem.Subsystem
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Papers.arxiv_2012_03933.E7LocalSubgraphChain
import Papers.arxiv_2012_03933.HighestRootMarks
import Papers.arxiv_2012_03933.LieThreeGradings
import Papers.arxiv_2012_03933.LineSystemClassification
import Papers.arxiv_2012_03933.RootLineSystems
import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import TauCeti.LinearAlgebra.RootSystem.Isomorphism
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Classification and Vertex Transitivity of Binary Decomposition Graphs

Classifies the non-orthogonality graph `nonOrthGraph (rootLineImage t ht hv Φpos)` of every
nontrivial `3`-grading of a valid simply-laced `DynkinType` (`A`, `D`, `E₆`, `E₇`, with `E₈`
impossible), matching Sections 3–4 of Benjamin Nasmith's *An Exceptional Combinatorial
Sequence and Standard Model Particles* (`arXiv:2012.03933`):

* Type `Aₙ`, cominuscule node `k` (`p = k + 1, q = n - k`): `rookGraph p q`;
* Type `Dₙ` (`4 ≤ n`), node `0` (even quadratic): `cocktailPartyGraph (n - 1)`;
* Type `Dₙ` (`4 ≤ n`), nodes `n - 2, n - 1` (alternating): `triangularGraph n`;
* Type `E₆`, nodes `0, 5` (bi-Cayley): `clebschComplGraph`;
* Type `E₇`, node `6` (Albert): `schlafliGraphᶜ`;
* Hence **every** binary decomposition graph of an indecomposable star-closed line system (via
  `rootSubGraph`, `nonOrthGraph`, or `LineSystemIso`) is vertex-transitive.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization Matrix TauCeti
open SimpleGraph TauCeti.DynkinType

section CoordinateTransfer

/-- In a simply-laced Dynkin type, `rootCoord t hv γ i` equals the `i`-th simple-coroot
coordinate of `γ` in `t.simplyConnectedRootDatum hv`. -/
theorem rootCoord_eq_coroot_of_isSimplyLaced (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) (γ : Fin t.numRoots) (i : Fin t.rank) :
    TauCeti.PopovProof.rootCoord t hv γ i =
      (t.simplyConnectedRootDatum hv).coroot γ i := by
  refine TauCeti.PopovProof.rootCoord_eq_of_root_eq_sum t hv ?_ i
  have hroot := t.root_eq_sum_coroot_smul_root_simpleIndex hv ht γ
  ext j
  have hq := congrArg (Int.cast (R := ℚ)) (congrFun hroot j)
  rw [Finset.sum_apply] at hq
  simp_rw [Pi.smul_apply, smul_eq_mul] at hq
  push_cast at hq
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.DynkinType.root_rationalRootSystem]
  exact hq

/-- Equivalence between `3`-gradings of `t.simplyConnectedRootDatum hv` and of
`t.rationalRootSystem hv`. -/
theorem isThreeGrading_simplyConnected_iff_rational (t : TauCeti.DynkinType) (hv : t.Valid)
    (Φneg Φzero Φpos : Set (Fin t.numRoots)) :
    IsThreeGrading (t.simplyConnectedRootDatum hv) Φneg Φzero Φpos ↔
      IsThreeGrading (t.rationalRootSystem hv) Φneg Φzero Φpos := by
  have hadd : ∀ i j k : Fin t.numRoots,
      (t.rationalRootSystem hv).root k =
        (t.rationalRootSystem hv).root i + (t.rationalRootSystem hv).root j ↔
      (t.simplyConnectedRootDatum hv).root k =
        (t.simplyConnectedRootDatum hv).root i + (t.simplyConnectedRootDatum hv).root j :=
    fun i j k ↦ by
      simpa only [Int.cast_one, one_smul] using
        t.root_rationalRootSystem_eq_add_zsmul_iff hv j i k 1
  have hsub : ∀ i j k : Fin t.numRoots,
      (t.rationalRootSystem hv).root k =
        (t.rationalRootSystem hv).root i - (t.rationalRootSystem hv).root j ↔
      (t.simplyConnectedRootDatum hv).root k =
        (t.simplyConnectedRootDatum hv).root i - (t.simplyConnectedRootDatum hv).root j :=
    fun i j k ↦ by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq,
        eq_comm (a := (t.rationalRootSystem hv).root k + (t.rationalRootSystem hv).root j),
        eq_comm (a := (t.simplyConnectedRootDatum hv).root k +
          (t.simplyConnectedRootDatum hv).root j),
        add_comm ((t.rationalRootSystem hv).root k),
        add_comm ((t.simplyConnectedRootDatum hv).root k)]
      exact hadd j k i
  refine ⟨fun h ↦ ⟨h.union_eq, h.disjoint_neg_zero, h.disjoint_neg_pos, h.disjoint_zero_pos,
      fun i ↦ by simpa only [reflectionPerm_rationalRootSystem] using h.symm i,
      fun a ha b hb i hi j hj k hk ↦ h.sum_closed a ha b hb i hi j hj k ((hadd i j k).mp hk),
      fun k ↦ (h.zero_iff k).trans <| exists_congr fun i ↦ and_congr Iff.rfl <|
        exists_congr fun j ↦ and_congr Iff.rfl (hsub i j k).symm⟩,
    fun h ↦ ⟨h.union_eq, h.disjoint_neg_zero, h.disjoint_neg_pos, h.disjoint_zero_pos,
      fun i ↦ by simpa only [← reflectionPerm_rationalRootSystem] using h.symm i,
      fun a ha b hb i hi j hj k hk ↦ h.sum_closed a ha b hb i hi j hj k ((hadd i j k).mpr hk),
      fun k ↦ (h.zero_iff k).trans <| exists_congr fun i ↦ and_congr Iff.rfl <|
        exists_congr fun j ↦ and_congr Iff.rfl (hsub i j k)⟩⟩

/-- Every nontrivial `3`-grading of a valid simply-laced Dynkin type `t` has `rootSubGraph`
isomorphic to `rootSubGraph t ht hv {γ | rootCoord t hv γ k = 1}` for a cominuscule node `k`. -/
theorem exists_cominusculeNode_rootSubGraph_iso (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {Φneg Φzero Φpos : Set (Fin t.numRoots)}
    (h3 : IsThreeGrading (t.simplyConnectedRootDatum hv) Φneg Φzero Φpos)
    (hne : Φpos.Nonempty) :
    ∃ k : Fin t.rank, IsCominusculeNode t k ∧
      Nonempty (rootSubGraph t ht hv Φpos ≃g
        rootSubGraph t ht hv {γ | TauCeti.PopovProof.rootCoord t hv γ k = 1}) := by
  classical
  let PR := t.rationalRootSystem hv
  let bR := t.rationalBase hv
  have : Nonempty (Fin t.numRoots) := ⟨hne.some⟩
  have h3Q := (isThreeGrading_simplyConnected_iff_rational t hv Φneg Φzero Φpos).mp h3
  obtain ⟨q, b, i₀, hq_min, hq_eq, _, _, hq_fc⟩ :=
    exists_minusculeCoweight_of_isThreeGrading h3Q hne
  have hct_bR : TauCeti.HasCartanType PR bR t :=
    TauCeti.DynkinType.hasCartanType_rationalRootSystem t hv
  have hct_b : TauCeti.HasCartanType PR b t := by
    rw [TauCeti.hasCartanType_iff_eq_classifiedDynkinType b hv,
      b.classifiedDynkinType_eq_classifiedDynkinType bR]
    exact (TauCeti.hasCartanType_iff_eq_classifiedDynkinType bR hv).mp hct_bR
  obtain ⟨e, he⟩ := hct_b.exists_supportEquiv_cartanMatrix_eq hct_bR
  let E : PR.Equiv PR := b.equivOfCartanMatrixEq bR e he
  let k : Fin t.rank := (t.simpleSupportEquiv hv).symm (e i₀)
  have heq_coeff : ∀ γ : Fin t.numRoots, ∀ j : b.support,
      bR.rootCoefficients (E.indexEquiv γ) (e j) = b.rootCoefficients γ j := fun γ j ↦ by
    have hsum : ∑ s : bR.support, (b.rootCoefficients γ (e.symm s) : ℤ) • PR.root s.1 =
        PR.root (E.indexEquiv γ) := by
      have hw : PR.root (E.indexEquiv γ) = E.weightEquiv (PR.root γ) :=
        (RootPairing.Hom.root_weightMap_apply PR PR γ E.toHom).symm
      rw [hw, ← b.sum_rootCoefficients_smul_root γ, map_sum]
      refine (Fintype.sum_equiv e _ _ fun x ↦ ?_).symm
      rw [map_zsmul, Equiv.symm_apply_apply]
      congr 1
      exact (RootPairing.Hom.root_weightMap_apply PR PR x.1 E.toHom).trans
        (congrArg PR.root (TauCeti.equivOfCartanMatrixEq_indexEquiv_apply b bR e he x))
    simpa only [Equiv.symm_apply_apply] using congrFun (bR.rootCoefficients_eq_iff.mpr hsum) (e j)
  have heR : ∀ i j : bR.support,
      bR.cartanMatrix i j = t.cartanMatrix ((t.simpleSupportEquiv hv).symm i)
        ((t.simpleSupportEquiv hv).symm j) := fun i j ↦ by
    rw [← t.cartanMatrix_rationalBase hv ((t.simpleSupportEquiv hv).symm i)
      ((t.simpleSupportEquiv hv).symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hminR : IsMinusculeCoweight PR (fundamentalCoweight bR (e i₀)) :=
    (isMinusculeCoweight_iff PR _).mpr fun γ ↦ by
      rw [toLinearMap_root_fundamentalCoweight,
        show γ = E.indexEquiv (E.indexEquiv.symm γ) from (E.indexEquiv.apply_symm_apply γ).symm,
        heq_coeff (E.indexEquiv.symm γ) i₀]
      have hm := (isMinusculeCoweight_iff PR q).mp hq_min (E.indexEquiv.symm γ)
      simpa only [hq_fc, toLinearMap_root_fundamentalCoweight] using hm
  have hmarkR : bR.affineMarks (some (e i₀)) = 1 :=
    (isMinusculeCoweight_fundamentalCoweight_iff bR (e i₀)).mp hminR
  have hcom : IsCominusculeNode t k := by
    have hm := affineMarks_eq_dynkinHighestRootMark hv (t.simpleSupportEquiv hv).symm heR k
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply, k] at hm
    exact (isCominusculeNode_iff t k).mpr (hm.symm.trans hmarkR)
  have hmem_pos : ∀ γ : Fin t.numRoots,
      γ ∈ Φpos ↔ TauCeti.PopovProof.rootCoord t hv (E.indexEquiv γ) k = 1 := fun γ ↦ by
    have h1 : γ ∈ Φpos ↔ PR.toLinearMap (PR.root γ) q = 1 := by
      have hp := congrArg (fun x ↦ γ ∈ x.2.2) hq_eq
      dsimp only at hp
      rw [threeGradingOfCoweight_snd_snd, Set.mem_ofPred_eq] at hp
      exact Eq.to_iff hp |>.symm
    rw [h1, hq_fc, toLinearMap_root_fundamentalCoweight,
      rootCoord_eq_rootCoefficients t hv (E.indexEquiv γ) k]
    simp only [k, Equiv.apply_symm_apply, Int.cast_eq_one]
    rw [heq_coeff γ i₀]
  refine ⟨k, hcom, ⟨{ toEquiv := ?_, map_rel_iff' := ?_ }⟩⟩
  · exact
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨E.indexEquiv γ, (hmem_pos γ).mp hγ⟩
        invFun := fun ⟨δ, hδ⟩ ↦ ⟨E.indexEquiv.symm δ,
          (hmem_pos (E.indexEquiv.symm δ)).mpr (by simpa using hδ)⟩
        left_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (E.indexEquiv.symm_apply_apply γ)
        right_inv := fun ⟨δ, _⟩ ↦ Subtype.ext (E.indexEquiv.apply_symm_apply δ) }
  · intro ⟨a, _⟩ ⟨b', _⟩
    simp only [Equiv.coe_fn_mk, rootSubGraph_adj, ne_eq, Subtype.ext_iff,
      E.indexEquiv.injective.eq_iff]
    refine and_congr Iff.rfl (not_congr ?_)
    have hp := E.toHom.pairing (i := a) (j := b')
    simp only [PR, TauCeti.DynkinType.pairing_rationalRootSystem, Int.cast_inj] at hp
    rw [hp]

end CoordinateTransfer

section TypeAAndTypeD

private lemma typeA_pairing_of_pos {n : ℕ} (hv : (TauCeti.DynkinType.A n).Valid)
    (k : Fin (TauCeti.DynkinType.A n).rank)
    (a₁ a₂ : Fin (k.1 + 1)) (b₁ b₂ : Fin (n - k.1)) :
    let _hn : 1 ≤ n := valid_A.mp hv
    let hk : k.1 < n := by simpa [rank_A] using k.isLt
    let mkIdx : Fin (k.1 + 1) → Fin (n - k.1) → Fin ((TauCeti.DynkinType.A n).numRoots) :=
      fun a b ↦ Fin.cast (numRoots_A n).symm (typeAIndexEquiv n
        ⟨(⟨a.1, by omega⟩, ⟨k.1 + 1 + b.1, by omega⟩), by simp [Fin.ext_iff]; omega⟩)
    ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing
        (mkIdx a₁ b₁) (mkIdx a₂ b₂) =
      (if a₁ = a₂ then 1 else 0) + (if b₁ = b₂ then 1 else 0) := by
  have hn : 1 ≤ n := valid_A.mp hv
  have hk : k.1 < n := by simpa [rank_A] using k.isLt
  dsimp only
  simp only [simplyConnectedRootDatum_A]
  change (typeASimplyConnectedRootDatum n).pairing
      (typeAIndexEquiv n ⟨(⟨a₁.1, by omega⟩, ⟨k.1 + 1 + b₁.1, by omega⟩),
        by simp [Fin.ext_iff]; omega⟩)
      (typeAIndexEquiv n ⟨(⟨a₂.1, by omega⟩, ⟨k.1 + 1 + b₂.1, by omega⟩),
        by simp [Fin.ext_iff]; omega⟩) = _
  rw [pairing_typeAIndexEquiv]
  simp only [Fin.ext_iff]
  have ha1 := a₁.isLt; have ha2 := a₂.isLt
  have h12 : ¬ a₁.1 = k.1 + 1 + b₂.1 := by omega
  have h21 : ¬ k.1 + 1 + b₁.1 = a₂.1 := by omega
  have hbe : k.1 + 1 + b₁.1 = k.1 + 1 + b₂.1 ↔ b₁.1 = b₂.1 := by omega
  simp only [h12, h21, ↓reduceIte, hbe]
  ring

/-- For type `Aₙ` (`1 ≤ n`) and cominuscule node `k : Fin n`, `rootSubGraph (.A n) ...
{γ | rootCoord (.A n) hv γ k = 1}` is isomorphic to `rookGraph (k.1 + 1) (n - k.1)`. -/
theorem rootSubGraph_A_iso_rookGraph (n : ℕ) (hv : (TauCeti.DynkinType.A n).Valid)
    (k : Fin (TauCeti.DynkinType.A n).rank) :
    Nonempty (rootSubGraph (.A n) (isSimplyLaced_A n) hv
      {γ | TauCeti.PopovProof.rootCoord (.A n) hv γ k = 1} ≃g
      rookGraph (k.1 + 1) (n - k.1)) := by
  have hn : 1 ≤ n := valid_A.mp hv
  have hk : k.1 < n := by simpa [rank_A] using k.isLt
  let k' : Fin n := ⟨k.1, hk⟩
  let eIdx : Fin (TauCeti.DynkinType.A n).numRoots ≃ TypeAIndex n :=
    (Fin.castOrderIso (numRoots_A n)).toEquiv.trans (typeAIndexEquiv n).symm
  have hcoord : ∀ γ : Fin (TauCeti.DynkinType.A n).numRoots,
      TauCeti.PopovProof.rootCoord (.A n) hv γ k = 1 ↔
        (eIdx γ).1.1.1 ≤ k.1 ∧ k.1 < (eIdx γ).1.2.1 := fun γ ↦ by
    rw [rootCoord_eq_coroot_of_isSimplyLaced (.A n) (isSimplyLaced_A n) hv γ k]
    simp only [simplyConnectedRootDatum_A]
    let p := eIdx γ
    have hγeq : (Fin.cast (numRoots_A n) γ) = typeAIndexEquiv n p :=
      ((typeAIndexEquiv n).apply_symm_apply _).symm
    change (typeASimplyConnectedRootDatum n).coroot (Fin.cast (numRoots_A n) γ) k' = 1 ↔ _
    rw [hγeq, coroot_typeAIndexEquiv]
    change (if p.1.1 ≤ k'.castSucc then (1 : ℤ) else 0) -
        (if p.1.2 ≤ k'.castSucc then 1 else 0) = 1 ↔ p.1.1.1 ≤ k.1 ∧ k.1 < p.1.2.1
    simp only [Fin.le_def, Fin.val_castSucc, k']
    split_ifs <;> omega
  let toFun : {γ | TauCeti.PopovProof.rootCoord (.A n) hv γ k = 1} →
      Fin (k.1 + 1) × Fin (n - k.1) := fun ⟨γ, hγ⟩ ↦
    have hc := (hcoord γ).mp hγ
    (⟨(eIdx γ).1.1.1, by omega⟩, ⟨(eIdx γ).1.2.1 - (k.1 + 1), by
      have hlt := (eIdx γ).1.2.isLt; omega⟩)
  let mkRoot (a : Fin (k.1 + 1)) (b : Fin (n - k.1)) : Fin (TauCeti.DynkinType.A n).numRoots :=
    eIdx.symm ⟨(⟨a.1, by omega⟩, ⟨k.1 + 1 + b.1, by omega⟩), by simp [Fin.ext_iff]; omega⟩
  have hmk_mem (a : Fin (k.1 + 1)) (b : Fin (n - k.1)) :
      TauCeti.PopovProof.rootCoord (.A n) hv (mkRoot a b) k = 1 := by
    rw [hcoord]
    simp only [mkRoot, Equiv.apply_symm_apply]
    have ha := a.isLt; omega
  let invFun : Fin (k.1 + 1) × Fin (n - k.1) →
      {γ | TauCeti.PopovProof.rootCoord (.A n) hv γ k = 1} :=
    fun ⟨a, b⟩ ↦ ⟨mkRoot a b, hmk_mem a b⟩
  refine ⟨{ toEquiv := ⟨toFun, invFun, ?_, ?_⟩, map_rel_iff' := ?_ }⟩
  · intro ⟨γ, hγ⟩
    apply Subtype.ext; apply eIdx.injective
    simp only [toFun, invFun, mkRoot, Equiv.apply_symm_apply]
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · rfl
    · have hc := (hcoord γ).mp hγ; dsimp; omega
  · rintro ⟨a, b⟩
    simp only [toFun, invFun, mkRoot, Equiv.apply_symm_apply]
    apply Prod.ext
    · apply Fin.ext; rfl
    · apply Fin.ext; dsimp; omega
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have ha1 := (hcoord a₁).mp b₁
    have ha2 := (hcoord a₂).mp b₂
    have heq1 : a₁ = mkRoot (toFun ⟨a₁, b₁⟩).1 (toFun ⟨a₁, b₁⟩).2 := by
      apply eIdx.injective; simp only [mkRoot, toFun, Equiv.apply_symm_apply]
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> [rfl; (dsimp; omega)]
    have heq2 : a₂ = mkRoot (toFun ⟨a₂, b₂⟩).1 (toFun ⟨a₂, b₂⟩).2 := by
      apply eIdx.injective; simp only [mkRoot, toFun, Equiv.apply_symm_apply]
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> [rfl; (dsimp; omega)]
    simp only [Equiv.coe_fn_mk, rookGraph_adj, rootSubGraph_adj, ne_eq, Subtype.ext_iff]
    have hp : ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing a₁ a₂ =
        (if (toFun ⟨a₁, b₁⟩).1 = (toFun ⟨a₂, b₂⟩).1 then 1 else 0) +
          (if (toFun ⟨a₁, b₁⟩).2 = (toFun ⟨a₂, b₂⟩).2 then 1 else 0) := by
      conv_lhs => rw [heq1, heq2]
      exact typeA_pairing_of_pos hv k (toFun ⟨a₁, b₁⟩).1 (toFun ⟨a₂, b₂⟩).1
        (toFun ⟨a₁, b₁⟩).2 (toFun ⟨a₂, b₂⟩).2
    have hneq : (⟨a₁, b₁⟩ : {γ | TauCeti.PopovProof.rootCoord (.A n) hv γ k = 1}).1 = a₂ ↔
        toFun ⟨a₁, b₁⟩ = toFun ⟨a₂, b₂⟩ := by
      refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
      have haa := congrArg Prod.fst h; have hbb := congrArg Prod.snd h
      have h1 : (eIdx a₁).1.1 = (eIdx a₂).1.1 :=
        Fin.ext (by simpa [toFun, Fin.ext_iff] using haa)
      have h2 : (eIdx a₁).1.2 = (eIdx a₂).1.2 := Fin.ext (by
        have hb' : (eIdx a₁).1.2.1 - (k.1 + 1) = (eIdx a₂).1.2.1 - (k.1 + 1) := by
          simpa [toFun, Fin.ext_iff] using hbb
        omega)
      exact eIdx.injective (Subtype.ext (Prod.ext h1 h2))
    rw [hp, hneq, Prod.ext_iff]
    by_cases h1 : (toFun ⟨a₁, b₁⟩).1 = (toFun ⟨a₂, b₂⟩).1 <;>
      by_cases h2 : (toFun ⟨a₁, b₁⟩).2 = (toFun ⟨a₂, b₂⟩).2 <;>
      simp only [h1, h2, ↓reduceIte] <;> norm_num

private lemma typeD_pairing_eq_dotProduct {n : ℕ} (hn : 4 ≤ n)
    (α β : Fin (2 * n * (n - 1))) :
    (typeDSimplyConnectedRootDatum n hn).pairing α β =
      (typeDRootEquiv n hn α).1 ⬝ᵥ (typeDRootEquiv n hn β).1 := by
  have hv : (TauCeti.DynkinType.D n).Valid := valid_D.mpr hn
  have h1 : (typeDSimplyConnectedRootDatum n hn).pairing α β =
      (((typeDSimplyConnectedRootDatum n hn).coroot α) ᵥ* CartanMatrix.D n) ⬝ᵥ
        (typeDSimplyConnectedRootDatum n hn).coroot β := by
    have h := (TauCeti.DynkinType.D n).pairing_eq_coroot_vecMul_dotProduct hv
      (isSimplyLaced_D n) (Fin.cast (numRoots_D n).symm α) (Fin.cast (numRoots_D n).symm β)
    simp only [simplyConnectedRootDatum_D, cartanMatrix_D] at h
    exact h
  rw [h1, coroot_typeDSimplyConnectedRootDatum hn, coroot_typeDSimplyConnectedRootDatum hn]
  have hα := sum_smul_typeDSimpleRootCoordinates hn (even_sum_typeDRoot (typeDRootEquiv n hn α))
  have hβ := sum_smul_typeDSimpleRootCoordinates hn (even_sum_typeDRoot (typeDRootEquiv n hn β))
  conv_rhs => rw [← hα, ← hβ]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    typeDSimpleRoot_dotProduct_typeDSimpleRoot hn]
  simp only [dotProduct, Matrix.vecMul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma cast_typeDSimpleRootCoordinates_apply {n : ℕ} (hn : 4 ≤ n) (x : TypeDRoot n)
    (k : Fin n) :
    (typeDSimpleRootCoordinates n hn x.1 k : ℚ) =
      if (k : ℕ) + 2 < n then ∑ j ∈ Finset.Iic k, (x.1 j : ℚ)
      else if (k : ℕ) + 1 < n then (1 / 2 : ℚ) * (∑ j, (x.1 j : ℚ)) - (x.1 ⟨n - 1, by omega⟩ : ℚ)
      else (1 / 2 : ℚ) * (∑ j, (x.1 j : ℚ)) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hsum := congrArg (fun v : Fin n → ℤ ↦ fun j ↦ (v j : ℚ))
    (sum_smul_typeDSimpleRootCoordinates hn (even_sum_typeDRoot x))
  have hsum' : (∑ i : Fin n, (typeDSimpleRootCoordinates n hn x.1 i : ℚ) •
      (typeDSimpleRootBasis ℚ n hn) i) = fun j ↦ (x.1 j : ℚ) := by
    ext j
    have hj := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at hj
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, typeDSimpleRootBasis_apply] using hj
  have hsum_apply (s : Finset (Fin n)) (f : Fin n → Fin n →₀ ℚ) (r : Fin n) :
      (∑ i ∈ s, f i) r = ∑ i ∈ s, f i r := by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  have hr := congrFun (congrArg (fun v ↦ ⇑((typeDSimpleRootBasis ℚ n hn).repr v)) hsum') k
  rw [map_sum, hsum_apply] at hr
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr
  rw [hr, typeDSimpleRootBasis_repr_apply]
  simp only [invOf_eq_inv, one_div]

private lemma typeDRoot_eq_pair {n : ℕ} (hn : 4 ≤ n) (x : TypeDRoot n)
    (hx0 : x.1 ⟨0, by omega⟩ = 1) :
    ∃ (j : Fin (n - 1)) (b : Bool),
      x.1 = Pi.single (⟨0, by omega⟩ : Fin n) 1 +
        Pi.single (⟨j.1 + 1, by omega⟩ : Fin n) (if b then 1 else -1) := by
  obtain ⟨i, k, hik, hshape⟩ := x.exists_eq_single_sub_or_add_or_neg_add
  let z0 : Fin n := ⟨0, by omega⟩
  change x.1 z0 = 1 at hx0
  rcases hshape with heq | heq | heq
  · rw [heq] at hx0
    simp only [Pi.sub_apply, Pi.single_apply] at hx0
    have hi0 : z0 = i := by by_contra hni; split_ifs at hx0 <;> simp_all
    subst hi0
    have hk0 : k.1 ≠ 0 := fun h ↦ hik.symm (Fin.ext (by dsimp [z0]; exact h))
    have hklt : k.1 - 1 < n - 1 := by have := k.isLt; omega
    refine ⟨⟨k.1 - 1, hklt⟩, false, ?_⟩
    rw [heq, sub_eq_add_neg]; congr 1
    have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    rw [hkeq]; ext r; simp [Pi.single_neg]
  · rw [heq] at hx0
    simp only [Pi.add_apply, Pi.single_apply] at hx0
    have hik0 : z0 = i ∨ z0 = k := by
      by_contra hno; push Not at hno; simp [hno.1, hno.2] at hx0
    rcases hik0 with rfl | rfl
    · have hk0 : k.1 ≠ 0 := fun h ↦ hik.symm (Fin.ext (by dsimp [z0]; exact h))
      have hklt : k.1 - 1 < n - 1 := by have := k.isLt; omega
      refine ⟨⟨k.1 - 1, hklt⟩, true, ?_⟩
      rw [heq]; congr 1
      have hkeq : (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hkeq]; simp
    · have hi0 : i.1 ≠ 0 := fun h ↦ hik (Fin.ext (by dsimp [z0]; exact h))
      have hilt : i.1 - 1 < n - 1 := by have := i.isLt; omega
      refine ⟨⟨i.1 - 1, hilt⟩, true, ?_⟩
      rw [heq, add_comm]; congr 1
      have hieq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [hieq]; simp
  · exfalso; rw [heq] at hx0
    simp only [Pi.neg_apply, Pi.add_apply, Pi.single_apply] at hx0
    split_ifs at hx0 <;> norm_num at hx0

/-- For type `Dₙ` (`4 ≤ n`) and node `0` (even quadratic `3`-grading), `rootSubGraph (.D n) ...
{γ | rootCoord (.D n) hv γ 0 = 1}` is isomorphic to `cocktailPartyGraph (n - 1)`. -/
theorem rootSubGraph_D_zero_iso_cocktailParty (n : ℕ) (hv : (TauCeti.DynkinType.D n).Valid) :
    Nonempty (rootSubGraph (.D n) (isSimplyLaced_D n) hv
      {γ | TauCeti.PopovProof.rootCoord (.D n) hv γ ⟨0, by simp; have := valid_D.mp hv; omega⟩ =
        1} ≃g cocktailPartyGraph (n - 1)) := by
  have hn : 4 ≤ n := valid_D.mp hv
  let k0 : Fin (TauCeti.DynkinType.D n).rank := ⟨0, by rw [rank_D]; omega⟩
  let z0 : Fin n := ⟨0, by omega⟩
  have hcoord : ∀ γ : Fin (TauCeti.DynkinType.D n).numRoots,
      TauCeti.PopovProof.rootCoord (.D n) hv γ k0 = 1 ↔
        (typeDRootEquiv n hn (Fin.cast (numRoots_D n) γ)).1 z0 = 1 := fun γ ↦ by
    rw [rootCoord_eq_coroot_of_isSimplyLaced (.D n) (isSimplyLaced_D n) hv γ k0]
    simp only [simplyConnectedRootDatum_D]
    change (typeDSimplyConnectedRootDatum n hn).coroot (Fin.cast (numRoots_D n) γ) z0 = 1 ↔ _
    rw [coroot_typeDSimplyConnectedRootDatum hn, ← Int.cast_inj (α := ℚ), Int.cast_one,
      cast_typeDSimpleRootCoordinates_apply]
    have hlt : (z0 : ℕ) + 2 < n := by simp [z0]; omega
    have hiic : Finset.Iic z0 = {z0} := by ext r; simp [Fin.le_def, Fin.ext_iff, z0]
    simp only [hlt, ↓reduceIte, hiic, Finset.sum_singleton, Int.cast_eq_one]
  let vecOf : Fin (n - 1) × Bool → Fin n → ℤ := fun ⟨j, b⟩ ↦
    Pi.single z0 1 + Pi.single (⟨j.1 + 1, by omega⟩ : Fin n) (if b then 1 else -1)
  have hdot_pair (c d : ℤ) (i j : Fin n) (hi : i ≠ z0) (hj : j ≠ z0) :
      (Pi.single z0 1 + Pi.single i c) ⬝ᵥ (Pi.single z0 1 + Pi.single j d) =
        1 + (if i = j then c * d else 0) := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_single, dotProduct_single,
      dotProduct_single, dotProduct_single]
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hj,
      Pi.single_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hvec_norm (p : Fin (n - 1) × Bool) : vecOf p ⬝ᵥ vecOf p = 2 := by
    have hne : (⟨p.1.1 + 1, by omega⟩ : Fin n) ≠ z0 := by simp [Fin.ext_iff, z0]
    dsimp only [vecOf]
    rw [hdot_pair _ _ _ _ hne hne]
    cases p.2 <;> simp
  let mkRoot (p : Fin (n - 1) × Bool) : Fin (TauCeti.DynkinType.D n).numRoots :=
    Fin.cast (numRoots_D n).symm ((typeDRootEquiv n hn).symm ⟨vecOf p, hvec_norm p⟩)
  have hmk_mem (p : Fin (n - 1) × Bool) :
      TauCeti.PopovProof.rootCoord (.D n) hv (mkRoot p) k0 = 1 := by
    rw [hcoord]
    simp [mkRoot, vecOf, Fin.ext_iff, z0]
  have hvec_dot (p q : Fin (n - 1) × Bool) :
      vecOf p ⬝ᵥ vecOf q =
        1 + (if p.1 = q.1 then (if p.2 = q.2 then 1 else -1) else 0) := by
    have h1 : (⟨q.1.1 + 1, by omega⟩ : Fin n) ≠ z0 := by simp [Fin.ext_iff, z0]
    have h2 : (⟨p.1.1 + 1, by omega⟩ : Fin n) ≠ z0 := by simp [Fin.ext_iff, z0]
    have hite : (if (⟨p.1.1 + 1, by omega⟩ : Fin n) = ⟨q.1.1 + 1, by omega⟩ then
        (if p.2 then (1 : ℤ) else -1) * (if q.2 then 1 else -1) else 0) =
        if p.1 = q.1 then (if p.2 then 1 else -1) * (if q.2 then 1 else -1) else 0 :=
      if_congr (by simp [Fin.ext_iff]) rfl rfl
    dsimp only [vecOf]
    rw [hdot_pair _ _ _ _ h2 h1, hite]
    by_cases heq : p.1 = q.1 <;> cases p.2 <;> cases q.2 <;> simp [heq]
  let invFun : Fin (n - 1) × Bool →
      {γ | TauCeti.PopovProof.rootCoord (.D n) hv γ k0 = 1} := fun p ↦ ⟨mkRoot p, hmk_mem p⟩
  have hbij : Function.Bijective invFun := by
    constructor
    · intro p q h
      have h' := congrArg (fun x ↦ (typeDRootEquiv n hn (Fin.cast (numRoots_D n) x.1)).1) h
      simp only [invFun, mkRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h'
      have hdot := congrArg (vecOf p ⬝ᵥ ·) h'
      rw [hvec_norm p, hvec_dot p q] at hdot
      by_cases hpq : p.1 = q.1 <;> cases hp : p.2 <;> cases hq : q.2 <;>
        simp only [hpq, hp, hq, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true] at hdot
      all_goals first | exact Prod.ext hpq (hp.trans hq.symm) | (exfalso; omega)
    · rintro ⟨γ, hγ⟩
      obtain ⟨j, b, heq⟩ := typeDRoot_eq_pair hn _ ((hcoord γ).mp hγ)
      refine ⟨(j, b), Subtype.ext (Fin.cast_injective (numRoots_D n) ?_)⟩
      apply (typeDRootEquiv n hn).injective
      simp only [invFun, mkRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]
      exact Subtype.ext heq.symm
  let e := Equiv.ofBijective invFun hbij
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := ?_ }⟩
  intro x y
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  rw [show e.symm (e p) = p from e.symm_apply_apply p,
    show e.symm (e q) = q from e.symm_apply_apply q]
  simp only [cocktailPartyGraph_adj, rootSubGraph_adj, ne_eq, Subtype.ext_iff,
    simplyConnectedRootDatum_D, e, Equiv.coe_ofBijective, invFun]
  change p.1 ≠ q.1 ↔
    (mkRoot p ≠ mkRoot q ∧
      (typeDSimplyConnectedRootDatum n hn).pairing (Fin.cast (numRoots_D n) (mkRoot p))
        (Fin.cast (numRoots_D n) (mkRoot q)) ≠ 0)
  rw [typeD_pairing_eq_dotProduct hn]
  simp only [mkRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply, hvec_dot]
  have hne : mkRoot p ≠ mkRoot q ↔ p ≠ q :=
    not_congr ⟨fun h ↦ hbij.1 (Subtype.ext h), fun h ↦ congrArg mkRoot h⟩
  rw [hne]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  by_cases hp1 : p1 = q1 <;> cases p2 <;> cases q2 <;> simp [hp1]

private lemma typeDRoot_sum_two_eq_pair {n : ℕ} (x : TypeDRoot n) (hs : ∑ i : Fin n, x.1 i = 2) :
    ∃ s : {s : Finset (Fin n) // s.card = 2},
      x.1 = fun r ↦ if r ∈ s.1 then 1 else 0 := by
  obtain ⟨i, j, hij, hshape⟩ := x.exists_eq_single_sub_or_add_or_neg_add
  rcases hshape with heq | heq | heq
  · exfalso; rw [heq] at hs; simp [Finset.sum_sub_distrib] at hs
  · refine ⟨⟨{i, j}, Finset.card_pair hij⟩, ?_⟩
    rw [heq]; ext r
    simp only [Pi.add_apply, Pi.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases hri : r = i <;> by_cases hrj : r = j <;> simp_all
  · exfalso; rw [heq] at hs; simp [Finset.sum_add_distrib] at hs

/-- For type `Dₙ` (`4 ≤ n`) and last fork node `n - 1` (alternating `3`-grading), `rootSubGraph
(.D n) ... {γ | rootCoord (.D n) hv γ (n - 1) = 1}` is isomorphic to `triangularGraph n`. -/
theorem rootSubGraph_D_last_iso_triangular (n : ℕ) (hv : (TauCeti.DynkinType.D n).Valid) :
    Nonempty (rootSubGraph (.D n) (isSimplyLaced_D n) hv
      {γ | TauCeti.PopovProof.rootCoord (.D n) hv γ
        ⟨n - 1, by simp; have := valid_D.mp hv; omega⟩ = 1} ≃g triangularGraph n) := by
  have hn : 4 ≤ n := valid_D.mp hv
  let kn : Fin (TauCeti.DynkinType.D n).rank := ⟨n - 1, by rw [rank_D]; omega⟩
  have hcoord : ∀ γ : Fin (TauCeti.DynkinType.D n).numRoots,
      TauCeti.PopovProof.rootCoord (.D n) hv γ kn = 1 ↔
        ∑ i : Fin n, (typeDRootEquiv n hn (Fin.cast (numRoots_D n) γ)).1 i = 2 := fun γ ↦ by
    rw [rootCoord_eq_coroot_of_isSimplyLaced (.D n) (isSimplyLaced_D n) hv γ kn]
    simp only [simplyConnectedRootDatum_D]
    let kn' : Fin n := ⟨n - 1, by omega⟩
    change (typeDSimplyConnectedRootDatum n hn).coroot (Fin.cast (numRoots_D n) γ) kn' = 1 ↔ _
    rw [coroot_typeDSimplyConnectedRootDatum hn, ← Int.cast_inj (α := ℚ), Int.cast_one,
      cast_typeDSimpleRootCoordinates_apply]
    have h1 : ¬ ((kn' : ℕ) + 2 < n) := by simp [kn']; omega
    have h2 : ¬ ((kn' : ℕ) + 1 < n) := by simp [kn']; omega
    simp only [h1, h2, ↓reduceIte]
    rw [← Int.cast_inj (α := ℚ), Int.cast_sum]
    simp only [Int.cast_ofNat]
    constructor <;> intro h <;> linarith
  let vecOf (s : {s : Finset (Fin n) // s.card = 2}) : Fin n → ℤ :=
    fun r ↦ if r ∈ s.1 then 1 else 0
  have hvec_norm (s : {s : Finset (Fin n) // s.card = 2}) : vecOf s ⬝ᵥ vecOf s = 2 := by
    have hsum : vecOf s ⬝ᵥ vecOf s = ∑ r : Fin n, if r ∈ s.1 then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp [vecOf]; split_ifs <;> norm_num
    rw [hsum, Finset.sum_boole]
    have hs : (Finset.univ.filter (· ∈ s.1)).card = s.1.card := by
      congr 1; ext; simp
    rw [hs, s.2]; norm_num
  have hvec_dot (s t : {s : Finset (Fin n) // s.card = 2}) :
      vecOf s ⬝ᵥ vecOf t = ((s.1 ∩ t.1).card : ℤ) := by
    have hsum : vecOf s ⬝ᵥ vecOf t =
        ∑ r : Fin n, if r ∈ s.1 ∩ t.1 then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp [vecOf]; simp only [Finset.mem_inter]; split_ifs <;> simp_all
    rw [hsum, Finset.sum_boole]
    have hs : (Finset.univ.filter (· ∈ s.1 ∩ t.1)).card = (s.1 ∩ t.1).card := by
      congr 1; ext; simp
    rw [hs]
  let mkRoot (s : {s : Finset (Fin n) // s.card = 2}) :
      Fin (TauCeti.DynkinType.D n).numRoots :=
    Fin.cast (numRoots_D n).symm ((typeDRootEquiv n hn).symm ⟨vecOf s, hvec_norm s⟩)
  have hmk_mem (s : {s : Finset (Fin n) // s.card = 2}) :
      TauCeti.PopovProof.rootCoord (.D n) hv (mkRoot s) kn = 1 := by
    rw [hcoord]
    simp only [mkRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply, vecOf]
    have hs : (Finset.univ.filter (· ∈ s.1)).card = s.1.card := by congr 1; ext; simp
    simpa [Finset.sum_boole, hs] using congrArg Nat.cast s.2
  let invFun : {s : Finset (Fin n) // s.card = 2} →
      {γ | TauCeti.PopovProof.rootCoord (.D n) hv γ kn = 1} := fun s ↦ ⟨mkRoot s, hmk_mem s⟩
  have hbij : Function.Bijective invFun := by
    constructor
    · intro s t h
      have h' := congrArg (fun x ↦ (typeDRootEquiv n hn (Fin.cast (numRoots_D n) x.1)).1) h
      simp only [invFun, mkRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply] at h'
      apply Subtype.ext; ext r
      have hr := congrFun h' r
      simp only [vecOf] at hr
      by_cases hrs : r ∈ s.1 <;> by_cases hrt : r ∈ t.1 <;> simp [hrs, hrt] at hr ⊢
    · rintro ⟨γ, hγ⟩
      obtain ⟨s, heq⟩ := typeDRoot_sum_two_eq_pair _ ((hcoord γ).mp hγ)
      refine ⟨s, Subtype.ext (Fin.cast_injective (numRoots_D n) ?_)⟩
      apply (typeDRootEquiv n hn).injective
      simp only [invFun, mkRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]
      exact Subtype.ext heq.symm
  let e := Equiv.ofBijective invFun hbij
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := ?_ }⟩
  intro x y
  obtain ⟨s, rfl⟩ := e.surjective x
  obtain ⟨t, rfl⟩ := e.surjective y
  rw [show e.symm (e s) = s from e.symm_apply_apply s,
    show e.symm (e t) = t from e.symm_apply_apply t]
  simp only [triangularGraph_adj, rootSubGraph_adj, ne_eq, Subtype.ext_iff,
    simplyConnectedRootDatum_D, e, Equiv.coe_ofBijective, invFun]
  change (s.1 ∩ t.1).card = 1 ↔
    (mkRoot s ≠ mkRoot t ∧
      (typeDSimplyConnectedRootDatum n hn).pairing (Fin.cast (numRoots_D n) (mkRoot s))
        (Fin.cast (numRoots_D n) (mkRoot t)) ≠ 0)
  rw [typeD_pairing_eq_dotProduct hn]
  simp only [mkRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply, hvec_dot]
  have hne : mkRoot s ≠ mkRoot t ↔ s ≠ t :=
    not_congr ⟨fun h ↦ hbij.1 (Subtype.ext h), fun h ↦ congrArg mkRoot h⟩
  rw [hne]
  have hc_le : (s.1 ∩ t.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2
  have hc_eq2 : (s.1 ∩ t.1).card = 2 ↔ s = t :=
    ⟨fun h ↦ Subtype.ext (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [h, s.2]) |>.symm.trans (Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (by rw [h, t.2]))),
      fun h ↦ by subst h; simp [s.2]⟩
  rw [Int.ofNat_ne_zero]
  by_cases hst : s = t
  · simp [hst, t.2]
  · have hlt2 : (s.1 ∩ t.1).card < 2 := lt_of_le_of_ne hc_le (mt hc_eq2.mp hst)
    simp only [hst, ne_eq, not_false_eq_true, true_and]
    omega

/-- For type `Dₙ` (`4 ≤ n`) and penultimate fork node `n - 2` (alternating `3`-grading),
`rootSubGraph (.D n) ... {γ | rootCoord (.D n) hv γ (n - 2) = 1}` is isomorphic to
`triangularGraph n`. -/
theorem rootSubGraph_D_penult_iso_triangular (n : ℕ) (hv : (TauCeti.DynkinType.D n).Valid) :
    Nonempty (rootSubGraph (.D n) (isSimplyLaced_D n) hv
      {γ | TauCeti.PopovProof.rootCoord (.D n) hv γ
        ⟨n - 2, by simp; have := valid_D.mp hv; omega⟩ = 1} ≃g triangularGraph n) := by
  have hn : 4 ≤ n := valid_D.mp hv
  let k2 : Fin (TauCeti.DynkinType.D n).rank := ⟨n - 2, by rw [rank_D]; omega⟩
  let k1 : Fin (TauCeti.DynkinType.D n).rank := ⟨n - 1, by rw [rank_D]; omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let flip : (Fin n → ℤ) → (Fin n → ℤ) := fun v j ↦ if j = last then -v j else v j
  have hflip_invol (v : Fin n → ℤ) : flip (flip v) = v := by
    ext j; dsimp [flip]; split_ifs <;> simp
  have hflip_dot (v w : Fin n → ℤ) : flip v ⬝ᵥ flip w = v ⬝ᵥ w := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [flip]; split_ifs <;> simp
  have hflip_norm (x : TypeDRoot n) : flip x.1 ⬝ᵥ flip x.1 = 2 := by
    rw [hflip_dot]; exact x.2
  have hflip_sum_rat (x : TypeDRoot n) :
      (∑ j : Fin n, (flip x.1 j : ℚ)) =
        (∑ j : Fin n, (x.1 j : ℚ)) - 2 * (x.1 last : ℚ) := by
    have hi : ∀ j : Fin n,
        (flip x.1 j : ℚ) = (x.1 j : ℚ) - (if j = last then 2 * (x.1 last : ℚ) else 0) :=
      fun j ↦ by dsimp [flip]; split_ifs with h <;> [rw [h]; skip] <;> push_cast <;> ring
    simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let flipRoot (γ : Fin (TauCeti.DynkinType.D n).numRoots) :
      Fin (TauCeti.DynkinType.D n).numRoots :=
    Fin.cast (numRoots_D n).symm ((typeDRootEquiv n hn).symm
      ⟨flip (typeDRootEquiv n hn (Fin.cast (numRoots_D n) γ)).1, hflip_norm _⟩)
  have hflipRoot_invol (γ : Fin (TauCeti.DynkinType.D n).numRoots) :
      flipRoot (flipRoot γ) = γ := by
    apply Fin.cast_injective (numRoots_D n)
    apply (typeDRootEquiv n hn).injective
    simp only [flipRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply]
    exact Subtype.ext (hflip_invol _)
  have hcoord2 (γ : Fin (TauCeti.DynkinType.D n).numRoots) :
      TauCeti.PopovProof.rootCoord (.D n) hv γ k2 = 1 ↔
        TauCeti.PopovProof.rootCoord (.D n) hv (flipRoot γ) k1 = 1 := by
    rw [rootCoord_eq_coroot_of_isSimplyLaced (.D n) (isSimplyLaced_D n) hv γ k2,
      rootCoord_eq_coroot_of_isSimplyLaced (.D n) (isSimplyLaced_D n) hv (flipRoot γ) k1]
    simp only [simplyConnectedRootDatum_D]
    let k2' : Fin n := ⟨n - 2, by omega⟩
    let k1' : Fin n := ⟨n - 1, by omega⟩
    change (typeDSimplyConnectedRootDatum n hn).coroot (Fin.cast (numRoots_D n) γ) k2' = 1 ↔
      (typeDSimplyConnectedRootDatum n hn).coroot
        (Fin.cast (numRoots_D n) (flipRoot γ)) k1' = 1
    rw [coroot_typeDSimplyConnectedRootDatum hn, coroot_typeDSimplyConnectedRootDatum hn,
      ← Int.cast_inj (α := ℚ), Int.cast_one]
    conv_rhs => rw [← Int.cast_inj (α := ℚ), Int.cast_one]
    rw [cast_typeDSimpleRootCoordinates_apply, cast_typeDSimpleRootCoordinates_apply]
    have h2_1 : ¬ ((k2' : ℕ) + 2 < n) := by simp [k2']; omega
    have h2_2 : (k2' : ℕ) + 1 < n := by simp [k2']; omega
    have h1_1 : ¬ ((k1' : ℕ) + 2 < n) := by simp [k1']; omega
    have h1_2 : ¬ ((k1' : ℕ) + 1 < n) := by simp [k1']; omega
    simp only [h2_1, h2_2, h1_1, h1_2, ↓reduceIte, flipRoot, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.apply_symm_apply]
    change (1 / 2 : ℚ) * (∑ j, ((typeDRootEquiv n hn (Fin.cast (numRoots_D n) γ)).1 j : ℚ)) -
        ((typeDRootEquiv n hn (Fin.cast (numRoots_D n) γ)).1 last : ℚ) = 1 ↔
      (1 / 2 : ℚ) * (∑ j, (flip (typeDRootEquiv n hn (Fin.cast (numRoots_D n) γ)).1 j : ℚ)) = 1
    rw [hflip_sum_rat (typeDRootEquiv n hn (Fin.cast (numRoots_D n) γ))]
    constructor <;> intro h <;> linarith
  let eFlip : rootSubGraph (.D n) (isSimplyLaced_D n) hv
      {γ | TauCeti.PopovProof.rootCoord (.D n) hv γ k2 = 1} ≃g
      rootSubGraph (.D n) (isSimplyLaced_D n) hv
        {γ | TauCeti.PopovProof.rootCoord (.D n) hv γ k1 = 1} :=
    { toEquiv :=
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨flipRoot γ, (hcoord2 γ).mp hγ⟩
        invFun := fun ⟨δ, hδ⟩ ↦ ⟨flipRoot δ,
          (hcoord2 (flipRoot δ)).mpr (by rwa [hflipRoot_invol])⟩
        left_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (hflipRoot_invol γ)
        right_inv := fun ⟨δ, _⟩ ↦ Subtype.ext (hflipRoot_invol δ) }
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, rootSubGraph_adj, ne_eq, Subtype.ext_iff,
          simplyConnectedRootDatum_D]
        have hneq : flipRoot a.1 ≠ flipRoot b.1 ↔ a.1 ≠ b.1 :=
          not_congr ⟨fun h ↦ by simpa only [hflipRoot_invol] using congrArg flipRoot h,
            congrArg flipRoot⟩
        change (flipRoot a.1 ≠ flipRoot b.1 ∧
            (typeDSimplyConnectedRootDatum n hn).pairing (Fin.cast (numRoots_D n) (flipRoot a.1))
              (Fin.cast (numRoots_D n) (flipRoot b.1)) ≠ 0) ↔
          a.1 ≠ b.1 ∧
            (typeDSimplyConnectedRootDatum n hn).pairing (Fin.cast (numRoots_D n) a.1)
              (Fin.cast (numRoots_D n) b.1) ≠ 0
        rw [hneq, typeD_pairing_eq_dotProduct hn, typeD_pairing_eq_dotProduct hn]
        simp only [flipRoot, Fin.cast_cast, Fin.cast_eq_self, Equiv.apply_symm_apply, hflip_dot] }
  obtain ⟨eTri⟩ := rootSubGraph_D_last_iso_triangular n hv
  exact ⟨eFlip.trans eTri⟩

end TypeAAndTypeD

section TypeE

private def e6DiagAut (i : Fin 6) : Fin 6 := ![5, 1, 4, 3, 2, 0] i

private lemma e6DiagAut_invol (i : Fin 6) : e6DiagAut (e6DiagAut i) = i := by
  fin_cases i <;> decide

private lemma e6DiagAut_cartan (i j : Fin 6) :
    CartanMatrix.E 6 (e6DiagAut i) (e6DiagAut j) = CartanMatrix.E 6 i j := by
  rw [CartanMatrix.E_six_eq]; fin_cases i <;> fin_cases j <;> decide

private lemma e7_vecMul_cartan6 (v : Fin 7 → ℤ) :
    (v ᵥ* (TauCeti.DynkinType.E7).cartanMatrix) ⟨6, by decide⟩ =
      -v ⟨5, by decide⟩ + 2 * v ⟨6, by decide⟩ := by
  rw [TauCeti.DynkinType.cartanMatrix_E7]
  change (∑ i : Fin 7, v i * CartanMatrix.E 7 i ⟨6, by decide⟩) =
    -v ⟨5, by decide⟩ + 2 * v ⟨6, by decide⟩
  rw [CartanMatrix.E_seven_eq, Fin.sum_univ_seven]
  simp; ring

private lemma e7_exists_posIdx_of_coroot6_eq_one
    {μ : Fin TauCeti.DynkinType.E7.numRoots}
    (hμ6 : (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).coroot
      μ ⟨6, by decide⟩ = 1) :
    ∃ i : Fin 63, μ = e7PosIdx i := by
  rw [simplyConnectedRootDatum_E7] at hμ6
  change e7SimplyConnectedRootDatum.coroot (Fin.cast numRoots_E7 μ) ⟨6, by decide⟩ = 1 at hμ6
  rw [e7SimplyConnectedRootDatum_coroot] at hμ6
  by_cases hlt : (Fin.cast numRoots_E7 μ : ℕ) < 63
  · refine ⟨⟨(Fin.cast numRoots_E7 μ : ℕ), hlt⟩, Fin.cast_injective numRoots_E7 ?_⟩
    apply Fin.ext; rfl
  · exfalso
    let j : Fin 63 := ⟨(Fin.cast numRoots_E7 μ : ℕ) - 63, by
      have := (Fin.cast numRoots_E7 μ).isLt; omega⟩
    have hx : Fin.cast numRoots_E7 μ = Fin.natAdd 63 j := by
      apply Fin.ext; simp only [Fin.val_natAdd, j]; omega
    rw [hx, Fin.natAdd_eq_addNat, e7Coroot_addNat, Pi.neg_apply] at hμ6
    have hnn := e7Coroot_nonneg j ⟨6, by decide⟩
    omega

/-- For type `E₆` and cominuscule node `5` (or `0`), `rootSubGraph .E6 ...` is isomorphic to
`clebschComplGraph`. -/
theorem rootSubGraph_E6_five_iso_clebschCompl :
    Nonempty (rootSubGraph .E6 isSimplyLaced_E6 valid_E6
      {γ | TauCeti.PopovProof.rootCoord .E6 valid_E6 γ ⟨5, by decide⟩ = 1} ≃g
      clebschComplGraph) := by
  classical
  let P₆ := (TauCeti.DynkinType.E6).rationalRootSystem valid_E6
  let b₆ := (TauCeti.DynkinType.E6).rationalBase valid_E6
  let P₇ := (TauCeti.DynkinType.E7).rationalRootSystem valid_E7
  let b₇ := (TauCeti.DynkinType.E7).rationalBase valid_E7
  let eS₆ := (TauCeti.DynkinType.E6).simpleSupportEquiv valid_E6
  let eS₇ := (TauCeti.DynkinType.E7).simpleSupportEquiv valid_E7
  let i₆ : b₇.support := eS₇ ⟨6, by decide⟩
  let J₇ : Finset (Fin TauCeti.DynkinType.E7.numRoots) := b₇.support.erase i₆.1
  have hJ₇ : (J₇ : Set (Fin TauCeti.DynkinType.E7.numRoots)) ⊆ b₇.support :=
    Finset.erase_subset _ _
  have hΨ : P₇.IsReflectionClosed (P₇.leviSet J₇) :=
    (P₇.isAddClosed_leviSet J₇).isReflectionClosed (P₇.isSymmetricSet_leviSet J₇)
  have hCompl := P₇.isPerfectCompl_subrootSpan_subcorootSpan (P₇.leviSet J₇)
  let Psub := P₇.subsystem hΨ hCompl
  let b₁ := b₇.leviBase hJ₇ hCompl
  have hmemJ : ∀ m : Fin 6,
      (TauCeti.DynkinType.E7).simpleIndex valid_E7 ⟨m.1, by rw [rank_E7]; omega⟩ ∈ J₇ :=
    fun m ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have hv : ((TauCeti.DynkinType.E7).simpleIndex valid_E7
          ⟨m.1, by rw [rank_E7]; omega⟩ : ℕ) = (i₆.1 : ℕ) := congrArg Fin.val h
      have h6 : (i₆.1 : ℕ) = 6 := by
        dsimp only [i₆]
        rw [(TauCeti.DynkinType.E7).coe_simpleSupportEquiv valid_E7,
          TauCeti.DynkinType.simpleIndex_val]
      rw [TauCeti.DynkinType.simpleIndex_val, h6] at hv
      dsimp at hv; omega,
    (TauCeti.DynkinType.E7).simpleIndex_mem_support _⟩
  let toSub : Fin 6 → b₁.support := fun m ↦
    ⟨⟨(TauCeti.DynkinType.E7).simpleIndex valid_E7 ⟨m.1, by rw [rank_E7]; omega⟩,
        P₇.self_mem_leviSet (hmemJ m)⟩,
      (b₇.mem_support_leviBase_iff hJ₇ hCompl).mpr (hmemJ m)⟩
  let ofSub : b₁.support → Fin 6 := fun y ↦
    let hyJ : y.1.1 ∈ J₇ := (b₇.mem_support_leviBase_iff hJ₇ hCompl).mp y.2
    let s := eS₇.symm ⟨y.1.1, hJ₇ hyJ⟩
    have hs : s.1 < 7 := by rw [← rank_E7]; exact s.isLt
    have hne : s ≠ ⟨6, by rw [rank_E7]; omega⟩ := fun h ↦ (Finset.mem_erase.mp hyJ).1 (by
      have h2 := congrArg eS₇ h
      rw [Equiv.apply_symm_apply] at h2
      exact congrArg Subtype.val h2)
    have hne_val : s.1 ≠ 6 := fun h ↦ hne (Fin.ext h)
    ⟨s.1, by omega⟩
  let eSub : Fin 6 ≃ b₁.support :=
    { toFun := toSub
      invFun := ofSub
      left_inv := fun m ↦ Fin.ext <| by
        dsimp only [toSub, ofSub]
        have h1 : (⟨(TauCeti.DynkinType.E7).simpleIndex valid_E7
              ⟨m.1, by rw [rank_E7]; omega⟩, hJ₇ (hmemJ m)⟩ : b₇.support) =
            eS₇ ⟨m.1, by rw [rank_E7]; omega⟩ := Subtype.ext <| by
          rw [(TauCeti.DynkinType.E7).coe_simpleSupportEquiv valid_E7]
        simp only [h1, Equiv.symm_apply_apply]
      right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
        dsimp only [toSub, ofSub]
        let hyJ : y.1.1 ∈ J₇ := (b₇.mem_support_leviBase_iff hJ₇ hCompl).mp y.2
        have heq : (⟨(eS₇.symm ⟨y.1.1, hJ₇ hyJ⟩).1,
              (eS₇.symm ⟨y.1.1, hJ₇ hyJ⟩).isLt⟩ : Fin TauCeti.DynkinType.E7.rank) =
            eS₇.symm ⟨y.1.1, hJ₇ hyJ⟩ := Fin.ext rfl
        rw [heq, ← (TauCeti.DynkinType.E7).coe_simpleSupportEquiv valid_E7,
          Equiv.apply_symm_apply] }
  let e6 : b₆.support ≃ Fin 6 := eS₆.symm.trans (finCongr rank_E6)
  let eSup : b₆.support ≃ b₁.support := e6.trans eSub
  have heSup : ∀ i j : b₆.support, b₁.cartanMatrix (eSup i) (eSup j) = b₆.cartanMatrix i j :=
    fun i j ↦ by
      obtain ⟨a, rfl⟩ := e6.symm.surjective i
      obtain ⟨b, rfl⟩ := e6.symm.surjective j
      simp only [eSup, Equiv.trans_apply, Equiv.apply_symm_apply, e6]
      change b₁.cartanMatrix (toSub a) (toSub b) =
        b₆.cartanMatrix (eS₆ ((finCongr rank_E6).symm a)) (eS₆ ((finCongr rank_E6).symm b))
      dsimp only [b₆, eS₆]
      rw [b₇.leviBase_cartanMatrix_apply hJ₇ hCompl,
        TauCeti.DynkinType.cartanMatrix_rationalBase .E6 valid_E6]
      have ha : (⟨(toSub a).1.1, hJ₇ (hmemJ a)⟩ : b₇.support) =
          eS₇ ⟨a.1, by rw [rank_E7]; omega⟩ := Subtype.ext <| by
        dsimp only [toSub, eS₇]
        exact ((TauCeti.DynkinType.E7).coe_simpleSupportEquiv valid_E7 _).symm
      have hb : (⟨(toSub b).1.1, hJ₇ (hmemJ b)⟩ : b₇.support) =
          eS₇ ⟨b.1, by rw [rank_E7]; omega⟩ := Subtype.ext <| by
        dsimp only [toSub, eS₇]
        exact ((TauCeti.DynkinType.E7).coe_simpleSupportEquiv valid_E7 _).symm
      rw [ha, hb, TauCeti.DynkinType.cartanMatrix_rationalBase .E7 valid_E7,
        TauCeti.DynkinType.cartanMatrix_E7, TauCeti.DynkinType.cartanMatrix_E6]
      rw [CartanMatrix.E_seven_eq, CartanMatrix.E_six_eq]
      fin_cases a <;> fin_cases b <;> decide
  let E : P₆.Equiv Psub := b₆.equivOfCartanMatrixEq b₁ eSup heSup
  have hcoeff : ∀ (γ : Fin TauCeti.DynkinType.E6.numRoots) (j : b₆.support),
      b₁.rootCoefficients (E.indexEquiv γ) (eSup j) = b₆.rootCoefficients γ j := fun γ j ↦ by
    have hsum : ∑ s : b₁.support,
        (b₆.rootCoefficients γ (eSup.symm s) : ℤ) • Psub.root s.1 =
        Psub.root (E.indexEquiv γ) := by
      have hw : Psub.root (E.indexEquiv γ) = E.weightEquiv (P₆.root γ) :=
        (RootPairing.Hom.root_weightMap_apply P₆ Psub γ E.toHom).symm
      rw [hw, ← b₆.sum_rootCoefficients_smul_root γ, map_sum]
      refine (Fintype.sum_equiv eSup _ _ fun x ↦ ?_).symm
      rw [map_zsmul, Equiv.symm_apply_apply]
      congr 1
      exact (RootPairing.Hom.root_weightMap_apply P₆ Psub x.1 E.toHom).trans
        (congrArg Psub.root (TauCeti.equivOfCartanMatrixEq_indexEquiv_apply b₆ b₁ eSup heSup x))
    simpa only [Equiv.symm_apply_apply] using
      congrFun (b₁.rootCoefficients_eq_iff.mpr hsum) (eSup j)
  have hcoord6 : ∀ γ : Fin TauCeti.DynkinType.E6.numRoots,
      TauCeti.PopovProof.rootCoord .E7 valid_E7 (E.indexEquiv γ).1 ⟨6, by decide⟩ = 0 :=
    fun γ ↦ by
      have hmem0 : (E.indexEquiv γ).1 ∈
          (threeGradingOfCoweight P₇ (fundamentalCoweight b₇ i₆)).2.1 := by
        dsimp only [J₇]
        rw [threeGradingOfCoweight_fundamentalCoweight_zero_eq_leviSet b₇ i₆, ← Finset.coe_erase]
        exact (E.indexEquiv γ).2
      rw [threeGradingOfCoweight_snd_fst, Set.mem_ofPred_eq,
        toLinearMap_root_fundamentalCoweight, Int.cast_eq_zero,
        ← rootCoord_eq_rootCoefficients .E7 valid_E7] at hmem0
      exact hmem0
  have hcoord5 : ∀ γ : Fin TauCeti.DynkinType.E6.numRoots,
      TauCeti.PopovProof.rootCoord .E6 valid_E6 γ ⟨5, by decide⟩ =
        TauCeti.PopovProof.rootCoord .E7 valid_E7 (E.indexEquiv γ).1 ⟨5, by decide⟩ :=
    fun γ ↦ by
      rw [rootCoord_eq_rootCoefficients .E6 valid_E6 γ ⟨5, by decide⟩,
        rootCoord_eq_rootCoefficients .E7 valid_E7 (E.indexEquiv γ).1 ⟨5, by decide⟩]
      let d : b₇.support → ℤ := fun s ↦
        if h : (finCongr rank_E7 (eS₇.symm s)).1 < 6 then
          b₆.rootCoefficients γ (e6.symm ⟨(finCongr rank_E7 (eS₇.symm s)).1, h⟩)
        else 0
      have hsum7 : ∑ s : b₇.support, d s • P₇.root s.1 = P₇.root (E.indexEquiv γ).1 := by
        have hsub := congrArg (P₇.subrootSpan ℚ (P₇.leviSet J₇)).subtype
          (b₁.sum_rootCoefficients_smul_root (E.indexEquiv γ))
        rw [map_sum] at hsub
        simp only [Psub, map_zsmul, Submodule.coe_subtype, RootPairing.coe_subsystem_root] at hsub
        rw [← hsub]
        rw [← Fintype.sum_equiv eSub (fun m : Fin 6 ↦
            (b₁.rootCoefficients (E.indexEquiv γ) (eSub m) : ℤ) • P₇.root (eSub m).1.1) _
          (fun _ ↦ rfl)]
        have hsplit : ∑ s : b₇.support, d s • P₇.root s.1 =
            ∑ m : Fin 6, d (eS₇ ⟨m.1, by rw [rank_E7]; omega⟩) •
              P₇.root (eS₇ ⟨m.1, by rw [rank_E7]; omega⟩).1 := by
          rw [Fintype.sum_equiv (eS₇.symm.trans (finCongr rank_E7)) _ (fun k : Fin 7 ↦
              d (eS₇ ((finCongr rank_E7).symm k)) • P₇.root (eS₇ ((finCongr rank_E7).symm k)).1)
            (fun s ↦ by
              simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply])]
          rw [Fin.sum_univ_castSucc]
          have hd6 : d (eS₇ ((finCongr rank_E7).symm (Fin.last 6))) = 0 := by
            dsimp only [d]
            simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Fin.val_last,
              lt_self_iff_false, ↓reduceDIte]
          rw [hd6, zero_zsmul, add_zero]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have heq : (finCongr rank_E7).symm m.castSucc = ⟨m.1, by rw [rank_E7]; omega⟩ := by
            apply (finCongr rank_E7).injective
            simp only [Equiv.apply_symm_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast,
              Fin.val_castSucc]
          rw [heq]
        rw [hsplit]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have heq_root : P₇.root (eS₇ ⟨m.1, by rw [rank_E7]; omega⟩).1 = P₇.root (eSub m).1.1 := by
          congr 1; exact (TauCeti.DynkinType.E7).coe_simpleSupportEquiv valid_E7 _
        have heq_dm : d (eS₇ ⟨m.1, by rw [rank_E7]; omega⟩) =
            b₁.rootCoefficients (E.indexEquiv γ) (eSub m) := by
          have hm6 :
              (finCongr rank_E7 (eS₇.symm (eS₇ ⟨m.1, by rw [rank_E7]; omega⟩))).1 = m.1 := by
            simp only [Equiv.symm_apply_apply, finCongr_apply, Fin.val_cast]
          dsimp only [d]; simp only [hm6 ▸ m.isLt, ↓reduceDIte]
          have hidx : (⟨(finCongr rank_E7 (eS₇.symm (eS₇ ⟨m.1, by rw [rank_E7]; omega⟩))).1,
              hm6 ▸ m.isLt⟩ : Fin 6) = m := Fin.ext hm6
          rw [hidx, ← hcoeff γ (e6.symm m)]
          simp only [eSup, Equiv.trans_apply, Equiv.apply_symm_apply]
        rw [heq_root, heq_dm]
      have hcoeff7 := congrFun (b₇.rootCoefficients_eq_iff.mpr hsum7) (eS₇ ⟨5, by decide⟩)
      dsimp only [b₇, eS₇] at hcoeff7
      rw [hcoeff7]
      dsimp only [d]
      have h5lt : (finCongr rank_E7
          ((TauCeti.DynkinType.E7.simpleSupportEquiv valid_E7).symm
            (TauCeti.DynkinType.E7.simpleSupportEquiv valid_E7 ⟨5, by decide⟩))).1 < 6 := by
        simp only [Equiv.symm_apply_apply]; decide
      split_ifs with hlt
      · congr 1
        apply eS₆.symm.injective
        apply (finCongr rank_E6).injective
        dsimp only [e6, eS₆, eS₇]
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [finCongr_apply, Fin.val_cast]
      · exact absurd h5lt hlt
  let S₇₀ : Set (Fin TauCeti.DynkinType.E7.numRoots) :=
    {δ | TauCeti.PopovProof.rootCoord .E7 valid_E7 δ ⟨6, by decide⟩ = 0 ∧
      TauCeti.PopovProof.rootCoord .E7 valid_E7 δ ⟨5, by decide⟩ = 1}
  let memOf : ∀ {δ : Fin TauCeti.DynkinType.E7.numRoots},
      TauCeti.PopovProof.rootCoord .E7 valid_E7 δ ⟨6, by decide⟩ = 0 →
      δ ∈ P₇.leviSet J₇ := fun hδ6 ↦ by
    dsimp only [J₇]
    rw [Finset.coe_erase,
      ← threeGradingOfCoweight_fundamentalCoweight_zero_eq_leviSet b₇ i₆,
      threeGradingOfCoweight_snd_fst, Set.mem_ofPred_eq,
      toLinearMap_root_fundamentalCoweight, Int.cast_eq_zero,
      ← rootCoord_eq_rootCoefficients .E7 valid_E7]
    exact hδ6
  let e₆₇ : rootSubGraph .E6 isSimplyLaced_E6 valid_E6
      {γ | TauCeti.PopovProof.rootCoord .E6 valid_E6 γ ⟨5, by decide⟩ = 1} ≃g
      rootSubGraph .E7 isSimplyLaced_E7 valid_E7 S₇₀ :=
    { toEquiv :=
      { toFun := fun ⟨γ, hγ⟩ ↦ ⟨(E.indexEquiv γ).1, hcoord6 γ, (hcoord5 γ).symm.trans hγ⟩
        invFun := fun ⟨δ, hδ6, hδ5⟩ ↦
          ⟨E.indexEquiv.symm ⟨δ, memOf hδ6⟩, by
            rw [Set.mem_ofPred_eq, hcoord5, Equiv.apply_symm_apply]; exact hδ5⟩
        left_inv := fun ⟨γ, _⟩ ↦ Subtype.ext <| by
          dsimp only
          have h : (⟨(E.indexEquiv γ).1, memOf (hcoord6 γ)⟩ : P₇.leviSet J₇) =
              E.indexEquiv γ := Subtype.ext rfl
          exact (congrArg E.indexEquiv.symm h).trans (E.indexEquiv.symm_apply_apply γ)
        right_inv := fun ⟨δ, _, _⟩ ↦ Subtype.ext <| by
          dsimp only
          exact congrArg Subtype.val (E.indexEquiv.apply_symm_apply _) }
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, rootSubGraph_adj, ne_eq, Subtype.ext_iff]
        have hneq : (E.indexEquiv a.1).1 = (E.indexEquiv b.1).1 ↔ a.1 = b.1 :=
          ⟨fun h ↦ E.indexEquiv.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
        have hp := E.toHom.pairing (i := a.1) (j := b.1)
        simp only [P₆, P₇, Psub, TauCeti.DynkinType.pairing_rationalRootSystem,
          RootPairing.subsystem_pairing] at hp
        have hp' : (TauCeti.DynkinType.E6.simplyConnectedRootDatum valid_E6).pairing a.1 b.1 =
            (TauCeti.DynkinType.E7.simplyConnectedRootDatum valid_E7).pairing
              (E.indexEquiv a.1).1 (E.indexEquiv b.1).1 := by
          exact_mod_cast hp.symm
        rw [hneq, hp'] }
  let P₇Z := (TauCeti.DynkinType.E7).simplyConnectedRootDatum valid_E7
  let s₆ : Fin TauCeti.DynkinType.E7.numRoots ≃ Fin TauCeti.DynkinType.E7.numRoots :=
    P₇Z.reflectionPerm ((TauCeti.DynkinType.E7).simpleIndex valid_E7 ⟨6, by decide⟩)
  have hs₆_invol : ∀ x, s₆ (s₆ x) = x := P₇Z.reflectionPerm_self _
  have hs₆_coroot : ∀ x,
      (TauCeti.PopovProof.rootCoord .E7 valid_E7 (s₆ x) ⟨5, by decide⟩ =
        TauCeti.PopovProof.rootCoord .E7 valid_E7 x ⟨5, by decide⟩) ∧
      (TauCeti.PopovProof.rootCoord .E7 valid_E7 (s₆ x) ⟨6, by decide⟩ =
        TauCeti.PopovProof.rootCoord .E7 valid_E7 x ⟨6, by decide⟩ -
          (-TauCeti.PopovProof.rootCoord .E7 valid_E7 x ⟨5, by decide⟩ +
            2 * TauCeti.PopovProof.rootCoord .E7 valid_E7 x ⟨6, by decide⟩)) := fun x ↦ by
    rw [rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7 (s₆ x) ⟨5, by decide⟩,
      rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7 x ⟨5, by decide⟩,
      rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7 (s₆ x) ⟨6, by decide⟩,
      rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7 x ⟨6, by decide⟩]
    have hc := (TauCeti.DynkinType.E7).coroot_reflectionPerm_simpleIndex valid_E7
      isSimplyLaced_E7 ⟨6, by decide⟩ x
    have h5 := congrFun hc ⟨5, by decide⟩
    have h6 := congrFun hc ⟨6, by decide⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.mk.injEq] at h5 h6
    have hv6 : (((TauCeti.DynkinType.E7).simplyConnectedRootDatum valid_E7).coroot x ᵥ*
        (TauCeti.DynkinType.E7).cartanMatrix) ⟨6, by decide⟩ =
        -((TauCeti.DynkinType.E7).simplyConnectedRootDatum valid_E7).coroot x ⟨5, by decide⟩ +
        2 * ((TauCeti.DynkinType.E7).simplyConnectedRootDatum valid_E7).coroot x ⟨6, by decide⟩ :=
      e7_vecMul_cartan6 _
    rw [hv6] at h6
    simp only [s₆, P₇Z]
    exact ⟨by simpa using h5, by simpa using h6⟩
  have hs₆_mem_step2 : ∀ {δ}, δ ∈ S₇₀ → s₆ δ ∈ e7Step2Roots := fun {δ} ⟨h6, h5⟩ ↦ by
    rw [mem_e7Step2Roots]
    have hc := hs₆_coroot δ
    have hc6 : P₇Z.coroot (s₆ δ) ⟨6, by decide⟩ = 1 := by
      rw [← rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7]; omega
    obtain ⟨i, hi⟩ := e7_exists_posIdx_of_coroot6_eq_one hc6
    refine ⟨i, hi, ?_, ?_⟩
    · rw [← e7_coroot_posIdx, ← hi]; exact hc6
    · have hc5 : P₇Z.coroot (s₆ δ) ⟨5, by decide⟩ = 1 := by
        rw [← rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7]; omega
      rw [← e7_coroot_posIdx, ← hi]; exact hc5
  have hs₆_mem_S₇₀ : ∀ {μ}, μ ∈ e7Step2Roots → s₆ μ ∈ S₇₀ := fun {μ} hμ ↦ by
    rw [mem_e7Step2Roots] at hμ
    rcases hμ with ⟨i, hi, h6, h5⟩
    have hc := hs₆_coroot μ
    have hμ6 : TauCeti.PopovProof.rootCoord .E7 valid_E7 μ ⟨6, by decide⟩ = 1 := by
      rw [rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7, hi,
        e7_coroot_posIdx]
      exact h6
    have hμ5 : TauCeti.PopovProof.rootCoord .E7 valid_E7 μ ⟨5, by decide⟩ = 1 := by
      rw [rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7, hi,
        e7_coroot_posIdx]
      exact h5
    exact ⟨by omega, by omega⟩
  let e₇ : rootSubGraph .E7 isSimplyLaced_E7 valid_E7 S₇₀ ≃g
      rootSubGraph .E7 isSimplyLaced_E7 valid_E7 e7Step2Roots :=
    { toEquiv :=
      { toFun := fun ⟨δ, hδ⟩ ↦ ⟨s₆ δ, hs₆_mem_step2 hδ⟩
        invFun := fun ⟨μ, hμ⟩ ↦ ⟨s₆ μ, hs₆_mem_S₇₀ hμ⟩
        left_inv := fun ⟨δ, _⟩ ↦ Subtype.ext (hs₆_invol δ)
        right_inv := fun ⟨μ, _⟩ ↦ Subtype.ext (hs₆_invol μ) }
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, rootSubGraph_adj, ne_eq, Subtype.ext_iff,
          s₆.injective.eq_iff]
        dsimp only [s₆]
        rw [P₇Z.pairing_reflectionPerm, P₇Z.reflectionPerm_self] }
  obtain ⟨eC⟩ := e7Step2_iso_clebschCompl
  exact ⟨e₆₇.trans (e₇.trans eC)⟩

/-- For type `E₆` and either cominuscule node `k ∈ {0, 5}`, `rootSubGraph .E6 ...
{γ | rootCoord .E6 valid_E6 γ k = 1}` is isomorphic to `clebschComplGraph`. -/
theorem rootSubGraph_E6_iso_clebschCompl (k : Fin TauCeti.DynkinType.E6.rank)
    (hk : IsCominusculeNode .E6 k) :
    Nonempty (rootSubGraph .E6 isSimplyLaced_E6 valid_E6
      {γ | TauCeti.PopovProof.rootCoord .E6 valid_E6 γ k = 1} ≃g clebschComplGraph) := by
  rcases (isCominusculeNode_E6_iff k).mp hk with hk0 | hk5
  · let bR := TauCeti.DynkinType.E6.rationalBase valid_E6
    let eS := TauCeti.DynkinType.E6.simpleSupportEquiv valid_E6
    let eD : Fin 6 ≃ Fin 6 := ⟨e6DiagAut, e6DiagAut, e6DiagAut_invol, e6DiagAut_invol⟩
    let eSup : bR.support ≃ bR.support :=
      (eS.symm.trans (finCongr rank_E6)).trans (eD.trans ((finCongr rank_E6).symm.trans eS))
    have heSup_eq : ∀ u : Fin TauCeti.DynkinType.E6.rank,
        eSup (eS u) = eS ((finCongr rank_E6).symm (e6DiagAut (finCongr rank_E6 u))) :=
      fun u ↦ by simp only [eSup, eD, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
    have heSup : ∀ i j : bR.support,
        bR.cartanMatrix (eSup i) (eSup j) = bR.cartanMatrix i j := fun i j ↦ by
      obtain ⟨a, rfl⟩ := eS.surjective i
      obtain ⟨b, rfl⟩ := eS.surjective j
      rw [heSup_eq a, heSup_eq b]
      dsimp only [bR, eS]
      rw [TauCeti.DynkinType.cartanMatrix_rationalBase .E6 valid_E6,
        TauCeti.DynkinType.cartanMatrix_rationalBase .E6 valid_E6,
        TauCeti.DynkinType.cartanMatrix_E6]
      exact e6DiagAut_cartan (finCongr rank_E6 a) (finCongr rank_E6 b)
    let E := bR.equivOfCartanMatrixEq bR eSup heSup
    have hcoeff : ∀ γ, TauCeti.PopovProof.rootCoord .E6 valid_E6 γ k =
        TauCeti.PopovProof.rootCoord .E6 valid_E6 (E.indexEquiv γ) ⟨5, by decide⟩ :=
      fun γ ↦ by
        rw [rootCoord_eq_rootCoefficients .E6 valid_E6 γ k,
          rootCoord_eq_rootCoefficients .E6 valid_E6 (E.indexEquiv γ) ⟨5, by decide⟩]
        let PR := TauCeti.DynkinType.E6.rationalRootSystem valid_E6
        have hsum : ∑ s : bR.support,
            (bR.rootCoefficients γ (eSup.symm s) : ℤ) • PR.root s.1 =
            PR.root (E.indexEquiv γ) := by
          have hw : PR.root (E.indexEquiv γ) = E.weightEquiv (PR.root γ) :=
            (RootPairing.Hom.root_weightMap_apply PR PR γ E.toHom).symm
          rw [hw, ← bR.sum_rootCoefficients_smul_root γ, map_sum]
          refine (Fintype.sum_equiv eSup _ _ fun x ↦ ?_).symm
          rw [map_zsmul, Equiv.symm_apply_apply]
          congr 1
          exact (RootPairing.Hom.root_weightMap_apply PR PR x.1 E.toHom).trans
            (congrArg PR.root
              (TauCeti.equivOfCartanMatrixEq_indexEquiv_apply bR bR eSup heSup x))
        have hcf := congrFun (bR.rootCoefficients_eq_iff.mpr hsum) (eS ⟨5, by decide⟩)
        have heSup_symm : eSup.symm (eS ⟨5, by decide⟩) = eS k := by
          apply eS.symm.injective
          dsimp only [eSup, eD]
          simp only [Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
          apply Fin.ext; rw [hk0]; simp only [finCongr_apply]; decide
        rw [heSup_symm] at hcf
        exact hcf.symm
    let eG : rootSubGraph .E6 isSimplyLaced_E6 valid_E6
        {γ | TauCeti.PopovProof.rootCoord .E6 valid_E6 γ k = 1} ≃g
        rootSubGraph .E6 isSimplyLaced_E6 valid_E6
          {γ | TauCeti.PopovProof.rootCoord .E6 valid_E6 γ ⟨5, by decide⟩ = 1} :=
      { toEquiv :=
        { toFun := fun ⟨γ, hγ⟩ ↦ ⟨E.indexEquiv γ, (hcoeff γ).symm.trans hγ⟩
          invFun := fun ⟨δ, hδ⟩ ↦ ⟨E.indexEquiv.symm δ, by
            refine (hcoeff (E.indexEquiv.symm δ)).trans ?_
            rw [Equiv.apply_symm_apply]
            exact hδ⟩
          left_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (E.indexEquiv.symm_apply_apply γ)
          right_inv := fun ⟨δ, _⟩ ↦ Subtype.ext (E.indexEquiv.apply_symm_apply δ) }
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.coe_fn_mk, rootSubGraph_adj, ne_eq, Subtype.ext_iff,
            E.indexEquiv.injective.eq_iff]
          refine and_congr Iff.rfl (not_congr ?_)
          have hp := E.toHom.pairing (i := a.1) (j := b.1)
          simp only [TauCeti.DynkinType.pairing_rationalRootSystem, Int.cast_inj] at hp
          rw [hp] }
    obtain ⟨e5⟩ := rootSubGraph_E6_five_iso_clebschCompl
    exact ⟨eG.trans e5⟩
  · rw [show k = ⟨5, by decide⟩ from Fin.ext hk5]
    exact rootSubGraph_E6_five_iso_clebschCompl

/-- For type `E₇` and its unique cominuscule node `6` (Albert `3`-grading), `rootSubGraph .E7 ...
{γ | rootCoord .E7 valid_E7 γ 6 = 1}` is isomorphic to `schlafliGraphᶜ`. -/
theorem rootSubGraph_E7_iso_schlafliCompl (k : Fin TauCeti.DynkinType.E7.rank)
    (hk : IsCominusculeNode .E7 k) :
    Nonempty (rootSubGraph .E7 isSimplyLaced_E7 valid_E7
      {γ | TauCeti.PopovProof.rootCoord .E7 valid_E7 γ k = 1} ≃g schlafliGraphᶜ) := by
  have hk6 : k = ⟨6, by decide⟩ := Fin.ext ((isCominusculeNode_E7_iff k).mp hk)
  subst hk6
  have hset : {γ | TauCeti.PopovProof.rootCoord .E7 valid_E7 γ ⟨6, by decide⟩ = 1} =
      e7Step1Roots := by
    ext γ
    rw [Set.mem_ofPred_eq, mem_e7Step1Roots,
      rootCoord_eq_coroot_of_isSimplyLaced .E7 isSimplyLaced_E7 valid_E7 γ ⟨6, by decide⟩]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := e7_exists_posIdx_of_coroot6_eq_one h
      refine ⟨i, rfl, ?_⟩
      rwa [← e7_coroot_posIdx]
    · rintro ⟨i, rfl, hi6⟩
      rwa [e7_coroot_posIdx]
  rw [hset]
  exact e7Step1_iso_schlafliCompl

end TypeE

section CompleteGraphClassification

/-- **Complete Binary Decomposition Graph Classification (Section 3–4):**
For every nontrivial `3`-grading `(Φneg, Φzero, Φpos)` of a valid simply-laced Dynkin type `t`:
1. `nonOrthGraph (rootLineImage t ht hv Φpos)` is isomorphic to one of the explicit Section 3–4
   models (`rookGraph p q`, `cocktailPartyGraph (n - 1)`, `triangularGraph n`,
   `clebschComplGraph`, or `schlafliGraphᶜ`), matching the type and cominuscule node of the
   `3`-grading;
2. `nonOrthGraph (rootLineImage t ht hv Φpos)` is **always vertex-transitive**. -/
theorem nonOrthGraph_threeGrading_classification (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {Φneg Φzero Φpos : Set (Fin t.numRoots)}
    (h3 : IsThreeGrading (t.simplyConnectedRootDatum hv) Φneg Φzero Φpos)
    (hne : Φpos.Nonempty) :
    (nonOrthGraph (rootLineImage t ht hv Φpos)).IsVertexTransitive ∧
      match t with
      | .A n => ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q = n + 1 ∧
          Nonempty (nonOrthGraph (rootLineImage (.A n) ht hv Φpos) ≃g rookGraph p q)
      | .D n => Nonempty (nonOrthGraph (rootLineImage (.D n) ht hv Φpos) ≃g
            cocktailPartyGraph (n - 1)) ∨
          Nonempty (nonOrthGraph (rootLineImage (.D n) ht hv Φpos) ≃g triangularGraph n)
      | .E6 => Nonempty (nonOrthGraph (rootLineImage .E6 ht hv Φpos) ≃g clebschComplGraph)
      | .E7 => Nonempty (nonOrthGraph (rootLineImage .E7 ht hv Φpos) ≃g schlafliGraphᶜ)
      | .E8 => False
      | .B _ | .C _ | .F4 | .G2 => False := by
  have hno : ∀ a ∈ Φpos, ∀ b ∈ Φpos,
      b ≠ (t.simplyConnectedRootDatum hv).reflectionPerm a a := fun a ha b hb h ↦
    Set.disjoint_left.mp h3.disjoint_neg_pos ((h3.pos_iff_neg a).mp ha) (h ▸ hb)
  obtain ⟨eLine⟩ := nonOrthGraph_rootLineImage_iso_rootSubGraph t ht hv Φpos hno
  obtain ⟨k, hcom, ⟨eNode⟩⟩ := exists_cominusculeNode_rootSubGraph_iso t ht hv h3 hne
  have eToNode : nonOrthGraph (rootLineImage t ht hv Φpos) ≃g
      rootSubGraph t ht hv {γ | TauCeti.PopovProof.rootCoord t hv γ k = 1} :=
    eLine.trans eNode
  cases t with
  | A n =>
    have hn : 1 ≤ n := valid_A.mp hv
    have hklt : k.1 < n := lt_of_lt_of_eq k.isLt (rank_A n)
    obtain ⟨eA⟩ := rootSubGraph_A_iso_rookGraph n hv k
    have eFin := eToNode.trans eA
    exact ⟨isVertexTransitive_of_iso eFin.symm (isVertexTransitive_rookGraph (k.1 + 1) (n - k.1)),
      k.1 + 1, n - k.1, by omega, by omega, by omega, ⟨eFin⟩⟩
  | D n =>
    have hn : 4 ≤ n := valid_D.mp hv
    rcases (isCominusculeNode_D_iff k).mp hcom with hk0 | hkp | hkl
    · have hk_eq : k = ⟨0, by rw [rank_D]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq] at eToNode
      obtain ⟨eD0⟩ := rootSubGraph_D_zero_iso_cocktailParty n hv
      have eFin := eToNode.trans eD0
      exact ⟨isVertexTransitive_of_iso eFin.symm
          (isVertexTransitive_cocktailPartyGraph (n - 1)), .inl ⟨eFin⟩⟩
    · have hk_eq : k = ⟨n - 2, by rw [rank_D]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq] at eToNode
      obtain ⟨eDp⟩ := rootSubGraph_D_penult_iso_triangular n hv
      have eFin := eToNode.trans eDp
      exact ⟨isVertexTransitive_of_iso eFin.symm (isVertexTransitive_triangularGraph n),
        .inr ⟨eFin⟩⟩
    · have hk_eq : k = ⟨n - 1, by rw [rank_D]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq] at eToNode
      obtain ⟨eDl⟩ := rootSubGraph_D_last_iso_triangular n hv
      have eFin := eToNode.trans eDl
      exact ⟨isVertexTransitive_of_iso eFin.symm (isVertexTransitive_triangularGraph n),
        .inr ⟨eFin⟩⟩
  | E6 =>
    obtain ⟨e6⟩ := rootSubGraph_E6_iso_clebschCompl k hcom
    have eFin := eToNode.trans e6
    exact ⟨isVertexTransitive_of_iso eFin.symm isVertexTransitive_clebschComplGraph, ⟨eFin⟩⟩
  | E7 =>
    obtain ⟨e7⟩ := rootSubGraph_E7_iso_schlafliCompl k hcom
    have eFin := eToNode.trans e7
    exact ⟨isVertexTransitive_of_iso eFin.symm isVertexTransitive_schlafliGraph_compl, ⟨eFin⟩⟩
  | E8 => exact absurd hcom (not_isCominusculeNode_E8 k)
  | B _ | C _ | F4 | G2 => simp at ht

/-- For any binary decomposition `(L₀, L₁)` of `rootLineSystem t ht hv` whose `L₁` represents
`nonOrthGraph L₁`, `nonOrthGraph L₁` is vertex-transitive. -/
theorem isVertexTransitive_nonOrthGraph_of_isBinaryDecomp (t : TauCeti.DynkinType)
    (ht : t.IsSimplyLaced) (hv : t.Valid)
    {L₀ L₁ : Finset (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))}
    (hbin : IsBinaryDecomp (rootLineSystem t ht hv) L₀ L₁)
    (hrep : RepresentsGraph L₁ (nonOrthGraph L₁)) :
    (nonOrthGraph L₁).IsVertexTransitive := by
  obtain ⟨Φneg, Φzero, Φpos, h3, hne, _, rfl⟩ :=
    (binaryDecomp_iff_exists_isThreeGrading t ht hv L₀ L₁).mp ⟨hbin, hrep⟩
  exact (nonOrthGraph_threeGrading_classification t ht hv h3 hne).1

end CompleteGraphClassification

end Papers.arxiv_2012_03933
