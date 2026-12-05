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

public import Papers.arxiv_2012_03933.LineSystemIsometry
public import Papers.arxiv_2012_03933.LineSystems
public import Papers.arxiv_2012_03933.RootLineSystems
public import Papers.arxiv_2012_03933.StarDecompositions
public import Papers.arxiv_2012_03933.StronglyRegularModels
public import Papers.arxiv_2012_03933.WeakGQClassification
public import TauCeti.LinearAlgebra.RootSystem.DynkinType

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Papers.arxiv_2012_03933.ProjectiveLines
import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.Basic

/-!
# Classification of Indecomposable Star-Closed Line Systems (Theorem 2.2)

Formalizes Theorem 2.2 (`\label{starclosedclassification}`) of Benjamin Nasmith's *An Exceptional
Combinatorial Sequence and Standard Model Particles* (`arXiv:2012.03933`, Section 2):

* `finrank_lineSpan_rootLineSystem`: `finrank ℝ (lineSpan (rootLineSystem t ht hv)) = t.rank`;
* `rootLineSystem_A_starDecompA_iso` (`2 ≤ n`), `rootLineSystem_D_starDecompA_iso` (`4 ≤ n`),
  and `rootLineSystem_E6_starDecompA_iso` / `E7` / `E8`: identification of `nonOrthGraph
  (starDecompA ...)` for every simply-laced root line system;
* `theorem2_2_starclosed_classification` and `existsUnique_dynkinType_lineSystemIso`: every
  nonempty finite indecomposable star-closed line system is line-system isometric to
  `rootLineSystem t ht hv` for a unique valid simply-laced Dynkin type `t`, matching the five
  strongly regular graph families of Theorem 2.2(a)–(e) (plus the `A₁` no-star single-line case).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open scoped LinearAlgebra.Projectivization InnerProductSpace
open Projectivization (mk submodule_mk)
open Finset SimpleGraph

/-! ### 1. Basic Isometry Invariants, Span Dimension, and Star Existence -/

section DimensionAndInvariants

theorem lineSystemIso_finrank {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {L₁ : Finset (ℙ ℝ E₁)} {L₂ : Finset (ℙ ℝ E₂)} (h : LineSystemIso L₁ L₂) :
    Module.finrank ℝ (lineSpan L₁) = Module.finrank ℝ (lineSpan L₂) := by
  obtain ⟨φ, _, _⟩ := h
  exact φ.toLinearEquiv.finrank_eq

theorem lineSpan_rootLineSystem_eq_top (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) : lineSpan (rootLineSystem t ht hv) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨x, rfl⟩ := (rootEuclideanMap_bijective t ht).2 y
  have hx : x = ∑ i : Fin t.rank, x i • (Pi.single i (1 : ℝ)) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (submodule_le_lineSpan
    ((mem_rootLineSystem t ht hv _).mpr ⟨t.simpleIndex hv i, rfl⟩) ?_)
  have hsingle : (fun j : Fin t.rank ↦ ((t.simplyConnectedRootDatum hv).coroot
      (t.simpleIndex hv i) j : ℝ)) = Pi.single i (1 : ℝ) := by
    ext j
    rw [t.coroot_simpleIndex hv i, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have hrv : rootEuclideanMap t ht (Pi.single i (1 : ℝ)) =
      rootVec t ht hv (t.simpleIndex hv i) := by
    rw [rootVec_apply, hsingle]
  rw [hrv, rootLine_apply]
  exact (mk_eq_iff_mem_submodule (rootVec_ne_zero t ht hv _) _).mp rfl

theorem finrank_lineSpan_rootLineSystem (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) : Module.finrank ℝ (lineSpan (rootLineSystem t ht hv)) = t.rank := by
  rw [lineSpan_rootLineSystem_eq_top t ht hv, finrank_top, finrank_euclideanSpace_fin]

theorem lineSystemIso_A1_of_card_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Finset (ℙ ℝ E)} (hc : L.card = 1) :
    LineSystemIso L (rootLineSystem (.A 1) (TauCeti.DynkinType.isSimplyLaced_A 1)
      (TauCeti.DynkinType.valid_A.mpr le_rfl)) := by
  classical
  obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hc
  obtain ⟨u, hu, nu, rfl⟩ := exists_unitRep l₀
  let L₁ := rootLineSystem (.A 1) (TauCeti.DynkinType.isSimplyLaced_A 1)
    (TauCeti.DynkinType.valid_A.mpr le_rfl)
  obtain ⟨l₁, hl₁⟩ := Finset.card_eq_one.mp rootLineSystem_A1_card
  obtain ⟨v₀, hv₀, hv₀_n, rfl⟩ := exists_unitRep l₁
  let g₁ : Fin 1 → E := fun _ ↦ u
  let g₂ : Fin 1 → EuclideanSpace ℝ (Fin (TauCeti.DynkinType.A 1).rank) := fun _ ↦ v₀
  have hn1 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_mul_norm, nu, one_mul]
  have hn2 : ⟪v₀, v₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hv₀_n, one_mul]
  have hg : ∀ i j, ⟪g₁ i, g₁ j⟫_ℝ = ⟪g₂ i, g₂ j⟫_ℝ := fun _ _ ↦ hn1.trans hn2.symm
  obtain ⟨φ₀, hφ₀⟩ := exists_linearIsometryEquiv_span_of_gram g₁ g₂ hg
  have hsp1 : Submodule.span ℝ (Set.range g₁) = lineSpan L := by
    rw [hl₀, lineSpan_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨_, mem_singleton_self _,
        (mk_eq_iff_mem_submodule hu _).mp rfl⟩)
    · intro z hz; obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp hz
      rw [mem_singleton.mp hm, submodule_mk] at hzm
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzm
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hsp2 : Submodule.span ℝ (Set.range g₂) = lineSpan L₁ := by
    rw [show L₁ = {mk ℝ v₀ hv₀} from hl₁, lineSpan_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨_, mem_singleton_self _,
        (mk_eq_iff_mem_submodule hv₀ _).mp rfl⟩)
    · intro z hz; obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp hz
      rw [mem_singleton.mp hm, submodule_mk] at hzm
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzm
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  let eq₁ : lineSpan L ≃ₗᵢ[ℝ] Submodule.span ℝ (Set.range g₁) :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ hsp1.symm, norm_map' _ := rfl }
  let eq₂ : Submodule.span ℝ (Set.range g₂) ≃ₗᵢ[ℝ] lineSpan L₁ :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ hsp2, norm_map' _ := rfl }
  let φ : lineSpan L ≃ₗᵢ[ℝ] lineSpan L₁ := (eq₁.trans φ₀).trans eq₂
  let e : L ≃ L₁ :=
    { toFun _ := ⟨mk ℝ v₀ hv₀, by dsimp [L₁]; rw [hl₁]; exact mem_singleton_self _⟩
      invFun _ := ⟨mk ℝ u hu, hl₀ ▸ mem_singleton_self _⟩
      left_inv x := Subtype.ext ((mem_singleton.mp (by simpa [hl₀] using x.2)).symm)
      right_inv y := Subtype.ext ((mem_singleton.mp (by rw [← hl₁]; exact y.2)).symm) }
  refine ⟨φ, e, fun x w hw _ hmk ↦ ?_⟩
  have hx : x.1 = mk ℝ u hu := mem_singleton.mp (hl₀ ▸ x.2)
  have hmk' : mk ℝ w hw = mk ℝ u hu := hmk.trans hx
  have hw_sub : w ∈ Submodule.span ℝ {u} := by
    simpa [submodule_mk] using (mk_eq_iff_mem_submodule hw _).mp hmk'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw_sub
  have huL : u ∈ lineSpan L :=
    submodule_le_lineSpan x.2 (hx ▸ (mk_eq_iff_mem_submodule hu _).mp rfl)
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hw
  have hrL : r • u ∈ lineSpan L :=
    submodule_le_lineSpan x.2 ((mk_eq_iff_mem_submodule (smul_ne_zero hr0 hu) _).mp hmk)
  have hphi_u : (φ ⟨u, huL⟩ : EuclideanSpace ℝ (Fin (TauCeti.DynkinType.A 1).rank)) = v₀ := hφ₀ 0
  have hsm : (⟨r • u, hrL⟩ : lineSpan L) = r • ⟨u, huL⟩ := rfl
  have hcoe : (φ ⟨r • u, hrL⟩ :
      EuclideanSpace ℝ (Fin (TauCeti.DynkinType.A 1).rank)) = r • v₀ := by
    rw [hsm, map_smul]; change r • (φ ⟨u, huL⟩ : _) = r • v₀; rw [hphi_u]
  rw [hcoe]
  exact Submodule.smul_mem _ _ ((mk_eq_iff_mem_submodule hv₀ _).mp rfl)

theorem exists_star_of_isIndecomposable_of_one_lt_card {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)}
    (hL : IsStarClosed L) (hInd : IsIndecomposable L) (hc : 1 < L.card) :
    ∃ a b c : ℙ ℝ E, IsStar {a, b, c} ∧ {a, b, c} ⊆ L := by
  by_cases hex : ∃ l₁ ∈ L, ∃ l₂ ∈ L, l₁ ≠ l₂ ∧ ¬ LineOrthogonal l₁ l₂
  · obtain ⟨l₁, hl₁, l₂, hl₂, hne, hno⟩ := hex
    have hcos : lineCosine l₁ l₂ = 1 / 2 :=
      (hL.isLineSystem.cosine_eq_zero_or_half hl₁ hl₂ hne).resolve_left hno
    let l₃ := starThird l₁ l₂
    have hS : IsStar {l₁, l₂, l₃} := starThird_isStar hne hcos
    have hl₃ : l₃ ∈ L := ((isStarClosed_iff L).mp hL).2 l₁ hl₁ l₂ hl₂ l₃ hne hcos hS
    exact ⟨l₁, l₂, l₃, hS, by simp [insert_subset_iff, hl₁, hl₂, hl₃]⟩
  · exfalso; push Not at hex
    obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    have h2 : (L.erase l₁).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hl₁]; omega)
    refine (isIndecomposable_iff L).mp hInd ⟨{l₁}, L.erase l₁, ⟨l₁, mem_singleton_self _⟩, h2,
      by simp, Finset.insert_erase hl₁, fun a ha b hb ↦ ?_⟩
    rw [mem_singleton] at ha; subst ha
    obtain ⟨hb_ne, hbL⟩ := mem_erase.mp hb
    exact hex _ hl₁ _ hbL hb_ne.symm

end DimensionAndInvariants

/-! ### 2. `starDecompA` Graph Identification for `Aₙ` (`n ≥ 2`), `Dₙ` (`n ≥ 4`), `E₆, E₇, E₈` -/

section RootLineDecompA

private lemma mem_starDecompA_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)} {a b c l : ℙ ℝ E}
    (hS : IsStar {a, b, c}) (hl : l ∈ L) (hoa : LineOrthogonal l a)
    (hob : ¬ LineOrthogonal l b) (hoc : ¬ LineOrthogonal l c) : l ∈ starDecompA L a b c := by
  have hcos := hS.isEquiangularWith
  have hab : a ≠ b := fun h ↦ by
    have := hS.card_eq_three; subst h; rw [Finset.insert_idem] at this
    have := Finset.card_le_two (a := a) (b := c); omega
  have hac : a ≠ c := fun h ↦ by
    have := hS.card_eq_three; subst h
    have he : ({a, b, a} : Finset (ℙ ℝ E)) = {b, a} := by ext; simp [or_comm]
    rw [he] at this; have := Finset.card_le_two (a := b) (b := a); omega
  have ha_ne : l ≠ a := fun h ↦ not_lineOrthogonal_self a (h ▸ hoa)
  have hb_ne : l ≠ b := fun h ↦ by
    have : lineCosine a b = 0 := (lineOrthogonal_iff a b).mp (lineOrthogonal_comm.mp (h ▸ hoa))
    linarith [hcos.lineCosine_eq (by simp) (by simp) hab]
  have hc_ne : l ≠ c := fun h ↦ by
    have : lineCosine a c = 0 := (lineOrthogonal_iff a c).mp (lineOrthogonal_comm.mp (h ▸ hoa))
    linarith [hcos.lineCosine_eq (by simp) (by simp) hac]
  exact mem_starDecompA.mpr ⟨hl, ha_ne, hb_ne, hc_ne, hoa, hob, hoc⟩

private lemma star_of_simple_adj (t : TauCeti.DynkinType) (ht : t.IsSimplyLaced)
    (hv : t.Valid) {i j : Fin t.rank} (hij : t.cartanMatrix i j = -1) :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))
    let si := t.simpleIndex hv i
    let sj := t.simpleIndex hv j
    let sk := (t.simplyConnectedRootDatum hv).reflectionPerm si sj
    let L := rootLineSystem t ht hv
    let a := rootLine t ht hv si
    let b := rootLine t ht hv sj
    let c := rootLine t ht hv sk
    IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
      (∀ x : Fin t.numRoots,
        LineOrthogonal (rootLine t ht hv x) a ↔ (t.simplyConnectedRootDatum hv).pairing x si = 0) ∧
      (∀ x : Fin t.numRoots,
        LineOrthogonal (rootLine t ht hv x) b ↔ (t.simplyConnectedRootDatum hv).pairing x sj = 0) ∧
      (∀ x : Fin t.numRoots,
        LineOrthogonal (rootLine t ht hv x) c ↔
          (t.simplyConnectedRootDatum hv).pairing x si +
            (t.simplyConnectedRootDatum hv).pairing x sj = 0) := by
  classical
  intro _ si sj sk L a b c
  have hp : (t.simplyConnectedRootDatum hv).pairing si sj = -1 := by
    rw [t.pairing_simpleIndex hv i j, hij]
  have hrv : rootVec t ht hv sk = rootVec t ht hv si + rootVec t ht hv sj := by
    simp only [sk, rootVec_reflectionPerm, hp, Int.cast_neg, Int.cast_one, neg_one_smul,
      sub_neg_eq_add, add_comm]
  have hsum : rootVec t ht hv si + rootVec t ht hv sj + (-rootVec t ht hv sk) = 0 := by
    rw [hrv]; abel
  have hS : IsStar {a, b, c} := by
    have hst := isStar_of_sq2_sum_zero (norm_sq_rootVec t ht hv si) (norm_sq_rootVec t ht hv sj)
      (norm_neg (rootVec t ht hv sk) ▸ norm_sq_rootVec t ht hv sk) hsum
    rw [mk_neg_eq (rootVec_ne_zero t ht hv sk)] at hst
    simpa only [← rootLine_apply] using hst
  have hsub : {a, b, c} ⊆ L := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨(mem_rootLineSystem t ht hv _).mpr ⟨si, rfl⟩,
      (mem_rootLineSystem t ht hv _).mpr ⟨sj, rfl⟩,
      (mem_rootLineSystem t ht hv _).mpr ⟨sk, rfl⟩⟩
  refine ⟨hS, hsub, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [a]; rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, inner_rootVec_rootVec]
    exact_mod_cast Iff.rfl
  · dsimp only [b]; rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, inner_rootVec_rootVec]
    exact_mod_cast Iff.rfl
  · dsimp only [c]; rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, hrv, inner_add_right,
      inner_rootVec_rootVec, inner_rootVec_rootVec]
    exact_mod_cast Iff.rfl

theorem rootLineSystem_A_starDecompA_iso (n : ℕ) (hn : 2 ≤ n) :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin (TauCeti.DynkinType.A n).rank)))
    let ht := TauCeti.DynkinType.isSimplyLaced_A n
    let hv := TauCeti.DynkinType.valid_A.mpr (by omega : 1 ≤ n)
    let L := rootLineSystem (.A n) ht hv
    ∃ a b c : ℙ ℝ (EuclideanSpace ℝ (Fin (TauCeti.DynkinType.A n).rank)),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
        Nonempty (nonOrthGraph (starDecompA L a b c) ≃g (⊤ : SimpleGraph (Fin (n - 2)))) := by
  classical
  intro _ ht hv L
  let i0 : Fin (TauCeti.DynkinType.A n).rank := ⟨0, by simp [TauCeti.DynkinType.rank_A]; omega⟩
  let i1 : Fin (TauCeti.DynkinType.A n).rank := ⟨1, by simp [TauCeti.DynkinType.rank_A]; omega⟩
  have hcart : (TauCeti.DynkinType.A n).cartanMatrix i0 i1 = -1 := by
    rw [TauCeti.DynkinType.cartanMatrix_A]
    change CartanMatrix.A n ⟨0, by omega⟩ ⟨1, by omega⟩ = -1
    simp [CartanMatrix.A]
  obtain ⟨hS, hsub, hoa, hob, hoc⟩ := star_of_simple_adj (.A n) ht hv hcart
  let si := (TauCeti.DynkinType.A n).simpleIndex hv i0
  let sj := (TauCeti.DynkinType.A n).simpleIndex hv i1
  let sk := ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).reflectionPerm si sj
  let a := rootLine (.A n) ht hv si
  let b := rootLine (.A n) ht hv sj
  let c := rootLine (.A n) ht hv sk
  refine ⟨a, b, c, hS, hsub, ?_⟩
  let toA (p : TauCeti.DynkinType.TypeAIndex n) : Fin (TauCeti.DynkinType.A n).numRoots :=
    ⟨(TauCeti.DynkinType.typeAIndexEquiv n p).1, by
      rw [TauCeti.DynkinType.numRoots_A]; exact (TauCeti.DynkinType.typeAIndexEquiv n p).2⟩
  let fromA (k : Fin (TauCeti.DynkinType.A n).numRoots) : TauCeti.DynkinType.TypeAIndex n :=
    (TauCeti.DynkinType.typeAIndexEquiv n).symm
      ⟨k.1, by rw [← TauCeti.DynkinType.numRoots_A]; exact k.2⟩
  have hto_from (k : Fin (TauCeti.DynkinType.A n).numRoots) : toA (fromA k) = k := Fin.ext <| by
    dsimp [toA, fromA]
    exact congrArg Fin.val ((TauCeti.DynkinType.typeAIndexEquiv n).apply_symm_apply _)
  have hp_pair (p q : TauCeti.DynkinType.TypeAIndex n) :
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing (toA p) (toA q) =
        (if p.1.1 = q.1.1 then 1 else 0) - (if p.1.1 = q.1.2 then 1 else 0) -
          ((if p.1.2 = q.1.1 then 1 else 0) - (if p.1.2 = q.1.2 then 1 else 0)) := by
    rw [TauCeti.DynkinType.simplyConnectedRootDatum_A]
    exact TauCeti.DynkinType.pairing_typeAIndexEquiv p q
  have hsi_eq : si = toA ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩ := Fin.ext <| by
    have h := TauCeti.DynkinType.typeAIndexEquiv_symm_typeASimpleIndex (n := n) ⟨0, by omega⟩
    have h0 : TauCeti.DynkinType.typeAIndexEquiv n
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩ =
        TauCeti.DynkinType.typeASimpleIndex n ⟨0, by omega⟩ := by
      simpa using (TauCeti.DynkinType.typeAIndexEquiv n).eq_symm_apply.mp h.symm
    rw [TauCeti.DynkinType.simpleIndex_val]
    dsimp only [toA, i0]
    rw [h0, TauCeti.DynkinType.typeASimpleIndex_val]
  have hsj_eq : sj = toA ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩ := Fin.ext <| by
    have h := TauCeti.DynkinType.typeAIndexEquiv_symm_typeASimpleIndex (n := n) ⟨1, by omega⟩
    have h0 : TauCeti.DynkinType.typeAIndexEquiv n
        ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩ =
        TauCeti.DynkinType.typeASimpleIndex n ⟨1, by omega⟩ := by
      simpa using (TauCeti.DynkinType.typeAIndexEquiv n).eq_symm_apply.mp h.symm
    rw [TauCeti.DynkinType.simpleIndex_val]
    dsimp only [toA, i1]
    rw [h0, TauCeti.DynkinType.typeASimpleIndex_val]
  let pOf : Fin (n - 2) → TauCeti.DynkinType.TypeAIndex n := fun k ↦
    ⟨(⟨2, by omega⟩, ⟨k.1 + 3, by omega⟩), by simp [Fin.ext_iff]⟩
  have hsi_def : (TauCeti.DynkinType.A n).simpleIndex hv i0 = si := rfl
  have hsj_def : (TauCeti.DynkinType.A n).simpleIndex hv i1 = sj := rfl
  have hp_k_si (k : Fin (n - 2)) :
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing
        (toA (pOf k)) si = 0 := by
    rw [hsi_eq, hp_pair]; simp only [pOf, Fin.ext_iff]; split_ifs <;> omega
  have hp_k_sj (k : Fin (n - 2)) :
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing
        (toA (pOf k)) sj ≠ 0 := by
    rw [hsj_eq, hp_pair]; simp only [pOf, Fin.ext_iff]; split_ifs <;> omega
  let f : Fin (n - 2) → starDecompA L a b c := fun k ↦
    let x := toA (pOf k)
    ⟨rootLine (.A n) ht hv x, mem_starDecompA_of_orth hS
      ((mem_rootLineSystem _ _ _ _).mpr ⟨x, rfl⟩)
      ((hoa x).mpr (hp_k_si k))
      (fun h ↦ hp_k_sj k ((hob x).mp h))
      (fun h ↦ by
        have h0 := (hoc x).mp h
        have hs0 : ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing x si = 0 :=
          hp_k_si k
        rw [hsi_def, hsj_def] at h0
        rw [hs0, zero_add] at h0
        exact hp_k_sj k h0)⟩
  have hpair_f {k₁ k₂ : Fin (n - 2)} (hk : k₁ ≠ k₂) :
      ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing
        (toA (pOf k₁)) (toA (pOf k₂)) = 1 := by
    rw [hp_pair]
    have hk_val : k₁.1 ≠ k₂.1 := fun h ↦ hk (Fin.ext h)
    simp only [pOf, Fin.ext_iff]; split_ifs <;> omega
  have hno_orth {k₁ k₂ : Fin (n - 2)} (hk : k₁ ≠ k₂) : ¬ LineOrthogonal (f k₁).1 (f k₂).1 := by
    intro ho
    have h0 : LineOrthogonal (rootLine (.A n) ht hv (toA (pOf k₁)))
        (rootLine (.A n) ht hv (toA (pOf k₂))) := ho
    rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, inner_rootVec_rootVec, hpair_f hk]
      at h0
    norm_num at h0
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by_contra fun hne ↦ by
    have h1 : lineCosine (f k₁).1 (f k₂).1 = 1 := by rw [h, lineCosine_self]
    have h2 : lineCosine (f k₁).1 (f k₂).1 = 1 / 2 := by
      change lineCosine (rootLine (.A n) ht hv (toA (pOf k₁)))
        (rootLine (.A n) ht hv (toA (pOf k₂))) = 1 / 2
      rw [lineCosine_rootLine, hpair_f hne]; norm_num
    linarith
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨k, hk⟩ := (mem_rootLineSystem _ _ _ _).mp (mem_starDecompA.mp y.2).1
    let q := fromA k
    have hkq : k = toA q := (hto_from k).symm
    have hoa_y : ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing k si = 0 :=
      (hoa k).mp (hk ▸ (mem_starDecompA.mp y.2).2.2.2.2.1)
    have hob_y : ((TauCeti.DynkinType.A n).simplyConnectedRootDatum hv).pairing k sj ≠ 0 :=
      mt (hob k).mpr (hk ▸ (mem_starDecompA.mp y.2).2.2.2.2.2.1)
    rw [hkq, hsi_eq, hp_pair] at hoa_y
    rw [hkq, hsj_eq, hp_pair] at hob_y
    have hne_uv : q.1.1.1 ≠ q.1.2.1 := fun h ↦ q.2 (Fin.ext h)
    simp only [Fin.ext_iff] at hoa_y hob_y
    have h2uv : (q.1.1.1 = 2 ∧ 3 ≤ q.1.2.1) ∨ (q.1.2.1 = 2 ∧ 3 ≤ q.1.1.1) := by
      split_ifs at hoa_y hob_y <;> omega
    rcases h2uv with ⟨hu2, hv3⟩ | ⟨hv2, hu3⟩
    · let idx : Fin (n - 2) := ⟨q.1.2.1 - 3, by have := q.1.2.isLt; omega⟩
      have hq_eq : pOf idx = q := by
        apply Subtype.ext; apply Prod.ext
        · exact Fin.ext hu2.symm
        · exact Fin.ext (by dsimp [pOf, idx]; omega)
      refine ⟨idx, Subtype.ext ((?_ : (f idx).1 = rootLine (.A n) ht hv k).trans hk)⟩
      change rootLine (.A n) ht hv (toA (pOf idx)) = rootLine (.A n) ht hv k
      rw [hq_eq, ← hkq]
    · let idx : Fin (n - 2) := ⟨q.1.1.1 - 3, by have := q.1.1.isLt; omega⟩
      refine ⟨idx, Subtype.ext (((lineCosine_eq_one_iff _ _).mp ?_).trans hk)⟩
      change lineCosine (rootLine (.A n) ht hv (toA (pOf idx))) (rootLine (.A n) ht hv k) = 1
      rw [lineCosine_rootLine, hkq, hp_pair]
      have hp_neg2 : (if (pOf idx).1.1 = q.1.1 then (1 : ℤ) else 0) -
          (if (pOf idx).1.1 = q.1.2 then 1 else 0) -
          ((if (pOf idx).1.2 = q.1.1 then 1 else 0) -
            (if (pOf idx).1.2 = q.1.2 then 1 else 0)) = -2 := by
        simp only [pOf, idx, Fin.ext_iff]; split_ifs <;> omega
      rw [hp_neg2]; norm_num
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨({ toEquiv := e, map_rel_iff' := fun {x₁ x₂} ↦ ?_ } :
    (⊤ : SimpleGraph (Fin (n - 2))) ≃g nonOrthGraph (starDecompA L a b c)).symm⟩
  rw [nonOrthGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun ⟨hne, _⟩ ↦ fun heq ↦ hne (congrArg e heq),
    fun hne ↦ ⟨e.injective.ne hne, hno_orth hne⟩⟩

private lemma pairing_typeDSimplyConnectedRootDatum_eq_dotProduct {n : ℕ} (hn : 4 ≤ n)
    (k l : Fin (2 * n * (n - 1))) :
    (TauCeti.DynkinType.typeDSimplyConnectedRootDatum n hn).pairing k l =
      (TauCeti.DynkinType.typeDRootEquiv n hn k).1 ⬝ᵥ
        (TauCeti.DynkinType.typeDRootEquiv n hn l).1 := by
  rw [← RootPairing.root_coroot_eq_pairing,
    TauCeti.DynkinType.toLinearMap_typeDSimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeDSimplyConnectedRootDatum]
  calc (TauCeti.DynkinType.typeDSimplyConnectedRootDatum n hn).root k ⬝ᵥ
        TauCeti.DynkinType.typeDSimpleRootCoordinates n hn
          (TauCeti.DynkinType.typeDRootEquiv n hn l)
      = ∑ j : Fin n, TauCeti.DynkinType.typeDSimpleRootCoordinates n hn
          (TauCeti.DynkinType.typeDRootEquiv n hn l) j *
          ((TauCeti.DynkinType.typeDRootEquiv n hn k).1 ⬝ᵥ
            TauCeti.DynkinType.typeDSimpleRoot n hn j) := by
        simp only [dotProduct, TauCeti.DynkinType.root_typeDSimplyConnectedRootDatum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = (TauCeti.DynkinType.typeDRootEquiv n hn k).1 ⬝ᵥ
          ∑ j : Fin n, TauCeti.DynkinType.typeDSimpleRootCoordinates n hn
            (TauCeti.DynkinType.typeDRootEquiv n hn l) j •
            TauCeti.DynkinType.typeDSimpleRoot n hn j := by
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_smul, smul_eq_mul]
    _ = (TauCeti.DynkinType.typeDRootEquiv n hn k).1 ⬝ᵥ
          (TauCeti.DynkinType.typeDRootEquiv n hn l).1 := by
        rw [TauCeti.DynkinType.sum_smul_typeDSimpleRootCoordinates hn
          (TauCeti.DynkinType.even_sum_typeDRoot _)]

theorem rootLineSystem_D_starDecompA_iso (n : ℕ) (hn : 4 ≤ n) :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin (TauCeti.DynkinType.D n).rank)))
    let ht := TauCeti.DynkinType.isSimplyLaced_D n
    let hv := TauCeti.DynkinType.valid_D.mpr hn
    let L := rootLineSystem (.D n) ht hv
    ∃ a b c : ℙ ℝ (EuclideanSpace ℝ (Fin (TauCeti.DynkinType.D n).rank)),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
        Nonempty (nonOrthGraph (starDecompA L a b c) ≃g cocktailPartyPlusIso (n - 3)) := by
  classical
  intro _ ht hv L
  let i0 : Fin (TauCeti.DynkinType.D n).rank := ⟨0, by simp [TauCeti.DynkinType.rank_D]; omega⟩
  let i1 : Fin (TauCeti.DynkinType.D n).rank := ⟨1, by simp [TauCeti.DynkinType.rank_D]; omega⟩
  have hcart : (TauCeti.DynkinType.D n).cartanMatrix i0 i1 = -1 := by
    rw [TauCeti.DynkinType.cartanMatrix_D]
    change CartanMatrix.D n ⟨0, by omega⟩ ⟨1, by omega⟩ = -1
    simp [CartanMatrix.D]; split_ifs <;> omega
  obtain ⟨hS, hsub, hoa, hob, hoc⟩ := star_of_simple_adj (.D n) ht hv hcart
  let si := (TauCeti.DynkinType.D n).simpleIndex hv i0
  let sj := (TauCeti.DynkinType.D n).simpleIndex hv i1
  let sk := ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).reflectionPerm si sj
  let a := rootLine (.D n) ht hv si
  let b := rootLine (.D n) ht hv sj
  let c := rootLine (.D n) ht hv sk
  refine ⟨a, b, c, hS, hsub, ?_⟩
  let toD (r : TauCeti.DynkinType.TypeDRoot n) : Fin (TauCeti.DynkinType.D n).numRoots :=
    ⟨((TauCeti.DynkinType.typeDRootEquiv n hn).symm r).1, by
      rw [TauCeti.DynkinType.numRoots_D]
      exact ((TauCeti.DynkinType.typeDRootEquiv n hn).symm r).2⟩
  let fromD (k : Fin (TauCeti.DynkinType.D n).numRoots) : TauCeti.DynkinType.TypeDRoot n :=
    TauCeti.DynkinType.typeDRootEquiv n hn
      ⟨k.1, by rw [← TauCeti.DynkinType.numRoots_D]; exact k.2⟩
  have hfrom_to (r : TauCeti.DynkinType.TypeDRoot n) : fromD (toD r) = r := by
    dsimp [fromD, toD]
    exact (TauCeti.DynkinType.typeDRootEquiv n hn).apply_symm_apply r
  have hpair_d (k l : Fin (TauCeti.DynkinType.D n).numRoots) :
      ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).pairing k l =
        (fromD k).1 ⬝ᵥ (fromD l).1 := by
    rw [TauCeti.DynkinType.simplyConnectedRootDatum_D]
    exact pairing_typeDSimplyConnectedRootDatum_eq_dotProduct hn _ _
  have hsi_vec : (fromD si).1 =
      Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1 := by
    have hsi : (⟨si.1, by rw [← TauCeti.DynkinType.numRoots_D]; exact si.2⟩ :
        Fin (2 * n * (n - 1))) = TauCeti.DynkinType.typeDSimpleIndex n hn ⟨0, by omega⟩ :=
      Fin.ext (by rw [TauCeti.DynkinType.simpleIndex_val, TauCeti.DynkinType.typeDSimpleIndex_val])
    change (TauCeti.DynkinType.typeDRootEquiv n hn
      ⟨si.1, by rw [← TauCeti.DynkinType.numRoots_D]; exact si.2⟩).1 = _
    rw [hsi, TauCeti.DynkinType.typeDRootEquiv_apply_typeDSimpleIndex,
      TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt hn (by simp; omega)]
  have hsj_vec : (fromD sj).1 =
      Pi.single ⟨1, by omega⟩ 1 - Pi.single ⟨2, by omega⟩ 1 := by
    have hsj : (⟨sj.1, by rw [← TauCeti.DynkinType.numRoots_D]; exact sj.2⟩ :
        Fin (2 * n * (n - 1))) = TauCeti.DynkinType.typeDSimpleIndex n hn ⟨1, by omega⟩ :=
      Fin.ext (by rw [TauCeti.DynkinType.simpleIndex_val, TauCeti.DynkinType.typeDSimpleIndex_val])
    change (TauCeti.DynkinType.typeDRootEquiv n hn
      ⟨sj.1, by rw [← TauCeti.DynkinType.numRoots_D]; exact sj.2⟩).1 = _
    rw [hsj, TauCeti.DynkinType.typeDRootEquiv_apply_typeDSimpleIndex,
      TauCeti.DynkinType.typeDSimpleRoot_of_add_one_lt hn (by simp; omega)]
  have hp_si (k : Fin (TauCeti.DynkinType.D n).numRoots) :
      ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).pairing k si =
        (fromD k).1 ⟨0, by omega⟩ - (fromD k).1 ⟨1, by omega⟩ := by
    rw [hpair_d, hsi_vec, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]
  have hp_sj (k : Fin (TauCeti.DynkinType.D n).numRoots) :
      ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).pairing k sj =
        (fromD k).1 ⟨1, by omega⟩ - (fromD k).1 ⟨2, by omega⟩ := by
    rw [hpair_d, hsj_vec, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]
  have hsi_def : (TauCeti.DynkinType.D n).simpleIndex hv i0 = si := rfl
  have hsj_def : (TauCeti.DynkinType.D n).simpleIndex hv i1 = sj := rfl
  have hsingle_dot (p q : Fin n) :
      (Pi.single p (1 : ℤ)) ⬝ᵥ (Pi.single q (1 : ℤ)) = if p = q then 1 else 0 := by
    by_cases h : p = q <;> simp [h]
  let vecModel : (Fin (n - 3) × Bool) ⊕ Unit → TauCeti.DynkinType.TypeDRoot n
    | Sum.inl (k, sgn) => ⟨Pi.single ⟨2, by omega⟩ 1 +
        (if sgn then (1 : ℤ) else -1) • Pi.single ⟨k.1 + 3, by omega⟩ 1, by
      have hne : (⟨2, by omega⟩ : Fin n) ≠ ⟨k.1 + 3, by omega⟩ := by simp [Fin.ext_iff]
      cases sgn <;> simp [dotProduct_add, hne, hne.symm]⟩
    | Sum.inr () => ⟨Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1, by
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      simp [dotProduct_add, hne, hne.symm]⟩
  let V := (Fin (n - 3) × Bool) ⊕ Unit
  have hdot (u v : V) : (vecModel u).1 ⬝ᵥ (vecModel v).1 =
      match u, v with
      | Sum.inl (k₁, b₁), Sum.inl (k₂, b₂) =>
          1 + (if b₁ then (1 : ℤ) else -1) * (if b₂ then 1 else -1) * (if k₁ = k₂ then 1 else 0)
      | Sum.inr (), Sum.inr () => 2
      | _, _ => 0 := by
    rcases u with ⟨k₁, b₁⟩ | u' <;> rcases v with ⟨k₂, b₂⟩ | v'
    · have h1 : (⟨2, by omega⟩ : Fin n) ≠ ⟨k₁.1 + 3, by omega⟩ := by simp [Fin.ext_iff]
      have h2 : (⟨2, by omega⟩ : Fin n) ≠ ⟨k₂.1 + 3, by omega⟩ := by simp [Fin.ext_iff]
      have hk : (⟨k₁.1 + 3, by omega⟩ : Fin n) = ⟨k₂.1 + 3, by omega⟩ ↔ k₁ = k₂ := by
        simp [Fin.ext_iff]
      dsimp only [vecModel]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hsingle_dot, h1.symm, h2, hk, ↓reduceIte]
      by_cases hke : k₁ = k₂
      · subst hke; cases b₁ <;> cases b₂ <;> simp
      · simp [hke]
    · cases v'
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨k₁.1 + 3, by omega⟩ := by simp [Fin.ext_iff]
      have h11 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨k₁.1 + 3, by omega⟩ := by simp [Fin.ext_iff]
      dsimp only [vecModel]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, smul_eq_mul, hsingle_dot,
        h01.symm, h02.symm, h11.symm, h12.symm, ↓reduceIte, mul_zero, add_zero]
    · cases u'
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨k₂.1 + 3, by omega⟩ := by simp [Fin.ext_iff]
      have h11 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨k₂.1 + 3, by omega⟩ := by simp [Fin.ext_iff]
      dsimp only [vecModel]
      simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, hsingle_dot,
        h01, h02, h11, h12, ↓reduceIte, mul_zero, add_zero]
    · cases u'; cases v'
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      dsimp only [vecModel]
      simp only [add_dotProduct, dotProduct_add, hsingle_dot, h01, h01.symm, ↓reduceIte,
        add_zero, zero_add]
      norm_num
  have hp_u_si (u : V) :
      ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).pairing
        (toD (vecModel u)) si = 0 := by
    rw [hp_si, hfrom_to]
    rcases u with ⟨k, b'⟩ | u'
    · cases b' <;> simp [vecModel]
    · cases u'; simp [vecModel]
  have hp_u_sj (u : V) :
      ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).pairing
        (toD (vecModel u)) sj ≠ 0 := by
    rw [hp_sj, hfrom_to]
    rcases u with ⟨k, b'⟩ | u'
    · cases b' <;> simp [vecModel]
    · cases u'; simp [vecModel]
  let f : V → starDecompA L a b c := fun u ↦
    let x := toD (vecModel u)
    ⟨rootLine (.D n) ht hv x, mem_starDecompA_of_orth hS
      ((mem_rootLineSystem _ _ _ _).mpr ⟨x, rfl⟩)
      ((hoa x).mpr (hp_u_si u))
      (fun h ↦ hp_u_sj u ((hob x).mp h))
      (fun h ↦ by
        have h0 := (hoc x).mp h
        have hs0 : ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).pairing x si = 0 :=
          hp_u_si u
        rw [hsi_def, hsj_def] at h0
        rw [hs0, zero_add] at h0
        exact hp_u_sj u h0)⟩
  have hpair_f (u v : V) :
      ((TauCeti.DynkinType.D n).simplyConnectedRootDatum hv).pairing
        (toD (vecModel u)) (toD (vecModel v)) =
      (vecModel u).1 ⬝ᵥ (vecModel v).1 := by
    rw [hpair_d, hfrom_to, hfrom_to]
  have hf_inj : Function.Injective f := fun u v huv ↦ by_contra fun hne ↦ by
    have h12 : (1 : ℝ) = |(((vecModel u).1 ⬝ᵥ (vecModel v).1 : ℤ) : ℝ)| / 2 :=
      (by rw [huv, lineCosine_self] : lineCosine (f u).1 (f v).1 = 1).symm.trans (by
        change lineCosine (rootLine (.D n) ht hv (toD (vecModel u)))
          (rootLine (.D n) ht hv (toD (vecModel v))) = _
        rw [lineCosine_rootLine, hpair_f])
    rw [hdot] at h12
    rcases u with ⟨k₁, b₁⟩ | u' <;> rcases v with ⟨k₂, b₂⟩ | v'
    · by_cases hk : k₁ = k₂
      · subst hk; cases b₁ <;> cases b₂
        · exact hne rfl
        · simp only [↓reduceIte] at h12; norm_num at h12
        · simp only [↓reduceIte] at h12; norm_num at h12
        · exact hne rfl
      · cases b₁ <;> cases b₂ <;> simp only [hk, ↓reduceIte] at h12 <;> norm_num at h12
    · cases v'; norm_num at h12
    · cases u'; norm_num at h12
    · cases u'; cases v'; exact hne rfl
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨k, hk⟩ := (mem_rootLineSystem _ _ _ _).mp (mem_starDecompA.mp y.2).1
    have hoa_y := (hoa k).mp (hk ▸ (mem_starDecompA.mp y.2).2.2.2.2.1)
    have hob_y := mt (hob k).mpr (hk ▸ (mem_starDecompA.mp y.2).2.2.2.2.2.1)
    rw [hsi_def, hp_si] at hoa_y; rw [hsj_def, hp_sj] at hob_y
    let x := fromD k
    have hx01 : x.1 ⟨0, by omega⟩ = x.1 ⟨1, by omega⟩ := sub_eq_zero.mp hoa_y
    have hx12 : x.1 ⟨1, by omega⟩ ≠ x.1 ⟨2, by omega⟩ :=
      fun heq ↦ hob_y (sub_eq_zero.mpr heq)
    obtain ⟨i, j, hij, hx_form⟩ :=
      TauCeti.DynkinType.TypeDRoot.exists_eq_single_sub_or_add_or_neg_add x
    have hline_of (u : V) (hd : x.1 = (vecModel u).1 ∨ x.1 = -(vecModel u).1) : f u = y := by
      refine Subtype.ext (((lineCosine_eq_one_iff _ _).mp ?_).trans hk)
      change lineCosine (rootLine (.D n) ht hv (toD (vecModel u)))
        (rootLine (.D n) ht hv k) = 1
      rw [lineCosine_rootLine, hpair_d, hfrom_to]
      rcases hd with h | h
      · rw [← h, x.2]; norm_num
      · rw [h, dotProduct_neg, (vecModel u).2]; norm_num
    have hne_ij : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hi_lt : i.1 < n := i.isLt
    have hj_lt : j.1 < n := j.isLt
    rcases hx_form with hform | hform | hform
    · have h0 := congrFun hform ⟨0, by omega⟩; have h1 := congrFun hform ⟨1, by omega⟩
      have h2 := congrFun hform ⟨2, by omega⟩
      simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff] at h0 h1 h2
      have hge2 : 2 ≤ i.1 ∧ 2 ≤ j.1 ∧ (i.1 = 2 ∨ j.1 = 2) := by
        split_ifs at h0 h1 h2 <;> omega
      rcases hge2.2.2 with hi2 | hj2
      · have hj3 : 3 ≤ j.1 := by omega
        let u : V := Sum.inl (⟨j.1 - 3, by omega⟩, false)
        refine ⟨u, hline_of u (.inl ?_)⟩
        rw [hform, show i = ⟨2, by omega⟩ from Fin.ext hi2,
          show j = ⟨j.1 - 3 + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [u, vecModel, sub_eq_add_neg]
      · have hi3 : 3 ≤ i.1 := by omega
        let u : V := Sum.inl (⟨i.1 - 3, by omega⟩, false)
        refine ⟨u, hline_of u (.inr ?_)⟩
        rw [hform, show j = ⟨2, by omega⟩ from Fin.ext hj2,
          show i = ⟨i.1 - 3 + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [u, vecModel]; abel
    · have h0 := congrFun hform ⟨0, by omega⟩; have h1 := congrFun hform ⟨1, by omega⟩
      have h2 := congrFun hform ⟨2, by omega⟩
      simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff] at h0 h1 h2
      have hcases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
          (2 ≤ i.1 ∧ 2 ≤ j.1 ∧ (i.1 = 2 ∨ j.1 = 2)) := by
        split_ifs at h0 h1 h2 <;> omega
      rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩ | ⟨_, _, hi2 | hj2⟩
      · refine ⟨Sum.inr (), hline_of (Sum.inr ()) (.inl ?_)⟩
        rw [hform, show i = ⟨0, by omega⟩ from Fin.ext hi0,
          show j = ⟨1, by omega⟩ from Fin.ext hj1]
      · refine ⟨Sum.inr (), hline_of (Sum.inr ()) (.inl ?_)⟩
        rw [hform, show i = ⟨1, by omega⟩ from Fin.ext hi1,
          show j = ⟨0, by omega⟩ from Fin.ext hj0, add_comm]
      · have hj3 : 3 ≤ j.1 := by omega
        let u : V := Sum.inl (⟨j.1 - 3, by omega⟩, true)
        refine ⟨u, hline_of u (.inl ?_)⟩
        rw [hform, show i = ⟨2, by omega⟩ from Fin.ext hi2,
          show j = ⟨j.1 - 3 + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [u, vecModel]
      · have hi3 : 3 ≤ i.1 := by omega
        let u : V := Sum.inl (⟨i.1 - 3, by omega⟩, true)
        refine ⟨u, hline_of u (.inl ?_)⟩
        rw [hform, show j = ⟨2, by omega⟩ from Fin.ext hj2,
          show i = ⟨i.1 - 3 + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [u, vecModel, add_comm]
    · have h0 := congrFun hform ⟨0, by omega⟩; have h1 := congrFun hform ⟨1, by omega⟩
      have h2 := congrFun hform ⟨2, by omega⟩
      simp only [Pi.neg_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff] at h0 h1 h2
      have hcases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
          (2 ≤ i.1 ∧ 2 ≤ j.1 ∧ (i.1 = 2 ∨ j.1 = 2)) := by
        split_ifs at h0 h1 h2 <;> omega
      rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩ | ⟨_, _, hi2 | hj2⟩
      · refine ⟨Sum.inr (), hline_of (Sum.inr ()) (.inr ?_)⟩
        rw [hform, show i = ⟨0, by omega⟩ from Fin.ext hi0,
          show j = ⟨1, by omega⟩ from Fin.ext hj1]
      · refine ⟨Sum.inr (), hline_of (Sum.inr ()) (.inr ?_)⟩
        rw [hform, show i = ⟨1, by omega⟩ from Fin.ext hi1,
          show j = ⟨0, by omega⟩ from Fin.ext hj0, add_comm]
      · have hj3 : 3 ≤ j.1 := by omega
        let u : V := Sum.inl (⟨j.1 - 3, by omega⟩, true)
        refine ⟨u, hline_of u (.inr ?_)⟩
        rw [hform, show i = ⟨2, by omega⟩ from Fin.ext hi2,
          show j = ⟨j.1 - 3 + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [u, vecModel]
      · have hi3 : 3 ≤ i.1 := by omega
        let u : V := Sum.inl (⟨i.1 - 3, by omega⟩, true)
        refine ⟨u, hline_of u (.inr ?_)⟩
        rw [hform, show j = ⟨2, by omega⟩ from Fin.ext hj2,
          show i = ⟨i.1 - 3 + 3, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [u, vecModel, add_comm]
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨({ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ } :
    cocktailPartyPlusIso (n - 3) ≃g nonOrthGraph (starDecompA L a b c)).symm⟩
  rw [nonOrthGraph_adj]
  have hadj_iff : (f u ≠ f v ∧ ¬ LineOrthogonal (f u).1 (f v).1) ↔
      (cocktailPartyPlusIso (n - 3)).Adj u v := by
    have hno : ¬ LineOrthogonal (f u).1 (f v).1 ↔ (vecModel u).1 ⬝ᵥ (vecModel v).1 ≠ 0 := by
      change ¬ LineOrthogonal (rootLine (.D n) ht hv (toD (vecModel u)))
        (rootLine (.D n) ht hv (toD (vecModel v))) ↔ _
      rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, inner_rootVec_rootVec, hpair_f]
      exact Int.cast_ne_zero
    rw [hno, hdot]
    rcases u with ⟨k₁, b₁⟩ | u' <;> rcases v with ⟨k₂, b₂⟩ | v'
    · simp only [cocktailPartyPlusIso_adj_inl_inl]
      constructor
      · rintro ⟨hne, hd⟩ hk; subst hk; cases b₁ <;> cases b₂
        · exact hne rfl
        · norm_num at hd
        · norm_num at hd
        · exact hne rfl
      · intro hk
        refine ⟨fun h ↦ hk (congrArg Prod.fst (Sum.inl.inj (@hf_inj (Sum.inl (k₁, b₁))
          (Sum.inl (k₂, b₂)) h))), ?_⟩
        simp [hk]
    · cases v'; simp
    · cases u'; simp
    · cases u'; cases v'
      exact ⟨fun ⟨h, _⟩ ↦ absurd rfl h,
        fun h ↦ absurd h (not_cocktailPartyPlusIso_adj_inr_right (n - 3) (Sum.inr ()) ())⟩
  change (f u ≠ f v ∧ ¬ LineOrthogonal (f u).1 (f v).1) ↔ _
  exact hadj_iff

private lemma eSeries_starDecompA_has_orth_pair (t : TauCeti.DynkinType)
    (ht : t.IsSimplyLaced) (hv : t.Valid) (h6 : 6 ≤ t.rank)
    (hE : ∀ i j : Fin 6, t.cartanMatrix ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
      CartanMatrix.E 6 i j) :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))
    let L := rootLineSystem t ht hv
    ∃ a b c : ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
        ∃ u₁ u₂ : starDecompA L a b c, u₁ ≠ u₂ ∧
          ¬ (nonOrthGraph (starDecompA L a b c)).Adj u₁ u₂ := by
  classical
  intro _ L
  let P := t.simplyConnectedRootDatum hv
  let s : Fin 6 → Fin t.numRoots := fun i ↦ t.simpleIndex hv ⟨i.1, by omega⟩
  have hE_ij (i j : Fin 6) :
      t.cartanMatrix ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = CartanMatrix.E 6 i j := hE i j
  have hcart02 : t.cartanMatrix ⟨0, by omega⟩ ⟨2, by omega⟩ = -1 := by
    simpa using (hE 0 2).trans (by rw [CartanMatrix.E_six_eq]; decide)
  obtain ⟨hS, hsub, hoa, hob, hoc⟩ := star_of_simple_adj t ht hv hcart02
  let a := rootLine t ht hv (s 0)
  let b := rootLine t ht hv (s 2)
  let c := rootLine t ht hv (P.reflectionPerm (s 0) (s 2))
  let e : Fin 6 → EuclideanSpace ℝ (Fin t.rank) := fun i ↦ rootVec t ht hv (s i)
  have he_in (i j : Fin 6) : ⟪e i, e j⟫_ℝ = (CartanMatrix.E 6 i j : ℝ) := by
    dsimp [e, s]; rw [inner_rootVec_rootVec, t.pairing_simpleIndex hv, hE i j]
  have he_p (i : Fin 6) (k : Fin t.numRoots) :
      (P.pairing (s i) k : ℝ) = ⟪e i, rootVec t ht hv k⟫_ℝ :=
    (inner_rootVec_rootVec t ht hv (s i) k).symm
  let step {v : EuclideanSpace ℝ (Fin t.rank)} (i : Fin 6) (k : Fin t.numRoots)
      (hv' : rootVec t ht hv k = v) (hin : ⟪e i, v⟫_ℝ = -1) :
      rootVec t ht hv (P.reflectionPerm (s i) k) = v + e i := by
    have hp : P.pairing (s i) k = -1 := by
      exact_mod_cast (by rw [he_p, hv', hin] : (P.pairing (s i) k : ℝ) = -1)
    rw [rootVec_reflectionPerm, hp]
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul, sub_neg_eq_add, hv']
    rw [add_comm]
  let k₁ := P.reflectionPerm (s 3) (s 1)
  have hv₁ : rootVec t ht hv k₁ = e 1 + e 3 :=
    step 3 (s 1) rfl (by rw [he_in 3 1, CartanMatrix.E_six_eq]; norm_num)
  let k₂ := P.reflectionPerm (s 2) k₁
  have hv₂ : rootVec t ht hv k₂ = e 1 + e 2 + e 3 := by
    rw [show e 1 + e 2 + e 3 = (e 1 + e 3) + e 2 by abel]
    exact step 2 k₁ hv₁ (by
      rw [inner_add_right, he_in 2 1, he_in 2 3, CartanMatrix.E_six_eq]; norm_num)
  let k₃ := P.reflectionPerm (s 4) k₂
  have hv₃ : rootVec t ht hv k₃ = e 1 + e 2 + e 3 + e 4 :=
    step 4 k₂ hv₂ (by
      rw [inner_add_right, inner_add_right, he_in 4 1, he_in 4 2, he_in 4 3,
        CartanMatrix.E_six_eq]; norm_num)
  let k₄ := P.reflectionPerm (s 3) k₃
  have hv₄ : rootVec t ht hv k₄ = e 1 + e 2 + (2 : ℝ) • e 3 + e 4 := by
    rw [show e 1 + e 2 + (2 : ℝ) • e 3 + e 4 = (e 1 + e 2 + e 3 + e 4) + e 3 by module]
    exact step 3 k₃ hv₃ (by
      rw [inner_add_right, inner_add_right, inner_add_right, he_in 3 1, he_in 3 2,
        he_in 3 3, he_in 3 4, CartanMatrix.E_six_eq]; norm_num)
  let k₅ := P.reflectionPerm (s 0) k₄
  have hv₅ : rootVec t ht hv k₅ = e 0 + e 1 + e 2 + (2 : ℝ) • e 3 + e 4 := by
    rw [show e 0 + e 1 + e 2 + (2 : ℝ) • e 3 + e 4 = (e 1 + e 2 + (2 : ℝ) • e 3 + e 4) + e 0 by
      module]
    exact step 0 k₄ hv₄ (by
      rw [inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right,
        he_in 0 1, he_in 0 2, he_in 0 3, he_in 0 4, CartanMatrix.E_six_eq]; norm_num)
  let k₆ := P.reflectionPerm (s 2) k₅
  have hv₆ : rootVec t ht hv k₆ = e 0 + e 1 + (2 : ℝ) • e 2 + (2 : ℝ) • e 3 + e 4 := by
    rw [show e 0 + e 1 + (2 : ℝ) • e 2 + (2 : ℝ) • e 3 + e 4 =
      (e 0 + e 1 + e 2 + (2 : ℝ) • e 3 + e 4) + e 2 by module]
    exact step 2 k₅ hv₅ (by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        real_inner_smul_right, he_in 2 0, he_in 2 1, he_in 2 2, he_in 2 3, he_in 2 4,
        CartanMatrix.E_six_eq]; norm_num)
  have h30 : CartanMatrix.E 6 3 0 = 0 := by rw [CartanMatrix.E_six_eq]; decide
  have h32 : CartanMatrix.E 6 3 2 = -1 := by rw [CartanMatrix.E_six_eq]; decide
  have hu₁ : rootLine t ht hv (s 3) ∈ starDecompA L a b c := mem_starDecompA_of_orth hS
    ((mem_rootLineSystem _ _ _ _).mpr ⟨s 3, rfl⟩)
    ((hoa (s 3)).mpr (by
      have hp : (P.pairing (s 3) (s 0) : ℝ) = 0 := by
        rw [← inner_rootVec_rootVec t ht hv]; exact (he_in 3 0).trans (by rw [h30]; norm_num)
      exact_mod_cast hp))
    (fun h ↦ by
      have h0 : (P.pairing (s 3) (s 2) : ℝ) = 0 := by exact_mod_cast (hob (s 3)).mp h
      rw [← inner_rootVec_rootVec t ht hv] at h0
      have h1 : (CartanMatrix.E 6 3 2 : ℝ) = 0 := (he_in 3 2).symm.trans h0
      rw [h32] at h1; revert h1; norm_num)
    (fun h ↦ by
      have h0 : (P.pairing (s 3) (s 0) : ℝ) + (P.pairing (s 3) (s 2) : ℝ) = 0 := by
        exact_mod_cast (hoc (s 3)).mp h
      rw [← inner_rootVec_rootVec t ht hv, ← inner_rootVec_rootVec t ht hv] at h0
      have h1 : (CartanMatrix.E 6 3 0 : ℝ) + CartanMatrix.E 6 3 2 = 0 :=
        by rw [← he_in 3 0, ← he_in 3 2]; exact h0
      rw [h30, h32] at h1; revert h1; norm_num)
  have hk₆_p (i : Fin 6) : ⟪rootVec t ht hv k₆, e i⟫_ℝ =
      (CartanMatrix.E 6 0 i + CartanMatrix.E 6 1 i + 2 * CartanMatrix.E 6 2 i +
        2 * CartanMatrix.E 6 3 i + CartanMatrix.E 6 4 i : ℤ) := by
    rw [hv₆, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, he_in 0 i, he_in 1 i, he_in 2 i,
      he_in 3 i, he_in 4 i]
    push_cast; ring
  have hk₆_pair (i : Fin 6) : (P.pairing k₆ (s i) : ℝ) =
      (CartanMatrix.E 6 0 i + CartanMatrix.E 6 1 i + 2 * CartanMatrix.E 6 2 i +
        2 * CartanMatrix.E 6 3 i + CartanMatrix.E 6 4 i : ℤ) := by
    rw [← inner_rootVec_rootVec t ht hv k₆ (s i)]; exact hk₆_p i
  have hu₂ : rootLine t ht hv k₆ ∈ starDecompA L a b c := mem_starDecompA_of_orth hS
    ((mem_rootLineSystem _ _ _ _).mpr ⟨k₆, rfl⟩)
    ((hoa k₆).mpr (by
      exact_mod_cast (by rw [hk₆_pair 0, CartanMatrix.E_six_eq]; norm_num :
        (P.pairing k₆ (s 0) : ℝ) = 0)))
    (fun h ↦ by
      have h0 : (P.pairing k₆ (s 2) : ℝ) = 0 := by exact_mod_cast (hob k₆).mp h
      rw [hk₆_pair 2, CartanMatrix.E_six_eq] at h0; revert h0; norm_num)
    (fun h ↦ by
      have h0 : (P.pairing k₆ (s 0) : ℝ) + (P.pairing k₆ (s 2) : ℝ) = 0 := by
        exact_mod_cast (hoc k₆).mp h
      rw [hk₆_pair 0, hk₆_pair 2, CartanMatrix.E_six_eq] at h0; revert h0; norm_num)
  have horth12 : LineOrthogonal (rootLine t ht hv (s 3)) (rootLine t ht hv k₆) := by
    rw [rootLine_apply, rootLine_apply, lineOrthogonal_mk, real_inner_comm,
      show rootVec t ht hv (s 3) = e 3 from rfl, hk₆_p 3, CartanMatrix.E_six_eq]
    norm_num
  have hne12 : (⟨rootLine t ht hv (s 3), hu₁⟩ : starDecompA L a b c) ≠
      ⟨rootLine t ht hv k₆, hu₂⟩ := fun h ↦ by
    have heq : rootLine t ht hv (s 3) = rootLine t ht hv k₆ := congrArg Subtype.val h
    rw [heq] at horth12
    exact not_lineOrthogonal_self _ horth12
  exact ⟨a, b, c, hS, hsub, ⟨_, hu₁⟩, ⟨_, hu₂⟩, hne12, fun hadj ↦
    ((nonOrthGraph_adj _ _ _).mp hadj).2 horth12⟩

private lemma eSeries_elim_top_cp_srg {t : TauCeti.DynkinType}
    (ht : t.IsSimplyLaced) (hv : t.Valid)
    [DecidableEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))]
    {a b c : ℙ ℝ (EuclideanSpace ℝ (Fin t.rank))}
    (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ rootLineSystem t ht hv)
    (u₁ u₂ : starDecompA (rootLineSystem t ht hv) a b c)
    (hne12 : u₁ ≠ u₂)
    (hnad12 : ¬ (nonOrthGraph (starDecompA (rootLineSystem t ht hv) a b c)).Adj u₁ u₂) :
    let L := rootLineSystem t ht hv
    (Nonempty (nonOrthGraph (starDecompA L a b c) ≃g
      (⊤ : SimpleGraph (Fin (starDecompA L a b c).card))) → False) ∧
    (∀ m : ℕ, 1 ≤ m →
      Nonempty (nonOrthGraph (starDecompA L a b c) ≃g cocktailPartyPlusIso m) →
      t.numRoots / 2 = (m + 3) * (m + 2) ∧ t.rank = m + 3) ∧
    (∀ {V : Type} [Fintype V] {G : SimpleGraph V} (k : ℕ),
      Fintype.card V = k →
      Nonempty (nonOrthGraph (starDecompA L a b c) ≃g G) →
      3 + 3 * k ≤ t.numRoots / 2) := by
  classical
  intro L
  have hL := isStarClosed_rootLineSystem t ht hv
  have hInd := isIndecomposable_rootLineSystem t ht hv
  refine ⟨fun ⟨etop⟩ ↦ absurd (etop.map_rel_iff.mp ((SimpleGraph.top_adj _ _).mpr
      (etop.injective.ne hne12))) hnad12,
    fun m hm ⟨ecp⟩ ↦ ?_, fun k hcard ⟨eg⟩ ↦ ?_⟩
  · obtain ⟨aD, bD, cD, hSD, hsubD, ⟨eD⟩⟩ := rootLineSystem_D_starDecompA_iso (m + 3) (by omega)
    have hiso : LineSystemIso L (rootLineSystem (.D (m + 3))
        (TauCeti.DynkinType.isSimplyLaced_D (m + 3))
        (TauCeti.DynkinType.valid_D.mpr (by omega))) :=
      lineSystem_iso_of_starDecompA_iso hL hInd hS hsub
        (isStarClosed_rootLineSystem (.D (m + 3)) _ _)
        (isIndecomposable_rootLineSystem (.D (m + 3)) _ _)
        hSD hsubD (ecp.trans eD.symm)
    have hc := lineSystemIso_card hiso
    have hf := lineSystemIso_finrank hiso
    rw [card_rootLineSystem, card_rootLineSystem] at hc
    rw [finrank_lineSpan_rootLineSystem, finrank_lineSpan_rootLineSystem] at hf
    simp only [TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.rank_D] at hc hf
    have hdiv : 2 * (m + 3) * (m + 3 - 1) / 2 = (m + 3) * (m + 2) := by
      rw [show m + 3 - 1 = m + 2 by omega, Nat.mul_assoc]
      exact Nat.mul_div_right _ (by decide)
    exact ⟨hc.trans hdiv, hf⟩
  · have hbd := card_starDecompA_bound hL hS hsub
    have hcA : (starDecompA L a b c).card = k := by
      rw [← Fintype.card_coe (starDecompA L a b c), Fintype.card_congr eg.toEquiv, hcard]
    have hcL : L.card = t.numRoots / 2 := card_rootLineSystem t ht hv
    rw [hcA, hcL] at hbd; omega

private lemma eSeries_elim_of_iso {t t' : TauCeti.DynkinType}
    (ht : t.IsSimplyLaced) (hv : t.Valid) (ht' : t'.IsSimplyLaced) (hv' : t'.Valid)
    [DecidableEq (ℙ ℝ (EuclideanSpace ℝ (Fin t.rank)))]
    [DecidableEq (ℙ ℝ (EuclideanSpace ℝ (Fin t'.rank)))]
    {a b c : ℙ ℝ (EuclideanSpace ℝ (Fin t.rank))}
    (hS : IsStar {a, b, c}) (hsub : {a, b, c} ⊆ rootLineSystem t ht hv)
    {a' b' c' : ℙ ℝ (EuclideanSpace ℝ (Fin t'.rank))}
    (hS' : IsStar {a', b', c'}) (hsub' : {a', b', c'} ⊆ rootLineSystem t' ht' hv')
    {V : Type} {G : SimpleGraph V}
    (hisoG : Nonempty (nonOrthGraph (starDecompA (rootLineSystem t ht hv) a b c) ≃g G))
    (hisoG' : Nonempty (nonOrthGraph (starDecompA (rootLineSystem t' ht' hv') a' b' c') ≃g G))
    (hne : t.numRoots / 2 ≠ t'.numRoots / 2) : False := by
  obtain ⟨e⟩ := hisoG; obtain ⟨e'⟩ := hisoG'
  have hiso := lineSystem_iso_of_starDecompA_iso
    (isStarClosed_rootLineSystem t ht hv) (isIndecomposable_rootLineSystem t ht hv) hS hsub
    (isStarClosed_rootLineSystem t' ht' hv') (isIndecomposable_rootLineSystem t' ht' hv')
    hS' hsub' (e.trans e'.symm)
  have hc := lineSystemIso_card hiso
  rw [card_rootLineSystem, card_rootLineSystem] at hc
  exact hne hc

theorem rootLineSystem_E6_starDecompA_iso :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E6.rank)))
    let ht := TauCeti.DynkinType.isSimplyLaced_E6
    let hv := TauCeti.DynkinType.valid_E6
    let L := rootLineSystem .E6 ht hv
    ∃ a b c : ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E6.rank)),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
        Nonempty (nonOrthGraph (starDecompA L a b c) ≃g grid3x3Graph) := by
  classical
  intro _ ht hv L
  obtain ⟨a, b, c, hS, hsub, u₁, u₂, hne12, hnad12⟩ :=
    eSeries_starDecompA_has_orth_pair .E6 ht hv (by simp) fun i j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E6]; rfl
  refine ⟨a, b, c, hS, hsub, ?_⟩
  have hE := eSeries_elim_top_cp_srg ht hv hS hsub u₁ u₂ hne12 hnad12
  rcases (classify_nonOrthGraph_decompA (isStarClosed_rootLineSystem .E6 ht hv)
      hS hsub).1 with htop | ⟨m, hm, hcp⟩ | hg | hs | hsc
  · exact absurd htop hE.1
  · obtain ⟨hc, hf⟩ := hE.2.1 m hm hcp
    rw [TauCeti.DynkinType.numRoots_E6] at hc
    rw [TauCeti.DynkinType.rank_E6] at hf
    have hm3 : m = 3 := by omega
    subst hm3; norm_num at hc
  · exact hg
  · exfalso; have hbd := hE.2.2 15 (by decide) hs
    rw [TauCeti.DynkinType.numRoots_E6] at hbd; omega
  · exfalso; have hbd := hE.2.2 27 (by decide) hsc
    rw [TauCeti.DynkinType.numRoots_E6] at hbd; omega

theorem rootLineSystem_E7_starDecompA_iso :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank)))
    let ht := TauCeti.DynkinType.isSimplyLaced_E7
    let hv := TauCeti.DynkinType.valid_E7
    let L := rootLineSystem .E7 ht hv
    ∃ a b c : ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E7.rank)),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
        Nonempty (nonOrthGraph (starDecompA L a b c) ≃g srg15Graph) := by
  classical
  intro _ ht hv L
  obtain ⟨a, b, c, hS, hsub, u₁, u₂, hne12, hnad12⟩ :=
    eSeries_starDecompA_has_orth_pair .E7 ht hv (by simp) fun i j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E7]
      change CartanMatrix.E 7 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = CartanMatrix.E 6 i j
      rw [CartanMatrix.E_seven_eq, CartanMatrix.E_six_eq]
      fin_cases i <;> fin_cases j <;> decide
  refine ⟨a, b, c, hS, hsub, ?_⟩
  have hE := eSeries_elim_top_cp_srg ht hv hS hsub u₁ u₂ hne12 hnad12
  rcases (classify_nonOrthGraph_decompA (isStarClosed_rootLineSystem .E7 ht hv)
      hS hsub).1 with htop | ⟨m, hm, hcp⟩ | hg | hs | hsc
  · exact absurd htop hE.1
  · obtain ⟨hc, hf⟩ := hE.2.1 m hm hcp
    rw [TauCeti.DynkinType.numRoots_E7] at hc
    rw [TauCeti.DynkinType.rank_E7] at hf
    have hm4 : m = 4 := by omega
    subst hm4; norm_num at hc
  · exfalso
    obtain ⟨a6, b6, c6, hS6, hsub6, h6⟩ := rootLineSystem_E6_starDecompA_iso
    exact eSeries_elim_of_iso ht hv _ _ hS hsub hS6 hsub6 hg h6 (by
      rw [TauCeti.DynkinType.numRoots_E7, TauCeti.DynkinType.numRoots_E6]; decide)
  · exact hs
  · exfalso; have hbd := hE.2.2 27 (by decide) hsc
    rw [TauCeti.DynkinType.numRoots_E7] at hbd; omega

theorem rootLineSystem_E8_starDecompA_iso :
    let _ := Classical.decEq (ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E8.rank)))
    let ht := TauCeti.DynkinType.isSimplyLaced_E8
    let hv := TauCeti.DynkinType.valid_E8
    let L := rootLineSystem .E8 ht hv
    ∃ a b c : ℙ ℝ (EuclideanSpace ℝ (Fin TauCeti.DynkinType.E8.rank)),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
        Nonempty (nonOrthGraph (starDecompA L a b c) ≃g schlafliGraphᶜ) := by
  classical
  intro _ ht hv L
  obtain ⟨a, b, c, hS, hsub, u₁, u₂, hne12, hnad12⟩ :=
    eSeries_starDecompA_has_orth_pair .E8 ht hv (by simp) fun i j ↦ by
      rw [TauCeti.DynkinType.cartanMatrix_E8]
      change CartanMatrix.E 8 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = CartanMatrix.E 6 i j
      rw [CartanMatrix.E_eight_eq, CartanMatrix.E_six_eq]
      fin_cases i <;> fin_cases j <;> decide
  refine ⟨a, b, c, hS, hsub, ?_⟩
  have hE := eSeries_elim_top_cp_srg ht hv hS hsub u₁ u₂ hne12 hnad12
  rcases (classify_nonOrthGraph_decompA (isStarClosed_rootLineSystem .E8 ht hv)
      hS hsub).1 with htop | ⟨m, hm, hcp⟩ | hg | hs | hsc
  · exact absurd htop hE.1
  · obtain ⟨hc, hf⟩ := hE.2.1 m hm hcp
    rw [TauCeti.DynkinType.numRoots_E8] at hc
    rw [TauCeti.DynkinType.rank_E8] at hf
    have hm5 : m = 5 := by omega
    subst hm5; norm_num at hc
  · exfalso
    obtain ⟨a6, b6, c6, hS6, hsub6, h6⟩ := rootLineSystem_E6_starDecompA_iso
    exact eSeries_elim_of_iso ht hv _ _ hS hsub hS6 hsub6 hg h6 (by
      rw [TauCeti.DynkinType.numRoots_E8, TauCeti.DynkinType.numRoots_E6]; decide)
  · exfalso
    obtain ⟨a7, b7, c7, hS7, hsub7, h7⟩ := rootLineSystem_E7_starDecompA_iso
    exact eSeries_elim_of_iso ht hv _ _ hS hsub hS7 hsub7 hs h7 (by
      rw [TauCeti.DynkinType.numRoots_E8, TauCeti.DynkinType.numRoots_E7]; decide)
  · exact hsc

end RootLineDecompA

/-! ### 3. Main Theorem 2.2 (`starclosedclassification`) and Uniqueness -/

section Theorem22

theorem eq_of_lineSystemIso_rootLineSystem {t₁ t₂ : TauCeti.DynkinType}
    (ht₁ : t₁.IsSimplyLaced) (hv₁ : t₁.Valid) (ht₂ : t₂.IsSimplyLaced) (hv₂ : t₂.Valid)
    (hiso : LineSystemIso (rootLineSystem t₁ ht₁ hv₁) (rootLineSystem t₂ ht₂ hv₂)) :
    t₁ = t₂ := by
  have hc := lineSystemIso_card hiso
  have hf := lineSystemIso_finrank hiso
  rw [card_rootLineSystem, card_rootLineSystem] at hc
  rw [finrank_lineSpan_rootLineSystem, finrank_lineSpan_rootLineSystem] at hf
  cases t₁ with
  | B _ | C _ | F4 | G2 => simp at ht₁
  | A n₁ =>
    have hn₁ : 1 ≤ n₁ := TauCeti.DynkinType.valid_A.mp hv₁
    cases t₂ with
    | B _ | C _ | F4 | G2 => simp at ht₂
    | A n₂ =>
      simp only [TauCeti.DynkinType.rank_A] at hf
      exact congrArg TauCeti.DynkinType.A hf
    | D n₂ =>
      have hn₂ : 4 ≤ n₂ := TauCeti.DynkinType.valid_D.mp hv₂
      simp only [TauCeti.DynkinType.numRoots_A, TauCeti.DynkinType.numRoots_D,
        TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_D] at hc hf
      subst hf
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn₂
      have hdiv : 2 * (4 + k) * (4 + k - 1) / 2 = (4 + k) * (3 + k) := by
        rw [show 4 + k - 1 = 3 + k by omega, Nat.mul_assoc]
        exact Nat.mul_div_right _ (by decide)
      rw [hdiv] at hc
      have hle : 2 * ((4 + k) * (4 + k + 1) / 2) ≤ (4 + k) * (4 + k + 1) :=
        Nat.mul_div_le _ 2
      rw [hc] at hle
      nlinarith
    | E6 =>
      simp only [TauCeti.DynkinType.numRoots_A, TauCeti.DynkinType.numRoots_E6,
        TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_E6] at hc hf
      subst hf; norm_num at hc
    | E7 =>
      simp only [TauCeti.DynkinType.numRoots_A, TauCeti.DynkinType.numRoots_E7,
        TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_E7] at hc hf
      subst hf; norm_num at hc
    | E8 =>
      simp only [TauCeti.DynkinType.numRoots_A, TauCeti.DynkinType.numRoots_E8,
        TauCeti.DynkinType.rank_A, TauCeti.DynkinType.rank_E8] at hc hf
      subst hf; norm_num at hc
  | D n₁ =>
    have hn₁ : 4 ≤ n₁ := TauCeti.DynkinType.valid_D.mp hv₁
    cases t₂ with
    | B _ | C _ | F4 | G2 => simp at ht₂
    | A n₂ =>
      have hn₂ : 1 ≤ n₂ := TauCeti.DynkinType.valid_A.mp hv₂
      simp only [TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_A,
        TauCeti.DynkinType.rank_D, TauCeti.DynkinType.rank_A] at hc hf
      subst hf
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn₁
      have hdiv : 2 * (4 + k) * (4 + k - 1) / 2 = (4 + k) * (3 + k) := by
        rw [show 4 + k - 1 = 3 + k by omega, Nat.mul_assoc]
        exact Nat.mul_div_right _ (by decide)
      rw [hdiv] at hc
      have hle : 2 * ((4 + k) * (4 + k + 1) / 2) ≤ (4 + k) * (4 + k + 1) :=
        Nat.mul_div_le _ 2
      rw [← hc] at hle
      nlinarith
    | D n₂ =>
      simp only [TauCeti.DynkinType.rank_D] at hf
      exact congrArg TauCeti.DynkinType.D hf
    | E6 =>
      simp only [TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_E6,
        TauCeti.DynkinType.rank_D, TauCeti.DynkinType.rank_E6] at hc hf
      subst hf; norm_num at hc
    | E7 =>
      simp only [TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_E7,
        TauCeti.DynkinType.rank_D, TauCeti.DynkinType.rank_E7] at hc hf
      subst hf; norm_num at hc
    | E8 =>
      simp only [TauCeti.DynkinType.numRoots_D, TauCeti.DynkinType.numRoots_E8,
        TauCeti.DynkinType.rank_D, TauCeti.DynkinType.rank_E8] at hc hf
      subst hf; norm_num at hc
  | E6 =>
    cases t₂ with
    | B _ | C _ | F4 | G2 => simp at ht₂
    | A n₂ =>
      simp only [TauCeti.DynkinType.numRoots_E6, TauCeti.DynkinType.numRoots_A,
        TauCeti.DynkinType.rank_E6, TauCeti.DynkinType.rank_A] at hc hf
      subst hf; norm_num at hc
    | D n₂ =>
      simp only [TauCeti.DynkinType.numRoots_E6, TauCeti.DynkinType.numRoots_D,
        TauCeti.DynkinType.rank_E6, TauCeti.DynkinType.rank_D] at hc hf
      subst hf; norm_num at hc
    | E6 => rfl
    | E7 => simp at hf
    | E8 => simp at hf
  | E7 =>
    cases t₂ with
    | B _ | C _ | F4 | G2 => simp at ht₂
    | A n₂ =>
      simp only [TauCeti.DynkinType.numRoots_E7, TauCeti.DynkinType.numRoots_A,
        TauCeti.DynkinType.rank_E7, TauCeti.DynkinType.rank_A] at hc hf
      subst hf; norm_num at hc
    | D n₂ =>
      simp only [TauCeti.DynkinType.numRoots_E7, TauCeti.DynkinType.numRoots_D,
        TauCeti.DynkinType.rank_E7, TauCeti.DynkinType.rank_D] at hc hf
      subst hf; norm_num at hc
    | E6 => simp at hf
    | E7 => rfl
    | E8 => simp at hf
  | E8 =>
    cases t₂ with
    | B _ | C _ | F4 | G2 => simp at ht₂
    | A n₂ =>
      simp only [TauCeti.DynkinType.numRoots_E8, TauCeti.DynkinType.numRoots_A,
        TauCeti.DynkinType.rank_E8, TauCeti.DynkinType.rank_A] at hc hf
      subst hf; norm_num at hc
    | D n₂ =>
      simp only [TauCeti.DynkinType.numRoots_E8, TauCeti.DynkinType.numRoots_D,
        TauCeti.DynkinType.rank_E8, TauCeti.DynkinType.rank_D] at hc hf
      subst hf; norm_num at hc
    | E6 => simp at hf
    | E7 => simp at hf
    | E8 => rfl

/-- **Theorem 2.2 (`starclosedclassification`)**: Every nonempty finite indecomposable star-closed
line system `L` is either a single line isometric to `A₁` (containing no star), or is the
star-closure `S ∪ starDecompA L a b c` of a star `S = {a, b, c} ⊆ L` and a star-free set
`A = starDecompA L a b c` representing its non-orthogonality graph `G` with maximal independent
sets forming a generalized quadrangle, falling into one of the five families:
(a) `Aₙ` (`2 ≤ n`) for `G ≃g K_{n-2}`,
(b) `Dₙ` (`4 ≤ n`) for `G ≃g CP(n-3) ⊔ K₁`,
(c) `E₆` for `G ≃g grid3x3Graph` (`srg(9, 4, 1, 2)`),
(d) `E₇` for `G ≃g srg15Graph` (`srg(15, 8, 4, 4)`),
(e) `E₈` for `G ≃g schlafliGraphᶜ` (`srg(27, 16, 10, 8)`). -/
theorem theorem2_2_starclosed_classification {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [DecidableEq (ℙ ℝ E)] {L : Finset (ℙ ℝ E)}
    (hne : L.Nonempty) (hL : IsStarClosed L) (hInd : IsIndecomposable L) :
    (L.card = 1 ∧ IsStarFree L ∧
      LineSystemIso L (rootLineSystem (.A 1) (TauCeti.DynkinType.isSimplyLaced_A 1)
        (TauCeti.DynkinType.valid_A.mpr le_rfl))) ∨
    (∃ (n : ℕ) (hn : 2 ≤ n) (a b c : ℙ ℝ E),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
      L = starClosure ({a, b, c} ∪ starDecompA L a b c) ∧
      IsStarFree (starDecompA L a b c) ∧
      RepresentsGraph (starDecompA L a b c) (nonOrthGraph (starDecompA L a b c)) ∧
      Nonempty (nonOrthGraph (starDecompA L a b c) ≃g (⊤ : SimpleGraph (Fin (n - 2)))) ∧
      LineSystemIso L (rootLineSystem (.A n) (TauCeti.DynkinType.isSimplyLaced_A n)
        (TauCeti.DynkinType.valid_A.mpr (by omega)))) ∨
    (∃ (n : ℕ) (hn : 4 ≤ n) (a b c : ℙ ℝ E),
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
      L = starClosure ({a, b, c} ∪ starDecompA L a b c) ∧
      IsStarFree (starDecompA L a b c) ∧
      RepresentsGraph (starDecompA L a b c) (nonOrthGraph (starDecompA L a b c)) ∧
      Nonempty (nonOrthGraph (starDecompA L a b c) ≃g cocktailPartyPlusIso (n - 3)) ∧
      LineSystemIso L (rootLineSystem (.D n) (TauCeti.DynkinType.isSimplyLaced_D n)
        (TauCeti.DynkinType.valid_D.mpr hn))) ∨
    (∃ a b c : ℙ ℝ E,
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
      L = starClosure ({a, b, c} ∪ starDecompA L a b c) ∧
      IsStarFree (starDecompA L a b c) ∧
      RepresentsGraph (starDecompA L a b c) (nonOrthGraph (starDecompA L a b c)) ∧
      Nonempty (nonOrthGraph (starDecompA L a b c) ≃g grid3x3Graph) ∧
      LineSystemIso L (rootLineSystem .E6 TauCeti.DynkinType.isSimplyLaced_E6
        TauCeti.DynkinType.valid_E6)) ∨
    (∃ a b c : ℙ ℝ E,
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
      L = starClosure ({a, b, c} ∪ starDecompA L a b c) ∧
      IsStarFree (starDecompA L a b c) ∧
      RepresentsGraph (starDecompA L a b c) (nonOrthGraph (starDecompA L a b c)) ∧
      Nonempty (nonOrthGraph (starDecompA L a b c) ≃g srg15Graph) ∧
      LineSystemIso L (rootLineSystem .E7 TauCeti.DynkinType.isSimplyLaced_E7
        TauCeti.DynkinType.valid_E7)) ∨
    (∃ a b c : ℙ ℝ E,
      IsStar {a, b, c} ∧ {a, b, c} ⊆ L ∧
      L = starClosure ({a, b, c} ∪ starDecompA L a b c) ∧
      IsStarFree (starDecompA L a b c) ∧
      RepresentsGraph (starDecompA L a b c) (nonOrthGraph (starDecompA L a b c)) ∧
      Nonempty (nonOrthGraph (starDecompA L a b c) ≃g schlafliGraphᶜ) ∧
      LineSystemIso L (rootLineSystem .E8 TauCeti.DynkinType.isSimplyLaced_E8
        TauCeti.DynkinType.valid_E8)) := by
  classical
  have hpos := Finset.card_pos.mpr hne
  by_cases hc1 : L.card = 1
  · left
    refine ⟨hc1, (isStarFree_iff L).mpr ⟨hL.isLineSystem, fun S hSL hS ↦ by
      have := (Finset.card_le_card hSL).trans_eq hc1; have := hS.card_eq_three; omega⟩,
      lineSystemIso_A1_of_card_eq_one hc1⟩
  · right
    obtain ⟨a, b, c, hS, hsub⟩ :=
      exists_star_of_isIndecomposable_of_one_lt_card hL hInd (by omega)
    have hsc := (starClosure_star_union_decompA_eq hL hInd hS hsub).symm
    have hsf := isStarFree_decompA hL.isLineSystem hS hsub
    have hrep := representsGraph_decompA_nonOrthGraph hL.isLineSystem hS hsub
    rcases (classify_nonOrthGraph_decompA hL hS hsub).1 with htop | ⟨m, hm, hcp⟩ |
        hg | hs | hsc'
    · obtain ⟨etop⟩ := htop
      left
      let n := (starDecompA L a b c).card + 2
      have hn : 2 ≤ n := by omega
      obtain ⟨aA, bA, cA, hSA, hsubA, ⟨eA⟩⟩ := rootLineSystem_A_starDecompA_iso n hn
      have hcardA : (starDecompA L a b c).card = n - 2 := by omega
      have e_top : nonOrthGraph (starDecompA L a b c) ≃g (⊤ : SimpleGraph (Fin (n - 2))) :=
        etop.trans ⟨finCongr hcardA, fun {x y} ↦ by simp [SimpleGraph.top_adj]⟩
      exact ⟨n, hn, a, b, c, hS, hsub, hsc, hsf, hrep, ⟨e_top⟩,
        lineSystem_iso_of_starDecompA_iso hL hInd hS hsub
          (isStarClosed_rootLineSystem (.A n) _ _)
          (isIndecomposable_rootLineSystem (.A n) _ _)
          hSA hsubA (e_top.trans eA.symm)⟩
    · obtain ⟨ecp⟩ := hcp
      right; left
      let n := m + 3
      have hn : 4 ≤ n := by omega
      obtain ⟨aD, bD, cD, hSD, hsubD, ⟨eD⟩⟩ := rootLineSystem_D_starDecompA_iso n hn
      have ecp' : nonOrthGraph (starDecompA L a b c) ≃g cocktailPartyPlusIso (n - 3) := by
        rw [show n - 3 = m by omega]; exact ecp
      exact ⟨n, hn, a, b, c, hS, hsub, hsc, hsf, hrep, ⟨ecp'⟩,
        lineSystem_iso_of_starDecompA_iso hL hInd hS hsub
          (isStarClosed_rootLineSystem (.D n) _ _)
          (isIndecomposable_rootLineSystem (.D n) _ _)
          hSD hsubD (ecp'.trans eD.symm)⟩
    · obtain ⟨eg⟩ := hg
      right; right; left
      obtain ⟨a6, b6, c6, hS6, hsub6, ⟨e6⟩⟩ := rootLineSystem_E6_starDecompA_iso
      exact ⟨a, b, c, hS, hsub, hsc, hsf, hrep, ⟨eg⟩,
        lineSystem_iso_of_starDecompA_iso hL hInd hS hsub
          (isStarClosed_rootLineSystem .E6 _ _)
          (isIndecomposable_rootLineSystem .E6 _ _)
          hS6 hsub6 (eg.trans e6.symm)⟩
    · obtain ⟨es⟩ := hs
      right; right; right; left
      obtain ⟨a7, b7, c7, hS7, hsub7, ⟨e7⟩⟩ := rootLineSystem_E7_starDecompA_iso
      exact ⟨a, b, c, hS, hsub, hsc, hsf, hrep, ⟨es⟩,
        lineSystem_iso_of_starDecompA_iso hL hInd hS hsub
          (isStarClosed_rootLineSystem .E7 _ _)
          (isIndecomposable_rootLineSystem .E7 _ _)
          hS7 hsub7 (es.trans e7.symm)⟩
    · obtain ⟨esc⟩ := hsc'
      right; right; right; right
      obtain ⟨a8, b8, c8, hS8, hsub8, ⟨e8⟩⟩ := rootLineSystem_E8_starDecompA_iso
      exact ⟨a, b, c, hS, hsub, hsc, hsf, hrep, ⟨esc⟩,
        lineSystem_iso_of_starDecompA_iso hL hInd hS hsub
          (isStarClosed_rootLineSystem .E8 _ _)
          (isIndecomposable_rootLineSystem .E8 _ _)
          hS8 hsub8 (esc.trans e8.symm)⟩

/-- Uniqueness form of Theorem 2.2: every nonempty finite indecomposable star-closed line system `L`
is line-system isometric to `rootLineSystem t ht hv` for a **unique** valid simply-laced Dynkin
type `t`. -/
theorem existsUnique_dynkinType_lineSystemIso {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : Finset (ℙ ℝ E)}
    (hne : L.Nonempty) (hL : IsStarClosed L) (hInd : IsIndecomposable L) :
    ∃! t : TauCeti.DynkinType,
      ∃ (ht : t.IsSimplyLaced) (hv : t.Valid), LineSystemIso L (rootLineSystem t ht hv) := by
  classical
  have hex : ∃ t : TauCeti.DynkinType,
      ∃ (ht : t.IsSimplyLaced) (hv : t.Valid), LineSystemIso L (rootLineSystem t ht hv) := by
    rcases theorem2_2_starclosed_classification hne hL hInd with
        ⟨_, _, h⟩ | ⟨n, hn, _, _, _, _, _, _, _, _, _, h⟩ |
        ⟨n, hn, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩
    exacts [⟨.A 1, _, _, h⟩, ⟨.A n, _, _, h⟩, ⟨.D n, _, _, h⟩, ⟨.E6, _, _, h⟩, ⟨.E7, _, _, h⟩,
      ⟨.E8, _, _, h⟩]
  obtain ⟨t, ht, hv, hiso⟩ := hex
  refine ⟨t, ⟨ht, hv, hiso⟩, fun t' ⟨ht', hv', hiso'⟩ ↦ ?_⟩
  exact eq_of_lineSystemIso_rootLineSystem ht' hv' ht hv
    (lineSystemIso_trans (lineSystemIso_symm hiso') hiso)

end Theorem22

end Papers.arxiv_2012_03933
