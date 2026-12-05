module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Switching for Small
   Strongly Regular Graphs", arXiv:2012.08390 (source file paper_all_srgs_v16.tex, 2022 revision),
   https://arxiv.org/abs/2012.08390. Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.PartialGeometry
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Symplectic Collinearity Seed Graphs `Sp(2d, q)` and `pg(6, 4, 3)` Clique Criterion

Strongly regular collinearity graphs of finite symplectic polar spaces `Sp(2d, q)` used in
Sections 3.3 and 3.11 of Ferdinand Ihringer, *Switching for Small Strongly Regular Graphs*
(`arXiv:2012.08390`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2012.08390».symplecticAltForm`,
  `Papers.«arxiv-2012.08390».isAlt_symplecticAltForm`,
  `Papers.«arxiv-2012.08390».nondegenerate_symplecticAltForm`: standard nondegenerate alternating
  symplectic form `ω(x, y) = ∑ i, (x_{2i} y_{2i+1} - x_{2i+1} y_{2i})` on `K^(2d)`.
- `Papers.«arxiv-2012.08390».symplecticGraph`,
  `Papers.«arxiv-2012.08390».isSRGWith_symplecticGraph`: collinearity graph `Sp(2d, q)` on
  `ℙ K (Fin (2 * d) → K)` and proof that it is strongly regular with parameters
  `((q^(2d) - 1) / (q - 1), q * (q^(2d - 2) - 1) / (q - 1),`
  `(q^(2d - 2) - 1) / (q - 1) - 2, (q^(2d - 2) - 1) / (q - 1))`.
- `Papers.«arxiv-2012.08390».isSRGWith_symplecticGraph_6_2`,
  `Papers.«arxiv-2012.08390».isSRGWith_symplecticGraph_4_4`: specializations `Sp(6, 2)`
  (`SRG(63, 30, 13, 15)`) and `Sp(4, 4)` (`SRG(85, 20, 3, 5)`).
- `Papers.«arxiv-2012.08390».pg_6_4_3_has_fortyfive_cliques`: `45`-clique necessary condition
  for a partial geometry of type `pg(6, 4, 3)`.
-/

@[expose] public section

namespace Papers.arxiv_2012_08390

open Finset SimpleGraph
open scoped LinearAlgebra.Projectivization

section SymplecticGraphs

/-- Standard alternating symplectic bilinear form on `Fin (2 * d) → K`:
`ω(x, y) = ∑ i : Fin d, (x_{2i} y_{2i+1} - x_{2i+1} y_{2i})`. -/
def symplecticAltForm (K : Type*) [CommRing K] (d : ℕ) :
    LinearMap.BilinForm K (Fin (2 * d) → K) :=
  LinearMap.mk₂ K
    (fun x y ↦ ∑ i : Fin d,
      (x ⟨2 * i, by omega⟩ * y ⟨2 * i + 1, by omega⟩ -
        x ⟨2 * i + 1, by omega⟩ * y ⟨2 * i, by omega⟩))
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Coordinate evaluation of `symplecticAltForm`. -/
@[simp, grind =]
lemma symplecticAltForm_apply (K : Type*) [CommRing K] (d : ℕ) (x y : Fin (2 * d) → K) :
    symplecticAltForm K d x y =
      ∑ i : Fin d,
        (x ⟨2 * i, by omega⟩ * y ⟨2 * i + 1, by omega⟩ -
          x ⟨2 * i + 1, by omega⟩ * y ⟨2 * i, by omega⟩) :=
  rfl

/-- `symplecticAltForm K d` is alternating (`ω(x, x) = 0`). -/
theorem isAlt_symplecticAltForm (K : Type*) [CommRing K] (d : ℕ) :
    (symplecticAltForm K d).IsAlt :=
  fun _ ↦ by rw [symplecticAltForm_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Orthogonality under `symplecticAltForm K d` is symmetric. -/
lemma symplecticAltForm_eq_zero_comm (K : Type*) [CommRing K] (d : ℕ)
    {x y : Fin (2 * d) → K} :
    symplecticAltForm K d x y = 0 ↔ symplecticAltForm K d y x = 0 :=
  (isAlt_symplecticAltForm K d).eq_iff

private lemma eq_zero_of_forall_symplecticAltForm_eq_zero {K : Type*} [CommRing K] {d : ℕ}
    {x : Fin (2 * d) → K} (hx : ∀ y, symplecticAltForm K d x y = 0) : x = 0 := by
  ext j
  have hk : j.1 / 2 < d := by omega
  let i : Fin d := ⟨j.1 / 2, hk⟩
  rcases Nat.mod_two_eq_zero_or_one j.1 with hmod | hmod
  · have hj : (⟨2 * i, by omega⟩ : Fin (2 * d)) = j := Fin.ext (by simp [i]; omega)
    have h := hx (Pi.single ⟨2 * i + 1, by omega⟩ 1)
    simp only [symplecticAltForm_apply, Pi.single_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simp only [↓reduceIte, mul_one, Fin.mk.injEq, Nat.left_eq_add, one_ne_zero, mul_zero,
        sub_zero] at h
      rwa [← hj]
    · intro i' _ hne
      have hi' : i'.1 ≠ i.1 := fun heq ↦ hne (Fin.ext heq)
      simp [hi', show 2 * i'.1 ≠ 2 * i.1 + 1 by omega]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  · have hj : (⟨2 * i + 1, by omega⟩ : Fin (2 * d)) = j := Fin.ext (by simp [i]; omega)
    have h := hx (Pi.single ⟨2 * i, by omega⟩ 1)
    simp only [symplecticAltForm_apply, Pi.single_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simp only [Fin.mk.injEq, add_eq_left, one_ne_zero, ↓reduceIte, mul_zero, mul_one,
        zero_sub, neg_eq_zero] at h
      rwa [← hj]
    · intro i' _ hne
      have hi' : i'.1 ≠ i.1 := fun heq ↦ hne (Fin.ext heq)
      simp [show 2 * i'.1 + 1 ≠ 2 * i.1 by omega, show 2 * i'.1 ≠ 2 * i.1 by omega]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))

/-- `symplecticAltForm K d` is nondegenerate on `Fin (2 * d) → K`. -/
theorem nondegenerate_symplecticAltForm (K : Type*) [CommRing K] (d : ℕ) :
    (symplecticAltForm K d).Nondegenerate :=
  ⟨fun _ hx ↦ eq_zero_of_forall_symplecticAltForm_eq_zero hx,
   fun _ hy ↦ eq_zero_of_forall_symplecticAltForm_eq_zero fun z ↦
     (symplecticAltForm_eq_zero_comm K d).mp (hy z)⟩

/-- Collinearity graph `Sp(2d, K)` on projective points `ℙ K (Fin (2 * d) → K)`, joining distinct
lines whose representative vectors are orthogonal under `symplecticAltForm K d`. -/
def symplecticGraph (K : Type*) [Field K] (d : ℕ) :
    SimpleGraph (ℙ K (Fin (2 * d) → K)) where
  Adj p q := p ≠ q ∧ symplecticAltForm K d p.rep q.rep = 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (symplecticAltForm_eq_zero_comm K d).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Classical decidable adjacency instance for `symplecticGraph K d`. -/
noncomputable instance instDecidableRelSymplecticGraphAdj (K : Type*) [Field K] (d : ℕ) :
    DecidableRel (symplecticGraph K d).Adj :=
  Classical.decRel _

/-- Adjacency characterization for `symplecticGraph`. -/
@[simp, grind =]
lemma symplecticGraph_adj (K : Type*) [Field K] (d : ℕ) (p q : ℙ K (Fin (2 * d) → K)) :
    (symplecticGraph K d).Adj p q ↔ p ≠ q ∧ symplecticAltForm K d p.rep q.rep = 0 :=
  Iff.rfl

private lemma geom_sum_mul_sub_one (q m : ℕ) (hq : 1 ≤ q) :
    (q - 1) * ∑ i ∈ Finset.range m, q ^ i = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ']
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have h2 : 1 ≤ q * q ^ m := Nat.mul_pos hq h1
    zify [hq, h1, h2]
    ring

private lemma natCard_proj_eq_div {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] {m : ℕ} (hm : Module.finrank K V = m) :
    Nat.card (ℙ K V) = (Fintype.card K ^ m - 1) / (Fintype.card K - 1) := by
  have h := Projectivization.card_of_finrank K V hm
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [h, Nat.card_eq_fintype_card, ← geom_sum_mul_sub_one (Fintype.card K) m (by omega),
    Nat.mul_div_cancel_left _ (by omega)]

private noncomputable def submoduleProjEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) : {p : ℙ K V // p.submodule ≤ U} ≃ ℙ K U where
  toFun p :=
    Projectivization.mk K ⟨p.1.rep, (p.1.submodule_eq ▸ p.2) (Submodule.mem_span_singleton_self _)⟩
      (fun h ↦ p.1.rep_ne_zero (congrArg Subtype.val h))
  invFun v :=
    ⟨Projectivization.map U.subtype Subtype.val_injective v, by
      induction v using Projectivization.ind with | h w hw =>
      rw [show Projectivization.map U.subtype Subtype.val_injective (Projectivization.mk K w hw) =
        Projectivization.mk K (w : V) (fun h ↦ hw (Subtype.ext h)) from rfl,
        Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact w.2⟩
  left_inv p := by
    ext
    dsimp only
    rw [show Projectivization.map U.subtype Subtype.val_injective
      (Projectivization.mk K ⟨p.1.rep, _⟩ _) =
      Projectivization.mk K p.1.rep p.1.rep_ne_zero from rfl]
    exact p.1.mk_rep
  right_inv v := by
    induction v using Projectivization.ind with | h w hw =>
    dsimp only
    have hw_ne : (w : V) ≠ 0 := fun h ↦ hw (Subtype.ext h)
    rw [Projectivization.mk_eq_mk_iff]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K (w : V) hw_ne
    exact ⟨a, Subtype.ext ha⟩

private lemma card_proj_le_submodule {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype (ℙ K V)] (U : Submodule K V)
    [DecidablePred fun p : ℙ K V ↦ p.submodule ≤ U] :
    #(Finset.univ.filter fun p : ℙ K V ↦ p.submodule ≤ U) =
      (Fintype.card K ^ Module.finrank K U - 1) / (Fintype.card K - 1) := by
  rw [← Fintype.card_subtype]
  have h1 : Fintype.card {p : ℙ K V // p.submodule ≤ U} = Nat.card (ℙ K U) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (submoduleProjEquiv U)
  exact h1.trans (natCard_proj_eq_div rfl)

private lemma mem_orthogonal_submodule_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (p q : ℙ K V) :
    q.submodule ≤ B.orthogonal p.submodule ↔ B p.rep q.rep = 0 := by
  rw [q.submodule_eq, p.submodule_eq, Submodule.span_singleton_le_iff_mem, B.mem_orthogonal_iff]
  refine ⟨fun h ↦ h p.rep (Submodule.mem_span_singleton_self p.rep), fun h u hu ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  rw [map_smul, LinearMap.smul_apply, h, smul_zero]

private lemma finrank_orthogonal_eq {K : Type*} [Field K] {d : ℕ}
    (U : Submodule K (Fin (2 * d) → K)) :
    Module.finrank K ((symplecticAltForm K d).orthogonal U) = 2 * d - Module.finrank K U := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := symplecticAltForm K d) U
  have hker : LinearMap.ker (symplecticAltForm K d) = ⊥ := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot, LinearMap.ext_iff]
    exact ⟨(nondegenerate_symplecticAltForm K d).1 x, by rintro rfl y; simp⟩
  rw [hker, inf_bot_eq, finrank_bot, add_zero, Module.finrank_fin_fun] at h
  omega

private lemma finrank_sup_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p r : ℙ K V} (hpr : p ≠ r) :
    Module.finrank K ↥(p.submodule ⊔ r.submodule) = 2 := by
  have hli := Projectivization.linearIndependent_pair_iff_ne.mpr hpr
  have hspan : p.submodule ⊔ r.submodule = Submodule.span K (Set.range ![p.rep, r.rep]) := by
    rw [p.submodule_eq, r.submodule_eq, ← Submodule.span_union]
    congr 1; ext x; simp [or_comm]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma le_orthogonal_sup_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (p r q : ℙ K V) :
    q.submodule ≤ B.orthogonal (p.submodule ⊔ r.submodule) ↔
      B p.rep q.rep = 0 ∧ B r.rep q.rep = 0 := by
  have horth : B.orthogonal (p.submodule ⊔ r.submodule) =
      B.orthogonal p.submodule ⊓ B.orthogonal r.submodule := by
    ext x
    simp only [Submodule.mem_inf, B.mem_orthogonal_iff, Submodule.mem_sup]
    refine ⟨fun h ↦ ⟨fun u hu ↦ h u ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩,
      fun v hv ↦ h v ⟨0, Submodule.zero_mem _, v, hv, zero_add v⟩⟩, ?_⟩
    rintro ⟨hp, hr⟩ _ ⟨u, hu, v, hv, rfl⟩
    rw [map_add, LinearMap.add_apply, hp u hu, hr v hv, add_zero]
  rw [horth, le_inf_iff, mem_orthogonal_submodule_iff, mem_orthogonal_submodule_iff]

/-- For any finite field `K` (`q = Fintype.card K`) and `2 ≤ d`, the symplectic graph `Sp(2d, K)`
is strongly regular with parameters `((q^(2d) - 1) / (q - 1), q * (q^(2d - 2) - 1) / (q - 1),
(q^(2d - 2) - 1) / (q - 1) - 2, (q^(2d - 2) - 1) / (q - 1))`. -/
theorem isSRGWith_symplecticGraph (K : Type*) [Field K] [Fintype K] {d : ℕ}
    [Fintype (ℙ K (Fin (2 * d) → K))] [DecidableRel (symplecticGraph K d).Adj] (hd : 2 ≤ d) :
    (symplecticGraph K d).IsSRGWith
      ((Fintype.card K ^ (2 * d) - 1) / (Fintype.card K - 1))
      (Fintype.card K * (Fintype.card K ^ (2 * d - 2) - 1) / (Fintype.card K - 1))
      ((Fintype.card K ^ (2 * d - 2) - 1) / (Fintype.card K - 1) - 2)
      ((Fintype.card K ^ (2 * d - 2) - 1) / (Fintype.card K - 1)) where
  card := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_proj_eq_div (Module.finrank_fin_fun (R := K) (n := 2 * d))
  regular p := by
    classical
    let B := symplecticAltForm K d
    have hp_mem : p.submodule ≤ B.orthogonal p.submodule :=
      (mem_orthogonal_submodule_iff B p p).mpr (isAlt_symplecticAltForm K d p.rep)
    have hnb : (symplecticGraph K d).neighborFinset p =
        (Finset.univ.filter fun q : ℙ K (Fin (2 * d) → K) ↦
          q.submodule ≤ B.orthogonal p.submodule).erase p := by
      ext q
      simp only [SimpleGraph.mem_neighborFinset, symplecticGraph_adj, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and, mem_orthogonal_submodule_iff]
      exact ⟨fun ⟨hpq, horth⟩ ↦ ⟨hpq.symm, horth⟩, fun ⟨hqp, horth⟩ ↦ ⟨hqp.symm, horth⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_mem⟩),
      card_proj_le_submodule, finrank_orthogonal_eq, p.finrank_submodule]
    have hq : 1 < Fintype.card K := Fintype.one_lt_card
    have heq1 : 2 * d - 1 = (2 * d - 2) + 1 := by omega
    rw [heq1, ← geom_sum_mul_sub_one (Fintype.card K) ((2 * d - 2) + 1) (by omega),
      Nat.mul_div_cancel_left _ (by omega), Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel]
    have hshift : ∑ i ∈ Finset.range (2 * d - 2), Fintype.card K ^ (i + 1) =
        Fintype.card K * ∑ i ∈ Finset.range (2 * d - 2), Fintype.card K ^ i := by
      simp_rw [pow_succ', Finset.mul_sum]
    have hgeom := geom_sum_mul_sub_one (Fintype.card K) (2 * d - 2) (by omega)
    have hdvd : Fintype.card K - 1 ∣ Fintype.card K ^ (2 * d - 2) - 1 := ⟨_, hgeom.symm⟩
    have hdiv : (Fintype.card K ^ (2 * d - 2) - 1) / (Fintype.card K - 1) =
        ∑ i ∈ Finset.range (2 * d - 2), Fintype.card K ^ i := by
      rw [← hgeom, Nat.mul_div_cancel_left _ (by omega)]
    rw [hshift, ← hdiv, Nat.mul_div_assoc _ hdvd]
  of_adj p r hadj := by
    classical
    let B := symplecticAltForm K d
    have hpr : p ≠ r := hadj.1
    have hpW : p.submodule ≤ B.orthogonal (p.submodule ⊔ r.submodule) :=
      (le_orthogonal_sup_iff B p r p).mpr ⟨isAlt_symplecticAltForm K d p.rep,
        (symplecticAltForm_eq_zero_comm K d).mp hadj.2⟩
    have hrW : r.submodule ≤ B.orthogonal (p.submodule ⊔ r.submodule) :=
      (le_orthogonal_sup_iff B p r r).mpr ⟨hadj.2, isAlt_symplecticAltForm K d r.rep⟩
    have hcn : Fintype.card ((symplecticGraph K d).commonNeighbors p r) =
        (((Finset.univ.filter fun q : ℙ K (Fin (2 * d) → K) ↦
          q.submodule ≤ B.orthogonal (p.submodule ⊔ r.submodule)).erase p).erase r).card := by
      rw [← Set.toFinset_card]
      congr 1; ext q
      simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, symplecticGraph_adj,
        Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, le_orthogonal_sup_iff]
      exact ⟨fun ⟨⟨hpq, hp⟩, ⟨hrq, hr⟩⟩ ↦ ⟨hrq.symm, hpq.symm, hp, hr⟩,
        fun ⟨hrq, hpq, hp, hr⟩ ↦ ⟨⟨hpq.symm, hp⟩, ⟨hrq.symm, hr⟩⟩⟩
    rw [hcn, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpr.symm,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrW⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpW⟩),
      card_proj_le_submodule, finrank_orthogonal_eq, finrank_sup_pair hpr]; omega
  of_not_adj p r hpr hnadj := by
    classical
    let B := symplecticAltForm K d
    have hBpr : B p.rep r.rep ≠ 0 := fun h0 ↦ hnadj ⟨hpr, h0⟩
    have hcn : Fintype.card ((symplecticGraph K d).commonNeighbors p r) =
        (Finset.univ.filter fun q : ℙ K (Fin (2 * d) → K) ↦
          q.submodule ≤ B.orthogonal (p.submodule ⊔ r.submodule)).card := by
      rw [← Set.toFinset_card]
      congr 1; ext q
      simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, symplecticGraph_adj,
        Finset.mem_filter, Finset.mem_univ, true_and, le_orthogonal_sup_iff]
      refine ⟨fun ⟨⟨_, hp⟩, ⟨_, hr⟩⟩ ↦ ⟨hp, hr⟩, fun ⟨hp, hr⟩ ↦ ?_⟩
      refine ⟨⟨fun hpq ↦ hBpr ((symplecticAltForm_eq_zero_comm K d).mp (hpq ▸ hr)), hp⟩,
        ⟨fun hrq ↦ hBpr (hrq ▸ hp), hr⟩⟩
    rw [hcn, card_proj_le_submodule, finrank_orthogonal_eq, finrank_sup_pair hpr]

/-- The symplectic graph `Sp(6, 2)` is strongly regular with parameters `(63, 30, 13, 15)`. -/
theorem isSRGWith_symplecticGraph_6_2
    (instF : Fintype (ℙ (ZMod 2) (Fin (2 * 3) → ZMod 2)))
    [DecidableRel (symplecticGraph (ZMod 2) 3).Adj] :
    let _ := instF; (symplecticGraph (ZMod 2) 3).IsSRGWith 63 30 13 15 := by
  let _ := instF
  simpa using isSRGWith_symplecticGraph (ZMod 2) (d := 3) (by decide)

/-- The symplectic graph `Sp(4, 4)` is strongly regular with parameters `(85, 20, 3, 5)`. -/
theorem isSRGWith_symplecticGraph_4_4
    (instF : Fintype (ℙ (GaloisField 2 2) (Fin (2 * 2) → GaloisField 2 2)))
    [DecidableRel (symplecticGraph (GaloisField 2 2) 2).Adj] :
    let _ := instF; (symplecticGraph (GaloisField 2 2) 2).IsSRGWith 85 20 3 5 := by
  classical
  let _ := instF
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have h := isSRGWith_symplecticGraph (GaloisField 2 2) (d := 2) (by decide)
  rw [hcard] at h
  simpa using h

/-- Any partial geometry of type `pg(6, 4, 3)` has `45` cliques of size `7` in its collinearity
graph that pairwise intersect in at most one vertex (Section 3.3). -/
theorem pg_6_4_3_has_fortyfive_cliques {P L : Type*} [DecidableEq P] [Fintype L]
    (blocks : L → Finset P) [BlockIncidence.IsPartialGeometry blocks 6 4 3] :
    ∃ 𝒞 : Finset (Finset P),
      𝒞.card = 45 ∧
      (∀ C ∈ 𝒞, (BlockIncidence.collinearityGraph blocks).IsNClique 7 C) ∧
      ∀ ⦃C₁ : Finset P⦄, C₁ ∈ 𝒞 → ∀ ⦃C₂ : Finset P⦄, C₂ ∈ 𝒞 → C₁ ≠ C₂ →
        (C₁ ∩ C₂).card ≤ 1 := by
  simpa using
    BlockIncidence.IsPartialGeometry.exists_cliques_pairwise_inter_le_one
      (blocks := blocks) (s := 6) (t := 4) (α := 3) (by decide)

end SymplecticGraphs

end Papers.arxiv_2012_08390
