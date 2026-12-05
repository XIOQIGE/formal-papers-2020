module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Greedoids from flames",
   arXiv:2008.09107 (v1), https://arxiv.org/abs/2008.09107v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2008_09107.KeyLemma

import Mathlib.Tactic.FinCases

/-!
# The Flame Greedoid and Lovász's Flame Theorem

Formalization of the main discrete results of Attila Joó's paper *Greedoids from flames*
(`arXiv:2008.09107v1`):
* `IsFlame.insert_of_isColoop`: adding an arrow `e ∉ F` with non-root head `v ≠ r` that is a coloop
  of `localGammoid (insert e F) r v` preserves `IsFlame r`.
* `flame_greedoid` and `flame_greedoid_rootZero`: subflames of a finite rooted digraph `(D, r)`
  form a greedoid, and every inclusion-maximal subflame preserves all non-root local
  edge-connectivities `λ_D(r, v)`.
* `isGreedoidBase_rootZeroFlameFamily_iff_lovasz` and `isGreedoidBase_flameFamily_iff_lovasz`:
  greedoid bases of the flame greedoid are precisely the spanning subdigraphs attaining
  `λ_D(r, v) = λ_H(r, v) = ϱ_H(v)` for all `v ≠ r`.
* `lovasz_large_flame`: Lovász's flame theorem deduced directly from greedoid bases of
  `rootZeroFlameFamily D r`, together with sharp edge-cardinality optimality.
* `threeMultiArcs_flame_witness`: non-trivial finite multigraph witness on `Fin 3` with parallel
  arcs, redundant arcs, and a root-entering arc.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.09107v1`):
* Section 1 (, lines 118–127, 139–140): `lovasz_large_flame`,
  `lovasz_large_flame_card_eq`, `isGreedoidBase_flameFamily_iff_lovasz`,
  `isGreedoidBase_rootZeroFlameFamily_iff_lovasz`.
* Section 1 & Section 3 (, lines 142–147 and proof at lines 292–311):
  `IsFlame.insert_of_isColoop`, `flame_greedoid`, `flame_greedoid_rootZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2008_09107

open Finset TauCeti TauCeti.ArrowSubgraph

/-! ### 1. Flame Greedoid and Lovász's Flame Theorem -/

section FlameGreedoidAndLovasz

/-- Adding an arrow `e ∉ F` with head `v ≠ r` that is a coloop of `localGammoid (insert e F) r v`
preserves `IsFlame r`. -/
theorem IsFlame.insert_of_isColoop
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {F : Finset (Σ u v, Q u v)} {r : V} (hF : IsFlame r F) {e : Σ u v, Q u v} (he : e ∉ F)
    (hne : e.2.1 ≠ r) (hcol : (localGammoid (insert e F) r e.2.1).IsColoop e) :
    IsFlame r (insert e F) := by
  rw [isFlame_iff_localGammoid_eq_freeOn]
  intro w hw
  rw [Matroid.eq_freeOn_iff, and_iff_right (localGammoid_ground _ r w)]
  by_cases hwe : w = e.2.1
  · subst hwe
    have hF_ind : (localGammoid F r e.2.1).Indep (inArcs F e.2.1 : Set (Σ u w, Q u w)) := by
      have hfree := (isFlame_iff_localGammoid_eq_freeOn F r).mp hF e.2.1 hne
      rw [hfree]
      exact Matroid.freeOn_indep Subset.rfl
    obtain ⟨hsub, hconn⟩ := (localGammoid_indep_coe_iff F hne (inArcs F e.2.1)).mp hF_ind
    have hsdiff_eq : insert e F \ inArcs (insert e F) e.2.1 = F \ inArcs F e.2.1 := by
      ext a
      simp only [mem_sdiff, mem_insert, mem_inArcs, not_and]
      constructor
      · rintro ⟨rfl | haF, hnot⟩
        · exact (hnot (Or.inl rfl) rfl).elim
        · exact ⟨haF, fun _ ↦ hnot (Or.inr haF)⟩
      · rintro ⟨haF, hnot⟩
        exact ⟨Or.inr haF, fun ha' hh ↦ ha'.elim (fun h ↦ he (h ▸ haF)) (fun h ↦ hnot h hh)⟩
    have hF'_ind : (localGammoid (insert e F) r e.2.1).Indep
        (inArcs F e.2.1 : Set (Σ u w, Q u w)) :=
      (localGammoid_indep_coe_iff (insert e F) hne (inArcs F e.2.1)).mpr
        ⟨hsub.trans (inArcs_mono (subset_insert e F) e.2.1), hsdiff_eq ▸ hconn⟩
    have hins_ind := hcol.insert_indep_of_indep hF'_ind
    rwa [inArcs_insert, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), coe_insert]
  · have hin_eq : inArcs (insert e F) w = inArcs F w := by
      rw [inArcs_insert, ite_eq_right_iff.mpr (fun h ↦ (hwe h.symm).elim)]
    rw [localGammoid_indep_coe_iff (insert e F) hw, and_iff_right Subset.rfl,
      sdiff_union_self_eq_union, union_eq_left.mpr (inArcs_subset (insert e F) w), hin_eq,
      ← inDegree_def]
    refine le_antisymm ?_ ?_
    · rw [inDegree_def, ← hin_eq, ← inDegree_def]
      exact localEdgeConn_le_inDegree (insert e F) r w
    · rw [← hF.localEdgeConn_eq_inDegree hw]
      exact localEdgeConn_mono (subset_insert e F) r w

open PaperLib

/-- The subflames of a finite digraph `D` rooted at `r` form a greedoid on `D`, and every
inclusion-maximal subflame `F*` preserves `λ_D(r, v)` for all `v ≠ r`. -/
theorem flame_greedoid
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (D : Finset (Σ u v, Q u v)) (r : V) :
    Greedoid.IsGreedoid D (flameFamily D r) ∧
      ∀ Fstar : Finset (Σ u v, Q u v),
        Maximal (· ∈ flameFamily D r) Fstar →
        ∀ v : V, v ≠ r → localEdgeConn Fstar r v = localEdgeConn D r v := by
  refine ⟨⟨fun _ hF ↦ (mem_flameFamily.mp hF).1,
      mem_flameFamily.mpr ⟨empty_subset D, isFlame_empty r⟩, ?_⟩, ?_⟩
  · intro F₀ F₁ hF₀ hF₁ hlt
    obtain ⟨hF₀D, hF₀flame⟩ := mem_flameFamily.mp hF₀
    obtain ⟨hF₁D, hF₁flame⟩ := mem_flameFamily.mp hF₁
    rw [← sum_inDegree_eq_card F₀, ← sum_inDegree_eq_card F₁] at hlt
    obtain ⟨u, -, hltu⟩ := exists_lt_of_sum_lt hlt
    by_cases hur : u = r
    · subst hur
      have hnot : ¬ inArcs F₁ u ⊆ inArcs F₀ u := fun hsub ↦
        hltu.not_ge (by rw [inDegree_def, inDegree_def]; exact card_le_card hsub)
      obtain ⟨e, he₁, he₀⟩ := not_subset.mp hnot
      obtain ⟨heF₁, hehead⟩ := mem_inArcs.mp he₁
      have henot : e ∉ F₀ := fun h ↦ he₀ (mem_inArcs.mpr ⟨h, hehead⟩)
      exact ⟨e, mem_sdiff.mpr ⟨heF₁, henot⟩,
        mem_flameFamily.mpr ⟨insert_subset (hF₁D heF₁) hF₀D, hF₀flame.insert_of_head_eq hehead⟩⟩
    · have hconn_lt : localEdgeConn F₀ r u < localEdgeConn F₁ r u := by
        rwa [hF₀flame.localEdgeConn_eq_inDegree hur, hF₁flame.localEdgeConn_eq_inDegree hur]
      obtain ⟨e, he, hne, hcol, -⟩ := key_lemma hur hconn_lt
      obtain ⟨heF₁, henot⟩ := mem_sdiff.mp he
      exact ⟨e, he, mem_flameFamily.mpr ⟨insert_subset (hF₁D heF₁) hF₀D,
        IsFlame.insert_of_isColoop hF₀flame henot hne hcol⟩⟩
  · intro Fstar hmax v hv
    obtain ⟨hFD, hFflame⟩ := mem_flameFamily.mp hmax.1
    refine le_antisymm (localEdgeConn_mono hFD r v) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨e, he, hne, hcol, -⟩ := key_lemma hv hlt
    obtain ⟨heD, henot⟩ := mem_sdiff.mp he
    have hins : insert e Fstar ∈ flameFamily D r := mem_flameFamily.mpr
      ⟨insert_subset heD hFD, IsFlame.insert_of_isColoop hFflame henot hne hcol⟩
    exact henot (hmax.2 hins (subset_insert e Fstar) (mem_insert_self e Fstar))

/-- Under the root-zero convention `inDegree F r = 0`, the root-zero subflames of `D` form a
greedoid on `D`, and every inclusion-maximal root-zero subflame `F*` preserves `λ_D(r, v)` for all
`v ≠ r`. -/
theorem flame_greedoid_rootZero
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    (D : Finset (Σ u v, Q u v)) (r : V) :
    Greedoid.IsGreedoid D (rootZeroFlameFamily D r) ∧
      ∀ Fstar : Finset (Σ u v, Q u v),
        Maximal (· ∈ rootZeroFlameFamily D r) Fstar →
        ∀ v : V, v ≠ r → localEdgeConn Fstar r v = localEdgeConn D r v := by
  refine ⟨⟨fun _ hF ↦ (mem_rootZeroFlameFamily.mp hF).1,
      mem_rootZeroFlameFamily.mpr ⟨empty_subset D, inDegree_empty r, isFlame_empty r⟩, ?_⟩, ?_⟩
  · intro F₀ F₁ hF₀ hF₁ hlt
    obtain ⟨hF₀D, hF₀r, hF₀flame⟩ := mem_rootZeroFlameFamily.mp hF₀
    obtain ⟨hF₁D, hF₁r, hF₁flame⟩ := mem_rootZeroFlameFamily.mp hF₁
    rw [← (sum_erase_inDegree_eq_card_iff F₀ r).mpr hF₀r,
      ← (sum_erase_inDegree_eq_card_iff F₁ r).mpr hF₁r] at hlt
    obtain ⟨u, hu, hltu⟩ := exists_lt_of_sum_lt hlt
    have hur : u ≠ r := (mem_erase.mp hu).1
    have hconn_lt : localEdgeConn F₀ r u < localEdgeConn F₁ r u := by
      rwa [hF₀flame.localEdgeConn_eq_inDegree hur, hF₁flame.localEdgeConn_eq_inDegree hur]
    obtain ⟨e, he, hne, hcol, -⟩ := key_lemma hur hconn_lt
    obtain ⟨heF₁, henot⟩ := mem_sdiff.mp he
    refine ⟨e, he, mem_rootZeroFlameFamily.mpr ⟨insert_subset (hF₁D heF₁) hF₀D, ?_,
      IsFlame.insert_of_isColoop hF₀flame henot hne hcol⟩⟩
    rw [inDegree_insert henot r, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), add_zero, hF₀r]
  · intro Fstar hmax v hv
    obtain ⟨hFD, hFr, hFflame⟩ := mem_rootZeroFlameFamily.mp hmax.1
    refine le_antisymm (localEdgeConn_mono hFD r v) (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨e, he, hne, hcol, -⟩ := key_lemma hv hlt
    obtain ⟨heD, henot⟩ := mem_sdiff.mp he
    have hins : insert e Fstar ∈ rootZeroFlameFamily D r :=
      mem_rootZeroFlameFamily.mpr ⟨insert_subset heD hFD, by
        rw [inDegree_insert henot r, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), add_zero, hFr],
        IsFlame.insert_of_isColoop hFflame henot hne hcol⟩
    exact henot (hmax.2 hins (subset_insert e Fstar) (mem_insert_self e Fstar))

/-- The greedoid bases of `rootZeroFlameFamily D r` are precisely the spanning subdigraphs `H ⊆ D`
with `inArcs H r = ∅` and `λ_D(r, v) = λ_H(r, v) = ϱ_H(v)` for every `v ≠ r`. -/
theorem isGreedoidBase_rootZeroFlameFamily_iff_lovasz
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    (D H : Finset (Σ u v, Q u v)) (r : V) :
    Greedoid.IsGreedoidBase (rootZeroFlameFamily D r) H ↔
      H ⊆ D ∧ inArcs H r = ∅ ∧
        ∀ v : V, v ≠ r →
          localEdgeConn D r v = localEdgeConn H r v ∧
            localEdgeConn H r v = inDegree H v := by
  rw [isGreedoidBase_rootZeroFlameFamily_iff, isMaximalFlame_iff, isFlame_iff, inDegree_def,
    Finset.card_eq_zero]
  constructor
  · rintro ⟨⟨hHD, hfl, hconn⟩, hr⟩
    exact ⟨hHD, hr, fun v hv ↦ ⟨(hconn v hv).symm, hfl v hv⟩⟩
  · rintro ⟨hHD, hr, h⟩
    exact ⟨⟨hHD, fun v hv ↦ (h v hv).2, fun v hv ↦ (h v hv).1.symm⟩, hr⟩

/-- When `inArcs D r = ∅`, the greedoid bases of `flameFamily D r` are precisely the spanning
subdigraphs `H ⊆ D` satisfying `λ_D(r, v) = λ_H(r, v) = ϱ_H(v)` for every `v ≠ r`. -/
theorem isGreedoidBase_flameFamily_iff_lovasz
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    {D : Finset (Σ u v, Q u v)} {r : V} (hrD : inArcs D r = ∅) (H : Finset (Σ u v, Q u v)) :
    Greedoid.IsGreedoidBase (flameFamily D r) H ↔
      H ⊆ D ∧ ∀ v : V, v ≠ r →
        localEdgeConn D r v = localEdgeConn H r v ∧
          localEdgeConn H r v = inDegree H v := by
  rw [isGreedoidBase_flameFamily_iff, isMaximalFlame_iff, isFlame_iff]
  constructor
  · rintro ⟨⟨hHD, hfl, hconn⟩, -⟩
    exact ⟨hHD, fun v hv ↦ ⟨(hconn v hv).symm, hfl v hv⟩⟩
  · rintro ⟨hHD, h⟩
    have hrH : inArcs H r = inArcs D r := by
      rw [hrD, eq_empty_iff_forall_notMem]
      exact fun a ha ↦ notMem_empty a (hrD ▸ inArcs_mono hHD r ha)
    exact ⟨⟨hHD, fun v hv ↦ (h v hv).2, fun v hv ↦ (h v hv).1.symm⟩, hrH⟩

/-- Every finite rooted digraph `(D, r)` contains a spanning subdigraph `H ⊆ D` with
`inArcs H r = ∅` such that `λ_D(r, v) = λ_H(r, v) = ϱ_H(v)` for all `v ≠ r`. -/
theorem lovasz_large_flame
    {V : Type*} {Q : V → V → Type*} [Finite V] [DecidableEq V]
    (D : Finset (Σ u v, Q u v)) (r : V) :
    ∃ H ⊆ D, inArcs H r = ∅ ∧
      ∀ v : V, v ≠ r →
        localEdgeConn D r v = localEdgeConn H r v ∧
          localEdgeConn H r v = inDegree H v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hG, hmax⟩ := flame_greedoid_rootZero D r
  obtain ⟨H, hHbase⟩ := hG.exists_isBase
  have hHmax : Maximal (· ∈ rootZeroFlameFamily D r) H := hG.isBase_iff_maximal.mp hHbase
  obtain ⟨hHD, hHr, hHflame⟩ := mem_rootZeroFlameFamily.mp hHmax.1
  have hHin : inArcs H r = ∅ := by
    rw [inDegree_def] at hHr
    exact Finset.card_eq_zero.mp hHr
  exact ⟨H, hHD, hHin, fun v hv ↦
    ⟨(hmax H hHmax v hv).symm, hHflame.localEdgeConn_eq_inDegree hv⟩⟩

/-- Sharpness of the trivial edge-count lower bound `∑_{v ≠ r} λ_D(r, v) ≤ |E(H)|`: there exists a
spanning subdigraph `H ⊆ D` preserving all `λ_D(r, v)` (`v ≠ r`) whose edge count attains the lower
bound `∑_{v ≠ r} λ_D(r, v)` with equality. -/
theorem lovasz_large_flame_card_eq
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    (D : Finset (Σ u v, Q u v)) (r : V) :
    (∀ H : Finset (Σ u v, Q u v),
      (∀ v : V, v ≠ r → localEdgeConn D r v ≤ localEdgeConn H r v) →
      (∑ v ∈ (univ : Finset V).erase r, localEdgeConn D r v) ≤ H.card) ∧
    ∃ H ⊆ D,
      (∀ v : V, v ≠ r → localEdgeConn H r v = localEdgeConn D r v) ∧
      H.card = ∑ v ∈ (univ : Finset V).erase r, localEdgeConn D r v := by
  refine ⟨fun H hH ↦ sum_erase_localEdgeConn_le_card_of_forall_le hH, ?_⟩
  obtain ⟨H, hHD, hHin, hH⟩ := lovasz_large_flame D r
  have hfl : IsFlame r H := isFlame_iff.mpr fun v hv ↦ (hH v hv).2
  have hHr : inDegree H r = 0 := by rw [inDegree_def, hHin, card_empty]
  refine ⟨H, hHD, fun v hv ↦ (hH v hv).1.symm, ?_⟩
  rw [hfl.card_eq_sum_erase_localEdgeConn hHr]
  exact sum_congr rfl fun v hv ↦ (hH v (mem_erase.mp hv).1).1.symm

end FlameGreedoidAndLovasz

/-! ### 2. Non-Trivial Finite Multigraph Witness -/

section Witnesses

open PaperLib

/-- Three-vertex ambient multigraph arrow family on `Fin 3` rooted at `0`, with parallel arcs
`0 → 1` (`a0`, `a1`), parallel arcs `1 → 2` (`b0`, `b1`, `b2`), a cross arc `0 → 2` (`c0`), and a
root-entering arc `2 → 0` (`d0`). -/
inductive ThreeMultiHom : Fin 3 → Fin 3 → Type
  /-- First parallel arc `0 → 1`. -/
  | a0 : ThreeMultiHom 0 1
  /-- Second parallel arc `0 → 1`. -/
  | a1 : ThreeMultiHom 0 1
  /-- First parallel arc `1 → 2`. -/
  | b0 : ThreeMultiHom 1 2
  /-- Second parallel arc `1 → 2`. -/
  | b1 : ThreeMultiHom 1 2
  /-- Third (redundant) parallel arc `1 → 2`. -/
  | b2 : ThreeMultiHom 1 2
  /-- Direct arc `0 → 2`. -/
  | c0 : ThreeMultiHom 0 2
  /-- Root-entering arc `2 → 0`. -/
  | d0 : ThreeMultiHom 2 0
  deriving DecidableEq

/-- Finite arrow-type instance on `ThreeMultiHom` for every vertex pair in `Fin 3`. -/
instance instFintypeThreeMultiHom : ∀ u v : Fin 3, Fintype (ThreeMultiHom u v)
  | 0, 1 => ⟨{.a0, .a1}, fun e ↦ by cases e <;> simp⟩
  | 1, 2 => ⟨{.b0, .b1, .b2}, fun e ↦ by cases e <;> simp⟩
  | 0, 2 => ⟨{.c0}, fun e ↦ by cases e; simp⟩
  | 2, 0 => ⟨{.d0}, fun e ↦ by cases e; simp⟩
  | 0, 0 | 1, 0 | 1, 1 | 2, 1 | 2, 2 => ⟨∅, fun e ↦ nomatch e⟩

/-- Full 7-arc multigraph `D` on `Fin 3`. -/
def threeMultiArcs : Finset (Σ u v : Fin 3, ThreeMultiHom u v) :=
  {⟨0, 1, .a0⟩, ⟨0, 1, .a1⟩, ⟨1, 2, .b0⟩, ⟨1, 2, .b1⟩, ⟨1, 2, .b2⟩, ⟨0, 2, .c0⟩, ⟨2, 0, .d0⟩}

/-- Strict 5-arc root-zero subflame `H ⊂ threeMultiArcs` dropping the redundant arc `b2` and
root-entering arc `d0`. -/
def threeMultiSubflame : Finset (Σ u v : Fin 3, ThreeMultiHom u v) :=
  {⟨0, 1, .a0⟩, ⟨0, 1, .a1⟩, ⟨1, 2, .b0⟩, ⟨1, 2, .b1⟩, ⟨0, 2, .c0⟩}

private lemma fin3_cut_cases {X : Finset (Fin 3)} (h0 : (0 : Fin 3) ∉ X) :
    X = ∅ ∨ X = {1} ∨ X = {2} ∨ X = {1, 2} := by
  by_cases h1 : (1 : Fin 3) ∈ X <;> by_cases h2 : (2 : Fin 3) ∈ X
  · right; right; right; ext x; fin_cases x <;> simp_all
  · right; left; ext x; fin_cases x <;> simp_all
  · right; right; left; ext x; fin_cases x <;> simp_all
  · left; ext x; fin_cases x <;> simp_all

/-- Concrete multigraph witness verifying `flame_greedoid`, `flame_greedoid_rootZero`,
`lovasz_large_flame`, strictness `H ⊂ D` (`b2 ∈ D \ H`), connectivity and in-degree preservation
`λ_D(0, v) = λ_H(0, v) = ϱ_H(v)` for `v ≠ 0`, and negative flame checks. -/
theorem threeMultiArcs_flame_witness :
    threeMultiSubflame ⊂ threeMultiArcs ∧
      inArcs threeMultiSubflame (0 : Fin 3) = ∅ ∧
      Maximal (· ∈ rootZeroFlameFamily threeMultiArcs (0 : Fin 3)) threeMultiSubflame ∧
      insert ⟨2, 0, .d0⟩ threeMultiSubflame ⊂ threeMultiArcs ∧
      Maximal (· ∈ flameFamily threeMultiArcs (0 : Fin 3))
        (insert ⟨2, 0, .d0⟩ threeMultiSubflame) ∧
      ¬ IsFlame (0 : Fin 3) threeMultiArcs ∧
      ¬ IsFlame (0 : Fin 3)
        ({⟨1, 2, .b0⟩} : Finset (Σ u v : Fin 3, ThreeMultiHom u v)) ∧
      (∀ v ≠ (0 : Fin 3),
        localEdgeConn threeMultiArcs (0 : Fin 3) v =
          localEdgeConn threeMultiSubflame (0 : Fin 3) v ∧
        localEdgeConn threeMultiSubflame (0 : Fin 3) v = inDegree threeMultiSubflame v) ∧
      Greedoid.IsGreedoid threeMultiArcs (flameFamily threeMultiArcs (0 : Fin 3)) := by
  have hssub : threeMultiSubflame ⊂ threeMultiArcs :=
    Finset.ssubset_iff_subset_ne.mpr ⟨by decide, fun h ↦ by
      have hm : (⟨1, 2, .b2⟩ : Σ u v : Fin 3, ThreeMultiHom u v) ∈ threeMultiSubflame :=
        h.symm ▸ (by decide : (⟨1, 2, .b2⟩ : Σ u v : Fin 3, ThreeMultiHom u v) ∈ threeMultiArcs)
      revert hm; decide⟩
  have hin0 : inArcs threeMultiSubflame (0 : Fin 3) = ∅ := by decide
  have hD1 : localEdgeConn threeMultiArcs (0 : Fin 3) 1 = 2 := by
    refine le_antisymm
      ((localEdgeConn_le_cutInDegree threeMultiArcs (X := {1})
        (by decide) (by decide)).trans_eq (by decide)) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet threeMultiArcs (by decide : (1 : Fin 3) ≠ 0)
    rw [← hX.cutInDegree_eq]
    rcases fin3_cut_cases hX.root_notMem with rfl | rfl | rfl | rfl <;>
      first | exact absurd hX.mem (by decide) | decide
  have hD2 : localEdgeConn threeMultiArcs (0 : Fin 3) 2 = 3 := by
    refine le_antisymm
      ((localEdgeConn_le_cutInDegree threeMultiArcs (X := {1, 2})
        (by decide) (by decide)).trans_eq (by decide)) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet threeMultiArcs (by decide : (2 : Fin 3) ≠ 0)
    rw [← hX.cutInDegree_eq]
    rcases fin3_cut_cases hX.root_notMem with rfl | rfl | rfl | rfl <;>
      first | exact absurd hX.mem (by decide) | decide
  have hH1 : localEdgeConn threeMultiSubflame (0 : Fin 3) 1 = 2 := by
    refine le_antisymm
      ((localEdgeConn_le_cutInDegree threeMultiSubflame (X := {1})
        (by decide) (by decide)).trans_eq (by decide)) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet threeMultiSubflame (by decide : (1 : Fin 3) ≠ 0)
    rw [← hX.cutInDegree_eq]
    rcases fin3_cut_cases hX.root_notMem with rfl | rfl | rfl | rfl <;>
      first | exact absurd hX.mem (by decide) | decide
  have hH2 : localEdgeConn threeMultiSubflame (0 : Fin 3) 2 = 3 := by
    refine le_antisymm
      ((localEdgeConn_le_cutInDegree threeMultiSubflame (X := {2})
        (by decide) (by decide)).trans_eq (by decide)) ?_
    obtain ⟨X, hX⟩ := exists_isTightSet threeMultiSubflame (by decide : (2 : Fin 3) ≠ 0)
    rw [← hX.cutInDegree_eq]
    rcases fin3_cut_cases hX.root_notMem with rfl | rfl | rfl | rfl <;>
      first | exact absurd hX.mem (by decide) | decide
  have hHflame : IsFlame (0 : Fin 3) threeMultiSubflame := isFlame_iff.mpr fun v hv ↦ by
    fin_cases v
    · exact (hv rfl).elim
    · change localEdgeConn threeMultiSubflame (0 : Fin 3) 1 =
        inDegree threeMultiSubflame (1 : Fin 3)
      rw [hH1]; decide
    · change localEdgeConn threeMultiSubflame (0 : Fin 3) 2 =
        inDegree threeMultiSubflame (2 : Fin 3)
      rw [hH2]; decide
  have hD_le : ∀ {G : Finset (Σ u v : Fin 3, ThreeMultiHom u v)},
      G ⊆ threeMultiArcs → IsFlame (0 : Fin 3) G → inDegree G 1 ≤ 2 ∧ inDegree G 2 ≤ 3 :=
    fun hGD hGf ↦
      ⟨((hGf.localEdgeConn_eq_inDegree (by decide : (1 : Fin 3) ≠ 0)).symm.trans_le
        (localEdgeConn_mono hGD 0 1)).trans_eq hD1,
       ((hGf.localEdgeConn_eq_inDegree (by decide : (2 : Fin 3) ≠ 0)).symm.trans_le
        (localEdgeConn_mono hGD 0 2)).trans_eq hD2⟩
  have hHmax :
      Maximal (· ∈ rootZeroFlameFamily threeMultiArcs (0 : Fin 3)) threeMultiSubflame := by
    refine ⟨mem_rootZeroFlameFamily.mpr ⟨by decide, by decide, hHflame⟩, fun G hG hHG a haG ↦ ?_⟩
    obtain ⟨hGD, hGr, hGflame⟩ := mem_rootZeroFlameFamily.mp hG
    obtain ⟨h1, h2⟩ := hD_le hGD hGflame
    have hcard_le : G.card ≤ 5 := by
      rw [← (sum_erase_inDegree_eq_card_iff G 0).mpr hGr,
        show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
        sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      omega
    exact (eq_of_subset_of_card_le hHG (by simpa [show threeMultiSubflame.card = 5 by decide])) ▸
      haG
  have hfull_ssub : insert ⟨2, 0, .d0⟩ threeMultiSubflame ⊂ threeMultiArcs :=
    Finset.ssubset_iff_subset_ne.mpr ⟨by decide, fun h ↦ by
      have hm : (⟨1, 2, .b2⟩ : Σ u v : Fin 3, ThreeMultiHom u v) ∈
          insert ⟨2, 0, .d0⟩ threeMultiSubflame :=
        h.symm ▸ (by decide : (⟨1, 2, .b2⟩ : Σ u v : Fin 3, ThreeMultiHom u v) ∈ threeMultiArcs)
      revert hm; decide⟩
  have hfullmax : Maximal (· ∈ flameFamily threeMultiArcs (0 : Fin 3))
      (insert ⟨2, 0, .d0⟩ threeMultiSubflame) := by
    refine ⟨mem_flameFamily.mpr ⟨by decide, hHflame.insert_of_head_eq rfl⟩,
      fun G hG hHG a haG ↦ ?_⟩
    obtain ⟨hGD, hGflame⟩ := mem_flameFamily.mp hG
    obtain ⟨h1, h2⟩ := hD_le hGD hGflame
    have h0 : inDegree G 0 ≤ 1 :=
      (inDegree_mono hGD 0).trans_eq (by decide : inDegree threeMultiArcs 0 = 1)
    have hcard_le : G.card ≤ 6 := by
      rw [← sum_inDegree_eq_card G, Fin.sum_univ_three]; omega
    have hcard6 : (insert ⟨2, 0, .d0⟩ threeMultiSubflame).card = 6 := by decide
    exact (eq_of_subset_of_card_le hHG (hcard6 ▸ hcard_le)) ▸ haG
  have hnotD : ¬ IsFlame (0 : Fin 3) threeMultiArcs := fun hF ↦ by
    have heq := hF.localEdgeConn_eq_inDegree (by decide : (2 : Fin 3) ≠ 0)
    have hin2 : inDegree threeMultiArcs (2 : Fin 3) = 4 := by decide
    omega
  have hnotB0 : ¬ IsFlame (0 : Fin 3)
      ({⟨1, 2, .b0⟩} : Finset (Σ u v : Fin 3, ThreeMultiHom u v)) := fun hF ↦ by
    have heq := hF.localEdgeConn_eq_inDegree (by decide : (2 : Fin 3) ≠ 0)
    have hin2 :
        inDegree ({⟨1, 2, .b0⟩} : Finset (Σ u v : Fin 3, ThreeMultiHom u v)) (2 : Fin 3) = 1 :=
      by decide
    have hle := localEdgeConn_le_cutInDegree
      ({⟨1, 2, .b0⟩} : Finset (Σ u v : Fin 3, ThreeMultiHom u v))
      (r := (0 : Fin 3)) (v := (2 : Fin 3)) (X := ({1, 2} : Finset (Fin 3)))
      (by decide) (by decide)
    have hcut0 : cutInDegree ({⟨1, 2, .b0⟩} : Finset (Σ u v : Fin 3, ThreeMultiHom u v))
        ({1, 2} : Finset (Fin 3)) = 0 := by decide
    omega
  refine ⟨hssub, hin0, hHmax, hfull_ssub, hfullmax, hnotD, hnotB0, fun v hv ↦ ?_,
    (flame_greedoid threeMultiArcs (0 : Fin 3)).1⟩
  fin_cases v <;> dsimp
  · exact (hv rfl).elim
  · exact ⟨by rw [hD1, hH1], by rw [hH1]; decide⟩
  · exact ⟨by rw [hD2, hH2], by rw [hH2]; decide⟩

end Witnesses

end Papers.arxiv_2008_09107
