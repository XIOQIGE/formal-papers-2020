module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "On Tur\'an-good graphs",
   arXiv:2012.12646, https://arxiv.org/abs/2012.12646. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12646.EdgeCriticalGood
public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalClique
import PaperLib.Combinatorics.ExtremalGraphTheory.GraphRemovalTuran
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Odd-Cycle and Book Turán-Goodness Corollaries (`arXiv:2012.12646`, Corollaries 1.7 and 1.8)

Formalizes the chromatic-number, edge-criticality, unique-coloring, and Turán-goodness corollaries
from Section 1 of Dániel Gerbner's "On Turán-good graphs" (`arXiv:2012.12646`) on canonical
`Mathlib` and `PaperLib` carriers using standard Lean axioms:

1. `chromaticNumber_cycleGraph_odd`, `isEdgeCritical_cycleGraph_odd`: odd cycles `C_{2ℓ+1}`
   (`ℓ ≥ 1`) are `3`-chromatic and edge-critical.
2. `chromaticNumber_bookGraph`, `isEdgeCritical_bookGraph`: books `B_t` (`t ≥ 1`) are `3`-chromatic
   and edge-critical.
3. `hasUniqueProperColoring_pathGraph`: paths `P_m` (`m ≥ 2`) have a unique proper `2`-coloring.
4. `isFTuranGood_pathGraph_cycleGraph_odd`, `isFTuranGood_cycleGraph_even_cycleGraph_odd`
   (`Corollary 1.7`): `P_m` and `C_{2m}` are `C_{2ℓ+1}`-Turán-good for all `m, ℓ ≥ 1`.
5. `isFTuranGood_pathGraph_bookGraph` (`Corollary 1.8`): `P_m` is `B_t`-Turán-good for all
   `m, t ≥ 1`.
-/

public section

namespace Papers.arxiv_2012_12646

open Filter SimpleGraph
open scoped Asymptotics

/-! ### 1. Odd Cycles and Book Graphs: Chromatic Number and Edge-Criticality -/

/-- Every odd cycle `C_{2ℓ+1}` (`ℓ ≥ 1`) has chromatic number `3`. -/
theorem chromaticNumber_cycleGraph_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (cycleGraph (2 * ℓ + 1)).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_of_odd (2 * ℓ + 1) (by omega) ⟨ℓ, rfl⟩

/-- Every odd cycle `C_{2ℓ+1}` (`ℓ ≥ 1`) is edge-critical: deleting the wrap-around edge
`{0, 2ℓ}` yields a `2`-colorable graph. -/
theorem isEdgeCritical_cycleGraph_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (cycleGraph (2 * ℓ + 1)).IsEdgeCritical := by
  have hχ : (cycleGraph (2 * ℓ + 1)).chromaticNumber = (2 + 1 : ℕ) := by
    simpa using chromaticNumber_cycleGraph_odd hℓ
  let n : ℕ := 2 * ℓ + 1
  have : NeZero n := ⟨by omega⟩
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨2 * ℓ, by omega⟩
  have h1 : v₀ + 1 = u₀ := by
    ext; simp [u₀, v₀, Fin.val_add, show 2 * ℓ + 1 = n by rfl]
  have hadj : (cycleGraph n).Adj u₀ v₀ := by
    rw [← h1]
    exact (TauCeti.cycleGraph_adj_add_one (m := n) (by omega) v₀).symm
  have hcol : ((cycleGraph n).deleteEdges {s(u₀, v₀)}).Colorable 2 := by
    refine ⟨Coloring.mk (fun i : Fin n ↦ ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro a b hab
    obtain ⟨hcyc, hne_e⟩ := deleteEdges_adj.mp hab
    have hdiff : ∀ {x y : Fin n}, y = x + 1 → s(x, y) ≠ s(u₀, v₀) →
        (⟨x.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠
          ⟨y.1 % 2, Nat.mod_lt _ (by omega)⟩ := fun {x y} hxy hne hEq ↦ by
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      by_cases hx : x.1 = 2 * ℓ
      · have hx_eq : x = v₀ := Fin.ext hx
        have hy_eq : y = u₀ := by rw [hxy, hx_eq]; exact h1
        exact hne (by simp [hx_eq, hy_eq, Sym2.eq_swap])
      · have hy_val : y.1 = x.1 + 1 := by
          rw [hxy, Fin.val_add]
          have h1 : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        rw [hy_val] at hval
        omega
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with h | h
    · exact hdiff h hne_e
    · exact (hdiff h (fun hs ↦ hne_e (by simpa [Sym2.eq_swap] using hs))).symm
  exact (isEdgeCritical_iff_exists_adj_colorable hχ).mpr ⟨u₀, v₀, hadj, hcol⟩

/-- Every book graph `B_t` (`t ≥ 1`) has chromatic number `3`. -/
theorem chromaticNumber_bookGraph {t : ℕ} (ht : 1 ≤ t) :
    (bookGraph t).chromaticNumber = 3 := by
  simpa [bookGraph_def] using chromaticNumber_genBookGraph (r := 2) (k := t) ht

/-- Every book graph `B_t` (`t ≥ 1`) is edge-critical along its spine edge. -/
theorem isEdgeCritical_bookGraph {t : ℕ} (ht : 1 ≤ t) :
    (bookGraph t).IsEdgeCritical := by
  have hχ : (bookGraph t).chromaticNumber = (2 + 1 : ℕ) := by
    simpa using chromaticNumber_bookGraph ht
  have hdel : ((bookGraph t).deleteEdges
      {s(Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2))}).Colorable 2 := by
    rw [← chromaticNumber_le_iff_colorable]
    have hdelχ :=
      chromaticNumber_genBookGraph_deleteSpineEdge (r := 2) (k := t) (by omega) ht
    rw [bookGraph_def]
    convert hdelχ.le <;> decide
  exact (isEdgeCritical_iff_exists_adj_colorable hχ).mpr ⟨.inl 0, .inl 1, by simp, hdel⟩

/-! ### 2. Unique Coloring of Paths and Clique-Extension Isomorphisms -/

/-- Every path graph `P_m` (`m ≥ 2`) has a unique proper `2`-coloring. -/
theorem hasUniqueProperColoring_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    HasUniqueProperColoring (pathGraph m) 2 := by
  let C₀ : (pathGraph m).Coloring (Fin 2) :=
    Coloring.mk (fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} huv ↦ by
      rw [pathGraph_adj] at huv
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      omega
  refine (hasUniqueProperColoring_iff _ _).mpr ⟨C₀, fun C ↦ ?_⟩
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 (C ⟨0, by omega⟩)
  refine ⟨π, fun w ↦ ?_⟩
  suffices h : ∀ k : ℕ, ∀ hk : k < m, C ⟨k, hk⟩ = π (C₀ ⟨k, hk⟩) from h w.1 w.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : C₀ ⟨0, hk⟩ = 0 := Fin.ext (Nat.zero_mod 2)
    rw [h0]
    exact (Equiv.swap_apply_left (0 : Fin 2) (C ⟨0, by omega⟩)).symm
  | succ k ih =>
    intro hk
    have hk' : k < m := by omega
    have hprev := ih hk'
    have hadj : (pathGraph m).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := pathGraph_adj.mpr (Or.inl rfl)
    have hne1 : C ⟨k + 1, hk⟩ ≠ C ⟨k, hk'⟩ := (C.valid hadj).symm
    have hne2 : π (C₀ ⟨k + 1, hk⟩) ≠ C ⟨k, hk'⟩ := by
      rw [hprev]
      exact π.injective.ne (C₀.valid hadj).symm
    have h1 : (C ⟨k + 1, hk⟩).1 < 2 := (C ⟨k + 1, hk⟩).isLt
    have h2 : (π (C₀ ⟨k + 1, hk⟩)).1 < 2 := (π (C₀ ⟨k + 1, hk⟩)).isLt
    have h3 : (C ⟨k, hk'⟩).1 < 2 := (C ⟨k, hk'⟩).isLt
    have h13 : (C ⟨k + 1, hk⟩).1 ≠ (C ⟨k, hk'⟩).1 := fun h ↦ hne1 (Fin.ext h)
    have h23 : (π (C₀ ⟨k + 1, hk⟩)).1 ≠ (C ⟨k, hk'⟩).1 := fun h ↦ hne2 (Fin.ext h)
    exact Fin.ext (by omega)

private def pathExtEdge (m : ℕ) : Fin m → Fin 2 → Prop :=
  fun w i ↦ w.1 = m - 1 ∧ i = 0

private def pathExtensionIso {m : ℕ} (hm : 1 ≤ m) :
    cliqueExtension (pathGraph m) (pathExtEdge m) ≃g pathGraph (m + 2) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {u v} := by
    rcases u with w₁ | i₁ <;> rcases v with w₂ | i₂
    · simp only [cliqueExtension_adj_inl_inl, pathGraph_adj, finSumFinEquiv_apply_left,
        Fin.val_castAdd]
    · have := w₁.isLt
      simp only [cliqueExtension_adj_inl_inr, pathExtEdge, pathGraph_adj,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      fin_cases i₂
      · simp only [add_zero, Fin.zero_eta, Fin.isValue, and_true]
        constructor <;> intro h <;> omega
      · simp only [Nat.add_right_cancel_iff, Fin.mk_one, Fin.isValue, one_ne_zero, and_false,
          iff_false, not_or]
        constructor <;> omega
    · have := w₂.isLt
      simp only [cliqueExtension_adj_inr_inl, pathExtEdge, pathGraph_adj,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      fin_cases i₁
      · simp only [add_zero, Fin.zero_eta, Fin.isValue, and_true]
        constructor <;> intro h <;> omega
      · simp only [Nat.add_right_cancel_iff, Fin.mk_one, Fin.isValue, one_ne_zero, and_false,
          iff_false, not_or]
        constructor <;> omega
    · simp only [cliqueExtension_adj_inr_inr, pathGraph_adj, finSumFinEquiv_apply_right,
        Fin.val_natAdd]
      fin_cases i₁ <;> fin_cases i₂ <;> simp

private def cycleExtEdge (n : ℕ) : Fin n → Fin 2 → Prop :=
  fun w i ↦ (w.1 = n - 1 ∧ i = 0) ∨ (w.1 = 0 ∧ i = 1)

private def cycleExtensionIso {n : ℕ} (hn : 2 ≤ n) :
    cliqueExtension (pathGraph n) (cycleExtEdge n) ≃g cycleGraph (n + 2) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {u v} := by
    have hadj_iff : ∀ a b : Fin (n + 2),
        (cycleGraph (n + 2)).Adj a b ↔
          (a.1 + 1) % (n + 2) = b.1 ∨ (b.1 + 1) % (n + 2) = a.1 := fun a b ↦ by
      rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
      have h1 : ((1 : Fin (n + 2)) : ℕ) = 1 := Fin.val_one (n + 1)
      simp only [Fin.ext_iff, Fin.val_add, h1]
      rw [eq_comm (a := a.1), eq_comm (a := b.1)]
      exact or_comm
    rcases u with w₁ | i₁ <;> rcases v with w₂ | i₂
    · have := w₁.isLt; have := w₂.isLt
      simp only [cliqueExtension_adj_inl_inl, pathGraph_adj, hadj_iff, finSumFinEquiv_apply_left,
        Fin.val_castAdd]
      rw [Nat.mod_eq_of_lt (by omega : w₁.1 + 1 < n + 2),
        Nat.mod_eq_of_lt (by omega : w₂.1 + 1 < n + 2)]
    · have := w₁.isLt
      simp only [cliqueExtension_adj_inl_inr, cycleExtEdge, hadj_iff, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [Nat.mod_eq_of_lt (by omega : w₁.1 + 1 < n + 2)]
      fin_cases i₂
      · simp only [add_zero, Nat.mod_succ, Fin.zero_eta, Fin.isValue, and_true, zero_ne_one,
          and_false, or_false]
        constructor <;> intro h <;> omega
      · simp only [Nat.add_right_cancel_iff, Nat.mod_self, Fin.mk_one, Fin.isValue, one_ne_zero,
          and_false, and_true, false_or]
        constructor <;> intro h <;> omega
    · have := w₂.isLt
      simp only [cliqueExtension_adj_inr_inl, cycleExtEdge, hadj_iff, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      rw [Nat.mod_eq_of_lt (by omega : w₂.1 + 1 < n + 2)]
      fin_cases i₁
      · simp only [add_zero, Nat.mod_succ, Fin.zero_eta, Fin.isValue, and_true, zero_ne_one,
          and_false, or_false]
        constructor <;> intro h <;> omega
      · simp only [Nat.mod_self, Nat.add_right_cancel_iff, Fin.mk_one, Fin.isValue, one_ne_zero,
          and_false, and_true, false_or]
        constructor <;> intro h <;> omega
    · simp only [cliqueExtension_adj_inr_inr, hadj_iff, finSumFinEquiv_apply_right,
        Fin.val_natAdd]
      fin_cases i₁ <;> fin_cases i₂ <;> simp [Nat.mod_eq_of_lt (by omega : n + 1 < n + 2)]

private lemma isOrderedCliqueExtension_cycleExt {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    IsOrderedCliqueExtension (pathGraph n) (cycleExtEdge n) := by
  refine (isOrderedCliqueExtension_iff _ _).mpr ⟨?_, fun i ↦ ?_⟩
  · exact (colorable_congr (cycleExtensionIso hn)).mpr
      (IsBipartite.cycleGraph_of_even (Even.add heven ⟨1, rfl⟩))
  · fin_cases i
    · let S : Finset (Fin n ⊕ Fin 2) := {.inl ⟨n - 1, by omega⟩, .inr 0}
      refine ⟨S, ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair (by simp)⟩, by simp [S], fun j hj ↦ ?_⟩
      · simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact (cliqueExtension_adj_inl_inr _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
        · exact (cliqueExtension_adj_inr_inl _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd rfl hxy
      · fin_cases j
        · exact absurd hj (by decide)
        · simp [S]
    · let S : Finset (Fin n ⊕ Fin 2) := {.inl ⟨0, by omega⟩, .inr 1}
      refine ⟨S, ⟨fun x hx y hy hxy ↦ ?_, Finset.card_pair (by simp)⟩, by simp [S],
        fun j hj ↦ absurd hj (by fin_cases j <;> decide)⟩
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact (cliqueExtension_adj_inl_inr _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
      · exact (cliqueExtension_adj_inr_inl _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd rfl hxy

/-! ### 3. Factored Path and Even-Cycle Turán-Goodness for 3-Chromatic Edge-Critical Targets -/

private lemma isFTuranGood_and_isKTuranGood_pathGraph_of_edgeCritical
    {U : Type*} [Finite U] {F : SimpleGraph U}
    (hχ : F.chromaticNumber = (3 : ℕ)) (hcrit : F.IsEdgeCritical)
    (hlittleO : (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) F : ℝ))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) :
    ∀ m : ℕ, 1 ≤ m → IsFTuranGood (pathGraph m) F ∧ IsKTuranGood (pathGraph m) 3 := by
  have hχ' : F.chromaticNumber = (2 + 1 : ℕ) := by simpa using hχ
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
    · have hiso : pathGraph 1 ≃g (⊤ : SimpleGraph (Fin 1)) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := fun {a b} ↦ by fin_cases a; fin_cases b; simp [pathGraph] }
      have hF : IsFTuranGood (⊤ : SimpleGraph (Fin 1)) F :=
        (isFTuranGood_iff _ _).mpr
          ⟨free_of_chromaticNumber_eq_of_colorable hχ'
              ((IsBipartite.pathGraph 1).of_hom hiso.symm.toHom),
            isTuranGood_top_of_isEdgeCritical F hcrit (by omega) hχ' (by omega) (by omega)⟩
      have hK : IsKTuranGood (⊤ : SimpleGraph (Fin 1)) 3 :=
        (isKTuranGood_iff _ _).mpr ((isFTuranGood_iff _ _).mpr
          ⟨free_of_chromaticNumber_eq_of_colorable
              (by rw [chromaticNumber_top, Fintype.card_fin])
              ((IsBipartite.pathGraph 1).of_hom hiso.symm.toHom),
            isTuranGood_top (r := 1) (k := 2) (by omega) (by omega)⟩)
      exact ⟨(isFTuranGood_congr hiso .refl).mpr hF, (isKTuranGood_congr hiso 3).mpr hK⟩
    · have hiso : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by intro a b; rw [pathGraph_two_eq_top]; rfl }
      have hF : IsFTuranGood (⊤ : SimpleGraph (Fin 2)) F :=
        (isFTuranGood_iff _ _).mpr
          ⟨free_of_chromaticNumber_eq_of_colorable hχ' (colorable_of_fintype _),
            isTuranGood_top_of_isEdgeCritical F hcrit (by omega) hχ' (by omega) (by omega)⟩
      exact ⟨(isFTuranGood_congr hiso .refl).mpr hF,
        (isKTuranGood_congr hiso 3).mpr (isKTuranGood_top_fin_two (by omega))⟩
    · obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 2 := ⟨m - 2, by omega⟩
      have hm₀ : 1 ≤ m₀ := by omega
      obtain ⟨hHF, hHk⟩ := ih m₀ (by omega) hm₀
      have hsup : IsCliqueExtensionSupport (pathGraph m₀) (pathExtEdge m₀)
          ({⟨m₀ - 1, by omega⟩} : Set (Fin m₀)) :=
        (isCliqueExtensionSupport_iff _ _ _).mpr
          ⟨fun a ha b hb hab ↦ absurd (ha.trans hb.symm) hab,
            fun w i ⟨hw, _⟩ ↦ Fin.ext hw⟩
      have hcol : (cliqueExtension (pathGraph m₀) (pathExtEdge m₀)).Colorable 2 :=
        (colorable_congr (pathExtensionIso hm₀)).mpr (IsBipartite.pathGraph (m₀ + 2))
      have hfree : (⊤ : SimpleGraph (Fin 3)).Free
          (cliqueExtension (pathGraph m₀) (pathExtEdge m₀)) :=
        cliqueFree_iff_free_top_fin.mp (hcol.cliqueFree (by omega))
      have hF_ext := (isFTuranGood_cliqueExtension_of_isEdgeCritical
        hχ hcrit hlittleO hHF hHk hsup hfree).1
      have hK_ext := isKTuranGood_cliqueExtension hHk hsup hfree
      exact ⟨(isFTuranGood_congr (pathExtensionIso hm₀) .refl).mp hF_ext,
        (isKTuranGood_congr (pathExtensionIso hm₀) 3).mp hK_ext⟩

private lemma isFTuranGood_cycleGraph_even_of_edgeCritical
    {U : Type*} [Finite U] {F : SimpleGraph U}
    (hχ : F.chromaticNumber = (3 : ℕ)) (hcrit : F.IsEdgeCritical)
    (hlittleO : (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) F : ℝ))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2)
    {m : ℕ} (hm : 1 ≤ m) :
    IsFTuranGood (cycleGraph (2 * m)) F := by
  have hpath := isFTuranGood_and_isKTuranGood_pathGraph_of_edgeCritical hχ hcrit hlittleO
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hiso : cycleGraph (2 * 1) ≃g pathGraph 2 :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by intro a b; rw [cycleGraph_two_eq_top, pathGraph_two_eq_top]; rfl }
    exact (isFTuranGood_congr hiso .refl).mpr (hpath 2 (by omega)).1
  · let n : ℕ := 2 * m - 2
    have hn : 2 ≤ n := by omega
    have h2m : n + 2 = 2 * m := by omega
    obtain ⟨hHF, hHk⟩ := hpath n (by omega)
    have huniq := hasUniqueProperColoring_pathGraph hn
    have hord := isOrderedCliqueExtension_cycleExt hn ⟨m - 1, by omega⟩
    have hF_ext := (isFTuranGood_orderedCliqueExtension_of_isEdgeCritical
      hχ hcrit hlittleO hHF hHk huniq hord).1
    have hiso : cliqueExtension (pathGraph n) (cycleExtEdge n) ≃g cycleGraph (2 * m) :=
      h2m ▸ cycleExtensionIso hn
    exact (isFTuranGood_congr hiso .refl).mp hF_ext

/-! ### 4. Corollaries 1.7 and 1.8 -/

/-- `Corollary 1.7` (part 1, `main.tex:223-225`): for all positive integers `m` and `ℓ`,
the path `P_m` (`pathGraph m`) is `C_{2ℓ+1}`-Turán-good. -/
theorem isFTuranGood_pathGraph_cycleGraph_odd {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    IsFTuranGood (pathGraph m) (cycleGraph (2 * ℓ + 1)) :=
  (isFTuranGood_and_isKTuranGood_pathGraph_of_edgeCritical
    (chromaticNumber_cycleGraph_odd hℓ) (isEdgeCritical_cycleGraph_odd hℓ)
    (isLittleO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd hℓ) m hm).1

/-- `Corollary 1.7` (part 2, `main.tex:223-225`): for all positive integers `m` and `ℓ`,
the even cycle `C_{2m}` (`cycleGraph (2 * m)`) is `C_{2ℓ+1}`-Turán-good. -/
theorem isFTuranGood_cycleGraph_even_cycleGraph_odd {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    IsFTuranGood (cycleGraph (2 * m)) (cycleGraph (2 * ℓ + 1)) :=
  isFTuranGood_cycleGraph_even_of_edgeCritical
    (chromaticNumber_cycleGraph_odd hℓ) (isEdgeCritical_cycleGraph_odd hℓ)
    (isLittleO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd hℓ) hm

/-- `Corollary 1.8` (`main.tex:229-231`): for all positive integers `m` and `t`,
the path `P_m` (`pathGraph m`) is `B_t`-Turán-good. -/
theorem isFTuranGood_pathGraph_bookGraph {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    IsFTuranGood (pathGraph m) (bookGraph t) :=
  (isFTuranGood_and_isKTuranGood_pathGraph_of_edgeCritical
    (chromaticNumber_bookGraph ht) (isEdgeCritical_bookGraph ht)
    (isLittleO_generalizedExtremalNumber_top_fin_three_bookGraph ht) m hm).1

end Papers.arxiv_2012_12646
