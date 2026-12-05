module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11706.Simultaneous

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses and Source-Threshold Counterexample

This module provides concrete, non-degenerate intended-domain witnesses inhabiting all hypotheses
of the main theorems in `Papers.arxiv_2011_11706`, together with a compiling counterexample to
the threshold implication in `main.tex:1092, 1107-1108`.

## Main definitions

* `Papers.arxiv_2011_11706.starGraph4`: the 5-vertex planar star graph `K_{1,4}` on `Fin 5`.
* `Papers.arxiv_2011_11706.cycleGraph4`: the 4-vertex planar 4-cycle `C_4` on `Fin 4`.

## Main results

* `Papers.arxiv_2011_11706.starGraph4_isTopologicallyPlanar`,
  `Papers.arxiv_2011_11706.cycleGraph4_isTopologicallyPlanar`: explicit topological planar
  drawings in `ℂ`.
* `Papers.arxiv_2011_11706.vorotnikova_threshold_counterexample`: on the planar star graph
  `K_{1,4}` with `k = 25`, `A'(K_{1,4}) = 4 ≥ 25 / 12.5` while `m(K_{1,4}) = 1 < 25 / 12.5`,
  refuting the literal threshold implication in `main.tex:1092, 1107-1108` and motivating the
  repaired threshold `z₃ ≥ k` in `Simultaneous.lean`.
* `Papers.arxiv_2011_11706.joint_nonvacuity_witness`: simultaneous intended-domain witness for
  all headline theorems (arboricity, planarity, sampling, streaming, and simultaneous protocol)
  on the non-acyclic planar graph `C_4`.
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph

section StraightLineHelper

/-- Straight-line path between two complex points `a` and `b`. -/
private noncomputable def segPath (a b : ℂ) : _root_.Path a b where
  toFun t := (1 - (t : ℝ)) • a + (t : ℝ) • b
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Straight-line path between distinct complex points is injective. -/
private lemma segPath_injective {a b : ℂ} (hab : a ≠ b) : Function.Injective (segPath a b) := by
  intro t₁ t₂ h
  have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) • (b - a) = 0 := by
    have h1 : (1 - (t₁ : ℝ)) • a + (t₁ : ℝ) • b = (1 - (t₂ : ℝ)) • a + (t₂ : ℝ) • b := h
    rw [Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul] at h1
    rw [Complex.real_smul]
    push_cast at h1 ⊢
    linear_combination h1
  rcases smul_eq_zero.mp hdiff with ht | hba
  · exact Subtype.ext (by linarith)
  · exact False.elim (hab (sub_eq_zero.mp hba).symm)

/-- Straight-line segment range is symmetric under endpoint reversal. -/
private lemma segPath_range_symm (a b : ℂ) :
    Set.range (segPath b a) = Set.range (segPath a b) := by
  ext z
  simp only [Set.mem_range, segPath, Path.coe_mk_mk]
  constructor <;> rintro ⟨t, rfl⟩
  · refine ⟨⟨1 - t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  · refine ⟨⟨1 - t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring

end StraightLineHelper

section StarWitness

/-- The planar star graph `K_{1,4}` on `Fin 5` with center `0` and four leaves `1, 2, 3, 4`. -/
def starGraph4 : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by rintro u v (h | h) <;> [exact Or.inr h; exact Or.inl h]⟩
  loopless := ⟨by rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h2 h1⟩

/-- Decidability of adjacency for `starGraph4`. -/
instance instDecidableRelStarGraph4Adj : DecidableRel starGraph4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- `starGraph4` is topologically planar via the standard four-axis star embedding in `ℂ`. -/
theorem starGraph4_isTopologicallyPlanar : starGraph4.IsTopologicallyPlanar := by
  let ν : Fin 5 → ℂ := ![0, 1, Complex.I, -1, -Complex.I]
  let γ : ∀ ⦃u v : Fin 5⦄, starGraph4.Adj u v → _root_.Path (ν u) (ν v) :=
    fun u v _ ↦ segPath (ν u) (ν v)
  have hν_inj : Function.Injective ν := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      have hre := congrArg Complex.re hab
      have him := congrArg Complex.im hab
      simp [ν] at hre him
    all_goals linarith
  -- Characterize open interior coordinates of each of the 4 star edges.
  have hioo : ∀ {u v : Fin 5} (h : starGraph4.Adj u v) {z : ℂ},
      z ∈ γ h '' Set.Ioo (0 : unitInterval) 1 →
      (s(u, v) = s(0, 1) ∧ 0 < z.re ∧ z.re < 1 ∧ z.im = 0) ∨
      (s(u, v) = s(0, 2) ∧ z.re = 0 ∧ 0 < z.im ∧ z.im < 1) ∨
      (s(u, v) = s(0, 3) ∧ -1 < z.re ∧ z.re < 0 ∧ z.im = 0) ∨
      (s(u, v) = s(0, 4) ∧ z.re = 0 ∧ -1 < z.im ∧ z.im < 0) := by
    intro u v h z ⟨t, ⟨ht0, ht1⟩, hz⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have hre : z.re = (1 - (t : ℝ)) * (ν u).re + (t : ℝ) * (ν v).re := by
      rw [← hz]; simp [γ, segPath, Complex.real_smul]
    have him : z.im = (1 - (t : ℝ)) * (ν u).im + (t : ℝ) * (ν v).im := by
      rw [← hz]; simp [γ, segPath, Complex.real_smul]
    fin_cases u <;> fin_cases v
    all_goals
      first
      | (simp [starGraph4] at h; done)
      | (simp [ν] at hre him
         first
         | exact Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩
         | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
         | exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))
         | exact Or.inr (Or.inr (Or.inr ⟨by decide, by linarith, by linarith, by linarith⟩)))
  rw [isTopologicallyPlanar_iff]
  refine ⟨ν, γ, isPlanarDrawing_iff.mpr ⟨hν_inj,
    fun u v h ↦ segPath_injective (fun heq ↦ h.ne (hν_inj heq)),
    fun u v _ ↦ segPath_range_symm (ν u) (ν v), fun u v h w hw ↦ ?_,
    fun u v u' v' h h' hne ↦ ?_⟩⟩
  · have hw_coord : ((ν w).re = 0 ∧ (ν w).im = 0) ∨ ((ν w).re = 1 ∧ (ν w).im = 0) ∨
        ((ν w).re = 0 ∧ (ν w).im = 1) ∨ ((ν w).re = -1 ∧ (ν w).im = 0) ∨
        ((ν w).re = 0 ∧ (ν w).im = -1) := by
      fin_cases w <;> simp [ν]
    rcases hioo h hw with ⟨_, hr1, hr2, hi⟩ | ⟨_, hr, hi1, hi2⟩ |
        ⟨_, hr1, hr2, hi⟩ | ⟨_, hr, hi1, hi2⟩ <;>
      rcases hw_coord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      linarith
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases hioo h hz1 with ⟨he1, hr1, _, hi1⟩ | ⟨he1, hr1, hi1, _⟩ |
        ⟨he1, _, hr1, hi1⟩ | ⟨he1, hr1, _, hi1⟩ <;>
      rcases hioo h' hz2 with ⟨he2, hr2, _, hi2⟩ | ⟨he2, hr2, hi2, _⟩ |
        ⟨he2, _, hr2, hi2⟩ | ⟨he2, hr2, _, hi2⟩ <;>
      first | exact hne (he1.trans he2.symm) | linarith

/-- Exact matching size of `starGraph4`: `m(K_{1,4}) = 1`. -/
theorem matchingSize_starGraph4 : matchingSize starGraph4 = 1 := by
  classical
  apply le_antisymm
  · obtain ⟨M, hM, hcard⟩ := exists_max_matching starGraph4
    rw [← hcard]
    by_contra hgt
    have hge2 : 2 ≤ M.edgeSet.ncard := by omega
    have hgt1 : 1 < M.edgeSet.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt1
    have hm1 : e₁ ∈ M.edgeSet := Set.mem_toFinset.mp he₁
    have hm2 : e₂ ∈ M.edgeSet := Set.mem_toFinset.mp he₂
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hab : M.Adj a b := hm1
        have hcd : M.Adj c d := hm2
        have h0_ab : a = 0 ∨ b = 0 := by
          rcases M.adj_sub hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        have h0_cd : c = 0 ∨ d = 0 := by
          rcases M.adj_sub hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases h0_ab with rfl | rfl <;> rcases h0_cd with rfl | rfl
        · exact hne (by rw [(hM (M.edge_vert hab)).unique hab hcd])
        · exact hne (by rw [(hM (M.edge_vert hab)).unique hab hcd.symm, Sym2.eq_swap])
        · exact hne (by rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd, Sym2.eq_swap])
        · exact hne (by rw [(hM (M.edge_vert hab.symm)).unique hab.symm hcd.symm])
  · let E : Finset (Sym2 (Fin 5)) := {s(0, 1)}
    have hE : ∀ e ∈ E, e ∈ starGraph4.edgeSet := by
      intro e he
      rw [Finset.mem_singleton.mp he]
      exact Or.inl ⟨rfl, by decide⟩
    let M := matchingOfEdgeFinset starGraph4 E hE
    have hM : M.IsMatching :=
      isMatching_matchingOfEdgeFinset starGraph4 E hE fun e₁ h1 e₂ h2 _ _ _ ↦ by
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    have hle := ncard_edgeSet_le_matchingSize hM
    simpa [M, edgeSet_matchingOfEdgeFinset, E] using hle

/-- Exact value of the McGregor--Vorotnikova estimator on `starGraph4`: `A'(K_{1,4}) = 4`. -/
theorem vorotnikovaEstimator_starGraph4 : vorotnikovaEstimator starGraph4 = 4 := by
  rw [vorotnikovaEstimator_eq_degree]
  have hn0 : starGraph4.neighborFinset 0 = {1, 2, 3, 4} := by
    ext x; rw [mem_neighborFinset]; fin_cases x <;> simp [starGraph4]
  have hn_leaf : ∀ u : Fin 5, u ≠ 0 → starGraph4.neighborFinset u = {0} := by
    intro u hu; ext x; rw [mem_neighborFinset]; fin_cases u <;> fin_cases x <;>
      simp [starGraph4] at hu ⊢
  have hd0 : starGraph4.degree 0 = 4 := by
    rw [← starGraph4.card_neighborFinset_eq_degree, hn0]; decide
  have hd1 : starGraph4.degree 1 = 1 := by
    rw [← starGraph4.card_neighborFinset_eq_degree, hn_leaf 1 (by decide)]; decide
  have hd2 : starGraph4.degree 2 = 1 := by
    rw [← starGraph4.card_neighborFinset_eq_degree, hn_leaf 2 (by decide)]; decide
  have hd3 : starGraph4.degree 3 = 1 := by
    rw [← starGraph4.card_neighborFinset_eq_degree, hn_leaf 3 (by decide)]; decide
  have hd4 : starGraph4.degree 4 = 1 := by
    rw [← starGraph4.card_neighborFinset_eq_degree, hn_leaf 4 (by decide)]; decide
  rw [Fin.sum_univ_five, hd0, hd1, hd2, hd3, hd4]
  norm_num

/-- **Counterexample to the threshold implication in `main.tex:1092, 1107-1108`**:
on the finite topologically planar star graph `K_{1,4}` with `k = 25`, we have
`A'(K_{1,4}) = 4 ≥ 25 / 12.5` while `m(K_{1,4}) = 1 < 25 / 12.5`. This demonstrates that
`z₃ ≥ k / 12.5` does not imply `m(G) ≥ k / 12.5`, motivating the repaired threshold `z₃ ≥ k`. -/
theorem vorotnikova_threshold_counterexample :
    starGraph4.IsTopologicallyPlanar ∧
      (25 : ℝ) / 12.5 ≤ vorotnikovaEstimator starGraph4 ∧
      (matchingSize starGraph4 : ℝ) < (25 : ℝ) / 12.5 := by
  refine ⟨starGraph4_isTopologicallyPlanar, ?_, ?_⟩
  · rw [vorotnikovaEstimator_starGraph4]; norm_num
  · rw [matchingSize_starGraph4]; norm_num

end StarWitness

section CycleWitness

/-- The planar 4-cycle graph `C_4` on `Fin 4` with edges `0-1-2-3-0`. -/
def cycleGraph4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> simp at h⟩

/-- Decidability of adjacency for `cycleGraph4`. -/
instance instDecidableRelCycleGraph4Adj : DecidableRel cycleGraph4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
     (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
     (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
     (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)))

/-- `cycleGraph4` is topologically planar via the unit-square embedding `0, 1, 1+i, i` in `ℂ`. -/
theorem cycleGraph4_isTopologicallyPlanar : cycleGraph4.IsTopologicallyPlanar := by
  let ν : Fin 4 → ℂ := ![0, 1, 1 + Complex.I, Complex.I]
  let γ : ∀ ⦃u v : Fin 4⦄, cycleGraph4.Adj u v → _root_.Path (ν u) (ν v) :=
    fun u v _ ↦ segPath (ν u) (ν v)
  have hν_inj : Function.Injective ν := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      have hre := congrArg Complex.re hab
      have him := congrArg Complex.im hab
      simp [ν] at hre him
  have hioo : ∀ {u v : Fin 4} (h : cycleGraph4.Adj u v) {z : ℂ},
      z ∈ γ h '' Set.Ioo (0 : unitInterval) 1 →
      (s(u, v) = s(0, 1) ∧ 0 < z.re ∧ z.re < 1 ∧ z.im = 0) ∨
      (s(u, v) = s(1, 2) ∧ z.re = 1 ∧ 0 < z.im ∧ z.im < 1) ∨
      (s(u, v) = s(2, 3) ∧ 0 < z.re ∧ z.re < 1 ∧ z.im = 1) ∨
      (s(u, v) = s(3, 0) ∧ z.re = 0 ∧ 0 < z.im ∧ z.im < 1) := by
    intro u v h z ⟨t, ⟨ht0, ht1⟩, hz⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have hre : z.re = (1 - (t : ℝ)) * (ν u).re + (t : ℝ) * (ν v).re := by
      rw [← hz]; simp [γ, segPath, Complex.real_smul]
    have him : z.im = (1 - (t : ℝ)) * (ν u).im + (t : ℝ) * (ν v).im := by
      rw [← hz]; simp [γ, segPath, Complex.real_smul]
    fin_cases u <;> fin_cases v
    all_goals
      first
      | (simp [cycleGraph4] at h; done)
      | (simp [ν] at hre him
         first
         | exact Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩
         | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
         | exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))
         | exact Or.inr (Or.inr (Or.inr ⟨by decide, by linarith, by linarith, by linarith⟩)))
  rw [isTopologicallyPlanar_iff]
  refine ⟨ν, γ, isPlanarDrawing_iff.mpr ⟨hν_inj,
    fun u v h ↦ segPath_injective (fun heq ↦ h.ne (hν_inj heq)),
    fun u v _ ↦ segPath_range_symm (ν u) (ν v), fun u v h w hw ↦ ?_,
    fun u v u' v' h h' hne ↦ ?_⟩⟩
  · have hw_coord : ((ν w).re = 0 ∧ (ν w).im = 0) ∨ ((ν w).re = 1 ∧ (ν w).im = 0) ∨
        ((ν w).re = 1 ∧ (ν w).im = 1) ∨ ((ν w).re = 0 ∧ (ν w).im = 1) := by
      fin_cases w <;> simp [ν]
    rcases hioo h hw with ⟨_, hr1, hr2, hi⟩ | ⟨_, hr, hi1, hi2⟩ |
        ⟨_, hr1, hr2, hi⟩ | ⟨_, hr, hi1, hi2⟩ <;>
      rcases hw_coord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      linarith
  · rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases hioo h hz1 with ⟨he1, hr1, hr1', hi1⟩ | ⟨he1, hr1, hi1, hi1'⟩ |
        ⟨he1, hr1, hr1', hi1⟩ | ⟨he1, hr1, hi1, hi1'⟩ <;>
      rcases hioo h' hz2 with ⟨he2, hr2, hr2', hi2⟩ | ⟨he2, hr2, hi2, hi2'⟩ |
        ⟨he2, hr2, hr2', hi2⟩ | ⟨he2, hr2, hi2, hi2'⟩ <;>
      first | exact hne (he1.trans he2.symm) | linarith

/-- `cycleGraph4` has arboricity at most `2` (edge-partition into two matchings of size `2`). -/
theorem cycleGraph4_hasArboricityLE_two : HasArboricityLE cycleGraph4 2 := by
  let F0 : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩ }
  let F1 : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
      symm := ⟨by intro u v h; fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨by intro u h; fin_cases u <;> simp at h⟩ }
  have hacyc0 : F0.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ b _ hab p =>
      cases p with
      | nil => simp at hlen
      | @cons _ d _ hbd q =>
        have hvd : v = d := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hbd with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            first | rfl | exact False.elim (by simp at h1)
        have hnd := hc.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inl (hvd ▸ Sym2.eq_swap))
  have hacyc1 : F1.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ b _ hab p =>
      cases p with
      | nil => simp at hlen
      | @cons _ d _ hbd q =>
        have hvd : v = d := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hbd with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
            first | rfl | exact False.elim (by simp at h1)
        have hnd := hc.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inl (hvd ▸ Sym2.eq_swap))
  rw [hasArboricityLE_iff]
  refine ⟨![F0, F1], fun i ↦ ?_, fun i u v huv ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> [exact hacyc0; exact hacyc1]
  · fin_cases i <;>
      (rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [cycleGraph4])
  · ext u v
    simp only [iSup_adj, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      F0, F1, cycleGraph4]
    constructor
    · rintro ((h | h | h | h) | (h | h | h | h)) <;> simp [h]
    · rintro (h | h | h | h | h | h | h | h) <;> simp [h]
  · dsimp only
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [F1] at he2
      · rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [F0] at he2
      · exact hij rfl

/-- Exact matching size `m(C_4) = 2` and locally superior count `ℓ(C_4) = 4`. -/
theorem cycleGraph4_invariants :
    matchingSize cycleGraph4 = 2 ∧ locallySuperiorCount cycleGraph4 = 4 := by
  constructor
  · apply le_antisymm
    · have h := two_mul_matchingSize_le_card cycleGraph4
      rw [Nat.card_fin] at h
      omega
    · let E : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
      have hE : ∀ e ∈ E, e ∈ cycleGraph4.edgeSet := by
        intro e he
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> simp [cycleGraph4]
      let M := matchingOfEdgeFinset cycleGraph4 E hE
      have hM : M.IsMatching := isMatching_matchingOfEdgeFinset cycleGraph4 E hE (by
        intro e₁ h1 e₂ h2 v hv1 hv2
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · rfl
        · fin_cases v <;> simp at hv1 hv2
        · fin_cases v <;> simp at hv1 hv2
        · rfl)
      have hle := ncard_edgeSet_le_matchingSize hM
      have hcard : E.card = 2 := Finset.card_pair (by decide)
      simpa [M, edgeSet_matchingOfEdgeFinset, hcard] using hle
  · have hdeg : ∀ u : Fin 4, cycleGraph4.degree u = 2 := by
      intro u
      rw [← cycleGraph4.card_neighborFinset_eq_degree]
      fin_cases u
      · change (cycleGraph4.neighborFinset 0).card = 2
        have : cycleGraph4.neighborFinset 0 = {1, 3} := by
          ext x; rw [mem_neighborFinset]; fin_cases x <;> simp [cycleGraph4]
        rw [this]; decide
      · change (cycleGraph4.neighborFinset 1).card = 2
        have : cycleGraph4.neighborFinset 1 = {0, 2} := by
          ext x; rw [mem_neighborFinset]; fin_cases x <;> simp [cycleGraph4]
        rw [this]; decide
      · change (cycleGraph4.neighborFinset 2).card = 2
        have : cycleGraph4.neighborFinset 2 = {1, 3} := by
          ext x; rw [mem_neighborFinset]; fin_cases x <;> simp [cycleGraph4]
        rw [this]; decide
      · change (cycleGraph4.neighborFinset 3).card = 2
        have : cycleGraph4.neighborFinset 3 = {0, 2} := by
          ext x; rw [mem_neighborFinset]; fin_cases x <;> simp [cycleGraph4]
        rw [this]; decide
    have hset : locallySuperiorSet cycleGraph4 = Set.univ := by
      ext u
      simp only [mem_locallySuperiorSet_iff, Set.mem_univ, iff_true,
        isLocallySuperior_iff_degree]
      fin_cases u
      · exact ⟨1, by simp [cycleGraph4], by rw [hdeg, hdeg]⟩
      · exact ⟨0, by simp [cycleGraph4], by rw [hdeg, hdeg]⟩
      · exact ⟨1, by simp [cycleGraph4], by rw [hdeg, hdeg]⟩
      · exact ⟨0, by simp [cycleGraph4], by rw [hdeg, hdeg]⟩
    rw [locallySuperiorCount_eq_ncard, hset, Set.ncard_univ, Nat.card_fin]

/-- **Joint Non-Vacuity Witness**: the 4-cycle `C_4` simultaneously inhabits all hypotheses of
the arboricity, planar, high-level sampling, edge-sampling, vertex-arrival streaming, and
2-player simultaneous communication theorems on a non-acyclic, nontrivial planar graph with
`m(C_4) = 2` and `ℓ(C_4) = 4`. -/
theorem joint_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (s_stream : List (Fin 4 × Finset (Fin 4))) (P : VertexPartition 4 2),
      G.IsTopologicallyPlanar ∧ HasArboricityLE G 2 ∧
      matchingSize G = 2 ∧ locallySuperiorCount G = 4 ∧
      IsVertexArrivalStream G s_stream ∧
      (planarMatchingStream 4 (1 / 2) (by omega)).SpaceLE 4 (streamSpaceBits 4 (1 / 2)) ∧
      (planarMatchingStream 4 (1 / 2) (by omega)).errorProb
        (fun _ est ↦ (matchingSize G : ℝ) ≤ est ∧ est ≤ (3.5 + 1 / 2) * (matchingSize G : ℝ))
        s_stream ≤ 1 / 8 ∧
      (planarSimultaneousProtocol 4 2 3 (1 / 2) (4 / 3) (by omega)).CommLE
        (simCommBits 4 3 (1 / 2)) ∧
      (planarSimultaneousProtocol 4 2 3 (1 / 2) (4 / 3) (by omega)).errorProb G P
        (fun est ↦ (matchingSize G : ℝ) ≤ est ∧ est ≤ (3.5 + 1 / 2) * (matchingSize G : ℝ)) ≤
        1 / 4 := by
  let s_stream : List (Fin 4 × Finset (Fin 4)) :=
    [(0, cycleGraph4.neighborFinset 0), (1, cycleGraph4.neighborFinset 1),
     (2, cycleGraph4.neighborFinset 2), (3, cycleGraph4.neighborFinset 3)]
  have hs : IsVertexArrivalStream cycleGraph4 s_stream := by
    rw [isVertexArrivalStream_iff]
    refine ⟨by decide, fun u ↦ by fin_cases u <;> decide, fun p hp ↦ ?_⟩
    simp only [s_stream, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  let P : VertexPartition 4 2 :=
    { part := ![({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))]
      pairwiseDisjoint := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · decide
        · decide
        · exact False.elim (hij rfl)
      biUnion_eq_univ := by decide }
  have hstr := streaming_planar_matching_approx (n := 4) (by omega) (ε := 1 / 2) (by norm_num)
    cycleGraph4_isTopologicallyPlanar hs
  have hsim := simultaneous_protocol_planar (n := 4) (t := 2) (by omega) (ε := 1 / 2) (by norm_num)
    cycleGraph4_isTopologicallyPlanar P
  exact ⟨cycleGraph4, instDecidableRelCycleGraph4Adj, s_stream, P,
    cycleGraph4_isTopologicallyPlanar, cycleGraph4_hasArboricityLE_two,
    cycleGraph4_invariants.1, cycleGraph4_invariants.2, hs, hstr.1, hstr.2, hsim.1, hsim.2⟩

end CycleWitness

end Papers.arxiv_2011_11706
