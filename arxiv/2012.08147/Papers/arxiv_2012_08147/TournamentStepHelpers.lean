module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ji-Hwan Jung, Suh-Ryung Kim, Hyesun Yoon,
"On competition indices and periods of multipartite tournaments", arXiv:2012.08147 (v1),
https://arxiv.org/abs/2012.08147v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08147.Tournaments

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Edge-Deletion Complements and Small Step-Competition Helpers for Tournaments

This module provides reusable helpers for deleting embedded copies of paths and 3-cycles from the
complete graph (`topMinusCopy`) as well as low-step (`m = 2, 3`) tournament adjacency lemmas and
the `s_1 = s_2 = s_3 = 1` directed 3-cycle classification used in
`Papers.arxiv_2012_08147.TournamentStepGraphs`.

## Main declarations

- `Papers.arxiv_2012_08147.topMinusCopy_pathGraph_two_eq`
- `Papers.arxiv_2012_08147.topMinusCopy_pathGraph_three_eq`
- `Papers.arxiv_2012_08147.topMinusCopy_pathGraph_four_eq`
- `Papers.arxiv_2012_08147.topMinusCopy_cycleGraph_three_eq`
- `Papers.arxiv_2012_08147.stepCompetitionGraph_eq_topMinusCopy_cycleGraph_three_of_three_ones`
- `Papers.arxiv_2012_08147.stepCompetitionGraph_three_and_four_of_s2_s3_eq_two`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`), Section 5,
   (lines 989–1014): structural helpers supporting
  `Papers.arxiv_2012_08147.TournamentStepGraphs`.

## Source discrepancy

See `Papers.arxiv_2012_08147.TournamentStepGraphs` for the two source discrepancy in Theorem 5.1
(, Ahn 1999).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2012_08147

section TournamentStepHelpers

variable {V : Type*}

private lemma topMinusCopy_eq_of_edge_iff {W : Type*} {H₀ : SimpleGraph W} (f : W ↪ V)
    {P : V → V → Prop} {G : SimpleGraph V}
    (hG : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ¬ P u v)
    (hP : ∀ u v : V, P u v ↔ ∃ a b : W, H₀.Adj a b ∧ f a = u ∧ f b = v) :
    ∃ f' : W ↪ V, G = topMinusCopy H₀ f' := by
  refine ⟨f, ?_⟩
  ext u v
  rw [hG, topMinusCopy_adj]
  exact and_congr_right fun _ ↦ not_congr (hP u v)

/-- Express a simple graph missing only `{a, b}` as `topMinusCopy (pathGraph 2) f`. -/
lemma topMinusCopy_pathGraph_two_eq {a b : V} (hab : a ≠ b) (G : SimpleGraph V)
    (hG : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :
    ∃ f : Fin 2 ↪ V, G = topMinusCopy (SimpleGraph.pathGraph 2) f := by
  let f : Fin 2 ↪ V :=
    ⟨![a, b], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only at hij
      exacts [rfl, (hab hij).elim, (hab hij.symm).elim, rfl]⟩
  refine topMinusCopy_eq_of_edge_iff f hG fun u v ↦ ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨0, 1, by decide, rfl, rfl⟩, ⟨1, 0, by decide, rfl, rfl⟩]
  · rintro ⟨i, j, hij, rfl, rfl⟩
    rw [SimpleGraph.pathGraph_adj] at hij
    fin_cases i <;> fin_cases j
    all_goals
      try (exfalso; revert hij; decide)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

/-- Express a simple graph missing only the 2-edge path `a - b - c` as
`topMinusCopy (pathGraph 3) f`. -/
lemma topMinusCopy_pathGraph_three_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (G : SimpleGraph V)
    (hG : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧
      ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b))) :
    ∃ f : Fin 3 ↪ V, G = topMinusCopy (SimpleGraph.pathGraph 3) f := by
  let f : Fin 3 ↪ V :=
    ⟨![a, b, c], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only at hij
      exacts [rfl, (hab hij).elim, (hac hij).elim, (hab hij.symm).elim, rfl, (hbc hij).elim,
        (hac hij.symm).elim, (hbc hij.symm).elim, rfl]⟩
  refine topMinusCopy_eq_of_edge_iff f hG fun u v ↦ ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨0, 1, by decide, rfl, rfl⟩, ⟨1, 0, by decide, rfl, rfl⟩,
      ⟨1, 2, by decide, rfl, rfl⟩, ⟨2, 1, by decide, rfl, rfl⟩]
  · rintro ⟨i, j, hij, rfl, rfl⟩
    rw [SimpleGraph.pathGraph_adj] at hij
    fin_cases i <;> fin_cases j
    all_goals
      try (exfalso; revert hij; decide)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- Express a simple graph missing only the 3-edge path `a - b - c - d` as
`topMinusCopy (pathGraph 4) f`. -/
lemma topMinusCopy_pathGraph_four_eq {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (G : SimpleGraph V)
    (hG : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧
      ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
        (u = c ∧ v = d) ∨ (u = d ∧ v = c))) :
    ∃ f : Fin 4 ↪ V, G = topMinusCopy (SimpleGraph.pathGraph 4) f := by
  let f : Fin 4 ↪ V :=
    ⟨![a, b, c, d], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only at hij
      exacts [rfl, (hab hij).elim, (hac hij).elim, (had hij).elim, (hab hij.symm).elim, rfl,
        (hbc hij).elim, (hbd hij).elim, (hac hij.symm).elim, (hbc hij.symm).elim, rfl,
        (hcd hij).elim, (had hij.symm).elim, (hbd hij.symm).elim, (hcd hij.symm).elim, rfl]⟩
  refine topMinusCopy_eq_of_edge_iff f hG fun u v ↦ ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨0, 1, by decide, rfl, rfl⟩, ⟨1, 0, by decide, rfl, rfl⟩,
      ⟨1, 2, by decide, rfl, rfl⟩, ⟨2, 1, by decide, rfl, rfl⟩,
      ⟨2, 3, by decide, rfl, rfl⟩, ⟨3, 2, by decide, rfl, rfl⟩]
  · rintro ⟨i, j, hij, rfl, rfl⟩
    rw [SimpleGraph.pathGraph_adj] at hij
    fin_cases i <;> fin_cases j
    all_goals
      try (exfalso; revert hij; decide)
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))

/-- Express a simple graph missing only the triangle on `{a, b, c}` as
`topMinusCopy (cycleGraph 3) f`. -/
lemma topMinusCopy_cycleGraph_three_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (G : SimpleGraph V)
    (hG : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (u ∉ ({a, b, c} : Set V) ∨ v ∉ ({a, b, c} : Set V))) :
    ∃ f : Fin 3 ↪ V, G = topMinusCopy (SimpleGraph.cycleGraph 3) f := by
  let f : Fin 3 ↪ V :=
    ⟨![a, b, c], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only at hij
      exacts [rfl, (hab hij).elim, (hac hij).elim, (hab hij.symm).elim, rfl, (hbc hij).elim,
        (hac hij.symm).elim, (hbc hij.symm).elim, rfl]⟩
  refine ⟨f, ?_⟩
  ext u v
  rw [hG, topMinusCopy_adj, SimpleGraph.cycleGraph_three_eq_top]
  refine and_congr_right fun huv ↦ ?_
  rw [← not_and_or]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨hu, hv⟩
    have hu' : ∃ i : Fin 3, f i = u := by
      rcases hu with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    have hv' : ∃ j : Fin 3, f j = v := by
      rcases hv with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨i, rfl⟩ := hu'
    obtain ⟨j, rfl⟩ := hv'
    exact ⟨i, j, fun hij ↦ huv (congrArg f hij), rfl, rfl⟩
  · rintro ⟨i, j, -, rfl, rfl⟩
    have hmem : ∀ k : Fin 3, f k ∈ ({a, b, c} : Set V) := fun k ↦ by
      fin_cases k
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    exact ⟨hmem i, hmem j⟩

/-- Two-step prey characterization: `IsStepPrey D 2 u w` iff `∃ z, D.Adj u z ∧ D.Adj z w`. -/
lemma isStepPrey_two_iff {D : Digraph V} {u w : V} :
    IsStepPrey D 2 u w ↔ ∃ z : V, D.Adj u z ∧ D.Adj z w := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, isStepPrey_succ_iff]
  simp

/-- Three-step prey characterization. -/
lemma isStepPrey_three_iff {D : Digraph V} {u w : V} :
    IsStepPrey D 3 u w ↔ ∃ y z : V, D.Adj u y ∧ D.Adj y z ∧ D.Adj z w := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, isStepPrey_succ_iff]
  simp only [isStepPrey_two_iff]
  exact ⟨fun ⟨y, huy, z, hyz, hzw⟩ ↦ ⟨y, z, huy, hyz, hzw⟩,
    fun ⟨y, z, huy, hyz, hzw⟩ ↦ ⟨y, huy, z, hyz, hzw⟩⟩

/-- If `v` has unique out-neighbor `y` in a tournament `D`, then every `x ∉ {v, y}` beats `v`. -/
lemma adj_of_outNeighborSet_eq_singleton {D : Digraph V} (hD : D.IsTournament) {v y x : V}
    (hvy : D.outNeighborSet v = {y}) (hxv : x ≠ v) (hxy : x ≠ y) :
    D.Adj x v :=
  (hD.adj_or_adj hxv).resolve_right fun hvx ↦ by
    have hx_mem : x ∈ ({y} : Set V) := by rw [← hvy]; exact Digraph.mem_outNeighborSet_iff.mpr hvx
    exact hxy (Set.mem_singleton_iff.mp hx_mem)

/-- If `N^+(v) = {y}`, then `IsStepPrey D 2 v w ↔ D.Adj y w`. -/
lemma isStepPrey_two_unique_of_outNeighborSet_eq_singleton {D : Digraph V} {v y w : V}
    (hvy : D.outNeighborSet v = {y}) :
    IsStepPrey D 2 v w ↔ D.Adj y w := by
  rw [isStepPrey_two_iff]
  constructor
  · rintro ⟨z, hvz, hzw⟩
    have hzy : z = y := by
      have hz_mem : z ∈ ({y} : Set V) := by
        rw [← hvy]
        exact Digraph.mem_outNeighborSet_iff.mpr hvz
      exact Set.mem_singleton_iff.mp hz_mem
    exact hzy ▸ hzw
  · intro hyw
    have hvy_adj : D.Adj v y := by
      have : y ∈ D.outNeighborSet v := by rw [hvy]; exact Set.mem_singleton y
      exact Digraph.mem_outNeighborSet_iff.mp this
    exact ⟨y, hvy_adj, hyw⟩

/-- Sinkless monotonicity from `m = 2`. -/
lemma stepCompetitionGraph_adj_of_two_le_of_sinkless {D : Digraph V}
    (hsinkless : ∀ x : V, ¬ D.IsSink x) {m : ℕ} (hm : 2 ≤ m) {u v : V}
    (hadj : (stepCompetitionGraph D 2).Adj u v) :
    (stepCompetitionGraph D m).Adj u v :=
  stepCompetitionGraph_mono_of_forall_not_isSink hsinkless (by omega) hm hadj

private lemma in_unique_of_three_ones_cycle {D : Digraph V} (hD : D.IsTournament)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbij_T : ∀ u ∈ ({a, b, c} : Set V), ∃! v, D.Adj u v) :
    ∀ v ∈ ({a, b, c} : Set V), ∃! u, u ∈ ({a, b, c} : Set V) ∧ D.Adj u v := by
  let T : Set V := {a, b, c}
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hcT : c ∈ T := by simp [T]
  have hcyc : (D.Adj a b ∧ D.Adj b c ∧ D.Adj c a) ∨ (D.Adj a c ∧ D.Adj c b ∧ D.Adj b a) := by
    obtain ⟨va, -, hva_u⟩ := hbij_T a haT
    obtain ⟨vb, -, hvb_u⟩ := hbij_T b hbT
    obtain ⟨vc, -, hvc_u⟩ := hbij_T c hcT
    rcases hD.adj_or_adj hab with hab_adj | hba_adj
    · left
      have hvab : va = b := (hva_u b hab_adj).symm
      have hnot_ac : ¬ D.Adj a c := fun hac_adj ↦ hbc (hvab.symm.trans (hva_u c hac_adj).symm)
      have hca_adj : D.Adj c a := (hD.adj_or_adj hac.symm).resolve_right hnot_ac
      have hvca : vc = a := (hvc_u a hca_adj).symm
      have hnot_cb : ¬ D.Adj c b := fun hcb_adj ↦ hab (hvca.symm.trans (hvc_u b hcb_adj).symm)
      exact ⟨hab_adj, (hD.adj_or_adj hbc).resolve_right hnot_cb, hca_adj⟩
    · right
      have hvba : vb = a := (hvb_u a hba_adj).symm
      have hnot_bc : ¬ D.Adj b c := fun hbc_adj ↦ hac (hvba.symm.trans (hvb_u c hbc_adj).symm)
      have hcb_adj : D.Adj c b := (hD.adj_or_adj hbc.symm).resolve_right hnot_bc
      have hvcb : vc = b := (hvc_u b hcb_adj).symm
      have hnot_ca : ¬ D.Adj c a := fun hca_adj ↦ hab.symm (hvcb.symm.trans (hvc_u a hca_adj).symm)
      exact ⟨(hD.adj_or_adj hac).resolve_right hnot_ca, hcb_adj, hba_adj⟩
  intro v hv
  rcases hcyc with ⟨hab', hbc', hca'⟩ | ⟨hac', hcb', hba'⟩
  · rcases hv with rfl | rfl | rfl
    · refine ⟨c, ⟨hcT, hca'⟩, fun u ⟨huT, huv⟩ ↦ ?_⟩
      rcases huT with rfl | rfl | rfl
      exacts [(hD.isLoopless.not_adj_self _ huv).elim,
        (hD.isOriented.not_adj_symm hab' huv).elim, rfl]
    · refine ⟨a, ⟨haT, hab'⟩, fun u ⟨huT, huv⟩ ↦ ?_⟩
      rcases huT with rfl | rfl | rfl
      exacts [rfl, (hD.isLoopless.not_adj_self _ huv).elim,
        (hD.isOriented.not_adj_symm hbc' huv).elim]
    · refine ⟨b, ⟨hbT, hbc'⟩, fun u ⟨huT, huv⟩ ↦ ?_⟩
      rcases huT with rfl | rfl | rfl
      exacts [(hD.isOriented.not_adj_symm hca' huv).elim, rfl,
        (hD.isLoopless.not_adj_self _ huv).elim]
  · rcases hv with rfl | rfl | rfl
    · refine ⟨b, ⟨hbT, hba'⟩, fun u ⟨huT, huv⟩ ↦ ?_⟩
      rcases huT with rfl | rfl | rfl
      exacts [(hD.isLoopless.not_adj_self _ huv).elim, rfl,
        (hD.isOriented.not_adj_symm hac' huv).elim]
    · refine ⟨c, ⟨hcT, hcb'⟩, fun u ⟨huT, huv⟩ ↦ ?_⟩
      rcases huT with rfl | rfl | rfl
      exacts [(hD.isOriented.not_adj_symm hba' huv).elim,
        (hD.isLoopless.not_adj_self _ huv).elim, rfl]
    · refine ⟨a, ⟨haT, hac'⟩, fun u ⟨huT, huv⟩ ↦ ?_⟩
      rcases huT with rfl | rfl | rfl
      exacts [rfl, (hD.isOriented.not_adj_symm hcb' huv).elim,
        (hD.isLoopless.not_adj_self _ huv).elim]

section FiniteHelpers

variable [Fintype V]

/-- Key 2-step tournament lemma: if `D.Adj u v` and `2 ≤ D.outDegree v`, then `u` and `v` are
adjacent in `stepCompetitionGraph D 2`. -/
lemma stepCompetitionGraph_two_adj_of_adj_of_two_le_outDegree {D : Digraph V}
    (hD : D.IsTournament) {u v : V} (huv : D.Adj u v) (hv : 2 ≤ D.outDegree v) :
    (stepCompetitionGraph D 2).Adj u v := by
  have hcard : 2 ≤ (D.outNeighborSet v).ncard := by rwa [← D.outDegree_eq_ncard]
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (D.outNeighborSet v).ncard)
  rw [Digraph.mem_outNeighborSet_iff] at hb₁ hb₂
  have huv_ne : u ≠ v := hD.isLoopless.ne_of_adj huv
  rcases hD.adj_or_adj hne with hb₁₂ | hb₂₁
  · exact ⟨huv_ne, b₂, isStepPrey_two_iff.mpr ⟨v, huv, hb₂⟩,
      isStepPrey_two_iff.mpr ⟨b₁, hb₁, hb₁₂⟩⟩
  · exact ⟨huv_ne, b₁, isStepPrey_two_iff.mpr ⟨v, huv, hb₁⟩,
      isStepPrey_two_iff.mpr ⟨b₂, hb₂, hb₂₁⟩⟩

/-- Symmetric corollary: any two distinct vertices of a tournament both having outdegree at least
`2` are adjacent in `stepCompetitionGraph D 2`. -/
lemma stepCompetitionGraph_two_adj_of_two_le_outDegree {D : Digraph V}
    (hD : D.IsTournament) {u v : V} (hne : u ≠ v) (hu : 2 ≤ D.outDegree u)
    (hv : 2 ≤ D.outDegree v) :
    (stepCompetitionGraph D 2).Adj u v := by
  rcases hD.adj_or_adj hne with huv | hvu
  · exact stepCompetitionGraph_two_adj_of_adj_of_two_le_outDegree hD huv hv
  · exact (stepCompetitionGraph_two_adj_of_adj_of_two_le_outDegree hD hvu hu).symm

/-- Extract the unique out-neighbor when `D.outDegree v = 1`. -/
lemma outNeighborSet_eq_singleton_of_outDegree_eq_one {D : Digraph V} {v : V}
    (hv : D.outDegree v = 1) :
    ∃ y : V, D.outNeighborSet v = {y} ∧ D.Adj v y := by
  rw [D.outDegree_eq_ncard] at hv
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hv
  have hadj : D.Adj v y := Digraph.mem_outNeighborSet_iff.mp (hy.symm ▸ Set.mem_singleton y)
  exact ⟨y, hy, hadj⟩

/-- In any tournament `D`, if `v` has outdegree `1` with `N^+(v) = {y}` and `y` has outdegree at
least `2`, then at most two vertices `x ≠ v` fail to be adjacent to `v` in
`stepCompetitionGraph D 2`. -/
lemma not_three_not_adj_stepCompetitionGraph_two_of_outDegree_eq_one {D : Digraph V}
    (hD : D.IsTournament) {v y : V} (hvy : D.outNeighborSet v = {y})
    (hy_deg : 2 ≤ D.outDegree y) {x₁ x₂ x₃ : V}
    (hx₁v : x₁ ≠ v) (hx₂v : x₂ ≠ v) (hx₃v : x₃ ≠ v)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hn₁ : ¬ (stepCompetitionGraph D 2).Adj v x₁)
    (hn₂ : ¬ (stepCompetitionGraph D 2).Adj v x₂)
    (hn₃ : ¬ (stepCompetitionGraph D 2).Adj v x₃) :
    False := by
  have hy_ncard : 2 ≤ (D.outNeighborSet y).ncard := by rwa [← D.outDegree_eq_ncard]
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (D.outNeighborSet y).ncard)
  rw [Digraph.mem_outNeighborSet_iff] at hw₁ hw₂
  have hv₂ : ∀ w, IsStepPrey D 2 v w ↔ D.Adj y w :=
    fun _ ↦ isStepPrey_two_unique_of_outNeighborSet_eq_singleton hvy
  have hno : ∀ x : V, x ≠ v → ¬ (stepCompetitionGraph D 2).Adj v x →
      ∀ w, D.Adj y w → ¬ IsStepPrey D 2 x w :=
    fun x hxv hnx w hyw hxw ↦ hnx ⟨hxv.symm, w, (hv₂ w).mpr hyw, hxw⟩
  have hy_or_eq : ∀ x : V, x ≠ v → ¬ (stepCompetitionGraph D 2).Adj v x → x = y ∨ D.Adj y x := by
    intro x hxv hnx
    by_cases hxy : x = y
    · exact .inl hxy
    · refine .inr ((hD.adj_or_adj (Ne.symm hxy)).resolve_right fun hxy_adj ↦ ?_)
      exact hno x hxv hnx w₁ hw₁ (isStepPrey_two_iff.mpr ⟨y, hxy_adj, hw₁⟩)
  have hnot_y_and_other : ∀ x : V, x ≠ v → x ≠ y → ¬ (stepCompetitionGraph D 2).Adj v y →
      ¬ (stepCompetitionGraph D 2).Adj v x → False := by
    intro x _ _ hny _
    have hy_ne_v : y ≠ v :=
      (hD.isLoopless.ne_of_adj (Digraph.mem_outNeighborSet_iff.mp
        (hvy.symm ▸ Set.mem_singleton y))).symm
    have hy_indep : ∀ a b : V, D.Adj y a → D.Adj y b → ¬ D.Adj a b :=
      fun a b hya hyb hab ↦ hno y hy_ne_v hny b hyb (isStepPrey_two_iff.mpr ⟨a, hya, hab⟩)
    rcases hD.adj_or_adj hw_ne with hw₁₂ | hw₂₁
    · exact hy_indep w₁ w₂ hw₁ hw₂ hw₁₂
    · exact hy_indep w₂ w₁ hw₂ hw₁ hw₂₁
  have hx₁y : x₁ ≠ y := fun heq ↦ by subst heq; exact hnot_y_and_other x₂ hx₂v h₁₂.symm hn₁ hn₂
  have hx₂y : x₂ ≠ y := fun heq ↦ by subst heq; exact hnot_y_and_other x₁ hx₁v h₁₂ hn₂ hn₁
  have hx₃y : x₃ ≠ y := fun heq ↦ by subst heq; exact hnot_y_and_other x₁ hx₁v h₁₃ hn₃ hn₁
  have hyx₁ : D.Adj y x₁ := (hy_or_eq x₁ hx₁v hn₁).resolve_left hx₁y
  have hyx₂ : D.Adj y x₂ := (hy_or_eq x₂ hx₂v hn₂).resolve_left hx₂y
  have hyx₃ : D.Adj y x₃ := (hy_or_eq x₃ hx₃v hn₃).resolve_left hx₃y
  have hno_arc : ∀ a b : V, a ≠ v → ¬ (stepCompetitionGraph D 2).Adj v a →
      (b = x₁ ∨ b = x₂ ∨ b = x₃) → ∀ c : V, (c = x₁ ∨ c = x₂ ∨ c = x₃) →
      D.Adj a b → ¬ D.Adj b c := by
    intro a b hav hna _ c hc hab hbc
    have hyc : D.Adj y c := by rcases hc with rfl | rfl | rfl <;> assumption
    exact hno a hav hna c hyc (isStepPrey_two_iff.mpr ⟨b, hab, hbc⟩)
  rcases hD.adj_or_adj h₁₂ with ha₁₂ | ha₂₁
  · rcases hD.adj_or_adj h₂₃ with ha₂₃ | ha₃₂
    · exact hno_arc x₁ x₂ hx₁v hn₁ (.inr (.inl rfl)) x₃ (.inr (.inr rfl)) ha₁₂ ha₂₃
    · rcases hD.adj_or_adj h₁₃ with ha₁₃ | ha₃₁
      · exact hno_arc x₁ x₃ hx₁v hn₁ (.inr (.inr rfl)) x₂ (.inr (.inl rfl)) ha₁₃ ha₃₂
      · exact hno_arc x₃ x₁ hx₃v hn₃ (.inl rfl) x₂ (.inr (.inl rfl)) ha₃₁ ha₁₂
  · rcases hD.adj_or_adj h₁₃ with ha₁₃ | ha₃₁
    · exact hno_arc x₂ x₁ hx₂v hn₂ (.inl rfl) x₃ (.inr (.inr rfl)) ha₂₁ ha₁₃
    · rcases hD.adj_or_adj h₂₃ with ha₂₃ | ha₃₂
      · exact hno_arc x₂ x₃ hx₂v hn₂ (.inr (.inr rfl)) x₁ (.inl rfl) ha₂₃ ha₃₁
      · exact hno_arc x₃ x₂ hx₃v hn₃ (.inr (.inl rfl)) x₁ (.inl rfl) ha₃₂ ha₂₁

/-- When `b` has outdegree `1` with `N^+(b) = {y}`, `y` has outdegree at least `2`, and `a` also
has outdegree `1` with `D.Adj a b`, at most one vertex `x ∉ {a, b}` fails to be adjacent to `b`
in `stepCompetitionGraph D 2`. -/
lemma unique_not_adj_stepCompetitionGraph_two_outside_triple {D : Digraph V}
    (hD : D.IsTournament) {a b y x₁ x₂ : V}
    (hab_set : D.outNeighborSet a = {b}) (hby_set : D.outNeighborSet b = {y})
    (hy_deg : 2 ≤ D.outDegree y)
    (hx₁a : x₁ ≠ a) (hx₁b : x₁ ≠ b)
    (hx₂a : x₂ ≠ a) (hx₂b : x₂ ≠ b)
    (hn₁ : ¬ (stepCompetitionGraph D 2).Adj b x₁)
    (hn₂ : ¬ (stepCompetitionGraph D 2).Adj b x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hab_adj : D.Adj a b := Digraph.mem_outNeighborSet_iff.mp (hab_set.symm ▸ Set.mem_singleton b)
  have hab_ne : a ≠ b := hD.isLoopless.ne_of_adj hab_adj
  have hna : ¬ (stepCompetitionGraph D 2).Adj b a := by
    rintro ⟨-, w, hbw, haw⟩
    have hwy : w = y := by
      have ha₂ := (isStepPrey_two_unique_of_outNeighborSet_eq_singleton hab_set).mp haw
      exact Set.mem_singleton_iff.mp (hby_set ▸ Digraph.mem_outNeighborSet_iff.mpr ha₂)
    subst hwy
    have hyy := (isStepPrey_two_unique_of_outNeighborSet_eq_singleton hby_set).mp hbw
    exact hD.isLoopless.not_adj_self w hyy
  exact not_three_not_adj_stepCompetitionGraph_two_of_outDegree_eq_one hD hby_set hy_deg
    hab_ne hx₁b hx₂b hx₁a.symm hx₂a.symm hne hna hn₁ hn₂

private lemma outNeighborSet_subset_triple_of_three_ones {D : Digraph V} (hD : D.IsTournament)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha1 : D.outDegree a = 1) (hb1 : D.outDegree b = 1) (hc1 : D.outDegree c = 1) :
    ∀ u ∈ ({a, b, c} : Set V), D.outNeighborSet u ⊆ ({a, b, c} : Set V) := by
  classical
  let T : Set V := {a, b, c}
  have hpair : ∀ x y : V, x ≠ y →
      1 ≤ (if D.Adj x y then 1 else 0) + (if D.Adj y x then 1 else 0) := fun x y hxy ↦ by
    rcases hD.adj_or_adj hxy with h | h <;> simp [h]
  have hcnt : ∀ u : V, u ∈ T →
      (if D.Adj u a then 1 else 0) + (if D.Adj u b then 1 else 0) +
        (if D.Adj u c then 1 else 0) ≤ (D.outNeighborSet u ∩ T).ncard := by
    intro u _
    let S : Finset V := ({a, b, c} : Finset V).filter (fun w ↦ D.Adj u w)
    have hS_sub : (S : Set V) ⊆ D.outNeighborSet u ∩ T := fun w hw ↦ by
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hw
      exact ⟨hw.2, hw.1⟩
    have hle := Set.ncard_le_ncard hS_sub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hle
    omega
  have ha := hcnt a (by simp [T])
  have hb := hcnt b (by simp [T])
  have hc := hcnt c (by simp [T])
  have hp1 := hpair a b hab
  have hp2 := hpair a c hac
  have hp3 := hpair b c hbc
  have haa : ¬ D.Adj a a := hD.isLoopless.not_adj_self a
  have hbb : ¬ D.Adj b b := hD.isLoopless.not_adj_self b
  have hcc : ¬ D.Adj c c := hD.isLoopless.not_adj_self c
  simp only [haa, hbb, hcc, ite_false] at ha hb hc
  have hle_a : (D.outNeighborSet a ∩ T).ncard ≤ D.outDegree a := by
    rw [D.outDegree_eq_ncard]; exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have hle_b : (D.outNeighborSet b ∩ T).ncard ≤ D.outDegree b := by
    rw [D.outDegree_eq_ncard]; exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have hle_c : (D.outNeighborSet c ∩ T).ncard ≤ D.outDegree c := by
    rw [D.outDegree_eq_ncard]; exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have heq_a : (D.outNeighborSet a ∩ T).ncard = (D.outNeighborSet a).ncard := by
    rw [← D.outDegree_eq_ncard]; omega
  have heq_b : (D.outNeighborSet b ∩ T).ncard = (D.outNeighborSet b).ncard := by
    rw [← D.outDegree_eq_ncard]; omega
  have heq_c : (D.outNeighborSet c ∩ T).ncard = (D.outNeighborSet c).ncard := by
    rw [← D.outDegree_eq_ncard]; omega
  intro u hu
  rcases hu with rfl | rfl | rfl
  · exact fun w hw ↦ ((Set.eq_of_subset_of_ncard_le Set.inter_subset_left heq_a.ge
      (Set.toFinite _)) ▸ hw).2
  · exact fun w hw ↦ ((Set.eq_of_subset_of_ncard_le Set.inter_subset_left heq_b.ge
      (Set.toFinite _)) ▸ hw).2
  · exact fun w hw ↦ ((Set.eq_of_subset_of_ncard_le Set.inter_subset_left heq_c.ge
      (Set.toFinite _)) ▸ hw).2

/-- Structure of a tournament with three vertices of outdegree `1` (`s 0 = s 1 = s 2 = 1`): those
three vertices form a directed 3-cycle beaten by every vertex outside `{v₀, v₁, v₂}`, and for
every `m ≥ 2`, `stepCompetitionGraph D m` equals $K_n - C_3$ (`topMinusCopy (cycleGraph 3) f`). -/
lemma stepCompetitionGraph_eq_topMinusCopy_cycleGraph_three_of_three_ones
    {n : ℕ} {D : Digraph V} (hD : D.IsTournament) {e : Fin n ≃ V}
    (hn : 3 ≤ n) (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 1)
    (hs₁ : D.outDegree (e ⟨1, by omega⟩) = 1) (hs₂ : D.outDegree (e ⟨2, by omega⟩) = 1)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ f : Fin 3 ↪ V,
      stepCompetitionGraph D m = topMinusCopy (SimpleGraph.cycleGraph 3) f := by
  let a := e ⟨0, by omega⟩
  let b := e ⟨1, by omega⟩
  let c := e ⟨2, by omega⟩
  have hab : a ≠ b := e.injective.ne (by simp [Fin.ext_iff])
  have hac : a ≠ c := e.injective.ne (by simp [Fin.ext_iff])
  have hbc : b ≠ c := e.injective.ne (by simp [Fin.ext_iff])
  let T : Set V := {a, b, c}
  have hout_sub : ∀ u ∈ T, D.outNeighborSet u ⊆ T :=
    outNeighborSet_subset_triple_of_three_ones hD hab hac hbc hs₀ hs₁ hs₂
  have hall_out_beats_T : ∀ x ∉ T, ∀ u ∈ T, D.Adj x u := fun x hx u hu ↦
    (hD.adj_or_adj (fun heq : x = u ↦ hx (heq ▸ hu))).resolve_right fun hux ↦
      hx (hout_sub u hu hux)
  have hbij_T : ∀ u ∈ T, ∃! v, D.Adj u v := by
    intro u hu
    have hdeg1 : D.outDegree u = 1 := by
      rcases hu with rfl | rfl | rfl; exacts [hs₀, hs₁, hs₂]
    obtain ⟨v, hv_eq, huv⟩ := outNeighborSet_eq_singleton_of_outDegree_eq_one hdeg1
    exact ⟨v, huv, fun w huw ↦ Set.mem_singleton_iff.mp (hv_eq ▸ huw)⟩
  have hin_one_T : ∀ v ∈ T, ∃! u, u ∈ T ∧ D.Adj u v :=
    in_unique_of_three_ones_cycle hD hab hac hbc hbij_T
  have hstay : ∀ q : ℕ, ∀ x ∈ T, ∀ y, IsStepPrey D q x y → y ∈ T := by
    intro q; induction q with
    | zero => intro x hx y hxy; exact (isStepPrey_zero_iff.mp hxy) ▸ hx
    | succ q ihq =>
      intro x hx y hxy
      obtain ⟨y₀, hxy₀, hy₀y⟩ := isStepPrey_succ_right_iff.mp hxy
      exact hout_sub y₀ (ihq x hx y₀ hxy₀) hy₀y
  have hstep_T : ∀ k : ℕ, ∀ u ∈ T, ∃! w, IsStepPrey D k u w ∧ w ∈ T := by
    intro k; induction k with
    | zero =>
      intro u hu
      exact ⟨u, ⟨isStepPrey_zero_iff.mpr rfl, hu⟩, fun w hw ↦ (isStepPrey_zero_iff.mp hw.1).symm⟩
    | succ k ih =>
      intro u hu
      obtain ⟨z, ⟨huz, hzT⟩, hz_uniq⟩ := ih u hu
      obtain ⟨w, hzw, hw_uniq⟩ := hbij_T z hzT
      refine ⟨w, ⟨isStepPrey_succ_right_iff.mpr ⟨z, huz, hzw⟩, hout_sub z hzT hzw⟩, ?_⟩
      rintro w' ⟨huw', _⟩
      obtain ⟨z', huz', hz'w'⟩ := isStepPrey_succ_right_iff.mp huw'
      have hzz' : z' = z := hz_uniq z' ⟨huz', hstay k u hu z' huz'⟩
      subst hzz'
      exact hw_uniq w' hz'w'
  have hstep_inj_T : ∀ k : ℕ, ∀ u₁ ∈ T, ∀ u₂ ∈ T, ∀ w,
      IsStepPrey D k u₁ w → IsStepPrey D k u₂ w → u₁ = u₂ := by
    intro k; induction k with
    | zero =>
      intro u₁ _ u₂ _ w h₁ h₂
      exact (isStepPrey_zero_iff.mp h₁).trans (isStepPrey_zero_iff.mp h₂).symm
    | succ k ih =>
      intro u₁ hu₁ u₂ hu₂ w h₁ h₂
      obtain ⟨z₁, hu₁z₁, hz₁w⟩ := isStepPrey_succ_right_iff.mp h₁
      obtain ⟨z₂, hu₂z₂, hz₂w⟩ := isStepPrey_succ_right_iff.mp h₂
      have hz₁T : z₁ ∈ T := hstay k u₁ hu₁ z₁ hu₁z₁
      have hz₂T : z₂ ∈ T := hstay k u₂ hu₂ z₂ hu₂z₂
      obtain ⟨z₀, -, hz₀_u⟩ := hin_one_T w (hout_sub z₁ hz₁T hz₁w)
      have hz₁₂ : z₁ = z₂ := (hz₀_u z₁ ⟨hz₁T, hz₁w⟩).trans (hz₀_u z₂ ⟨hz₂T, hz₂w⟩).symm
      exact ih u₁ hu₁ u₂ hu₂ z₁ hu₁z₁ (hz₁₂ ▸ hu₂z₂)
  have hout_reaches_all_T : ∀ k ≥ 1, ∀ x ∉ T, ∀ w ∈ T, IsStepPrey D k x w := by
    intro k hk x hx
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    induction d with
    | zero => intro w hw; exact isStepPrey_one_iff.mpr (hall_out_beats_T x hx w hw)
    | succ d ihd =>
      intro w hw
      obtain ⟨z, ⟨hzT, hzw⟩, -⟩ := hin_one_T w hw
      exact isStepPrey_succ_right_iff.mpr ⟨z, ihd (Nat.succ_pos d) z hzT, hzw⟩
  refine topMinusCopy_cycleGraph_three_eq hab hac hbc (stepCompetitionGraph D m) fun u v ↦ ?_
  rw [stepCompetitionGraph_adj]
  refine and_congr_right fun huv ↦ ⟨?_, ?_⟩
  · rintro ⟨w, huw, hvw⟩
    by_contra hboth
    push Not at hboth
    exact huv (hstep_inj_T m u hboth.1 v hboth.2 w huw hvw)
  · rintro (hu_out | hv_out)
    · by_cases hv_out : v ∉ T
      · exact ⟨a, hout_reaches_all_T m (by omega) u hu_out a (by simp [T]),
          hout_reaches_all_T m (by omega) v hv_out a (by simp [T])⟩
      · push Not at hv_out
        obtain ⟨w, ⟨hvw, hwT⟩, -⟩ := hstep_T m v hv_out
        exact ⟨w, hout_reaches_all_T m (by omega) u hu_out w hwT, hvw⟩
    · by_cases hu_in : u ∈ T
      · obtain ⟨w, ⟨huw, hwT⟩, -⟩ := hstep_T m u hu_in
        exact ⟨w, huw, hout_reaches_all_T m (by omega) v hv_out w hwT⟩
      · exact ⟨a, hout_reaches_all_T m (by omega) u hu_in a (by simp [T]),
          hout_reaches_all_T m (by omega) v hv_out a (by simp [T])⟩

private lemma outNeighborSet_subset_S4_of_sum_six {D : Digraph V} (hD : D.IsTournament)
    {S4 : Finset V} (hS4_card : #S4 = 4) (hsum_S4 : ∑ u ∈ S4, D.outDegree u = 6) :
    ∀ u ∈ S4, D.outNeighborSet u ⊆ (S4 : Set V) := by
  have hDS4 := hD.induce (S4 : Set V)
  have harc : (D.induce (S4 : Set V)).arcCount = 6 := by
    rw [hDS4.arcCount_eq_choose_two]
    have hcard_coe : Fintype.card (S4 : Set V) = 4 := by
      simpa using (Fintype.card_coe S4).trans hS4_card
    rw [hcard_coe]
    decide
  have hsum_in : ∑ u : (S4 : Set V), (D.induce (S4 : Set V)).outDegree u = 6 :=
    (D.induce (S4 : Set V)).sum_outDegree_eq_arcCount.trans harc
  have hle_each : ∀ u : (S4 : Set V), (D.induce (S4 : Set V)).outDegree u ≤ D.outDegree u.1 := by
    intro u
    rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨z, hz, rfl⟩
    exact Digraph.induce_adj.mp hz
  have hle_inter : ∀ u : (S4 : Set V),
      (D.induce (S4 : Set V)).outDegree u = (D.outNeighborSet u.1 ∩ (S4 : Set V)).ncard := by
    intro u
    rw [Digraph.outDegree_eq_ncard, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext z
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Digraph.induce_adj,
      Set.mem_inter_iff, Finset.mem_coe]
    exact ⟨fun ⟨z', hz', hval⟩ ↦ ⟨hval ▸ hz', hval ▸ z'.2⟩,
      fun ⟨huz, hzS⟩ ↦ ⟨⟨z, hzS⟩, huz, rfl⟩⟩
  intro u hu
  have heq_u : (D.induce (S4 : Set V)).outDegree ⟨u, hu⟩ = D.outDegree u := by
    by_contra hne_u
    have hlt_u : (D.induce (S4 : Set V)).outDegree ⟨u, hu⟩ < D.outDegree u :=
      lt_of_le_of_ne (hle_each ⟨u, hu⟩) hne_u
    have hsum_lt : ∑ x : (S4 : Set V), (D.induce (S4 : Set V)).outDegree x <
        ∑ x : (S4 : Set V), D.outDegree x.1 :=
      Finset.sum_lt_sum (fun x _ ↦ hle_each x) ⟨⟨u, hu⟩, Finset.mem_univ _, hlt_u⟩
    have hsum_coe : ∑ x : (S4 : Set V), D.outDegree x.1 = ∑ x ∈ S4, D.outDegree x := by
      simpa using Finset.sum_coe_sort S4 (fun x ↦ D.outDegree x)
    rw [hsum_in, hsum_coe, hsum_S4] at hsum_lt
    exact lt_irrefl 6 hsum_lt
  rw [hle_inter, D.outDegree_eq_ncard] at heq_u
  have hinter := Set.eq_of_subset_of_ncard_le Set.inter_subset_left heq_u.ge (Set.toFinite _)
  exact fun z hz ↦ (hinter ▸ hz).2

private lemma structure_four_set_of_s2_s3_eq_two {D : Digraph V} (hD : D.IsTournament)
    {a b y : V} {S4 : Finset V} (hS4_card : #S4 = 4)
    (hout_sub_S4 : ∀ u ∈ S4, D.outNeighborSet u ⊆ (S4 : Set V))
    (ha_in_S4 : a ∈ S4) (hb_in_S4 : b ∈ S4) (hab_ne : a ≠ b)
    (ha_set : D.outNeighborSet a = {b}) (hy_set : D.outNeighborSet b = {y})
    (hby_adj : D.Adj b y) (hby_ne : b ≠ y) (hay_ne : a ≠ y)
    (hy_deg2 : 2 ≤ D.outDegree y) :
    ∃ w ∈ S4, w ≠ a ∧ w ≠ b ∧ w ≠ y ∧ (S4 : Set V) = {a, b, y, w} ∧
      D.Adj y a ∧ D.Adj w b ∧ D.Adj w a ∧ D.Adj y w ∧
      D.outNeighborSet y = {a, w} ∧ D.outNeighborSet w = {a, b} := by
  classical
  have hy_in_S4 : y ∈ S4 := hout_sub_S4 b hb_in_S4 hby_adj
  have hsub3 : ({a, b, y} : Finset V) ⊆ S4 := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : #({a, b, y} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hay_ne]),
      Finset.card_insert_of_notMem (by simp [hby_ne]), Finset.card_singleton]
  have hdiff_card : #(S4 \ {a, b, y}) = 1 := by
    rw [Finset.card_sdiff_of_subset hsub3, hS4_card, hcard3]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hw_mem : w ∈ S4 \ {a, b, y} := hw_eq.symm ▸ Finset.mem_singleton_self w
  rw [Finset.mem_sdiff] at hw_mem
  have hw_not3 : w ≠ a ∧ w ≠ b ∧ w ≠ y := by simpa using hw_mem.2
  have hS4_set : (S4 : Set V) = {a, b, y, w} := by
    ext z
    simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_cases hz3 : z ∈ ({a, b, y} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz3
        rcases hz3 with rfl | rfl | rfl
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))]
      · exact .inr (.inr (.inr (Finset.mem_singleton.mp
          (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hz, hz3⟩))))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [ha_in_S4, hb_in_S4, hy_in_S4, hw_mem.1]
  have hya_adj : D.Adj y a := adj_of_outNeighborSet_eq_singleton hD ha_set hay_ne.symm hby_ne.symm
  have hwb_adj : D.Adj w b :=
    adj_of_outNeighborSet_eq_singleton hD hy_set hw_not3.2.1 hw_not3.2.2
  have hwa_adj : D.Adj w a :=
    adj_of_outNeighborSet_eq_singleton hD ha_set hw_not3.1 hw_not3.2.1
  have hyw_adj : D.Adj y w := by
    rw [D.outDegree_eq_ncard] at hy_deg2
    obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (D.outNeighborSet y).ncard)
    have hz₁S : z₁ ∈ ({a, b, y, w} : Set V) := hS4_set ▸ hout_sub_S4 y hy_in_S4 hz₁
    have hz₂S : z₂ ∈ ({a, b, y, w} : Set V) := hS4_set ▸ hout_sub_S4 y hy_in_S4 hz₂
    have hnot_yb : ¬ D.Adj y b := hD.isOriented.not_adj_symm hby_adj
    have hnot_yy : ¬ D.Adj y y := hD.isLoopless.not_adj_self y
    rcases hz₁S with rfl | rfl | rfl | rfl
    · rcases hz₂S with rfl | rfl | rfl | rfl
      exacts [(hz_ne rfl).elim, (hnot_yb hz₂).elim, (hnot_yy hz₂).elim, hz₂]
    · exact (hnot_yb hz₁).elim
    · exact (hnot_yy hz₁).elim
    · exact hz₁
  have hy_out_eq : D.outNeighborSet y = {a, w} := by
    ext z
    simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hyz ↦ ?_, fun h ↦ h.elim (fun hza ↦ hza ▸ hya_adj) (fun hzw ↦ hzw ▸ hyw_adj)⟩
    rcases (hS4_set ▸ hout_sub_S4 y hy_in_S4 hyz : z ∈ ({a, b, y, w} : Set V)) with
      rfl | rfl | rfl | rfl
    exacts [.inl rfl, (hD.isOriented.not_adj_symm hby_adj hyz).elim,
      (hD.isLoopless.not_adj_self z hyz).elim, .inr rfl]
  have hw_out_eq : D.outNeighborSet w = {a, b} := by
    ext z
    simp only [Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hwz ↦ ?_, fun h ↦ h.elim (fun hza ↦ hza ▸ hwa_adj) (fun hzb ↦ hzb ▸ hwb_adj)⟩
    rcases (hS4_set ▸ hout_sub_S4 w hw_mem.1 hwz : z ∈ ({a, b, y, w} : Set V)) with
      rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr rfl, (hD.isOriented.not_adj_symm hyw_adj hwz).elim,
      (hD.isLoopless.not_adj_self z hwz).elim]
  exact ⟨w, hw_mem.1, hw_not3.1, hw_not3.2.1, hw_not3.2.2, hS4_set,
    hya_adj, hwb_adj, hwa_adj, hyw_adj, hy_out_eq, hw_out_eq⟩

private lemma stepCompetitionGraph_three_spec_of_S4_structure {D : Digraph V} (hD : D.IsTournament)
    {a b y w : V} (hsinkless : ∀ x : V, ¬ D.IsSink x)
    (hdeg_two' : ∀ x : V, x ≠ a → x ≠ b → 2 ≤ D.outDegree x)
    {S4 : Finset V} (hS4_set : (S4 : Set V) = {a, b, y, w})
    (hout_sub_S4 : ∀ u ∈ S4, D.outNeighborSet u ⊆ (S4 : Set V)) (hy_in_S4 : y ∈ S4)
    (hab_ne : a ≠ b) (hby_ne : b ≠ y) (hay_ne : a ≠ y) (hwb_ne : w ≠ b) (hwy_ne : w ≠ y)
    (ha_set : D.outNeighborSet a = {b}) (hy_set : D.outNeighborSet b = {y})
    (hy_out_eq : D.outNeighborSet y = {a, w}) (hw_out_eq : D.outNeighborSet w = {a, b})
    (hab_adj : D.Adj a b) (hby_adj : D.Adj b y) (hya_adj : D.Adj y a)
    (hwb_adj : D.Adj w b) (hwa_adj : D.Adj w a) (hyw_adj : D.Adj y w) :
    ∀ u v : V, (stepCompetitionGraph D 3).Adj u v ↔
      u ≠ v ∧ ¬ ((u = a ∧ v = y) ∨ (u = y ∧ v = a)) := by
  have ha_prey3 : ∀ z : V, IsStepPrey D 3 a z ↔ z = a ∨ z = w := by
    intro z; rw [isStepPrey_three_iff]; constructor
    · rintro ⟨u₁, u₂, hau₁, hu₁₂, hu₂z⟩
      have hu₁b : u₁ = b := Set.mem_singleton_iff.mp (ha_set ▸ hau₁)
      subst hu₁b
      have hu₂y : u₂ = y := Set.mem_singleton_iff.mp (hy_set ▸ hu₁₂)
      subst hu₂y
      exact (Set.ext_iff.mp hy_out_eq z).mp hu₂z
    · rintro (rfl | rfl)
      exacts [⟨b, y, hab_adj, hby_adj, hya_adj⟩, ⟨b, y, hab_adj, hby_adj, hyw_adj⟩]
  have hy_prey3 : ∀ z : V, IsStepPrey D 3 y z → z = b ∨ z = y := by
    intro z hyz3; obtain ⟨u₁, u₂, hyu₁, hu₁₂, hu₂z⟩ := isStepPrey_three_iff.mp hyz3
    rcases (Set.ext_iff.mp hy_out_eq u₁).mp hyu₁ with rfl | rfl
    · have hu₂b : u₂ = b := Set.mem_singleton_iff.mp (ha_set ▸ hu₁₂)
      subst hu₂b
      exact .inr (Set.mem_singleton_iff.mp (hy_set ▸ hu₂z))
    · rcases (Set.ext_iff.mp hw_out_eq u₂).mp hu₁₂ with rfl | rfl
      exacts [.inl (Set.mem_singleton_iff.mp (ha_set ▸ hu₂z)),
        .inr (Set.mem_singleton_iff.mp (hy_set ▸ hu₂z))]
  have hnot_ay3 : ¬ (stepCompetitionGraph D 3).Adj a y := by
    rintro ⟨-, z, haz, hyz⟩
    rcases (ha_prey3 z).mp haz with rfl | rfl
    · rcases hy_prey3 z hyz with hzb | hzy; exacts [hab_ne hzb, hay_ne hzy]
    · rcases hy_prey3 z hyz with hwb | hwy; exacts [hwb_ne hwb, hwy_ne hwy]
  have hadj_ab3 : (stepCompetitionGraph D 3).Adj a b :=
    ⟨hab_ne, a, (ha_prey3 a).mpr (.inl rfl),
      isStepPrey_three_iff.mpr ⟨y, w, hby_adj, hyw_adj, hwa_adj⟩⟩
  have hadj_bw3 : (stepCompetitionGraph D 3).Adj b w :=
    ⟨hwb_ne.symm, a, isStepPrey_three_iff.mpr ⟨y, w, hby_adj, hyw_adj, hwa_adj⟩,
      isStepPrey_three_iff.mpr ⟨b, y, hwb_adj, hby_adj, hya_adj⟩⟩
  have hadj_ax2 : ∀ x : V, x ≠ a → x ≠ b → x ≠ y → (stepCompetitionGraph D 2).Adj a x := by
    intro x hxa hxb hxy
    exact ⟨hxa.symm, y, isStepPrey_two_iff.mpr ⟨b, hab_adj, hby_adj⟩,
      isStepPrey_two_iff.mpr ⟨b, adj_of_outNeighborSet_eq_singleton hD hy_set hxb hxy, hby_adj⟩⟩
  have hadj_bx3 : ∀ x : V, x ≠ b → (stepCompetitionGraph D 3).Adj b x := by
    intro x hxb
    by_cases hxa : x = a
    · exact hxa ▸ hadj_ab3.symm
    · by_cases hxy : x = y
      · exact hxy ▸ stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
          (stepCompetitionGraph_two_adj_of_adj_of_two_le_outDegree hD hby_adj
            (hdeg_two' y hay_ne.symm hby_ne.symm))
      · by_cases hxw : x = w
        · exact hxw ▸ hadj_bw3
        · have hx_not_S4 : x ∉ (S4 : Set V) := by rw [hS4_set]; simp [hxa, hxb, hxy, hxw]
          have hxy_adj : D.Adj x y := (hD.adj_or_adj hxy).resolve_right fun hyx ↦
            hx_not_S4 (hout_sub_S4 y hy_in_S4 hyx)
          exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
            ⟨hxb.symm, a, isStepPrey_two_iff.mpr ⟨y, hby_adj, hya_adj⟩,
              isStepPrey_two_iff.mpr ⟨y, hxy_adj, hya_adj⟩⟩
  intro u v
  refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨huv, hnot_pair⟩ ↦ ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hnot_ay3 hadj, hnot_ay3 hadj.symm]
  · by_cases hua : u = a
    · subst hua
      by_cases hvy : v = y
      · exact (hnot_pair (.inl ⟨rfl, hvy⟩)).elim
      · by_cases hvb : v = b
        · exact hvb ▸ hadj_ab3
        · exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
            (hadj_ax2 v huv.symm hvb hvy)
    · by_cases hva : v = a
      · subst hva
        by_cases huy : u = y
        · exact (hnot_pair (.inr ⟨huy, rfl⟩)).elim
        · by_cases hub : u = b
          · exact hub ▸ hadj_ab3.symm
          · exact (stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
              (hadj_ax2 u huv hub huy)).symm
      · by_cases hub : u = b
        · subst hub; exact hadj_bx3 v huv.symm
        · by_cases hvb : v = b
          · subst hvb; exact (hadj_bx3 u huv).symm
          · exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
              (stepCompetitionGraph_two_adj_of_two_le_outDegree hD huv
                (hdeg_two' u hua hub) (hdeg_two' v hva hvb))

/-- Shared structural core for `s_0 = s_1 = 1` and `s_2 = s_3 = 2` (with `4 ≤ n`), yielding both
`stepCompetitionGraph D 3 = topMinusCopy (pathGraph 2) f` and `stepCompetitionGraph D 4 = ⊤`. -/
lemma stepCompetitionGraph_three_and_four_of_s2_s3_eq_two
    {n : ℕ} {D : Digraph V} (hD : D.IsTournament) {e : Fin n ≃ V} (he : IsScoreSequence D e)
    (hn₄ : 4 ≤ n) (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 1)
    (hs₁ : D.outDegree (e ⟨1, by omega⟩) = 1) (hs₂ : D.outDegree (e ⟨2, by omega⟩) = 2)
    (hs₃ : D.outDegree (e ⟨3, by omega⟩) = 2) :
    (∃ f : Fin 2 ↪ V, stepCompetitionGraph D 3 = topMinusCopy (SimpleGraph.pathGraph 2) f) ∧
      stepCompetitionGraph D 4 = ⊤ := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let i₃ : Fin n := ⟨3, by omega⟩
  have hsinkless : ∀ x : V, ¬ D.IsSink x := fun x hx ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : D.outDegree (e j) = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hx
    have h1 : 1 ≤ D.outDegree (e i₀) := by have h' : D.outDegree (e i₀) = 1 := hs₀; omega
    have hge : 1 ≤ D.outDegree (e j) := h1.trans (he (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)))
    omega
  have hdeg_two : ∀ x : V, x ≠ e i₀ → x ≠ e i₁ → 2 ≤ D.outDegree x := fun x hx₀ hx₁ ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : j.1 ≠ 0 := Fin.val_ne_of_ne fun heq ↦ hx₀ (congrArg e heq)
    have h1 : j.1 ≠ 1 := Fin.val_ne_of_ne fun heq ↦ hx₁ (congrArg e heq)
    have h2 : 2 ≤ D.outDegree (e i₂) := by change 2 ≤ D.outDegree (e ⟨2, by omega⟩); omega
    exact h2.trans (he (Fin.le_iff_val_le_val.mpr (show 2 ≤ j.1 by omega)))
  have hex_ab : ∃ a b : V, a ≠ b ∧ ({a, b} : Set V) = {e i₀, e i₁} ∧
      D.outDegree a = 1 ∧ D.outDegree b = 1 ∧ D.Adj a b := by
    have hne01 : e i₀ ≠ e i₁ := e.injective.ne (by simp [i₀, i₁])
    rcases hD.adj_or_adj hne01 with h01 | h10
    exacts [⟨e i₀, e i₁, hne01, rfl, hs₀, hs₁, h01⟩,
      ⟨e i₁, e i₀, hne01.symm, Set.pair_comm _ _, hs₁, hs₀, h10⟩]
  obtain ⟨a, b, hab_ne, hab_pair, ha_deg, hb_deg, hab_adj⟩ := hex_ab
  have hdeg_two' : ∀ x : V, x ≠ a → x ≠ b → 2 ≤ D.outDegree x := fun x hxa hxb ↦ by
    have hx_not : x ∉ ({e i₀, e i₁} : Set V) := by rw [← hab_pair]; simp [hxa, hxb]
    exact hdeg_two x (fun h ↦ hx_not (.inl h)) (fun h ↦ hx_not (.inr h))
  have ha_set : D.outNeighborSet a = {b} := by
    obtain ⟨z, hz_set, _⟩ := outNeighborSet_eq_singleton_of_outDegree_eq_one ha_deg
    have hzb : b = z :=
      Set.mem_singleton_iff.mp (hz_set ▸ Digraph.mem_outNeighborSet_iff.mpr hab_adj)
    exact hzb ▸ hz_set
  obtain ⟨y, hy_set, hby_adj⟩ := outNeighborSet_eq_singleton_of_outDegree_eq_one hb_deg
  have hby_ne : b ≠ y := hD.isLoopless.ne_of_adj hby_adj
  have hay_ne : a ≠ y := fun heq ↦ hD.isOriented.not_adj_symm hab_adj (heq ▸ hby_adj)
  let S4 : Finset V := {e i₀, e i₁, e i₂, e i₃}
  have hS4_card : #S4 = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff, i₀, i₁, i₂, i₃]),
      Finset.card_insert_of_notMem (by simp [e.injective.eq_iff, i₁, i₂, i₃]),
      Finset.card_insert_of_notMem (by simp [e.injective.eq_iff, i₂, i₃]), Finset.card_singleton]
  have hsum_S4 : ∑ u ∈ S4, D.outDegree u = 6 := by
    rw [Finset.sum_insert (by simp [e.injective.eq_iff, i₀, i₁, i₂, i₃]),
      Finset.sum_insert (by simp [e.injective.eq_iff, i₁, i₂, i₃]),
      Finset.sum_insert (by simp [e.injective.eq_iff, i₂, i₃]), Finset.sum_singleton]
    change D.outDegree (e ⟨0, by omega⟩) + (D.outDegree (e ⟨1, by omega⟩) +
      (D.outDegree (e ⟨2, by omega⟩) + D.outDegree (e ⟨3, by omega⟩))) = 6
    omega
  have hout_sub_S4 := outNeighborSet_subset_S4_of_sum_six hD hS4_card hsum_S4
  have ha_in_S4 : a ∈ S4 := by
    rcases (hab_pair ▸ Set.mem_insert a {b} : a ∈ ({e i₀, e i₁} : Set V)) with rfl | rfl <;>
      simp [S4]
  have hb_in_S4 : b ∈ S4 := by
    rcases (hab_pair ▸ Set.mem_insert_of_mem a rfl : b ∈ ({e i₀, e i₁} : Set V)) with rfl | rfl <;>
      simp [S4]
  obtain ⟨w, -, _, hwb_ne, hwy_ne, hS4_set, hya_adj, hwb_adj, hwa_adj, hyw_adj,
      hy_out_eq, hw_out_eq⟩ :=
    structure_four_set_of_s2_s3_eq_two hD hS4_card hout_sub_S4 ha_in_S4 hb_in_S4 hab_ne
      ha_set hy_set hby_adj hby_ne hay_ne (hdeg_two' y hay_ne.symm hby_ne.symm)
  have h3_spec := stepCompetitionGraph_three_spec_of_S4_structure hD hsinkless hdeg_two'
    hS4_set hout_sub_S4 (hout_sub_S4 b hb_in_S4 hby_adj) hab_ne hby_ne hay_ne hwb_ne hwy_ne
    ha_set hy_set hy_out_eq hw_out_eq hab_adj hby_adj hya_adj hwb_adj hwa_adj hyw_adj
  refine ⟨topMinusCopy_pathGraph_two_eq hay_ne (stepCompetitionGraph D 3) h3_spec, ?_⟩
  have hadj_ay4 : (stepCompetitionGraph D 4).Adj a y := by
    refine ⟨hay_ne, a, ?_, ?_⟩
    · rw [show (4 : ℕ) = 1 + 3 from rfl, isStepPrey_succ_iff]
      exact ⟨b, hab_adj, isStepPrey_three_iff.mpr ⟨y, w, hby_adj, hyw_adj, hwa_adj⟩⟩
    · rw [show (4 : ℕ) = 1 + 3 from rfl, isStepPrey_succ_iff]
      exact ⟨a, hya_adj, isStepPrey_three_iff.mpr ⟨b, y, hab_adj, hby_adj, hya_adj⟩⟩
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  by_cases hpair : (u = a ∧ v = y) ∨ (u = y ∧ v = a)
  · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hadj_ay4, hadj_ay4.symm]
  · exact stepCompetitionGraph_mono_of_forall_not_isSink hsinkless (by omega : 1 ≤ 3) (by omega)
      ((h3_spec u v).mpr ⟨huv, hpair⟩)

end FiniteHelpers

end TournamentStepHelpers

end Papers.arxiv_2012_08147
