module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adarsh Srinivasan, N S Narayanaswamy, "The
   Connected Domination Number of Grids", arXiv:2011.11328 (v1),
   https://arxiv.org/abs/2011.11328v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11328.ExcessBasic

/-!
# Excess-Plus-Leaf Characterization Including `4`-Row and `4`-Column Grids

Completes the boundary-excess analysis for connected dominating sets `S` of `rectGridGraph n m`
with `4 ≤ n`, `4 ≤ m`, and `inducedLeafCount S ≤ 1`, showing that either
`6 ≤ excess n m S + inducedLeafCount S` or `S` contains a full central `2`-row or `2`-column
band (`n = 4` or `m = 4`).

## Main declarations

- `Papers.arxiv_2011_11328.excess_add_leafCount_ge_six_or_fullBand`: for `4 ≤ n` and `4 ≤ m`,
  any connected dominating set `S` with `inducedLeafCount S ≤ 1` satisfies
  `6 ≤ excess n m S + inducedLeafCount S`, unless `n = 4` with rows `1, 2` full in `S`, or
  `m = 4` with columns `1, 2` full in `S`.

## Source correspondence

- `paper.tex:281-294` ( supporting boundary excess dichotomy for `l ≤ 1`):
  `excess_add_leafCount_ge_six_or_fullBand`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### Four-Row and Four-Column Boundary Band Analysis -/

section ExcessFourRow

private lemma fullBand_of_top_bot_m4 {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n × Fin 4)}
    (hS : (rectGridGraph n 4).IsConnectedDominatingSet (S : Set (Fin n × Fin 4)))
    (hsum : excess n 4 S + inducedLeafCount S ≤ 5)
    (h01 : (⟨0, by omega⟩, (1 : Fin 4)) ∈ S) (h02 : (⟨0, by omega⟩, (2 : Fin 4)) ∈ S)
    (hn1 : (⟨n - 1, by omega⟩, (1 : Fin 4)) ∈ S) (hn2 : (⟨n - 1, by omega⟩, (2 : Fin 4)) ∈ S) :
    ∀ i : Fin n, (i, (1 : Fin 4)) ∈ S ∧ (i, (2 : Fin 4)) ∈ S := by
  have hconnS : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  let p01 : Fin n × Fin 4 := (⟨0, by omega⟩, 1)
  let p02 : Fin n × Fin 4 := (⟨0, by omega⟩, 2)
  let pn1 : Fin n × Fin 4 := (⟨n - 1, by omega⟩, 1)
  let pn2 : Fin n × Fin 4 := (⟨n - 1, by omega⟩, 2)
  let B := S ∩ gridBoundary n 4
  have hB_le : B.card + inducedLeafCount S ≤ 5 := by rw [← excess_def]; exact hsum
  let T₄ : Finset (Fin n × Fin 4) := {p01, p02, pn1, pn2}
  have hT_sub : T₄ ⊆ B := fun v hv ↦ by
    simp only [T₄, Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_inter.mpr ⟨by rcases hv with rfl | rfl | rfl | rfl <;> assumption, ?_⟩
    rw [mem_gridBoundary_iff_coords (by omega) (by omega)]
    rcases hv with rfl | rfl | rfl | rfl <;> dsimp only [p01, p02, pn1, pn2] <;> omega
  have hT_card : T₄.card = 4 := by
    rw [Finset.card_insert_of_notMem
        (by simp [p01, p02, pn1, pn2, Prod.ext_iff, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [p02, pn1, pn2, Prod.ext_iff, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [pn1, pn2, Prod.ext_iff, Fin.ext_iff]),
      Finset.card_singleton]
  have hB_eq : B = T₄ := by
    by_contra hne
    have hss := ssubset_iff_subset_ne.mpr ⟨hT_sub, fun h ↦ hne h.symm⟩
    obtain ⟨b, hbB, hbT⟩ := Finset.exists_of_ssubset hss
    have h5le : 5 ≤ B.card := by have := Finset.card_lt_card hss; omega
    have hB_ins : B = insert b T₄ := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hbB, hT_sub⟩)
      (by rw [Finset.card_insert_of_notMem hbT, hT_card]; omega)).symm
    have hS4 : 4 ≤ S.card :=
      (by omega : 4 ≤ B.card).trans (Finset.card_le_card Finset.inter_subset_left)
    have hb_G := (Finset.mem_inter.mp hbB).2
    rw [mem_gridBoundary_iff_coords (by omega) (by omega)] at hb_G
    have hb_nc := Finset.disjoint_left.mp
      (disjoint_boundary_gridCorners_of_le_five hn (by omega) hS hsum) hbB
    rw [mem_gridCorners] at hb_nc
    simp only [T₄, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, not_or,
      p01, p02, pn1, pn2, Fin.val_one, Fin.val_two] at hbT
    have := b.1.2; have := b.2.2
    have h1le := le_inducedLeafCount_of_no_boundary_nbr hn (by omega) hconnS (by omega) hbB
      fun w hw hadj ↦ by
        change w ∈ B at hw; rw [hB_ins, Finset.mem_insert] at hw
        rcases hw with rfl | hwT
        · exact hadj.ne rfl
        · simp only [T₄, Finset.mem_insert, Finset.mem_singleton] at hwT
          rw [rectGridGraph_adj, rectGridDist_def] at hadj
          rcases hwT with rfl | rfl | rfl | rfl <;>
            dsimp only [p01, p02, pn1, pn2] at hadj <;> omega
    omega
  intro i
  by_cases hi0 : i.1 = 0
  · exact (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ ⟨h01, h02⟩
  · by_cases hin : i.1 + 1 = n
    · exact (Fin.ext (by dsimp only; omega) : i = ⟨n - 1, by omega⟩) ▸ ⟨hn1, hn2⟩
    · have hdom_col : ∀ j₁ j₂ : Fin 4, (j₁.1 = 0 ∧ j₂.1 = 1) ∨ (j₁.1 = 3 ∧ j₂.1 = 2) →
          (i, j₂) ∈ S := fun j₁ j₂ hj_pair ↦ by
        have hnotB : (i, j₁) ∉ S := fun hmem ↦ by
          have hjB : (i, j₁) ∈ B := Finset.mem_inter.mpr ⟨hmem, by
            rw [mem_gridBoundary_iff_coords (by omega) (by omega)]; dsimp only; omega⟩
          rw [hB_eq] at hjB; simp only [T₄, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
            Fin.ext_iff, p01, p02, pn1, pn2] at hjB; omega
        obtain ⟨s, hsS, hadj⟩ := hS.2 (i, j₁) hnotB
        rw [rectGridGraph_adj_iff, Fin.ext_iff, Fin.ext_iff] at hadj; dsimp only at hadj
        have hbad : ∀ k : ℕ, k = 0 ∨ k = 3 → s.2.1 ≠ k := fun k hk hsk ↦ by
          have hsB : s ∈ B := Finset.mem_inter.mpr ⟨hsS, by
            rw [mem_gridBoundary_iff_coords (by omega) (by omega)]; omega⟩
          rw [hB_eq] at hsB; simp only [T₄, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
            Fin.ext_iff, p01, p02, pn1, pn2] at hsB; omega
        have := hbad 0 (Or.inl rfl); have := hbad 3 (Or.inr rfl); have := s.2.2
        exact (Prod.ext (Fin.ext (by dsimp only; rcases hj_pair with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
          (Fin.ext (by dsimp only; rcases hj_pair with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)) :
          s = (i, j₂)) ▸ hsS
      exact ⟨hdom_col 0 1 (Or.inl ⟨rfl, rfl⟩), hdom_col 3 2 (Or.inr ⟨rfl, rfl⟩)⟩

private lemma fullBand_left_of_n4 {n : ℕ} (hn4 : n = 4) {S : Finset (Fin n × Fin 4)}
    (hS : (rectGridGraph n 4).IsConnectedDominatingSet (S : Set (Fin n × Fin 4)))
    (hsum : excess n 4 S + inducedLeafCount S ≤ 5)
    (h10 : (⟨1, by omega⟩, (0 : Fin 4)) ∈ S) (h20 : (⟨2, by omega⟩, (0 : Fin 4)) ∈ S)
    (h13 : (⟨1, by omega⟩, (3 : Fin 4)) ∈ S) (h23 : (⟨2, by omega⟩, (3 : Fin 4)) ∈ S) :
    ∀ j : Fin 4, (⟨1, by omega⟩, j) ∈ S ∧ (⟨2, by omega⟩, j) ∈ S := by
  subst hn4; let e := rectGridSwapIso 4 4; let Ssw := S.map e.toEquiv.toEmbedding
  have hsum_sw : excess 4 4 Ssw + inducedLeafCount Ssw ≤ 5 := by
    rw [excess_map_iso, inducedLeafCount_map_iso]; exact hsum
  have hto : ∀ {p : Fin 4 × Fin 4}, p ∈ S → e p ∈ Ssw := fun hp ↦ Finset.mem_map.mpr ⟨_, hp, rfl⟩
  have hband := fullBand_of_top_bot_m4 le_rfl ((isConnectedDominatingSet_map_iff e S).mpr hS)
    hsum_sw (hto h10) (hto h20) (hto h13) (hto h23)
  have hfrom : ∀ {p : Fin 4 × Fin 4}, p ∈ Ssw → p.swap ∈ S := fun {p} hp ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hp
    exact ((by have := congrArg Prod.swap heq; simpa [e] using this : u = p.swap) ▸ hu)
  exact fun j ↦ ⟨hfrom (hband j).1, hfrom (hband j).2⟩

private lemma corner_nbr_m4_cases {n : ℕ} (hn : 4 ≤ n) {s : Fin n × Fin 4} :
    ((rectGridGraph n 4).Adj (⟨0, by omega⟩, 0) s →
        s = (⟨0, by omega⟩, 1) ∨ s = (⟨1, by omega⟩, 0)) ∧
    ((rectGridGraph n 4).Adj (⟨0, by omega⟩, 3) s →
        s = (⟨0, by omega⟩, 2) ∨ s = (⟨1, by omega⟩, 3)) ∧
    ((rectGridGraph n 4).Adj (⟨n - 1, by omega⟩, 0) s →
        s = (⟨n - 1, by omega⟩, 1) ∨ s = (⟨n - 2, by omega⟩, 0)) ∧
    ((rectGridGraph n 4).Adj (⟨n - 1, by omega⟩, 3) s →
        s = (⟨n - 1, by omega⟩, 2) ∨ s = (⟨n - 2, by omega⟩, 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    rw [rectGridGraph_adj_iff] at h <;> simp only [Fin.ext_iff] at h <;>
    have hs1 := s.1.2 <;> have hs2 := s.2.2 <;>
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    first | (left; ext <;> dsimp only <;> omega) | (right; ext <;> dsimp only <;> omega)

private lemma m4_corner_ball_cases {n : ℕ} {c s : Fin n × Fin 4}
    (hc : c ∈ gridCorners n 4) (hsC : s ∉ gridCorners n 4)
    (hsB : s ∈ (rectGridGraph n 4).closedNeighborFinset c) :
    (rectGridGraph n 4).Adj c s :=
  ((SimpleGraph.mem_closedNeighborFinset _ _ _).mp hsB).resolve_left fun h ↦ hsC (h ▸ hc)

private lemma deg_boundary_le_one_of_sub_balls_m4 {n : ℕ} (hn : 4 ≤ n)
    {S : Finset (Fin n × Fin 4)}
    (hno_corner : Disjoint (S ∩ gridBoundary n 4) (gridCorners n 4))
    (hsub : S ∩ gridBoundary n 4 ⊆
      (gridCorners n 4).biUnion (rectGridGraph n 4).closedNeighborFinset) :
    ∀ u : ↑(S ∩ gridBoundary n 4),
      ((inducedGraph (S ∩ gridBoundary n 4)).neighborSet u).ncard ≤ 1 := by
  classical
  intro u; rw [ncard_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  rw [SimpleGraph.mem_neighborFinset, inducedGraph_adj, rectGridGraph_adj_iff] at hw₁ hw₂
  have hw1_B := (Finset.mem_inter.mp w₁.2).2; have hw2_B := (Finset.mem_inter.mp w₂.2).2
  rw [mem_gridBoundary_iff_coords (by omega) (by omega)] at hw1_B hw2_B
  have hw1_nc := Finset.disjoint_left.mp hno_corner w₁.2
  have hw2_nc := Finset.disjoint_left.mp hno_corner w₂.2
  rw [mem_gridCorners] at hw1_nc hw2_nc
  obtain ⟨c, hcC, hc_ball⟩ := Finset.mem_biUnion.mp (hsub u.2)
  have hu_adj := m4_corner_ball_cases hcC (Finset.disjoint_left.mp hno_corner u.2) hc_ball
  rw [gridCorners_eq (by omega) (by omega)] at hcC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcC
  have := w₁.1.1.2; have := w₁.1.2.2; have := w₂.1.1.2; have := w₂.1.2.2
  have hu_cases := corner_nbr_m4_cases hn (s := u.1)
  rcases hcC with rfl | rfl | rfl | rfl <;>
    [rcases hu_cases.1 hu_adj with h | h; rcases hu_cases.2.1 hu_adj with h | h;
     rcases hu_cases.2.2.1 hu_adj with h | h; rcases hu_cases.2.2.2 hu_adj with h | h] <;>
    (rw [h] at hw₁ hw₂; simp only [Fin.ext_iff] at hw₁ hw₂; exact Subtype.ext (by ext <;> omega))

private lemma m4_R_empty_case {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n × Fin 4)}
    (hS : (rectGridGraph n 4).IsConnectedDominatingSet (S : Set (Fin n × Fin 4)))
    (hsum : excess n 4 S + inducedLeafCount S ≤ 5) {s₁ s₂ s₃ s₄ : Fin n × Fin 4}
    (hs₁B : s₁ ∈ S ∩ gridBoundary n 4) (hs₂B : s₂ ∈ S ∩ gridBoundary n 4)
    (hs₃B : s₃ ∈ S ∩ gridBoundary n 4) (hs₄B : s₄ ∈ S ∩ gridBoundary n 4)
    (hc1 : s₁ = (⟨0, by omega⟩, 1) ∨ s₁ = (⟨1, by omega⟩, 0))
    (hc2 : s₂ = (⟨0, by omega⟩, 2) ∨ s₂ = (⟨1, by omega⟩, 3))
    (hc3 : s₃ = (⟨n - 1, by omega⟩, 1) ∨ s₃ = (⟨n - 2, by omega⟩, 0))
    (hc4 : s₄ = (⟨n - 1, by omega⟩, 2) ∨ s₄ = (⟨n - 2, by omega⟩, 3))
    (hB_eq : S ∩ gridBoundary n 4 = {s₁, s₂, s₃, s₄})
    (hdeg1 : ∀ u : ↑(S ∩ gridBoundary n 4),
      ((inducedGraph (S ∩ gridBoundary n 4)).neighborSet u).ncard = 1) :
    (n = 4 ∧ ∀ j : Fin 4, (⟨1, by omega⟩, j) ∈ S ∧ (⟨2, by omega⟩, j) ∈ S) ∨
      ∀ i : Fin n, (i, (1 : Fin 4)) ∈ S ∧ (i, (2 : Fin 4)) ∈ S := by
  classical
  have hnbr : ∀ {v : Fin n × Fin 4} (hvB : v ∈ S ∩ gridBoundary n 4),
      ∃ w ∈ S ∩ gridBoundary n 4, w ≠ v ∧ (rectGridGraph n 4).Adj v w := fun {v} hvB ↦ by
    have hpos : 0 < ((inducedGraph (S ∩ gridBoundary n 4)).neighborFinset ⟨v, hvB⟩).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, ← ncard_eq_degree, hdeg1 ⟨v, hvB⟩]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    rw [SimpleGraph.mem_neighborFinset, inducedGraph_adj] at hw; exact ⟨w.1, w.2, hw.ne.symm, hw⟩
  have hadj14 : ¬ (rectGridGraph n 4).Adj s₁ s₄ := fun h ↦ by
    rcases hc1 with h1 | h1 <;> rcases hc4 with h4 | h4 <;>
      (rw [h1, h4, rectGridGraph_adj_iff] at h; simp only [Fin.ext_iff] at h; omega)
  have hadj32 : ¬ (rectGridGraph n 4).Adj s₃ s₂ := fun h ↦ by
    rcases hc3 with h3 | h3 <;> rcases hc2 with h2 | h2 <;>
      (rw [h3, h2, rectGridGraph_adj_iff] at h; simp only [Fin.ext_iff] at h; omega)
  obtain ⟨w₁, hw₁B, hw₁_ne, hw₁_adj⟩ := hnbr hs₁B
  rw [hB_eq] at hw₁B; simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁B
  rcases hw₁B with hw | hw | hw | hw
  · exact absurd hw hw₁_ne
  · rw [hw] at hw₁_adj
    have ⟨hs1_eq, hs2_eq⟩ : s₁ = (⟨0, by omega⟩, 1) ∧ s₂ = (⟨0, by omega⟩, 2) := by
      rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rw [h1, h2] at hw₁_adj
      · exact ⟨h1, h2⟩
      all_goals rw [rectGridGraph_adj_iff] at hw₁_adj; simp only [Fin.ext_iff] at hw₁_adj; omega
    obtain ⟨w₃, hw₃B, hw₃_ne, hw₃_adj⟩ := hnbr hs₃B
    rw [hB_eq] at hw₃B; simp only [Finset.mem_insert, Finset.mem_singleton] at hw₃B
    rcases hw₃B with hw3 | hw3 | hw3 | hw3
    · rw [hw3, hs1_eq] at hw₃_adj; rcases hc3 with h3 | h3 <;>
        (rw [h3, rectGridGraph_adj_iff] at hw₃_adj; simp only [Fin.ext_iff] at hw₃_adj; omega)
    · exact absurd (hw3 ▸ hw₃_adj) hadj32
    · exact absurd hw3 hw₃_ne
    · rw [hw3] at hw₃_adj
      have ⟨hs3_eq, hs4_eq⟩ : s₃ = (⟨n - 1, by omega⟩, 1) ∧ s₄ = (⟨n - 1, by omega⟩, 2) := by
        rcases hc3 with h3 | h3 <;> rcases hc4 with h4 | h4 <;> rw [h3, h4] at hw₃_adj
        · exact ⟨h3, h4⟩
        all_goals
          rw [rectGridGraph_adj_iff] at hw₃_adj; simp only [Fin.ext_iff] at hw₃_adj; omega
      exact Or.inr (fullBand_of_top_bot_m4 hn hS hsum
        (hs1_eq ▸ (Finset.mem_inter.mp hs₁B).1) (hs2_eq ▸ (Finset.mem_inter.mp hs₂B).1)
        (hs3_eq ▸ (Finset.mem_inter.mp hs₃B).1) (hs4_eq ▸ (Finset.mem_inter.mp hs₄B).1))
  · rw [hw] at hw₁_adj
    have ⟨hn4, hs1_eq, hs3_eq⟩ :
        n = 4 ∧ s₁ = (⟨1, by omega⟩, 0) ∧ s₃ = (⟨2, by omega⟩, 0) := by
      rcases hc1 with h1 | h1 <;> rcases hc3 with h3 | h3 <;> rw [h1, h3] at hw₁_adj <;>
        rw [rectGridGraph_adj_iff] at hw₁_adj <;> simp only [Fin.ext_iff] at hw₁_adj
      · omega
      · omega
      · omega
      · exact ⟨by omega, h1, h3.trans (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)⟩
    obtain ⟨w₂, hw₂B, hw₂_ne, hw₂_adj⟩ := hnbr hs₂B
    rw [hB_eq] at hw₂B; simp only [Finset.mem_insert, Finset.mem_singleton] at hw₂B
    rcases hw₂B with hw2 | hw2 | hw2 | hw2
    · rw [hw2, hs1_eq] at hw₂_adj; rcases hc2 with h2 | h2 <;>
        (rw [h2, rectGridGraph_adj_iff] at hw₂_adj; simp only [Fin.ext_iff] at hw₂_adj; omega)
    · exact absurd hw2 hw₂_ne
    · exact absurd (hw2 ▸ hw₂_adj).symm hadj32
    · rw [hw2] at hw₂_adj
      have ⟨hs2_eq, hs4_eq⟩ : s₂ = (⟨1, by omega⟩, 3) ∧ s₄ = (⟨2, by omega⟩, 3) := by
        rcases hc2 with h2 | h2 <;> rcases hc4 with h4 | h4 <;> rw [h2, h4] at hw₂_adj <;>
          rw [rectGridGraph_adj_iff] at hw₂_adj <;> simp only [Fin.ext_iff] at hw₂_adj
        · omega
        · omega
        · omega
        · exact ⟨h2, h4.trans (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)⟩
      exact Or.inl ⟨hn4, fullBand_left_of_n4 hn4 hS hsum
        (hs1_eq ▸ (Finset.mem_inter.mp hs₁B).1) (hs3_eq ▸ (Finset.mem_inter.mp hs₃B).1)
        (hs2_eq ▸ (Finset.mem_inter.mp hs₂B).1) (hs4_eq ▸ (Finset.mem_inter.mp hs₄B).1)⟩
  · exact absurd (hw ▸ hw₁_adj) hadj14

private lemma m4_R_one_contr {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n × Fin 4)}
    (hconnS : (inducedGraph S).Connected) (hS4 : 4 ≤ S.card) (hleaf0 : inducedLeafCount S = 0)
    {r s₁ s₂ s₃ s₄ : Fin n × Fin 4}
    (hrB : r ∈ S ∩ gridBoundary n 4) (hs₁B : s₁ ∈ S ∩ gridBoundary n 4)
    (hs₂B : s₂ ∈ S ∩ gridBoundary n 4) (hs₃B : s₃ ∈ S ∩ gridBoundary n 4)
    (hs₄B : s₄ ∈ S ∩ gridBoundary n 4)
    (hr_mid : 2 ≤ r.1.1 ∧ r.1.1 + 2 < n ∧ (r.2.1 = 0 ∨ r.2.1 = 3))
    (hc1 : s₁ = (⟨0, by omega⟩, 1) ∨ s₁ = (⟨1, by omega⟩, 0))
    (hc2 : s₂ = (⟨0, by omega⟩, 2) ∨ s₂ = (⟨1, by omega⟩, 3))
    (hc3 : s₃ = (⟨n - 1, by omega⟩, 1) ∨ s₃ = (⟨n - 2, by omega⟩, 0))
    (hc4 : s₄ = (⟨n - 1, by omega⟩, 2) ∨ s₄ = (⟨n - 2, by omega⟩, 3))
    (hB_eq : S ∩ gridBoundary n 4 = {r, s₁, s₂, s₃, s₄}) : False := by
  have hhas_nbr : ∀ {v : Fin n × Fin 4}, v ∈ S ∩ gridBoundary n 4 →
      ∃ w ∈ S ∩ gridBoundary n 4, w ≠ v ∧ (rectGridGraph n 4).Adj v w := fun {v} hvB ↦ by
    by_contra hnone; push Not at hnone
    have := le_inducedLeafCount_of_no_boundary_nbr hn (by omega) hconnS (by omega) hvB
      fun w hw hadj ↦ hnone w hw hadj.ne.symm hadj
    omega
  have h5n : 5 ≤ n := by omega
  have hrow_gap : ∀ {a b : Fin n × Fin 4}, a.1.1 + 2 ≤ b.1.1 → ¬ (rectGridGraph n 4).Adj a b :=
    fun hgap h ↦ by rw [rectGridGraph_adj_iff] at h; simp only [Fin.ext_iff] at h; omega
  have hcol_gap : ∀ {a b : Fin n × Fin 4}, a.2.1 + 2 ≤ b.2.1 → ¬ (rectGridGraph n 4).Adj a b :=
    fun hgap h ↦ by rw [rectGridGraph_adj_iff] at h; simp only [Fin.ext_iff] at h; omega
  have hs1b : s₁.1.1 ≤ 1 ∧ s₁.2.1 ≤ 1 := by
    rcases hc1 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hs2b : s₂.1.1 ≤ 1 ∧ 2 ≤ s₂.2.1 := by
    rcases hc2 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hs3b : 3 ≤ s₃.1.1 ∧ s₃.2.1 ≤ 1 := by
    rcases hc3 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hs4b : 3 ≤ s₄.1.1 ∧ 2 ≤ s₄.2.1 := by
    rcases hc4 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hn13 := hrow_gap (by omega : s₁.1.1 + 2 ≤ s₃.1.1)
  have hn14 := hrow_gap (by omega : s₁.1.1 + 2 ≤ s₄.1.1)
  have hn23 := hrow_gap (by omega : s₂.1.1 + 2 ≤ s₃.1.1)
  have hn24 := hrow_gap (by omega : s₂.1.1 + 2 ≤ s₄.1.1)
  have hrow0 : (rectGridGraph n 4).Adj s₁ s₂ → (rectGridGraph n 4).Adj s₃ s₄ → False :=
    fun h12 h34 ↦ by
    have hs12 : s₁ = (⟨0, by omega⟩, 1) ∧ s₂ = (⟨0, by omega⟩, 2) := by
      rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
      · exact ⟨h1, h2⟩
      all_goals rw [h1, h2, rectGridGraph_adj_iff] at h12; simp only [Fin.ext_iff] at h12; omega
    have hs34 : s₃ = (⟨n - 1, by omega⟩, 1) ∧ s₄ = (⟨n - 1, by omega⟩, 2) := by
      rcases hc3 with h3 | h3 <;> rcases hc4 with h4 | h4
      · exact ⟨h3, h4⟩
      all_goals rw [h3, h4, rectGridGraph_adj_iff] at h34; simp only [Fin.ext_iff] at h34; omega
    obtain ⟨wr, hwrB, hwr_ne, hwr_adj⟩ := hhas_nbr hrB
    rw [hB_eq] at hwrB; simp only [Finset.mem_insert, Finset.mem_singleton] at hwrB
    rcases hwrB with hw | hw | hw | hw | hw
    · exact absurd hw hwr_ne
    · rw [hw, hs12.1, rectGridGraph_adj_iff] at hwr_adj; simp only [Fin.ext_iff] at hwr_adj; omega
    · rw [hw, hs12.2, rectGridGraph_adj_iff] at hwr_adj; simp only [Fin.ext_iff] at hwr_adj; omega
    · rw [hw, hs34.1, rectGridGraph_adj_iff] at hwr_adj; simp only [Fin.ext_iff] at hwr_adj; omega
    · rw [hw, hs34.2, rectGridGraph_adj_iff] at hwr_adj; simp only [Fin.ext_iff] at hwr_adj; omega
  have find_pair : ∀ {a b c d : Fin n × Fin 4}, a ∈ S ∩ gridBoundary n 4 →
      ({s₁, s₂, s₃, s₄} : Finset _) = {a, b, c, d} → ¬ (rectGridGraph n 4).Adj a r →
      ¬ (rectGridGraph n 4).Adj a c → ¬ (rectGridGraph n 4).Adj a d →
      (rectGridGraph n 4).Adj a b := fun haB hset hnr hnc hnd ↦ by
    obtain ⟨w, hwB, hne, hadj⟩ := hhas_nbr haB
    rw [hB_eq, Finset.mem_insert, hset] at hwB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwB
    rcases hwB with hw | hw | hw | hw | hw <;> rw [hw] at hadj hne
    exacts [absurd hadj hnr, absurd rfl hne, hadj, absurd hadj hnc, absurd hadj hnd]
  have hset34 : ({s₁, s₂, s₃, s₄} : Finset (Fin n × Fin 4)) = {s₃, s₄, s₁, s₂} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp,
           fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  rcases hr_mid.2.2 with hcol0 | hcol3
  · exact hrow0
      (find_pair hs₂B (Finset.insert_comm s₁ s₂ _) (fun h ↦ hcol_gap (by omega) h.symm)
        hn23 hn24).symm
      (find_pair hs₄B (hset34.trans (Finset.insert_comm s₃ s₄ _))
        (fun h ↦ hcol_gap (by omega) h.symm) (fun h ↦ hn14 h.symm) (fun h ↦ hn24 h.symm)).symm
  · exact hrow0 (find_pair hs₁B rfl (hcol_gap (by omega)) hn13 hn14)
      (find_pair hs₃B hset34 (hcol_gap (by omega)) (fun h ↦ hn13 h.symm) (fun h ↦ hn23 h.symm))

private lemma excess_add_leafCount_ge_six_or_fullBand_m4 {n : ℕ} (hn : 4 ≤ n)
    {S : Finset (Fin n × Fin 4)}
    (hS : (rectGridGraph n 4).IsConnectedDominatingSet (S : Set (Fin n × Fin 4)))
    (hleaf : inducedLeafCount S ≤ 1) (hsum : excess n 4 S + inducedLeafCount S ≤ 5) :
    (n = 4 ∧ ∀ j : Fin 4, (⟨1, by omega⟩, j) ∈ S ∧ (⟨2, by omega⟩, j) ∈ S) ∨
      ∀ i : Fin n, (i, (1 : Fin 4)) ∈ S ∧ (i, (2 : Fin 4)) ∈ S := by
  classical
  have hconnS : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
  have h4ex := four_le_excess_of_isDominatingSet hn (by omega) hS.2
  have hS_card : 4 ≤ S.card := by
    rw [excess_def] at h4ex; exact h4ex.trans (Finset.card_le_card Finset.inter_subset_left)
  let B := S ∩ gridBoundary n 4
  have hB_le : B.card + inducedLeafCount S ≤ 5 := by rw [← excess_def]; exact hsum
  have hno_corner := disjoint_boundary_gridCorners_of_le_five hn (by omega) hS hsum
  let c₁ : Fin n × Fin 4 := (⟨0, by omega⟩, 0); let c₂ : Fin n × Fin 4 := (⟨0, by omega⟩, 3)
  let c₃ : Fin n × Fin 4 := (⟨n - 1, by omega⟩, 0)
  let c₄ : Fin n × Fin 4 := (⟨n - 1, by omega⟩, 3)
  let U := (gridCorners n 4).biUnion (rectGridGraph n 4).closedNeighborFinset
  let R := gridBoundary n 4 \ U
  have hpart := boundary_excess_partition hn (by omega) S; dsimp only at hpart
  rw [excess_def, sum_gridCorners (by omega) (by omega)] at hpart
  let k₁ := (S ∩ (rectGridGraph n 4).closedNeighborFinset c₁).card
  let k₂ := (S ∩ (rectGridGraph n 4).closedNeighborFinset c₂).card
  let k₃ := (S ∩ (rectGridGraph n 4).closedNeighborFinset c₃).card
  let k₄ := (S ∩ (rectGridGraph n 4).closedNeighborFinset c₄).card
  change B.card = k₁ + k₂ + k₃ + k₄ + (S ∩ R).card at hpart
  have hc₁ : c₁ ∈ gridCorners n 4 := by rw [mem_gridCorners]; simp [c₁]
  have hc₂ : c₂ ∈ gridCorners n 4 := by rw [mem_gridCorners]; simp [c₂]
  have hc₃ : c₃ ∈ gridCorners n 4 := by rw [mem_gridCorners]; simp [c₃]; omega
  have hc₄ : c₄ ∈ gridCorners n 4 := by rw [mem_gridCorners]; simp [c₄]; omega
  obtain ⟨s₁, hs₁_mem⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₁
  obtain ⟨s₂, hs₂_mem⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₂
  obtain ⟨s₃, hs₃_mem⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₃
  obtain ⟨s₄, hs₄_mem⟩ := exists_mem_inter_closedNeighborFinset hS.2 c₄
  have hk_pos : 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 1 ≤ k₃ ∧ 1 ≤ k₄ :=
    ⟨Finset.card_pos.mpr ⟨s₁, hs₁_mem⟩, Finset.card_pos.mpr ⟨s₂, hs₂_mem⟩,
     Finset.card_pos.mpr ⟨s₃, hs₃_mem⟩, Finset.card_pos.mpr ⟨s₄, hs₄_mem⟩⟩
  have hcorner : ∀ {c s : Fin n × Fin 4}, c ∈ gridCorners n 4 →
      s ∈ S ∩ (rectGridGraph n 4).closedNeighborFinset c →
      s ∈ B ∧ (rectGridGraph n 4).Adj c s := fun {c s} hc hm ↦
    let hsB : s ∈ B := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1,
      closedNeighborFinset_corner_subset_gridBoundary hn (by omega) hc
        (Finset.mem_inter.mp hm).2⟩
    ⟨hsB, m4_corner_ball_cases hc (Finset.disjoint_left.mp hno_corner hsB)
      (Finset.mem_inter.mp hm).2⟩
  obtain ⟨hs₁B, ha₁⟩ := hcorner hc₁ hs₁_mem; obtain ⟨hs₂B, ha₂⟩ := hcorner hc₂ hs₂_mem
  obtain ⟨hs₃B, ha₃⟩ := hcorner hc₃ hs₃_mem; obtain ⟨hs₄B, ha₄⟩ := hcorner hc₄ hs₄_mem
  have hc_s1 := (corner_nbr_m4_cases hn (s := s₁)).1 ha₁
  have hc_s2 := (corner_nbr_m4_cases hn (s := s₂)).2.1 ha₂
  have hc_s3 := (corner_nbr_m4_cases hn (s := s₃)).2.2.1 ha₃
  have hc_s4 := (corner_nbr_m4_cases hn (s := s₄)).2.2.2 ha₄
  have hq1 : s₁.1.1 ≤ 1 ∧ s₁.2.1 ≤ 1 := by
    rcases hc_s1 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hq2 : s₂.1.1 ≤ 1 ∧ 2 ≤ s₂.2.1 := by
    rcases hc_s2 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hq3 : 2 ≤ s₃.1.1 ∧ s₃.2.1 ≤ 1 := by
    rcases hc_s3 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hq4 : 2 ≤ s₄.1.1 ∧ 2 ≤ s₄.2.1 := by
    rcases hc_s4 with h | h <;> rw [h] <;> dsimp only <;> omega
  have hcard4 : ({s₁, s₂, s₃, s₄} : Finset (Fin n × Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Prod.ext_iff, Fin.ext_iff]; omega),
      Finset.card_singleton]
  by_cases hR0 : (S ∩ R).card = 0
  · have hR_empty : S ∩ R = ∅ := Finset.card_eq_zero.mp hR0
    have hnc_le1 := deg_boundary_le_one_of_sub_balls_m4 hn hno_corner fun u hu ↦ by
      by_contra hu_not
      exact Finset.notMem_empty u (hR_empty ▸ Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hu).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).2, hu_not⟩⟩)
    have hdeg_le1 : ∀ u : B, (inducedGraph B).degree u ≤ 1 := fun u ↦ by
      have h1 := hnc_le1 u; rwa [ncard_eq_degree] at h1
    let zeros := Finset.univ.filter fun u : B ↦ (inducedGraph B).degree u = 0
    have hzeros_le : zeros.card ≤ inducedLeafCount S := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine card_filter_ncard_le_one_le_inducedLeafCount hconnS (by omega) _ (fun _ hv ↦
        let ⟨u, _, h⟩ := Finset.mem_map.mp hv; h ▸ (Finset.mem_inter.mp u.2).1) fun v hv ↦ ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      have hle := ncard_neighborSet_induced_le_boundary_add hn (by omega)
        (Finset.mem_inter.mp u.2).1 u.2
      rw [ncard_eq_degree, ncard_eq_degree] at hle
      change (inducedGraph S).degree ⟨u.1, _⟩ ≤ (inducedGraph B).degree u + _ at hle
      rw [(Finset.mem_filter.mp hu).2] at hle; rw [ncard_eq_degree]
      change (inducedGraph S).degree ⟨u.1, _⟩ ≤ 1; split_ifs at hle <;> omega
    have hsum_deg : (∑ u : B, (inducedGraph B).degree u) + zeros.card = B.card := by
      have h := Finset.sum_congr (rfl : (Finset.univ : Finset B) = Finset.univ) fun u _ ↦
        (by have := hdeg_le1 u; split_ifs <;> omega :
          (inducedGraph B).degree u + (if (inducedGraph B).degree u = 0 then 1 else 0) = 1)
      simpa [zeros, Finset.sum_add_distrib, Finset.sum_boole] using h
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∑ u : B, (inducedGraph B).degree u = 2 * k :=
      ⟨(inducedGraph B).edgeFinset.card, (inducedGraph B).sum_degrees_eq_twice_card_edges⟩
    have hB4 : B.card = 4 := by omega
    have hnc_all1 : ∀ u : ↑(S ∩ gridBoundary n 4),
        ((inducedGraph (S ∩ gridBoundary n 4)).neighborSet u).ncard = 1 := fun u ↦ by
      rw [ncard_eq_degree]; by_contra hne; change (inducedGraph B).degree u ≠ 1 at hne
      have hu0 : (inducedGraph B).degree u = 0 := by have := hdeg_le1 u; omega
      have hpos := Finset.card_pos.mpr
        ⟨u, show u ∈ zeros from Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩⟩; omega
    have hB_eq4 : B = {s₁, s₂, s₃, s₄} := (Finset.eq_of_subset_of_card_le (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption) (by omega)).symm
    exact m4_R_empty_case hn hS hsum hs₁B hs₂B hs₃B hs₄B hc_s1 hc_s2 hc_s3 hc_s4 hB_eq4 hnc_all1
  · exfalso
    have hR1 : (S ∩ R).card = 1 := by omega
    have hleaf0 : inducedLeafCount S = 0 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hR1
    have hr_mem : r ∈ S ∩ R := hr ▸ Finset.mem_singleton_self r
    have hrG : r ∈ gridBoundary n 4 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr_mem).2).1
    have hrB : r ∈ B := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr_mem).1, hrG⟩
    have hdist_r : ∀ c ∈ gridCorners n 4, 2 ≤ rectGridDist c r := fun c hc ↦ by
      by_contra hlt
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr_mem).2).2 (Finset.mem_biUnion.mpr
        ⟨c, hc, (mem_closedNeighborFinset_iff_dist_le_one _ _).mpr (by omega)⟩)
    have hnot_eq : ∀ {c s}, c ∈ gridCorners n 4 →
        s ∈ S ∩ (rectGridGraph n 4).closedNeighborFinset c → r ≠ s := fun {c s} hc hs heq ↦
      absurd ((mem_closedNeighborFinset_iff_dist_le_one _ _).mp (Finset.mem_inter.mp hs).2)
        (by have := hdist_r c hc; rw [← heq]; omega)
    have hr_not_s : r ∉ ({s₁, s₂, s₃, s₄} : Finset (Fin n × Fin 4)) := by
      simp [hnot_eq hc₁ hs₁_mem, hnot_eq hc₂ hs₂_mem, hnot_eq hc₃ hs₃_mem, hnot_eq hc₄ hs₄_mem]
    have hB_eq5 : B = {r, s₁, s₂, s₃, s₄} := (Finset.eq_of_subset_of_card_le (fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem hr_not_s, hcard4]; omega)).symm
    rw [mem_gridBoundary_iff_coords (by omega) (by omega)] at hrG
    have hd1 := hdist_r c₁ hc₁; have hd2 := hdist_r c₂ hc₂
    have hd3 := hdist_r c₃ hc₃; have hd4 := hdist_r c₄ hc₄
    simp only [rectGridDist_def, c₁, c₂, c₃, c₄] at hd1 hd2 hd3 hd4
    have := r.1.2; have := r.2.2
    exact m4_R_one_contr hn hconnS hS_card hleaf0 hrB hs₁B hs₂B hs₃B hs₄B
      (by omega) hc_s1 hc_s2 hc_s3 hc_s4 hB_eq5

/-- For `4 ≤ n` and `4 ≤ m`, any connected dominating set `S` of `rectGridGraph n m` with
`inducedLeafCount S ≤ 1` satisfies `6 ≤ excess n m S + inducedLeafCount S`, unless `n = 4` and
rows `1` and `2` are full in `S`, or `m = 4` and columns `1` and `2` are full in `S`. -/
theorem excess_add_leafCount_ge_six_or_fullBand {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    (hleaf : inducedLeafCount S ≤ 1) :
    6 ≤ excess n m S + inducedLeafCount S ∨
      (n = 4 ∧ ∀ j : Fin m, (⟨1, by omega⟩, j) ∈ S ∧ (⟨2, by omega⟩, j) ∈ S) ∨
      (m = 4 ∧ ∀ i : Fin n, (i, ⟨1, by omega⟩) ∈ S ∧ (i, ⟨2, by omega⟩) ∈ S) := by
  by_cases h5 : 5 ≤ n ∧ 5 ≤ m
  · exact Or.inl (excess_add_leafCount_ge_six_of_five_le h5.1 h5.2 hS hleaf)
  · by_cases hsum : 6 ≤ excess n m S + inducedLeafCount S
    · exact Or.inl hsum
    · have hle5 : excess n m S + inducedLeafCount S ≤ 5 := by omega
      rcases (by omega : m = 4 ∨ n = 4) with rfl | rfl
      · exact (excess_add_leafCount_ge_six_or_fullBand_m4 hn hS hleaf hle5).elim
          (fun h ↦ Or.inr (Or.inl ⟨h.1, h.2⟩)) fun h ↦ Or.inr (Or.inr ⟨rfl, h⟩)
      · let e := rectGridSwapIso 4 m; let Ssw := S.map e.toEquiv.toEmbedding
        have hSsw := (isConnectedDominatingSet_map_iff e S).mpr hS
        have hleaf_sw : inducedLeafCount Ssw ≤ 1 := by rw [inducedLeafCount_map_iso]; exact hleaf
        have hle5_sw : excess m 4 Ssw + inducedLeafCount Ssw ≤ 5 := by
          rw [excess_map_iso, inducedLeafCount_map_iso]; exact hle5
        have hfrom : ∀ {p : Fin m × Fin 4}, p ∈ Ssw → p.swap ∈ S := fun {p} hp ↦ by
          obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hp
          exact ((by have := congrArg Prod.swap heq; simpa [e] using this : u = p.swap) ▸ hu)
        rcases excess_add_leafCount_ge_six_or_fullBand_m4 hm hSsw hleaf_sw hle5_sw with
            ⟨hm4, hrow_sw⟩ | hcol_sw
        · subst hm4
          exact Or.inr (Or.inr ⟨rfl, fun i ↦ ⟨hfrom (hrow_sw i).1, hfrom (hrow_sw i).2⟩⟩)
        · exact Or.inr (Or.inl ⟨rfl, fun j ↦ ⟨hfrom (hcol_sw j).1, hfrom (hcol_sw j).2⟩⟩)

end ExcessFourRow

end Papers.arxiv_2011_11328
