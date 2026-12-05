module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
Thomas Michael Keller, and Dawei Shen, "The Adjacency Spectra of Some Families of Minimally
Connected Prime Graphs", arXiv:2011.08938, https://arxiv.org/abs/2011.08938.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_08938.ReseminantNegOne

import Papers.arxiv_2011_08938.Determinants

/-!
# Structural Classification and Isomorphisms of Reseminant Graphs (`arxiv-2011.08938`)

Formalization of the structural results in Section 4 of Chris Florez, Jonathan Higgins, Kyle Huang,
Thomas Michael Keller, and Dawei Shen, *The Adjacency Spectra of Some Families of Minimally
Connected Prime Graphs* (`arXiv:2011.08938`, https://arxiv.org/abs/2011.08938):

1. **Maximal $K^-_n$ induced subgraphs and characterizations of `\tilde{\mathcal{R}}`**:
   a reseminant graph lies in `\tilde{\mathcal{R}}` if and only if it has at most one maximal
   $K^-_{i \ge 4}$ induced subgraph, and if and only if it has at least two adjacent vertices of
   degree `2`.
2. **Uniqueness of `\tilde{R}_n` and isomorphism `\tilde{R}_n \cong S(n + 2, 2)`**: up to graph
   isomorphism there is a unique graph in `\tilde{\mathcal{R}}` on `n ≥ 5` vertices, namely
   `tildeRGraph (n - 5)`, which is canonically isomorphic to `S(n + 2, 2)` and has adjacency
   determinant `(-1)^n (3n + 2)`.
3. **Concrete Figure 2 witness**: explicit 7-vertex graph in `\mathcal{R} \setminus
   \tilde{\mathcal{R}}`.

## Main declarations

- **Maximal $K^-_n$ induced subgraphs & `\tilde{\mathcal{R}}` characterizations**:
  `IsAlmostComplete`, `isAlmostComplete_def`, `isAlmostComplete_iff`,
  `IsMaximalAlmostComplete`, `isMaximalAlmostComplete_def`, `isMaximalAlmostComplete_iff`,
  `iso_isAlmostComplete_iff`, `iso_isMaximalAlmostComplete_iff`,
  `isSameVertexReseminant_iff_subsingleton_maximalAlmostComplete`,
  `isSameVertexReseminant_iff_exists_adj_degree_two`.
- **Existence and uniqueness of `\tilde{R}_n`**: `exists_isSameVertexReseminant_fin`,
  `nonempty_iso_of_isSameVertexReseminant`, `nonempty_iso_tildeRGraph_of_isSameVertexReseminant`.
- **Explicit structure & suspension isomorphism of `\tilde{R}_n`**: `tildeRGraph_adj_iff`,
  `tildeRGraphIsoSuspensionGraph`, `det_adjMatrix_tildeRGraph`.
- **Figure 2 witness**: `figureTwoGraph`, `figureTwoGraph_def`, `isReseminant_figureTwoGraph`,
  `not_isSameVertexReseminant_figureTwoGraph`.

## Source correspondence

- Section 4 (Definition of maximal $K^-_n$ induced subgraph): `IsAlmostComplete`,
  `IsMaximalAlmostComplete`.
- Section 4 ( and Figure 2):
  `isSameVertexReseminant_iff_subsingleton_maximalAlmostComplete`, `figureTwoGraph`,
  `isReseminant_figureTwoGraph`, `not_isSameVertexReseminant_figureTwoGraph`.
- Section 4: `isSameVertexReseminant_iff_exists_adj_degree_two`.
- Section 4 (Uniqueness of `\tilde{R}_n` of order `n ≥ 5`): `exists_isSameVertexReseminant_fin`,
  `nonempty_iso_of_isSameVertexReseminant`, `nonempty_iso_tildeRGraph_of_isSameVertexReseminant`.
- Section 4 ( and determinant step in
  ): `tildeRGraph_adj_iff`,
  `tildeRGraphIsoSuspensionGraph`, `det_adjMatrix_tildeRGraph`.

## Formalization Notes

None.
-/

public section

open SimpleGraph Matrix
open scoped Matrix

namespace Papers.arxiv_2011_08938

/-! ### 1. Maximal `K^-_n` Induced Subgraphs and Characterizations of `\tilde{\mathcal{R}}` -/

section MaximalAlmostComplete

/-- A finite vertex set `S` induces an almost-complete subgraph `K^-_{|S|}` of `G` if `S` contains
a unique pair of distinct non-adjacent vertices `u ≠ v`, and every other pair of distinct vertices
in `S` is adjacent in `G`. -/
@[expose] def IsAlmostComplete {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x, y) ≠ s(u, v) → G.Adj x y

/-- Definitional expansion of `IsAlmostComplete`. -/
theorem isAlmostComplete_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsAlmostComplete G S =
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x, y) ≠ s(u, v) → G.Adj x y) :=
  rfl

/-- Equivalence unfolding `IsAlmostComplete`. -/
@[grind =]
theorem isAlmostComplete_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    IsAlmostComplete G S ↔
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G.Adj u v ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x, y) ≠ s(u, v) → G.Adj x y :=
  Iff.rfl

/-- A finite vertex set `S` induces a *maximal `K^-_{|S|}` induced subgraph* of `G` if `S` induces
`K^-_{|S|}` and no proper superset `insert v S` (`v ∉ S`) induces `K^-_{|S|+1}`. -/
@[expose] def IsMaximalAlmostComplete {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) : Prop :=
  IsAlmostComplete G S ∧ ∀ v ∉ S, ¬ IsAlmostComplete G (insert v S)

/-- Definitional expansion of `IsMaximalAlmostComplete`. -/
theorem isMaximalAlmostComplete_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    IsMaximalAlmostComplete G S =
      (IsAlmostComplete G S ∧ ∀ v ∉ S, ¬ IsAlmostComplete G (insert v S)) :=
  rfl

/-- Equivalence unfolding `IsMaximalAlmostComplete`. -/
@[grind =]
theorem isMaximalAlmostComplete_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} :
    IsMaximalAlmostComplete G S ↔
      IsAlmostComplete G S ∧ ∀ v ∉ S, ¬ IsAlmostComplete G (insert v S) :=
  Iff.rfl

/-- Transport of `IsAlmostComplete` along a graph isomorphism `e : G ≃g H`. -/
theorem iso_isAlmostComplete_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V) :
    IsAlmostComplete G S ↔ IsAlmostComplete H (S.map e.toEquiv.toEmbedding) := by
  constructor
  · rintro ⟨u, hu, v, hv, huv, hnot, hall⟩
    refine ⟨e u, Finset.mem_map_of_mem _ hu, e v, Finset.mem_map_of_mem _ hv,
      e.injective.ne huv, fun h ↦ hnot (e.map_adj_iff.mp h), ?_⟩
    intro x hx y hy hxy hne
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    have hxy' : x' ≠ y' := fun h ↦ hxy (congrArg e h)
    have hne' : s(x', y') ≠ s(u, v) := by
      intro hs
      apply hne
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    exact e.map_adj_iff.mpr (hall x' hx' y' hy' hxy' hne')
  · rintro ⟨u', hu', v', hv', huv', hnot', hall'⟩
    rcases Finset.mem_map.mp hu' with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hv' with ⟨v, hv, rfl⟩
    refine ⟨u, hu, v, hv, fun h ↦ huv' (congrArg e h), fun h ↦ hnot' (e.map_adj_iff.mpr h), ?_⟩
    intro x hx y hy hxy hne
    have hxy' : e x ≠ e y := e.injective.ne hxy
    have hne' : s(e x, e y) ≠ s(e u, e v) := by
      intro hs
      apply hne
      rcases Sym2.eq_iff.mp hs with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · rw [e.injective hx1, e.injective hy1]
      · rw [e.injective hx1, e.injective hy1, Sym2.eq_swap]
    exact e.map_adj_iff.mp
      (hall' (e x) (Finset.mem_map_of_mem _ hx) (e y) (Finset.mem_map_of_mem _ hy) hxy' hne')

/-- Transport of `IsMaximalAlmostComplete` along a graph isomorphism `e : G ≃g H`. -/
theorem iso_isMaximalAlmostComplete_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    IsMaximalAlmostComplete G S ↔ IsMaximalAlmostComplete H (S.map e.toEquiv.toEmbedding) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(iso_isAlmostComplete_iff e S).mp h1, ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(iso_isAlmostComplete_iff e S).mpr h1, ?_⟩⟩
  · intro w hw hins
    have hmem : e.symm w ∉ S := fun h ↦ hw (by
      simpa using Finset.mem_map_of_mem e.toEquiv.toEmbedding h)
    have hmap : insert w (S.map e.toEquiv.toEmbedding) =
        (insert (e.symm w) S).map e.toEquiv.toEmbedding := by
      rw [Finset.map_insert]
      simp
    rw [hmap] at hins
    exact h2 (e.symm w) hmem ((iso_isAlmostComplete_iff e _).mpr hins)
  · intro v hv hins
    have hmem : e v ∉ S.map e.toEquiv.toEmbedding := fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨x, hx, hxv⟩
      exact hv (e.injective hxv ▸ hx)
    have hins' := (iso_isAlmostComplete_iff e (insert v S)).mp hins
    rw [Finset.map_insert] at hins'
    exact h2 (e v) hmem hins'

private def c5BlowupFiberFinset (b : Fin 5 → ℕ) (i : Fin 5) :
    Finset (Σ k : Fin 5, Fin (b k)) :=
  Finset.univ.map
    ⟨fun j : Fin (b i) ↦ ⟨i, j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

private lemma mem_c5BlowupFiberFinset_iff (b : Fin 5 → ℕ) (i : Fin 5)
    (x : Σ k : Fin 5, Fin (b k)) :
    x ∈ c5BlowupFiberFinset b i ↔ x.1 = i := by
  simp only [c5BlowupFiberFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro hx
    rcases x with ⟨k, j⟩
    dsimp only at hx
    subst hx
    exact ⟨j, rfl⟩

private lemma card_c5BlowupFiberFinset (b : Fin 5 → ℕ) (i : Fin 5) :
    (c5BlowupFiberFinset b i).card = b i := by
  simp [c5BlowupFiberFinset]

private lemma cycleGraph_five_sub_one_ne_add_one (i : Fin 5) : i - 1 ≠ i + 1 := by
  fin_cases i <;> decide

private lemma cycleGraph_five_sub_one_ne (i : Fin 5) : i - 1 ≠ i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_add_one_ne (i : Fin 5) : i + 1 ≠ i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_add_two_ne (i : Fin 5) : i + 2 ≠ i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_add_three_ne (i : Fin 5) : i + 3 ≠ i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_add_two_ne_add_three (i : Fin 5) : i + 2 ≠ i + 3 := by
  fin_cases i <;> decide

private lemma cycleGraph_five_adj_sub_one (i : Fin 5) : (cycleGraph 5).Adj (i - 1) i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_adj_add_one (i : Fin 5) : (cycleGraph 5).Adj (i + 1) i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_adj_add_two_add_three (i : Fin 5) :
    (cycleGraph 5).Adj (i + 2) (i + 3) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_not_adj_sub_one_add_one (i : Fin 5) :
    ¬ (cycleGraph 5).Adj (i - 1) (i + 1) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_not_adj_add_one_sub_one (i : Fin 5) :
    ¬ (cycleGraph 5).Adj (i + 1) (i - 1) := by
  fin_cases i <;> decide

private lemma cycleGraph_five_not_adj_add_two (i : Fin 5) :
    ¬ (cycleGraph 5).Adj (i + 2) i := by
  fin_cases i <;> decide

private lemma cycleGraph_five_not_adj_add_three (i : Fin 5) :
    ¬ (cycleGraph 5).Adj (i + 3) i := by
  fin_cases i <;> decide

private lemma fin5_ne_cases (i w : Fin 5) (h : w ≠ i) :
    w = i + 1 ∨ w = i + 2 ∨ w = i + 3 ∨ w = i - 1 := by
  fin_cases i <;> fin_cases w <;> simp at h <;> decide

private lemma cycleGraph_five_nonadj_pair (u v : Fin 5) (hne : u ≠ v)
    (hadj : ¬ (cycleGraph 5).Adj u v) :
    (∃ i : Fin 5, u = i - 1 ∧ v = i + 1) ∨ (∃ i : Fin 5, u = i + 1 ∧ v = i - 1) := by
  revert hadj hne
  fin_cases u <;> fin_cases v <;> decide

private lemma cycleGraph_five_eq_or_adj_common (i w : Fin 5)
    (hL : w = i - 1 ∨ (cycleGraph 5).Adj w (i - 1))
    (hR : w = i + 1 ∨ (cycleGraph 5).Adj w (i + 1)) : w = i := by
  revert hL hR
  fin_cases i <;> fin_cases w <;> decide

private lemma cycleGraph_five_nbrs_card_four (i j : Fin 5) (hne : i ≠ j) :
    4 ≤ ({i - 1, i, i + 1, j - 1, j, j + 1} : Finset (Fin 5)).card := by
  revert hne
  fin_cases i <;> fin_cases j <;> decide

private lemma c5Blowup_singleFiber_isMaximalAlmostComplete (b : Fin 5 → ℕ)
    (hb : ∀ k, 1 ≤ b k) (i : Fin 5)
    (uL : Fin (b (i - 1))) (uR : Fin (b (i + 1))) :
    IsMaximalAlmostComplete (c5Blowup b)
      (insert ⟨i - 1, uL⟩ (insert ⟨i + 1, uR⟩ (c5BlowupFiberFinset b i))) := by
  let S := insert ⟨i - 1, uL⟩ (insert ⟨i + 1, uR⟩ (c5BlowupFiberFinset b i))
  have hne_LR : (⟨i - 1, uL⟩ : Σ k, Fin (b k)) ≠ ⟨i + 1, uR⟩ := fun h ↦
    cycleGraph_five_sub_one_ne_add_one i (congrArg Sigma.fst h)
  have hnot_LR : ¬ (c5Blowup b).Adj ⟨i - 1, uL⟩ ⟨i + 1, uR⟩ := by
    simp [cycleGraph_five_sub_one_ne_add_one i, cycleGraph_five_not_adj_sub_one_add_one i]
  have halmost : IsAlmostComplete (c5Blowup b) S := by
    refine ⟨⟨i - 1, uL⟩, Finset.mem_insert_self _ _,
      ⟨i + 1, uR⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      hne_LR, hnot_LR, ?_⟩
    intro x hx y hy hxy hne_pair
    simp only [S, Finset.mem_insert, mem_c5BlowupFiberFinset_iff] at hx hy
    refine ⟨hxy, ?_⟩
    rcases hx with rfl | rfl | hx_i <;> rcases hy with rfl | rfl | hy_i
    · exact absurd rfl hxy
    · exact absurd rfl hne_pair
    · exact Or.inr (hy_i ▸ cycleGraph_five_adj_sub_one i)
    · exact absurd Sym2.eq_swap hne_pair
    · exact absurd rfl hxy
    · exact Or.inr (hy_i ▸ cycleGraph_five_adj_add_one i)
    · exact Or.inr (hx_i ▸ (cycleGraph_five_adj_sub_one i).symm)
    · exact Or.inr (hx_i ▸ (cycleGraph_five_adj_add_one i).symm)
    · exact Or.inl (hx_i.trans hy_i.symm)
  refine ⟨halmost, ?_⟩
  intro w hw hins
  have hw_ne_i : w.1 ≠ i := fun hwi ↦ hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    ((mem_c5BlowupFiberFinset_iff b i w).mpr hwi)))
  have hw_ne_L : w ≠ ⟨i - 1, uL⟩ := fun h ↦ by subst h; exact hw (Finset.mem_insert_self _ _)
  have hw_ne_R : w ≠ ⟨i + 1, uR⟩ := fun h ↦ by
    subst h; exact hw (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨u, hu, v, hv, huv, hnot_uv, hall_uv⟩ := hins
  let z₀ : Σ k, Fin (b k) := ⟨i, ⟨0, hb i⟩⟩
  have hz₀_mem : z₀ ∈ insert w S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem ((mem_c5BlowupFiberFinset_iff b i z₀).mpr rfl)))
  have hL_mem : (⟨i - 1, uL⟩ : Σ k, Fin (b k)) ∈ insert w S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hR_mem : (⟨i + 1, uR⟩ : Σ k, Fin (b k)) ∈ insert w S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hw_mem : w ∈ insert w S := Finset.mem_insert_self _ _
  have hL_ne_z₀ : (⟨i - 1, uL⟩ : Σ k, Fin (b k)) ≠ z₀ := fun h ↦
    cycleGraph_five_sub_one_ne i (congrArg Sigma.fst h)
  have hR_ne_z₀ : (⟨i + 1, uR⟩ : Σ k, Fin (b k)) ≠ z₀ := fun h ↦
    cycleGraph_five_add_one_ne i (congrArg Sigma.fst h)
  have hw_ne_z₀ : w ≠ z₀ := fun h ↦ hw_ne_i (congrArg Sigma.fst h)
  have huniq : ∀ a ∈ insert w S, ∀ c ∈ insert w S, a ≠ c → ¬ (c5Blowup b).Adj a c →
      s(a, c) = s(u, v) := by
    intro a ha c hc hac hnot_ac
    by_contra hne_s
    exact hnot_ac (hall_uv a ha c hc hac hne_s)
  have hsLR : s(⟨i - 1, uL⟩, ⟨i + 1, uR⟩) = s(u, v) :=
    huniq _ hL_mem _ hR_mem hne_LR hnot_LR
  rcases fin5_ne_cases i w.1 hw_ne_i with hw1 | hw1 | hw1 | hw1
  · have hnot_wL : ¬ (c5Blowup b).Adj w ⟨i - 1, uL⟩ := by
      simp [c5Blowup_adj, hw1, (cycleGraph_five_sub_one_ne_add_one i).symm,
        cycleGraph_five_not_adj_add_one_sub_one i]
    have hswL := huniq w hw_mem _ hL_mem hw_ne_L hnot_wL
    rw [← hsLR, Sym2.eq_iff] at hswL
    rcases hswL with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hw_ne_L h1'
    · exact hw_ne_R h1'
  · have hnot_wz : ¬ (c5Blowup b).Adj w z₀ := by
      simp [c5Blowup_adj, z₀, hw1, cycleGraph_five_add_two_ne i,
        cycleGraph_five_not_adj_add_two i]
    have hswz := huniq w hw_mem z₀ hz₀_mem hw_ne_z₀ hnot_wz
    rw [← hsLR, Sym2.eq_iff] at hswz
    rcases hswz with ⟨_, h2'⟩ | ⟨_, h2'⟩
    · exact hR_ne_z₀ h2'.symm
    · exact hL_ne_z₀ h2'.symm
  · have hnot_wz : ¬ (c5Blowup b).Adj w z₀ := by
      simp [c5Blowup_adj, z₀, hw1, cycleGraph_five_add_three_ne i,
        cycleGraph_five_not_adj_add_three i]
    have hswz := huniq w hw_mem z₀ hz₀_mem hw_ne_z₀ hnot_wz
    rw [← hsLR, Sym2.eq_iff] at hswz
    rcases hswz with ⟨_, h2'⟩ | ⟨_, h2'⟩
    · exact hR_ne_z₀ h2'.symm
    · exact hL_ne_z₀ h2'.symm
  · have hnot_wR : ¬ (c5Blowup b).Adj w ⟨i + 1, uR⟩ := by
      simp [c5Blowup_adj, hw1, cycleGraph_five_sub_one_ne_add_one i,
        cycleGraph_five_not_adj_sub_one_add_one i]
    have hswR := huniq w hw_mem _ hR_mem hw_ne_R hnot_wR
    rw [← hsLR, Sym2.eq_iff] at hswR
    rcases hswR with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hw_ne_L h1'
    · exact hw_ne_R h1'

private lemma c5Blowup_maximalAlmostComplete_structure (b : Fin 5 → ℕ)
    (_hb : ∀ k, 1 ≤ b k) (S : Finset (Σ k : Fin 5, Fin (b k)))
    (hcard : 4 ≤ S.card) (hmax : IsMaximalAlmostComplete (c5Blowup b) S) :
    ∃ (i : Fin 5) (uL : Fin (b (i - 1))) (uR : Fin (b (i + 1))),
      2 ≤ b i ∧ S = insert ⟨i - 1, uL⟩ (insert ⟨i + 1, uR⟩ (c5BlowupFiberFinset b i)) := by
  obtain ⟨⟨u, hu, v, hv, huv, hnot_uv, hall_uv⟩, hno_ins⟩ := hmax
  have hnot_fib : u.1 ≠ v.1 := fun h1 ↦ hnot_uv ⟨huv, Or.inl h1⟩
  have hnot_adj_fib : ¬ (cycleGraph 5).Adj u.1 v.1 := fun h1 ↦ hnot_uv ⟨huv, Or.inr h1⟩
  have hcommon_w (w : Σ k, Fin (b k)) (hw : w ∈ S) (hwu : w ≠ u) (hwv : w ≠ v)
      {i : Fin 5} (hL : w.1 = i - 1 ∨ (cycleGraph 5).Adj w.1 (i - 1))
      (hR : w.1 = i + 1 ∨ (cycleGraph 5).Adj w.1 (i + 1)) : w.1 = i :=
    cycleGraph_five_eq_or_adj_common i w.1 hL hR
  have hcommon : ∃ i : Fin 5, u.1 ≠ i ∧ v.1 ≠ i ∧
      ((u.1 = i - 1 ∧ v.1 = i + 1) ∨ (u.1 = i + 1 ∧ v.1 = i - 1)) ∧
      ∀ w ∈ S, w ≠ u → w ≠ v → w.1 = i := by
    have hall_adj (w : Σ k, Fin (b k)) (hw : w ∈ S) (hwu : w ≠ u) (hwv : w ≠ v) :
        (w.1 = u.1 ∨ (cycleGraph 5).Adj w.1 u.1) ∧
          (w.1 = v.1 ∨ (cycleGraph 5).Adj w.1 v.1) := by
      have hne_su : s(w, u) ≠ s(u, v) := by
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨h1, _⟩
        · exact hwu rfl
        · exact hwv h1
      have hne_sv : s(w, v) ≠ s(u, v) := by
        intro hs; rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwu h1
        · exact hwv h1
      exact ⟨(hall_uv w hw u hu hwu hne_su).2, (hall_uv w hw v hv hwv hne_sv).2⟩
    rcases cycleGraph_five_nonadj_pair u.1 v.1 hnot_fib hnot_adj_fib with
        ⟨i, hu1, hv1⟩ | ⟨i, hu1, hv1⟩
    · refine ⟨i, hu1 ▸ cycleGraph_five_sub_one_ne i, hv1 ▸ cycleGraph_five_add_one_ne i,
        Or.inl ⟨hu1, hv1⟩, fun w hw hwu hwv ↦ ?_⟩
      obtain ⟨hLu, hRv⟩ := hall_adj w hw hwu hwv
      exact hcommon_w w hw hwu hwv (hu1 ▸ hLu) (hv1 ▸ hRv)
    · refine ⟨i, hu1 ▸ cycleGraph_five_add_one_ne i, hv1 ▸ cycleGraph_five_sub_one_ne i,
        Or.inr ⟨hu1, hv1⟩, fun w hw hwu hwv ↦ ?_⟩
      obtain ⟨hRu, hLv⟩ := hall_adj w hw hwu hwv
      exact hcommon_w w hw hwu hwv (hv1 ▸ hLv) (hu1 ▸ hRu)
  obtain ⟨i, hui_ne, hvi_ne, hLR_or, hw_fib⟩ := hcommon
  have hsub_fib : (S.erase u).erase v ⊆ c5BlowupFiberFinset b i := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    exact (mem_c5BlowupFiberFinset_iff b i w).mpr (hw_fib w hw.2.2 hw.2.1 hw.1)
  have hcard_er : 2 ≤ ((S.erase u).erase v).card := by
    have h1 : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
    have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have h2 : ((S.erase u).erase v).card = (S.erase u).card - 1 := Finset.card_erase_of_mem hv_er
    omega
  have hbi : 2 ≤ b i := by
    rw [← card_c5BlowupFiberFinset b i]
    exact hcard_er.trans (Finset.card_le_card hsub_fib)
  have hfib_sub_S : c5BlowupFiberFinset b i ⊆ S := by
    intro z hz
    by_contra hzS
    have hzi : z.1 = i := (mem_c5BlowupFiberFinset_iff b i z).mp hz
    have hzu : z ≠ u := fun h ↦ hui_ne (by rw [← h]; exact hzi)
    have hzv : z ≠ v := fun h ↦ hvi_ne (by rw [← h]; exact hzi)
    apply hno_ins z hzS
    refine ⟨u, Finset.mem_insert_of_mem hu, v, Finset.mem_insert_of_mem hv, huv, hnot_uv, ?_⟩
    intro x hx y hy hxy hne_s
    rw [Finset.mem_insert] at hx hy
    have hadj_z (w : Σ k, Fin (b k)) (hw : w ∈ S) : (c5Blowup b).Adj z w := by
      by_cases hwu : w = u
      · subst hwu
        refine ⟨hzu, Or.inr ?_⟩
        rw [hzi]
        rcases hLR_or with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> rw [hu1]
        · exact (cycleGraph_five_adj_sub_one i).symm
        · exact (cycleGraph_five_adj_add_one i).symm
      · by_cases hwv : w = v
        · subst hwv
          refine ⟨hzv, Or.inr ?_⟩
          rw [hzi]
          rcases hLR_or with ⟨_, hv1⟩ | ⟨_, hv1⟩ <;> rw [hv1]
          · exact (cycleGraph_five_adj_add_one i).symm
          · exact (cycleGraph_five_adj_sub_one i).symm
        · exact ⟨fun h ↦ hzS (h ▸ hw), Or.inl (hzi.trans (hw_fib w hw hwu hwv).symm)⟩
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hadj_z y hy
    · exact (hadj_z x hx).symm
    · exact hall_uv x hx y hy hxy hne_s
  have hS_eq : S = insert u (insert v (c5BlowupFiberFinset b i)) := by
    ext x
    simp only [Finset.mem_insert]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · exact Or.inr (Or.inr ((mem_c5BlowupFiberFinset_iff b i x).mpr (hw_fib x hx hxu hxv)))
    · rintro (rfl | rfl | hx)
      · exact hu
      · exact hv
      · exact hfib_sub_S hx
  rcases hLR_or with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
  · rcases u with ⟨u1, u2⟩; dsimp only at hu1; subst hu1
    rcases v with ⟨v1, v2⟩; dsimp only at hv1; subst hv1
    exact ⟨i, u2, v2, hbi, hS_eq⟩
  · rcases u with ⟨u1, u2⟩; dsimp only at hu1; subst hu1
    rcases v with ⟨v1, v2⟩; dsimp only at hv1; subst hv1
    refine ⟨i, v2, u2, hbi, ?_⟩
    rw [hS_eq, Finset.insert_comm]

/-- A reseminant graph `G` belongs to `\tilde{\mathcal{R}}` if and only if `G` has at most one
maximal `K^-_{i ≥ 4}` induced subgraph. -/
theorem isSameVertexReseminant_iff_subsingleton_maximalAlmostComplete {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : IsReseminant G) :
    IsSameVertexReseminant G ↔
      Set.Subsingleton {S : Finset V | 4 ≤ S.card ∧ IsMaximalAlmostComplete G S} := by
  classical
  obtain ⟨b, hb, ⟨e⟩⟩ := exists_c5Blowup_iso_of_isReseminant hG
  have hsub_iso :
      Set.Subsingleton {S : Finset V | 4 ≤ S.card ∧ IsMaximalAlmostComplete G S} ↔
        Set.Subsingleton
          {T : Finset (Σ k : Fin 5, Fin (b k)) |
            4 ≤ T.card ∧ IsMaximalAlmostComplete (c5Blowup b) T} := by
    constructor
    · intro hsub T₁ hT₁ T₂ hT₂
      let S₁ := T₁.map e.symm.toEquiv.toEmbedding
      let S₂ := T₂.map e.symm.toEquiv.toEmbedding
      have hS₁ : S₁ ∈ {S : Finset V | 4 ≤ S.card ∧ IsMaximalAlmostComplete G S} :=
        ⟨by simpa [S₁] using hT₁.1, (iso_isMaximalAlmostComplete_iff e.symm T₁).mp hT₁.2⟩
      have hS₂ : S₂ ∈ {S : Finset V | 4 ≤ S.card ∧ IsMaximalAlmostComplete G S} :=
        ⟨by simpa [S₂] using hT₂.1, (iso_isMaximalAlmostComplete_iff e.symm T₂).mp hT₂.2⟩
      have hEq := hsub hS₁ hS₂
      ext x
      have h1 : x ∈ T₁ ↔ e.symm x ∈ S₁ :=
        ⟨fun hx ↦ Finset.mem_map_of_mem _ hx,
          fun hx ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx; exact e.symm.injective hyx ▸ hy⟩
      have h2 : x ∈ T₂ ↔ e.symm x ∈ S₂ :=
        ⟨fun hx ↦ Finset.mem_map_of_mem _ hx,
          fun hx ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx; exact e.symm.injective hyx ▸ hy⟩
      rw [h1, h2, hEq]
    · intro hsub S₁ hS₁ S₂ hS₂
      let T₁ := S₁.map e.toEquiv.toEmbedding
      let T₂ := S₂.map e.toEquiv.toEmbedding
      have hT₁ : T₁ ∈ {T : Finset (Σ k : Fin 5, Fin (b k)) |
          4 ≤ T.card ∧ IsMaximalAlmostComplete (c5Blowup b) T} :=
        ⟨by simpa [T₁] using hS₁.1, (iso_isMaximalAlmostComplete_iff e S₁).mp hS₁.2⟩
      have hT₂ : T₂ ∈ {T : Finset (Σ k : Fin 5, Fin (b k)) |
          4 ≤ T.card ∧ IsMaximalAlmostComplete (c5Blowup b) T} :=
        ⟨by simpa [T₂] using hS₂.1, (iso_isMaximalAlmostComplete_iff e S₂).mp hS₂.2⟩
      have hEq := hsub hT₁ hT₂
      ext x
      have h1 : x ∈ S₁ ↔ e x ∈ T₁ :=
        ⟨fun hx ↦ Finset.mem_map_of_mem _ hx,
          fun hx ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx; exact e.injective hyx ▸ hy⟩
      have h2 : x ∈ S₂ ↔ e x ∈ T₂ :=
        ⟨fun hx ↦ Finset.mem_map_of_mem _ hx,
          fun hx ↦ by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx; exact e.injective hyx ▸ hy⟩
      rw [h1, h2, hEq]
  rw [iso_isSameVertexReseminant_iff e, hsub_iso]
  constructor
  · intro hsame
    obtain ⟨n, i₀, ⟨e₀⟩⟩ := isSameVertexReseminant_iff_exists_c5Blowup.mp hsame
    have hb_at_most_one : ∀ i₁ i₂ : Fin 5, 2 ≤ b i₁ → 2 ≤ b i₂ → i₁ = i₂ := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i₁, i₂, hb₁, hb₂, hne12⟩ := hnot
      let b₀ : Fin 5 → ℕ := Function.update (fun _ ↦ 1) i₀ (n + 1)
      have hdeg2_b₀ : 2 ≤ (Finset.univ.filter fun x : Σ k : Fin 5, Fin (b₀ k) ↦
          (c5Blowup b₀).degree x = 2).card := by
        let x₁ : Σ k : Fin 5, Fin (b₀ k) :=
          ⟨i₀ + 2, ⟨0, by simp [b₀, cycleGraph_five_add_two_ne i₀]⟩⟩
        let x₂ : Σ k : Fin 5, Fin (b₀ k) :=
          ⟨i₀ + 3, ⟨0, by simp [b₀, cycleGraph_five_add_three_ne i₀]⟩⟩
        have hx₁_deg : (c5Blowup b₀).degree x₁ = 2 := by
          rw [degree_c5Blowup]
          have h1 : i₀ + 2 ≠ i₀ := cycleGraph_five_add_two_ne i₀
          have h2 : i₀ + 2 - 1 ≠ i₀ := by
            rw [show i₀ + 2 - 1 = i₀ + 1 by fin_cases i₀ <;> rfl]
            exact cycleGraph_five_add_one_ne i₀
          have h3 : i₀ + 2 + 1 ≠ i₀ := by
            rw [show i₀ + 2 + 1 = i₀ + 3 by fin_cases i₀ <;> rfl]
            exact cycleGraph_five_add_three_ne i₀
          simp [b₀, x₁, h1, h2, h3]
        have hx₂_deg : (c5Blowup b₀).degree x₂ = 2 := by
          rw [degree_c5Blowup]
          have h1 : i₀ + 3 ≠ i₀ := cycleGraph_five_add_three_ne i₀
          have h2 : i₀ + 3 - 1 ≠ i₀ := by
            rw [show i₀ + 3 - 1 = i₀ + 2 by fin_cases i₀ <;> rfl]
            exact cycleGraph_five_add_two_ne i₀
          have h3 : i₀ + 3 + 1 ≠ i₀ := by
            rw [show i₀ + 3 + 1 = i₀ - 1 by fin_cases i₀ <;> rfl]
            exact cycleGraph_five_sub_one_ne i₀
          simp [b₀, x₂, h1, h2, h3]
        have hne_x : x₁ ≠ x₂ := fun h ↦
          cycleGraph_five_add_two_ne_add_three i₀ (congrArg Sigma.fst h)
        have hsub : ({x₁, x₂} : Finset (Σ k : Fin 5, Fin (b₀ k))) ⊆
            Finset.univ.filter fun x ↦ (c5Blowup b₀).degree x = 2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl <;> assumption
        simpa [Finset.card_pair hne_x] using Finset.card_le_card hsub
      have hdeg2_eq :
          (Finset.univ.filter fun x : Σ k : Fin 5, Fin (b k) ↦
            (c5Blowup b).degree x = 2).card =
          (Finset.univ.filter fun x : Σ k : Fin 5, Fin (b₀ k) ↦
            (c5Blowup b₀).degree x = 2).card := by
        refine Finset.card_bij (fun x _ ↦ e₀ x) ?_ (fun _ _ _ _ h ↦ e₀.injective h) ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [e₀.degree_eq x]
          exact hx
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨e₀.symm y, ?_, e₀.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [e₀.symm.degree_eq y]
          exact hy
      have h1lt : 1 < (Finset.univ.filter fun x : Σ k : Fin 5, Fin (b k) ↦
          (c5Blowup b).degree x = 2).card := by
        omega
      obtain ⟨x₁, hx₁, x₂, hx₂, hne_x⟩ := Finset.one_lt_card.mp h1lt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      rw [degree_c5Blowup] at hx₁ hx₂
      have hfib_x₁ : b x₁.1 = 1 ∧ b (x₁.1 - 1) = 1 ∧ b (x₁.1 + 1) = 1 := by
        have := hb x₁.1; have := hb (x₁.1 - 1); have := hb (x₁.1 + 1); omega
      have hfib_x₂ : b x₂.1 = 1 ∧ b (x₂.1 - 1) = 1 ∧ b (x₂.1 + 1) = 1 := by
        have := hb x₂.1; have := hb (x₂.1 - 1); have := hb (x₂.1 + 1); omega
      have hne_fib_x : x₁.1 ≠ x₂.1 := by
        intro hfib_eq
        apply hne_x
        rcases x₁ with ⟨k₁, j₁⟩
        rcases x₂ with ⟨k₂, j₂⟩
        dsimp only at hfib_eq hfib_x₁
        subst hfib_eq
        have hj1 : j₁.1 = 0 := by have := j₁.isLt; omega
        have hj2 : j₂.1 = 0 := by have := j₂.isLt; omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (hj1.trans hj2.symm)))
      have hfour : 4 ≤ ({x₁.1 - 1, x₁.1, x₁.1 + 1, x₂.1 - 1, x₂.1, x₂.1 + 1} :
          Finset (Fin 5)).card :=
        cycleGraph_five_nbrs_card_four x₁.1 x₂.1 hne_fib_x
      let N6 : Finset (Fin 5) := {x₁.1 - 1, x₁.1, x₁.1 + 1, x₂.1 - 1, x₂.1, x₂.1 + 1}
      have hall_one : ∀ k ∈ N6, b k = 1 := by
        intro k hk
        simp only [N6, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      have hi₁_nmem : i₁ ∉ N6 := fun h ↦ by have := hall_one i₁ h; omega
      have hi₂_nmem : i₂ ∉ N6 := fun h ↦ by have := hall_one i₂ h; omega
      have hdisj : Disjoint ({i₁, i₂} : Finset (Fin 5)) N6 := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hi₁_nmem hz2
        · exact hi₂_nmem hz2
      have hfive : ({i₁, i₂} ∪ N6 : Finset (Fin 5)).card ≤ 5 :=
        (Finset.card_le_univ _).trans (by simp)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne12] at hfive
      change 4 ≤ N6.card at hfour
      omega
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨i₁, uL₁, uR₁, hbi₁, hT₁_eq⟩ :=
      c5Blowup_maximalAlmostComplete_structure b hb T₁ hT₁.1 hT₁.2
    obtain ⟨i₂, uL₂, uR₂, hbi₂, hT₂_eq⟩ :=
      c5Blowup_maximalAlmostComplete_structure b hb T₂ hT₂.1 hT₂.2
    have hi_eq : i₁ = i₂ := hb_at_most_one i₁ i₂ hbi₁ hbi₂
    subst hi_eq
    have hbL : b (i₁ - 1) = 1 := by
      by_contra hne
      have hge : 2 ≤ b (i₁ - 1) := by have := hb (i₁ - 1); omega
      exact cycleGraph_five_sub_one_ne i₁ (hb_at_most_one (i₁ - 1) i₁ hge hbi₁)
    have hbR : b (i₁ + 1) = 1 := by
      by_contra hne
      have hge : 2 ≤ b (i₁ + 1) := by have := hb (i₁ + 1); omega
      exact cycleGraph_five_add_one_ne i₁ (hb_at_most_one (i₁ + 1) i₁ hge hbi₁)
    have huL_eq : uL₁ = uL₂ := Fin.ext (by have := uL₁.isLt; have := uL₂.isLt; omega)
    have huR_eq : uR₁ = uR₂ := Fin.ext (by have := uR₁.isLt; have := uR₂.isLt; omega)
    rw [hT₁_eq, hT₂_eq, huL_eq, huR_eq]
  · intro hsub
    by_cases hall1 : ∀ i : Fin 5, b i = 1
    · have hb_eq : ∀ i : Fin 5, b i = Function.update (fun _ ↦ 1) 0 (0 + 1) i := by
        intro i; by_cases hi : i = 0 <;> simp [hi, hall1 0, hall1 i]
      exact isSameVertexReseminant_iff_exists_c5Blowup.mpr ⟨0, 0, ⟨c5BlowupCongr hb_eq⟩⟩
    · push Not at hall1
      obtain ⟨i₀, hbi₀_ne⟩ := hall1
      have hbi₀ : 2 ≤ b i₀ := by have := hb i₀; omega
      have hother : ∀ i : Fin 5, i ≠ i₀ → b i = 1 := by
        intro i hi
        by_contra hne
        have hbi : 2 ≤ b i := by have := hb i; omega
        let T₁ := insert ⟨i₀ - 1, ⟨0, hb (i₀ - 1)⟩⟩
          (insert ⟨i₀ + 1, ⟨0, hb (i₀ + 1)⟩⟩ (c5BlowupFiberFinset b i₀))
        let T₂ := insert ⟨i - 1, ⟨0, hb (i - 1)⟩⟩
          (insert ⟨i + 1, ⟨0, hb (i + 1)⟩⟩ (c5BlowupFiberFinset b i))
        have hcard_single (j : Fin 5) (hbj : 2 ≤ b j) :
            4 ≤ (insert ⟨j - 1, ⟨0, hb (j - 1)⟩⟩
              (insert ⟨j + 1, ⟨0, hb (j + 1)⟩⟩ (c5BlowupFiberFinset b j))).card := by
          have hL_nmem : (⟨j - 1, ⟨0, hb (j - 1)⟩⟩ : Σ k, Fin (b k)) ∉
              insert ⟨j + 1, ⟨0, hb (j + 1)⟩⟩ (c5BlowupFiberFinset b j) := by
            simp only [Finset.mem_insert, mem_c5BlowupFiberFinset_iff]
            rintro (h | h)
            · exact cycleGraph_five_sub_one_ne_add_one j (congrArg Sigma.fst h)
            · exact cycleGraph_five_sub_one_ne j h
          have hR_nmem : (⟨j + 1, ⟨0, hb (j + 1)⟩⟩ : Σ k, Fin (b k)) ∉
              c5BlowupFiberFinset b j := by
            rw [mem_c5BlowupFiberFinset_iff]
            exact cycleGraph_five_add_one_ne j
          rw [Finset.card_insert_of_notMem hL_nmem, Finset.card_insert_of_notMem hR_nmem,
            card_c5BlowupFiberFinset]
          omega
        have hEq := hsub
          ⟨hcard_single i₀ hbi₀, c5Blowup_singleFiber_isMaximalAlmostComplete b hb i₀ _ _⟩
          ⟨hcard_single i hbi, c5Blowup_singleFiber_isMaximalAlmostComplete b hb i _ _⟩
        have h0_T₁ : (⟨i₀, ⟨0, by omega⟩⟩ : Σ k, Fin (b k)) ∈ T₁ :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((mem_c5BlowupFiberFinset_iff b i₀ _).mpr rfl))
        have h1_T₁ : (⟨i₀, ⟨1, by omega⟩⟩ : Σ k, Fin (b k)) ∈ T₁ :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((mem_c5BlowupFiberFinset_iff b i₀ _).mpr rfl))
        dsimp only [T₁] at h0_T₁ h1_T₁
        rw [hEq] at h0_T₁ h1_T₁
        change (⟨i₀, ⟨0, by omega⟩⟩ : Σ k, Fin (b k)) ∈ T₂ at h0_T₁
        change (⟨i₀, ⟨1, by omega⟩⟩ : Σ k, Fin (b k)) ∈ T₂ at h1_T₁
        have hT₂_uniq : ∀ z ∈ T₂, z.1 ≠ i →
            z = ⟨i - 1, ⟨0, hb (i - 1)⟩⟩ ∨ z = ⟨i + 1, ⟨0, hb (i + 1)⟩⟩ := by
          intro z hz hzi
          simp only [T₂, Finset.mem_insert, mem_c5BlowupFiberFinset_iff] at hz
          rcases hz with rfl | rfl | hzi'
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hzi' hzi
        rcases hT₂_uniq _ h0_T₁ hi.symm with h0eq | h0eq <;>
          rcases hT₂_uniq _ h1_T₁ hi.symm with h1eq | h1eq
        · have hv := congrArg (fun z : Σ k, Fin (b k) ↦ z.2.1) (h0eq.trans h1eq.symm)
          simp at hv
        · have hf0 := congrArg Sigma.fst h0eq
          have hf1 := congrArg Sigma.fst h1eq
          dsimp only at hf0 hf1
          exact cycleGraph_five_sub_one_ne_add_one i (hf0.symm.trans hf1)
        · have hf0 := congrArg Sigma.fst h0eq
          have hf1 := congrArg Sigma.fst h1eq
          dsimp only at hf0 hf1
          exact cycleGraph_five_sub_one_ne_add_one i (hf1.symm.trans hf0)
        · have hv := congrArg (fun z : Σ k, Fin (b k) ↦ z.2.1) (h0eq.trans h1eq.symm)
          simp at hv
      have hb_eq : ∀ i : Fin 5, b i = Function.update (fun _ ↦ 1) i₀ ((b i₀ - 1) + 1) i := by
        intro i
        by_cases hi : i = i₀
        · rw [hi, Function.update_self]; omega
        · simp [hi, hother i hi]
      exact isSameVertexReseminant_iff_exists_c5Blowup.mpr
        ⟨b i₀ - 1, i₀, ⟨c5BlowupCongr hb_eq⟩⟩

/-- A reseminant graph `G` belongs to `\tilde{\mathcal{R}}` if and only if `G` contains at least
two adjacent vertices of degree `2`. -/
theorem isSameVertexReseminant_iff_exists_adj_degree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsReseminant G) :
    IsSameVertexReseminant G ↔
      ∃ u v : V, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 := by
  classical
  obtain ⟨b, hb, ⟨e⟩⟩ := exists_c5Blowup_iso_of_isReseminant hG
  rw [iso_isSameVertexReseminant_iff e]
  have hadj_iff :
      (∃ u v : V, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2) ↔
        ∃ x y : Σ k : Fin 5, Fin (b k),
          (c5Blowup b).Adj x y ∧ (c5Blowup b).degree x = 2 ∧ (c5Blowup b).degree y = 2 := by
    constructor
    · rintro ⟨u, v, huv, hdu, hdv⟩
      exact ⟨e u, e v, e.map_adj_iff.mpr huv,
        by rw [e.degree_eq u]; exact hdu, by rw [e.degree_eq v]; exact hdv⟩
    · rintro ⟨x, y, hxy, hdx, hdy⟩
      exact ⟨e.symm x, e.symm y, e.symm.map_adj_iff.mpr hxy,
        by rw [e.symm.degree_eq x]; exact hdx, by rw [e.symm.degree_eq y]; exact hdy⟩
  rw [hadj_iff]
  constructor
  · intro hsame
    obtain ⟨n, i₀, ⟨e₀⟩⟩ := isSameVertexReseminant_iff_exists_c5Blowup.mp hsame
    let b₀ : Fin 5 → ℕ := Function.update (fun _ ↦ 1) i₀ (n + 1)
    let x₀ : Σ k : Fin 5, Fin (b₀ k) :=
      ⟨i₀ + 2, ⟨0, by simp [b₀, cycleGraph_five_add_two_ne i₀]⟩⟩
    let y₀ : Σ k : Fin 5, Fin (b₀ k) :=
      ⟨i₀ + 3, ⟨0, by simp [b₀, cycleGraph_five_add_three_ne i₀]⟩⟩
    have hadj0 : (c5Blowup b₀).Adj x₀ y₀ := by
      refine ⟨fun h ↦ cycleGraph_five_add_two_ne_add_three i₀ (congrArg Sigma.fst h),
        Or.inr (cycleGraph_five_adj_add_two_add_three i₀)⟩
    have hdeg_x₀ : (c5Blowup b₀).degree x₀ = 2 := by
      rw [degree_c5Blowup]
      have h1 : i₀ + 2 ≠ i₀ := cycleGraph_five_add_two_ne i₀
      have h2 : i₀ + 2 - 1 ≠ i₀ := by
        rw [show i₀ + 2 - 1 = i₀ + 1 by fin_cases i₀ <;> rfl]
        exact cycleGraph_five_add_one_ne i₀
      have h3 : i₀ + 2 + 1 ≠ i₀ := by
        rw [show i₀ + 2 + 1 = i₀ + 3 by fin_cases i₀ <;> rfl]
        exact cycleGraph_five_add_three_ne i₀
      simp [b₀, x₀, h1, h2, h3]
    have hdeg_y₀ : (c5Blowup b₀).degree y₀ = 2 := by
      rw [degree_c5Blowup]
      have h1 : i₀ + 3 ≠ i₀ := cycleGraph_five_add_three_ne i₀
      have h2 : i₀ + 3 - 1 ≠ i₀ := by
        rw [show i₀ + 3 - 1 = i₀ + 2 by fin_cases i₀ <;> rfl]
        exact cycleGraph_five_add_two_ne i₀
      have h3 : i₀ + 3 + 1 ≠ i₀ := by
        rw [show i₀ + 3 + 1 = i₀ - 1 by fin_cases i₀ <;> rfl]
        exact cycleGraph_five_sub_one_ne i₀
      simp [b₀, y₀, h1, h2, h3]
    refine ⟨e₀.symm x₀, e₀.symm y₀, e₀.symm.map_adj_iff.mpr hadj0, ?_, ?_⟩
    · rw [e₀.symm.degree_eq x₀]; exact hdeg_x₀
    · rw [e₀.symm.degree_eq y₀]; exact hdeg_y₀
  · rintro ⟨x, y, hxy, hdx, hdy⟩
    rw [degree_c5Blowup] at hdx hdy
    have hfx : b x.1 = 1 ∧ b (x.1 - 1) = 1 ∧ b (x.1 + 1) = 1 := by
      have := hb x.1; have := hb (x.1 - 1); have := hb (x.1 + 1); omega
    have hfy : b y.1 = 1 ∧ b (y.1 - 1) = 1 ∧ b (y.1 + 1) = 1 := by
      have := hb y.1; have := hb (y.1 - 1); have := hb (y.1 + 1); omega
    have hne_fib : x.1 ≠ y.1 := by
      intro hfib
      rcases x with ⟨k₁, j₁⟩; rcases y with ⟨k₂, j₂⟩
      dsimp only at hfib hfx
      subst hfib
      have hj1 : j₁.1 = 0 := by have := j₁.isLt; omega
      have hj2 : j₂.1 = 0 := by have := j₂.isLt; omega
      exact hxy.1 (Sigma.ext rfl (heq_of_eq (Fin.ext (hj1.trans hj2.symm))))
    let N6 : Finset (Fin 5) := {x.1 - 1, x.1, x.1 + 1, y.1 - 1, y.1, y.1 + 1}
    have hfour : 4 ≤ N6.card := cycleGraph_five_nbrs_card_four x.1 y.1 hne_fib
    have hall_one : ∀ k ∈ N6, b k = 1 := by
      intro k hk
      simp only [N6, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    by_cases hall : ∀ k : Fin 5, b k = 1
    · have hb_eq : ∀ k : Fin 5, b k = Function.update (fun _ ↦ 1) 0 (0 + 1) k := by
        intro k; by_cases hk : k = 0 <;> simp [hk, hall 0, hall k]
      exact isSameVertexReseminant_iff_exists_c5Blowup.mpr ⟨0, 0, ⟨c5BlowupCongr hb_eq⟩⟩
    · push Not at hall
      obtain ⟨i₀, hbi₀⟩ := hall
      have hi₀_nmem : i₀ ∉ N6 := fun h ↦ hbi₀ (hall_one i₀ h)
      have hother : ∀ k : Fin 5, k ≠ i₀ → b k = 1 := by
        intro k hk
        by_contra hkne
        have hk_nmem : k ∉ N6 := fun h ↦ hkne (hall_one k h)
        have hdisj : Disjoint ({i₀, k} : Finset (Fin 5)) N6 := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact hi₀_nmem hz2
          · exact hk_nmem hz2
        have hfive : ({i₀, k} ∪ N6 : Finset (Fin 5)).card ≤ 5 :=
          (Finset.card_le_univ _).trans (by simp)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hk.symm] at hfive
        omega
      have hb_eq : ∀ k : Fin 5, b k = Function.update (fun _ ↦ 1) i₀ ((b i₀ - 1) + 1) k := by
        intro k
        by_cases hk : k = i₀
        · rw [hk, Function.update_self]; have := hb i₀; omega
        · simp [hk, hother k hk]
      exact isSameVertexReseminant_iff_exists_c5Blowup.mpr
        ⟨b i₀ - 1, i₀, ⟨c5BlowupCongr hb_eq⟩⟩

private def c5BlowupRotateEquiv (b : Fin 5 → ℕ) (d : Fin 5) :
    (Σ i : Fin 5, Fin (b i)) ≃ Σ i : Fin 5, Fin (b (i - d)) where
  toFun := fun ⟨i, j⟩ ↦ ⟨i + d, by simpa [add_sub_cancel_right] using j⟩
  invFun := fun ⟨i, j⟩ ↦ ⟨i - d, j⟩
  left_inv := fun ⟨i, j⟩ ↦ Sigma.ext (add_sub_cancel_right i d) (by simp)
  right_inv := fun ⟨i, j⟩ ↦ Sigma.ext (sub_add_cancel i d) (by simp)

private def c5BlowupRotateIso (b : Fin 5 → ℕ) (d : Fin 5) :
    c5Blowup b ≃g c5Blowup (fun i ↦ b (i - d)) where
  toEquiv := c5BlowupRotateEquiv b d
  map_rel_iff' {x y} := by
    have hcycle : (cycleGraph 5).Adj (x.1 + d) (y.1 + d) ↔ (cycleGraph 5).Adj x.1 y.1 := by
      rcases x with ⟨i₁, _⟩; rcases y with ⟨i₂, _⟩
      dsimp only
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases d <;> decide
    have hfst : ∀ z : Σ i : Fin 5, Fin (b i), (c5BlowupRotateEquiv b d z).1 = z.1 + d :=
      fun ⟨_, _⟩ ↦ rfl
    rw [c5Blowup_adj, c5Blowup_adj, hfst x, hfst y,
      (c5BlowupRotateEquiv b d).injective.ne_iff, add_left_inj, hcycle]

/-- For every order `n ≥ 5`, there exists a graph on `Fin n` belonging to `\tilde{\mathcal{R}}`. -/
theorem exists_isSameVertexReseminant_fin {n : ℕ} (hn : 5 ≤ n) :
    ∃ G : SimpleGraph (Fin n), IsSameVertexReseminant G := by
  let e : Fin n ≃ Fin ((n - 5) + 5) := finCongr (by omega)
  let G : SimpleGraph (Fin n) := (tildeRGraph (n - 5)).comap e
  let iso : G ≃g tildeRGraph (n - 5) := ⟨e, Iff.rfl⟩
  exact ⟨G, (iso_isSameVertexReseminant_iff iso).mpr (isSameVertexReseminant_tildeRGraph (n - 5))⟩

/-- Any two graphs in `\tilde{\mathcal{R}}` with the same finite number of vertices are
isomorphic. -/
theorem nonempty_iso_of_isSameVertexReseminant {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsSameVertexReseminant G) (hH : IsSameVertexReseminant H)
    (hcard : Fintype.card V = Fintype.card W) :
    Nonempty (G ≃g H) := by
  obtain ⟨n₁, i₁, ⟨e₁⟩⟩ := isSameVertexReseminant_iff_exists_c5Blowup.mp hG
  obtain ⟨n₂, i₂, ⟨e₂⟩⟩ := isSameVertexReseminant_iff_exists_c5Blowup.mp hH
  have hn_eq : n₁ = n₂ := by
    have hc₁ := Fintype.card_congr e₁.toEquiv
    have hc₂ := Fintype.card_congr e₂.toEquiv
    rw [card_c5Blowup, Finset.sum_update_of_mem (Finset.mem_univ _)] at hc₁ hc₂
    simp only [Finset.sum_const, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
      Finset.inter_univ, Finset.card_singleton, smul_eq_mul, mul_one] at hc₁ hc₂
    omega
  subst hn_eq
  have hupd : ∀ i : Fin 5, Function.update (fun _ ↦ 1) i₁ (n₁ + 1) (i - (i₂ - i₁)) =
      Function.update (fun _ ↦ 1) i₂ (n₁ + 1) i := by
    intro i
    by_cases hi : i = i₂
    · subst hi; simp
    · have hne : i - (i₂ - i₁) ≠ i₁ := by
        intro h
        revert h hi
        fin_cases i <;> fin_cases i₁ <;> fin_cases i₂ <;> decide
      simp [hi, hne]
  let rot := (c5BlowupRotateIso (Function.update (fun _ ↦ 1) i₁ (n₁ + 1)) (i₂ - i₁)).trans
    (c5BlowupCongr hupd)
  exact ⟨(e₁.trans rot).trans e₂.symm⟩

/-- Every graph in `\tilde{\mathcal{R}}` on `n + 5` vertices is isomorphic to `tildeRGraph n`. -/
theorem nonempty_iso_tildeRGraph_of_isSameVertexReseminant {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsSameVertexReseminant G) (n : ℕ)
    (hcard : Fintype.card V = n + 5) :
    Nonempty (G ≃g tildeRGraph n) :=
  nonempty_iso_of_isSameVertexReseminant hG (isSameVertexReseminant_tildeRGraph n)
    (hcard.trans (Fintype.card_fin (n + 5)).symm)

end MaximalAlmostComplete

/-! ### 2. Explicit Adjacency of `\tilde{R}_n` and Isomorphism `\tilde{R}_n \cong S(n+2, 2)` -/

section TildeRSuspension

/-- Explicit coordinate characterization of adjacency in `tildeRGraph n` on `Fin (n + 5)`:
vertices in `{0, 5, …, n + 4}` form a clique of size `n + 1`, each adjacent to `1` and `4`,
while `{1, 2, 3, 4}` forms a path `1 — 2 — 3 — 4`. -/
theorem tildeRGraph_adj_iff (n : ℕ) (x y : Fin (n + 5)) :
    (tildeRGraph n).Adj x y ↔
      x ≠ y ∧
        (((x.1 = 0 ∨ 5 ≤ x.1) ∧ (y.1 = 0 ∨ 5 ≤ y.1)) ∨
          ((x.1 = 0 ∨ 5 ≤ x.1) ∧ (y.1 = 1 ∨ y.1 = 4)) ∨
          ((y.1 = 0 ∨ 5 ≤ y.1) ∧ (x.1 = 1 ∨ x.1 = 4)) ∨
          (x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1) ∨
          (x.1 = 2 ∧ y.1 = 3) ∨ (x.1 = 3 ∧ y.1 = 2) ∨
          (x.1 = 3 ∧ y.1 = 4) ∨ (x.1 = 4 ∧ y.1 = 3)) := by
  induction n with
  | zero =>
      rw [tildeRGraph_zero]
      fin_cases x <;> fin_cases y <;> decide
  | succ n ih =>
      rw [tildeRGraph_succ]
      induction x using Fin.lastCases with
      | last =>
          induction y using Fin.lastCases with
          | last => simp
          | cast j =>
              rw [duplicateVertexFin_adj_last_castSucc, ih]
              have hne : Fin.last (n + 5) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne.symm
              constructor
              · rintro (rfl | ⟨_, hc⟩)
                · exact ⟨hne, Or.inl ⟨Or.inr (by simp), Or.inl rfl⟩⟩
                · refine ⟨hne, ?_⟩
                  rcases hc with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨hy, hx⟩ | hx | hx | hx | hx | hx | hx
                  · exact Or.inl ⟨Or.inr (by simp), hy⟩
                  · exact Or.inr (Or.inl ⟨Or.inr (by simp), hy⟩)
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
              · rintro ⟨_, hc⟩
                simp only [Fin.val_castSucc] at hc
                rcases hc with ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨hj, hx⟩ | hx | hx | hx | hx | hx | hx
                · rcases hj with hj0 | hj5
                  · exact Or.inl (Fin.ext hj0)
                  · refine Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, ?_⟩
                    exact Or.inl ⟨Or.inl rfl, Or.inr hj5⟩
                · refine Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, ?_⟩
                  exact Or.inr (Or.inl ⟨Or.inl rfl, hj⟩)
                · simp at hx
                · simp at hx
                · simp at hx
                · simp at hx
                · simp at hx
                · simp at hx
                · simp at hx
      | cast i =>
          induction y using Fin.lastCases with
          | last =>
              rw [duplicateVertexFin_adj_castSucc_last, ih]
              have hne : i.castSucc ≠ Fin.last (n + 5) := (Fin.castSucc_lt_last i).ne
              constructor
              · rintro (rfl | ⟨_, hc⟩)
                · exact ⟨hne, Or.inl ⟨Or.inl rfl, Or.inr (by simp)⟩⟩
                · refine ⟨hne, ?_⟩
                  rcases hc with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨hi, hx⟩ | hx | hx | hx | hx | hx | hx
                  · exact Or.inl ⟨hi, Or.inr (by simp)⟩
                  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (by simp), hi⟩))
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
                  · simp at hx
              · rintro ⟨_, hc⟩
                simp only [Fin.val_castSucc] at hc
                rcases hc with ⟨hi, _⟩ | ⟨hi, hy⟩ | ⟨_, hi⟩ | hx | hx | hx | hx | hx | hx
                · rcases hi with hi0 | hi5
                  · exact Or.inl (Fin.ext hi0)
                  · refine Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, ?_⟩
                    exact Or.inl ⟨Or.inl rfl, Or.inr hi5⟩
                · simp at hy
                · refine Or.inr ⟨fun h ↦ by have := congrArg Fin.val h; simp at this; omega, ?_⟩
                  exact Or.inr (Or.inl ⟨Or.inl rfl, hi⟩)
                · simp at hx
                · simp at hx
                · simp at hx
                · simp at hx
                · simp at hx
                · simp at hx
          | cast j =>
              rw [duplicateVertexFin_adj_castSucc_castSucc, ih]
              simp [Fin.castSucc_inj]

private def tildeRToSuspension (n : ℕ) (x : Fin (n + 5)) : (Fin (n + 2) ⊕ Fin 2) ⊕ Unit :=
  if x.1 = 0 then .inl (.inl ⟨0, by omega⟩)
  else if x.1 = 1 then .inr ()
  else if x.1 = 2 then .inl (.inr ⟨1, by decide⟩)
  else if x.1 = 3 then .inl (.inr ⟨0, by decide⟩)
  else if x.1 = 4 then .inl (.inl ⟨n + 1, by omega⟩)
  else .inl (.inl ⟨x.1 - 4, by omega⟩)

private def suspensionToTildeR (n : ℕ) : (Fin (n + 2) ⊕ Fin 2) ⊕ Unit → Fin (n + 5)
  | .inl (.inl u) =>
      if _ : u.1 = 0 then ⟨0, by omega⟩
      else if _ : u.1 = n + 1 then ⟨4, by omega⟩
      else ⟨u.1 + 4, by have := u.isLt; omega⟩
  | .inl (.inr w) =>
      if w.1 = 0 then ⟨3, by omega⟩
      else ⟨2, by omega⟩
  | .inr () => ⟨1, by omega⟩

private lemma clique_idx_lt {n : ℕ} {x : Fin (n + 5)} :
    (if x.1 = 0 then 0 else x.1 - 4) < n + 2 := by
  have := x.isLt
  split_ifs <;> omega

private lemma clique_idx_ne_last {n : ℕ} {x : Fin (n + 5)} (_hx : x.1 = 0 ∨ 5 ≤ x.1) :
    (⟨if x.1 = 0 then 0 else x.1 - 4, clique_idx_lt⟩ : Fin (n + 2)) ≠
      ⟨(n + 2) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := x.isLt
  dsimp only at hv
  split_ifs at hv <;> omega

private lemma clique_idx_inj {n : ℕ} {x y : Fin (n + 5)}
    (hx : x.1 = 0 ∨ 5 ≤ x.1) (hy : y.1 = 0 ∨ 5 ≤ y.1) :
    (⟨if x.1 = 0 then 0 else x.1 - 4, clique_idx_lt⟩ : Fin (n + 2)) =
        ⟨if y.1 = 0 then 0 else y.1 - 4, clique_idx_lt⟩ ↔ x = y := by
  rw [Fin.ext_iff, Fin.ext_iff]
  dsimp only
  split_ifs <;> omega

private lemma tildeRToSuspension_of_clique {n : ℕ} {x : Fin (n + 5)}
    (hx : x.1 = 0 ∨ 5 ≤ x.1) :
    tildeRToSuspension n x = .inl (.inl ⟨if x.1 = 0 then 0 else x.1 - 4, clique_idx_lt⟩) := by
  rcases hx with h0 | h5
  · simp [tildeRToSuspension, h0]
  · simp [tildeRToSuspension, show x.1 ≠ 0 by omega, show x.1 ≠ 1 by omega,
      show x.1 ≠ 2 by omega, show x.1 ≠ 3 by omega, show x.1 ≠ 4 by omega]

private lemma tildeRToSuspension_one (n : ℕ) {x : Fin (n + 5)} (hx : x.1 = 1) :
    tildeRToSuspension n x = .inr () := by
  simp [tildeRToSuspension, hx]

private lemma tildeRToSuspension_two (n : ℕ) {x : Fin (n + 5)} (hx : x.1 = 2) :
    tildeRToSuspension n x = .inl (.inr ⟨1, by decide⟩) := by
  simp [tildeRToSuspension, hx]

private lemma tildeRToSuspension_three (n : ℕ) {x : Fin (n + 5)} (hx : x.1 = 3) :
    tildeRToSuspension n x = .inl (.inr ⟨0, by decide⟩) := by
  simp [tildeRToSuspension, hx]

private lemma tildeRToSuspension_four (n : ℕ) {x : Fin (n + 5)} (hx : x.1 = 4) :
    tildeRToSuspension n x = .inl (.inl ⟨(n + 2) - 1, Nat.sub_lt (by omega) zero_lt_one⟩) := by
  simp [tildeRToSuspension, hx]

private lemma tildeRToSuspension_adj_iff (n : ℕ) (x y : Fin (n + 5)) :
    (suspensionGraph (n + 2) 2 (by omega) (by decide)).Adj
        (tildeRToSuspension n x) (tildeRToSuspension n y) ↔
      (tildeRGraph n).Adj x y := by
  rw [tildeRGraph_adj_iff]
  have hcases (z : Fin (n + 5)) :
      (z.1 = 0 ∨ 5 ≤ z.1) ∨ z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3 ∨ z.1 = 4 := by omega
  rcases hcases x with hx | hx | hx | hx | hx <;>
    rcases hcases y with hy | hy | hy | hy | hy
  · rw [tildeRToSuspension_of_clique hx, tildeRToSuspension_of_clique hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inl,
      ne_eq, clique_idx_inj hx hy]
    exact ⟨fun h ↦ ⟨h, Or.inl ⟨hx, hy⟩⟩, fun h ↦ h.1⟩
  · rw [tildeRToSuspension_of_clique hx, tildeRToSuspension_one n hy,
      suspensionGraph_adj_inl_inr]
    simp only [ne_eq, Sum.inl.injEq, clique_idx_ne_last hx, not_false_eq_true, reduceCtorEq,
      and_self, true_iff]
    exact ⟨fun h ↦ by subst h; omega, Or.inr (Or.inl ⟨hx, Or.inl hy⟩)⟩
  · rw [tildeRToSuspension_of_clique hx, tildeRToSuspension_two n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inr]
    exact ⟨fun h ↦ False.elim (clique_idx_ne_last hx h.1), fun ⟨_, hc⟩ ↦ by omega⟩
  · rw [tildeRToSuspension_of_clique hx, tildeRToSuspension_three n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inr]
    exact ⟨fun h ↦ False.elim (clique_idx_ne_last hx h.1), fun ⟨_, hc⟩ ↦ by omega⟩
  · rw [tildeRToSuspension_of_clique hx, tildeRToSuspension_four n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inl]
    refine ⟨fun _ ↦ ⟨fun h ↦ by subst h; omega, Or.inr (Or.inl ⟨hx, Or.inr hy⟩)⟩,
      fun _ ↦ clique_idx_ne_last hx⟩
  · rw [tildeRToSuspension_one n hx, tildeRToSuspension_of_clique hy,
      suspensionGraph_adj_inr_inl]
    simp only [ne_eq, Sum.inl.injEq, clique_idx_ne_last hy, not_false_eq_true, reduceCtorEq,
      and_self, true_iff]
    exact ⟨fun h ↦ by subst h; omega, Or.inr (Or.inr (Or.inl ⟨hy, Or.inl hx⟩))⟩
  · rw [tildeRToSuspension_one n hx, tildeRToSuspension_one n hy]
    refine ⟨fun h ↦ absurd h (not_suspensionGraph_adj_inr_inr () ()), fun ⟨_, hc⟩ ↦ by omega⟩
  · rw [tildeRToSuspension_one n hx, tildeRToSuspension_two n hy,
      suspensionGraph_adj_inr_inl]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Sum.inr.injEq, Fin.ext_iff,
      one_ne_zero, and_self, true_iff]
    exact ⟨fun h ↦ by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))⟩
  · rw [tildeRToSuspension_one n hx, tildeRToSuspension_three n hy,
      suspensionGraph_adj_inr_inl]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_true_eq_false, false_iff]
    rintro ⟨_, hc⟩; omega
  · rw [tildeRToSuspension_one n hx, tildeRToSuspension_four n hy,
      suspensionGraph_adj_inr_inl]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, not_true_eq_false, false_iff]
    rintro ⟨_, hc⟩; omega
  · rw [tildeRToSuspension_two n hx, tildeRToSuspension_of_clique hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inl]
    exact ⟨fun h ↦ False.elim (clique_idx_ne_last hy h.1), fun ⟨_, hc⟩ ↦ by omega⟩
  · rw [tildeRToSuspension_two n hx, tildeRToSuspension_one n hy,
      suspensionGraph_adj_inl_inr]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Sum.inr.injEq, Fin.ext_iff,
      one_ne_zero, and_self, true_iff]
    exact ⟨fun h ↦ by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))⟩
  · rw [tildeRToSuspension_two n hx, tildeRToSuspension_two n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inr]
    refine ⟨fun h ↦ absurd rfl h, fun ⟨hne, _⟩ ↦ False.elim (hne (Fin.ext (hx.trans hy.symm)))⟩
  · rw [tildeRToSuspension_two n hx, tildeRToSuspension_three n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inr]
    simp only [ne_eq, Fin.ext_iff, one_ne_zero, not_false_eq_true, true_iff]
    exact ⟨fun h ↦ by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))))⟩
  · rw [tildeRToSuspension_two n hx, tildeRToSuspension_four n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inl]
    simp only [Fin.ext_iff, one_ne_zero, and_false, false_iff]
    rintro ⟨_, hc⟩; omega
  · rw [tildeRToSuspension_three n hx, tildeRToSuspension_of_clique hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inl]
    exact ⟨fun h ↦ False.elim (clique_idx_ne_last hy h.1), fun ⟨_, hc⟩ ↦ by omega⟩
  · rw [tildeRToSuspension_three n hx, tildeRToSuspension_one n hy,
      suspensionGraph_adj_inl_inr]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_true_eq_false, false_iff]
    rintro ⟨_, hc⟩; omega
  · rw [tildeRToSuspension_three n hx, tildeRToSuspension_two n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inr]
    simp only [ne_eq, Fin.ext_iff, zero_ne_one, not_false_eq_true, true_iff]
    exact ⟨fun h ↦ by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))))⟩
  · rw [tildeRToSuspension_three n hx, tildeRToSuspension_three n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inr]
    refine ⟨fun h ↦ absurd rfl h, fun ⟨hne, _⟩ ↦ False.elim (hne (Fin.ext (hx.trans hy.symm)))⟩
  · rw [tildeRToSuspension_three n hx, tildeRToSuspension_four n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inr_inl]
    simp only [and_self, true_iff]
    exact ⟨fun h ↦ by subst h; omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))))))⟩
  · rw [tildeRToSuspension_four n hx, tildeRToSuspension_of_clique hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inl]
    refine ⟨fun _ ↦ ⟨fun h ↦ by subst h; omega, Or.inr (Or.inr (Or.inl ⟨hy, Or.inr hx⟩))⟩,
      fun _ ↦ (clique_idx_ne_last hy).symm⟩
  · rw [tildeRToSuspension_four n hx, tildeRToSuspension_one n hy,
      suspensionGraph_adj_inl_inr]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_true, not_true_eq_false, false_iff]
    rintro ⟨_, hc⟩; omega
  · rw [tildeRToSuspension_four n hx, tildeRToSuspension_two n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inr]
    simp only [Fin.ext_iff, one_ne_zero, and_false, false_iff]
    rintro ⟨_, hc⟩; omega
  · rw [tildeRToSuspension_four n hx, tildeRToSuspension_three n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inr]
    simp only [and_self, true_iff]
    exact ⟨fun h ↦ by subst h; omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩)))))))⟩
  · rw [tildeRToSuspension_four n hx, tildeRToSuspension_four n hy,
      suspensionGraph_adj_inl_inl, completeBridgeGraph_adj_inl_inl]
    refine ⟨fun h ↦ absurd rfl h, fun ⟨hne, _⟩ ↦ False.elim (hne (Fin.ext (hx.trans hy.symm)))⟩

/-- For every `n : ℕ`, the canonical same-vertex reseminant graph `\tilde{R}_n` on `n + 5`
vertices is isomorphic to the suspension graph `S(n + 2, 2)`. -/
def tildeRGraphIsoSuspensionGraph (n : ℕ) :
    tildeRGraph n ≃g suspensionGraph (n + 2) 2 (by omega) (by decide) where
  toEquiv :=
    { toFun := tildeRToSuspension n
      invFun := suspensionToTildeR n
      left_inv := fun x ↦ by
        apply Fin.ext
        dsimp only [tildeRToSuspension]
        rcases eq_or_ne x.1 0 with h0 | h0
        · simp [h0, suspensionToTildeR]
        · rcases eq_or_ne x.1 1 with h1 | h1
          · simp [h1, suspensionToTildeR]
          · rcases eq_or_ne x.1 2 with h2 | h2
            · simp [h2, suspensionToTildeR]
            · rcases eq_or_ne x.1 3 with h3 | h3
              · simp [h3, suspensionToTildeR]
              · rcases eq_or_ne x.1 4 with h4 | h4
                · simp [h4, suspensionToTildeR]
                · have hx_lt : x.1 < n + 5 := x.isLt
                  simp [h0, h1, h2, h3, h4, suspensionToTildeR,
                    show x.1 - 4 ≠ 0 by omega, show x.1 - 4 ≠ n + 1 by omega,
                    show x.1 - 4 + 4 = x.1 by omega]
      right_inv := by
        rintro ((u | w) | ⟨⟩)
        · dsimp only [suspensionToTildeR]
          have hu := u.isLt
          rcases eq_or_ne u.1 0 with hu0 | hu0
          · simp [hu0, tildeRToSuspension, Fin.ext_iff]
          · rcases eq_or_ne u.1 (n + 1) with hun | hun
            · simp [hun, tildeRToSuspension, Fin.ext_iff]
            · simp [hu0, hun, tildeRToSuspension,
                show u.1 + 4 ≠ 1 by omega, show u.1 + 4 ≠ 2 by omega,
                show u.1 + 4 ≠ 3 by omega]
        · dsimp only [tildeRToSuspension, suspensionToTildeR]
          fin_cases w <;> simp
        · rfl }
  map_rel_iff' {x y} := tildeRToSuspension_adj_iff n x y

/-- Over any commutative ring `R`, the adjacency determinant of `\tilde{R}_n` equals
`(-1) ^ n * (3 * n + 2)`. -/
theorem det_adjMatrix_tildeRGraph (n : ℕ) (R : Type*) [CommRing R] :
    ((tildeRGraph n).adjMatrix R).det = (-1 : R) ^ n * (3 * (n : R) + 2) := by
  rw [(tildeRGraphIsoSuspensionGraph n).det_adjMatrix_eq R,
    det_adjMatrix_suspensionGraph (by omega) (by decide) R]
  have hpow : (-1 : R) ^ (n + 2 + 2) = (-1 : R) ^ n := by
    rw [show n + 2 + 2 = n + 2 * 2 by omega, pow_add, pow_mul]
    norm_num
  push_cast
  rw [hpow]
  ring

end TildeRSuspension

/-! ### 3. Concrete Figure 2 Witness (`\mathcal{R} \setminus \tilde{\mathcal{R}}`) -/

section Figure2Witness

/-- Concrete 7-vertex graph obtained from `cycleGraph 5` by duplicating two distinct vertices
(`1` and `2`), witnessing that `\mathcal{R} \setminus \tilde{\mathcal{R}}` is nonempty. -/
@[expose] def figureTwoGraph : SimpleGraph (Fin 7) :=
  duplicateVertexFin (duplicateVertexFin (cycleGraph 5) 1) 2

/-- Definitional expansion of `figureTwoGraph`. -/
theorem figureTwoGraph_def :
    figureTwoGraph = duplicateVertexFin (duplicateVertexFin (cycleGraph 5) 1) 2 :=
  rfl

/-- Decidability of adjacency in `figureTwoGraph`. -/
instance instDecidableRelFigureTwoGraphAdj : DecidableRel figureTwoGraph.Adj :=
  inferInstanceAs
    (DecidableRel (duplicateVertexFin (duplicateVertexFin (cycleGraph 5) 1) 2).Adj)

/-- `figureTwoGraph` belongs to the reseminant class `\mathcal{R}`. -/
theorem isReseminant_figureTwoGraph : IsReseminant figureTwoGraph :=
  ⟨2, (ReseminantSeq.base.dup 1).dup 2, ⟨Iso.refl⟩⟩

/-- `figureTwoGraph` does not belong to `\tilde{\mathcal{R}}` (it has no two adjacent vertices of
degree `2`). -/
theorem not_isSameVertexReseminant_figureTwoGraph : ¬ IsSameVertexReseminant figureTwoGraph := by
  rw [isSameVertexReseminant_iff_exists_adj_degree_two isReseminant_figureTwoGraph]
  decide

end Figure2Witness

end Papers.arxiv_2011_08938
