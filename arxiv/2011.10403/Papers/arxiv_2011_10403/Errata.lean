module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10403.Asymptotics
public import Papers.arxiv_2011_10403.Diameter
public import Papers.arxiv_2011_10403.Generation
public import Papers.arxiv_2011_10403.Hamiltonian
public import Papers.arxiv_2011_10403.ReseminantCount
public import Papers.arxiv_2011_10403.SelfComplementary

/-!
# Statement-Discrepancy Counterexamples and Non-Vacuity Witnesses

This module provides compiling Lean 4 counterexamples on genuine finite simple graphs satisfying
all standing assumptions of Florez, Higgins, Huang, Keller, and Shen, *Minimal Prime Graphs of
Solvable Groups* (`arXiv:2011.10403`), documenting the seven compiled-source discrepancies listed
in `README.md#formalization-notes`, together with joint intended-domain non-vacuity witnesses
verifying simultaneous satisfiability of the main theorem hypotheses.

## Main declarations

- `counterexample_lemma_2_4_disjunction`: `completeBridgeGraph 1 1` ($K_2$) with proper spanning
  subgraph `⊥` shows that literal disjunction "(i), (ii), or (iii)" in Lemma 2.4 requires
  conjunction "(i), (ii), and (iii)".
- `counterexample_theorem_3_6_bridge_one_one`, `counterexample_theorem_3_6_bridge_two_one`:
  $B_{1,1}$ and $B_{2,1}$ belong to $\mathcal{C}$ yet cannot generate any minimal prime graph.
- `diameterTwoCounterexample`, `counterexample_lemma_4_6_converse`: a non-complete $5$-vertex
  connected solvable prime graph (`B_{3,2}` with one additional edge to a bridge vertex) of
  diameter $2$ whose every MCPG spanning subgraph belongs to $\mathcal{C}$, refuting the converse
  direction of Lemma 4.6 and Theorem 4.7(iii).
- `counterexample_theorem_5_4_complete_three`: $K_3$ is a solvable prime graph containing
  $B_{2,1}$ whose sole extra edge shares a bridge vertex, yet $K_3$ is Hamiltonian.
- `figureSixGraph`, `counterexample_figure_6_not_solvablePrimeGraph`: the $8$-vertex, $14$-edge
  TikZ graph in Figure 6 has a $4$-element independent set $\{n_1, n_6, n_7, n_8\}$ (a $K_4$ in its
  complement), so it is neither a solvable prime graph nor an MPG, whereas `wagnerComplGraph` is a
  valid $8$-vertex non-reseminant MPG.
- `counterexample_kolenbrander_indexing`: at `n = 5`, the Section 7 floor formula evaluates to `16`
  (the count on `n + 5 = 10` vertices) rather than `1` (the count on `5` vertices).
- `counterexample_corollary_8_2_even`, `counterexample_corollary_8_3_even`: exact divergence of
  $\lfloor (k - 1) / 2 \rfloor$ and $\lfloor (k - 1) / 2 \rfloor - 1$ on all even $k \ge 2$
  (with explicit witnesses at $k = 2$ and $k = 4$).
- `witness_non_reseminant_mpg_eight`, `witness_non_hamiltonian_non_bridge`,
  `witness_self_complementary_and_reseminant_values`: joint intended-domain non-vacuity checks.

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`):
  - Section 2 (`\label{Minimality of MCPGs}`, L370): `counterexample_lemma_2_4_disjunction`.
  - Section 3 (`\label{Collecting Construction Lemmas}`, L510, L519):
    `counterexample_theorem_3_6_bridge_one_one`, `counterexample_theorem_3_6_bridge_two_one`.
  - Section 4 (`\label{Characterization of prime graphs w/ diameter 3}`, L638;
    `\label{classifying graphs by their diameter}`, L653): `diameterTwoCounterexample`,
    `counterexample_lemma_4_6_converse`.
  - Section 5 (L785–787): `counterexample_theorem_5_4_complete_three`.
  - Section 7 (Figure 6, L842–869): `figureSixGraph`,
    `counterexample_figure_6_not_solvablePrimeGraph`.
  - Section 7 (floor-formula indexing, L974–979): `counterexample_kolenbrander_indexing`.
  - Section 8 (`\label{Counting the difference between MPG and PDMPG}`, L1011;
    `\label{Counting the difference between MPG and MCPG}`, L1018):
    `counterexample_corollary_8_2_even`, `counterexample_corollary_8_3_even`.

## Formalization notes

See `README.md#formalization-notes` for full mathematical discussion of each counterexample.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

/-! ### 1. Discrepancy 1 — Lemma 2.4 (`\label{Minimality of MCPGs}`, L370) -/

/-- The MCPG `completeBridgeGraph 1 1` ($K_2$) has a proper spanning subgraph `⊥` satisfying the
disjunction `H.Connected ∨ Hᶜ.CliqueFree 3 ∨ Hᶜ.Colorable 3`. -/
theorem counterexample_lemma_2_4_disjunction :
    let G := completeBridgeGraph 1 1
    let H : SimpleGraph (Fin 1 ⊕ Fin 1) := ⊥
    IsMCPG G ∧ H ≤ G ∧ (H.Connected ∨ Hᶜ.CliqueFree 3 ∨ Hᶜ.Colorable 3) ∧ H ≠ G := by
  refine ⟨?_, bot_le, Or.inr (Or.inl ?_), ?_⟩
  · exact (isMCPG_completeBridgeGraph_iff (m := 1) (n := 1) (by omega) (by omega)).mpr
      (Or.inr ⟨rfl, Or.inl rfl⟩)
  · intro s hs
    have hcard : s.card ≤ Fintype.card (Fin 1 ⊕ Fin 1) := Finset.card_le_univ s
    have hfin : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by simp
    have hs3 : s.card = 3 := hs.card_eq
    omega
  · intro heq
    have hadj : (completeBridgeGraph 1 1).Adj (.inl 0) (.inr 0) := by simp
    rw [← heq] at hadj
    exact hadj

/-! ### 2. Discrepancy 2 — Theorem 3.6(3) (`\label{Collecting Construction Lemmas}`, L510, L519) -/

/-- $B_{1,1} \in \mathcal{C}$ cannot generate any minimal prime graph, because every minimal prime
graph has at least $5$ vertices while any graph generated from $B_{1,1}$ has $3$ vertices. -/
theorem counterexample_theorem_3_6_bridge_one_one :
    IsMCPGBridge (completeBridgeGraph 1 1) ∧
      ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
        Generates (completeBridgeGraph 1 1) H → ¬ IsMPG H := by
  refine ⟨(isMCPGBridge_iff _).mpr ⟨1, 1, Or.inr ⟨rfl, Or.inl rfl⟩, ⟨Iso.refl⟩⟩,
    fun {W} _ H hgen hH ↦ ?_⟩
  have h5 : 5 ≤ Fintype.card W := five_le_card_of_isMPG hH
  have hcard : Fintype.card W = Fintype.card (Fin 1 ⊕ Fin 1) + 1 := (generates_iff _ _).mp hgen |>.1
  have h2 : Fintype.card (Fin 1 ⊕ Fin 1) = 2 := by simp
  omega

/-- $B_{2,1} \in \mathcal{C}$ cannot generate any minimal prime graph, because every minimal prime
graph has at least $5$ vertices while any graph generated from $B_{2,1}$ has $4$ vertices. -/
theorem counterexample_theorem_3_6_bridge_two_one :
    IsMCPGBridge (completeBridgeGraph 2 1) ∧
      ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
        Generates (completeBridgeGraph 2 1) H → ¬ IsMPG H := by
  refine ⟨(isMCPGBridge_iff _).mpr ⟨2, 1, Or.inr ⟨rfl, Or.inr rfl⟩, ⟨Iso.refl⟩⟩,
    fun {W} _ H hgen hH ↦ ?_⟩
  have h5 : 5 ≤ Fintype.card W := five_le_card_of_isMPG hH
  have hcard : Fintype.card W = Fintype.card (Fin 2 ⊕ Fin 1) + 1 := (generates_iff _ _).mp hgen |>.1
  have h3 : Fintype.card (Fin 2 ⊕ Fin 1) = 3 := by simp
  omega

/-! ### 3. Discrepancy 3 — Lemma 4.6 & Theorem 4.7(iii) (L638, L653) -/

/-- A $5$-vertex connected non-complete solvable prime graph on `Fin 5`: vertex `0` is universal
(adjacent to `1, 2, 3, 4`), with additional edges `1 ~ 2` and `3 ~ 4`. Its complement is
`C₄ ⊔ {0}`, and it arises from `B_{3,2}` by adjoining a single extra edge at a bridge vertex. -/
def diameterTwoCounterexample : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `diameterTwoCounterexample`. -/
@[simp]
theorem diameterTwoCounterexample_adj (u v : Fin 5) :
    diameterTwoCounterexample.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)) := by
  rfl

/-- Decidable adjacency instance for `diameterTwoCounterexample`. -/
instance instDecidableRelDiameterTwoCounterexampleAdj :
    DecidableRel diameterTwoCounterexample.Adj := fun u v ↦ by
  simp only [diameterTwoCounterexample_adj]
  infer_instance

/-- `diameterTwoCounterexample` is a connected, non-complete solvable prime graph on $5$ vertices
with `ediam = 2`, yet every MCPG spanning subgraph of it is a complete bridge graph in
$\mathcal{C}$. -/
theorem counterexample_lemma_4_6_converse :
    diameterTwoCounterexample.Connected ∧
      IsSolvablePrimeGraph diameterTwoCounterexample ∧
      diameterTwoCounterexample ≠ ⊤ ∧
      diameterTwoCounterexample.ediam = 2 ∧
      ∀ H : SimpleGraph (Fin 5), H ≤ diameterTwoCounterexample → IsMCPG H → IsMCPGBridge H := by
  have hconn : diameterTwoCounterexample.Connected := by
    refine Connected.mk fun u v ↦ ?_
    by_cases hu : u = 0
    · subst hu
      by_cases hv : v = 0
      · subst hv; exact Reachable.refl 0
      · exact Adj.reachable (by simp [Ne.symm hv])
    · by_cases hv : v = 0
      · subst hv; exact Adj.reachable (by simp [hu])
      · exact (Adj.reachable (show diameterTwoCounterexample.Adj u 0 by simp [hu])).trans
          (Adj.reachable (show diameterTwoCounterexample.Adj 0 v by simp [Ne.symm hv]))
  have hcol2 : diameterTwoCounterexampleᶜ.Colorable 2 := by
    let c : Fin 5 → Fin 2 := fun i ↦ if i = 1 ∨ i = 2 then 0 else 1
    refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
    revert u v huv
    decide
  have hp : IsSolvablePrimeGraph diameterTwoCounterexample :=
    (isSolvablePrimeGraph_iff _).mpr
      ⟨cliqueFree_three_of_colorable_two hcol2, colorable_three_of_colorable_two hcol2⟩
  have hnetop : diameterTwoCounterexample ≠ ⊤ := by
    intro htop
    have h13 : diameterTwoCounterexample.Adj 1 3 := by
      rw [htop]; decide
    simp at h13
  have hediam : diameterTwoCounterexample.ediam = 2 := by
    apply le_antisymm
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hu : u = 0
        · subst hu
          exact (edist_le (Walk.cons (show diameterTwoCounterexample.Adj 0 v by simp [huv])
            Walk.nil)).trans (by simp)
        · by_cases hv : v = 0
          · subst hv
            exact (edist_le (Walk.cons (show diameterTwoCounterexample.Adj u 0 by simp [hu])
              Walk.nil)).trans (by simp)
          · have h1 : diameterTwoCounterexample.Adj u 0 := by simp [hu]
            have h2 : diameterTwoCounterexample.Adj 0 v := by simp [Ne.symm hv]
            exact edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    · have h13_dist : (2 : ℕ∞) ≤ diameterTwoCounterexample.edist 1 3 := by
        cases hval : diameterTwoCounterexample.edist 1 3 with
        | top => exact le_top
        | coe n =>
          have hne0 : n ≠ 0 := by
            intro h0
            rw [h0, Nat.cast_zero] at hval
            exact absurd (edist_eq_zero_iff.mp hval) (by decide)
          have hne1 : n ≠ 1 := by
            intro h1
            rw [h1, Nat.cast_one] at hval
            have hadj : diameterTwoCounterexample.Adj 1 3 := edist_eq_one_iff_adj.mp hval
            simp at hadj
          have h2 : 2 ≤ n := by omega
          exact_mod_cast h2
      exact h13_dist.trans edist_le_ediam
  refine ⟨hconn, hp, hnetop, hediam, fun H hle hH ↦ ?_⟩
  refine isMCPGBridge_of_isMCPG_not_isMPG hH fun hMPG ↦ ?_
  have hcf : Hᶜ.CliqueFree 3 := (isMPG_iff H).mp hMPG |>.2.2.1
  have hno := cliqueFree_three_iff_no_triangle.mp hcf
  have hHc_ge : diameterTwoCounterexampleᶜ ≤ Hᶜ := compl_le_compl hle
  have h13 : Hᶜ.Adj 1 3 := hHc_ge (by decide)
  have h14 : Hᶜ.Adj 1 4 := hHc_ge (by decide)
  have h23 : Hᶜ.Adj 2 3 := hHc_ge (by decide)
  have h24 : Hᶜ.Adj 2 4 := hHc_ge (by decide)
  have hn12 : ¬ Hᶜ.Adj 1 2 := fun h ↦ hno 1 2 3 h h23 h13
  have hn34 : ¬ Hᶜ.Adj 3 4 := fun h ↦ hno 1 3 4 h13 h h14
  have hcolH : Hᶜ.Colorable 2 := by
    by_cases h012 : Hᶜ.Adj 0 1 ∨ Hᶜ.Adj 0 2
    · have hn03 : ¬ Hᶜ.Adj 0 3 := fun h03 ↦ by
        rcases h012 with h01 | h02
        · exact hno 0 1 3 h01 h13 h03
        · exact hno 0 2 3 h02 h23 h03
      have hn04 : ¬ Hᶜ.Adj 0 4 := fun h04 ↦ by
        rcases h012 with h01 | h02
        · exact hno 0 1 4 h01 h14 h04
        · exact hno 0 2 4 h02 h24 h04
      let c : Fin 5 → Fin 2 := fun i ↦ if i = 1 ∨ i = 2 then 0 else 1
      refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd rfl (Hᶜ.ne_of_adj huv)
        | exact absurd huv hn12 | exact absurd huv.symm hn12
        | exact absurd huv hn34 | exact absurd huv.symm hn34
        | exact absurd huv hn03 | exact absurd huv.symm hn03
        | exact absurd huv hn04 | exact absurd huv.symm hn04
        | decide
    · push Not at h012
      let c : Fin 5 → Fin 2 := fun i ↦ if i = 3 ∨ i = 4 then 1 else 0
      refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd rfl (Hᶜ.ne_of_adj huv)
        | exact absurd huv hn12 | exact absurd huv.symm hn12
        | exact absurd huv hn34 | exact absurd huv.symm hn34
        | exact absurd huv h012.1 | exact absurd huv.symm h012.1
        | exact absurd huv h012.2 | exact absurd huv.symm h012.2
        | decide
  exact not_colorable_two_compl_of_isMPG hMPG hcolH

/-! ### 4. Discrepancy 4 — Theorem 5.4 (L785–787) -/

/-- The complete graph $K_3$ on `Fin 3` is a solvable prime graph containing the spanning complete
bridge graph $B_{2,1}$ with its sole extra edge sharing the bridge vertex `inr 0`, yet $K_3$ is
Hamiltonian. -/
theorem counterexample_theorem_5_4_complete_three :
    IsSolvablePrimeGraph (⊤ : SimpleGraph (Fin 3)) ∧
      HasSharedBridgeSpanning (⊤ : SimpleGraph (Fin 3)) 2 1 ∧
      (⊤ : SimpleGraph (Fin 3)).IsHamiltonian := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isSolvablePrimeGraph_iff, compl_top]
    exact ⟨cliqueFree_three_of_colorable_two ⟨Coloring.mk (fun _ ↦ 0) (by simp)⟩,
      ⟨Coloring.mk (fun _ ↦ 0) (by simp)⟩⟩
  · rw [hasSharedBridgeSpanning_iff]
    let e : (Fin 2 ⊕ Fin 1) ≃ Fin 3 :=
      { toFun := fun x ↦ match x with
          | .inl ⟨0, _⟩ => 0
          | .inl ⟨1, _⟩ => 1
          | .inr ⟨0, _⟩ => 2
        invFun := fun i ↦ match i with
          | ⟨0, _⟩ => .inl 0
          | ⟨1, _⟩ => .inl 1
          | ⟨2, _⟩ => .inr 0
        left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    refine ⟨e, fun x y hxy ↦ e.injective.ne ((completeBridgeGraph 2 1).ne_of_adj hxy),
      Or.inr fun _ j _ ↦ by fin_cases j; rfl⟩
  · exact isHamiltonian_top (by decide)

/-! ### 5. Discrepancy 5 — Figure 6 (`\label{non-reseminant graph}`, L842–869) -/

/-- Directed edge indicator on `Fin 8` for the `14`-edge graph with edge list
`{0-1, 1-2, 2-3, 3-4, 4-0, 3-5, 4-5, 2-5, 1-6, 2-6, 3-6, 4-6, 1-7, 2-7}` (indexing `n1..n8` as
`0..7`). -/
def figureSixPair (u v : Fin 8) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) || (u == 3 && v == 4) ||
    (u == 4 && v == 0) || (u == 3 && v == 5) || (u == 4 && v == 5) || (u == 2 && v == 5) ||
    (u == 1 && v == 6) || (u == 2 && v == 6) || (u == 3 && v == 6) || (u == 4 && v == 6) ||
    (u == 1 && v == 7) || (u == 2 && v == 7)

/-- The `8`-vertex, `14`-edge graph on `Fin 8` with edges `{0-1, 1-2, 2-3, 3-4, 4-0, 3-5, 4-5,
2-5, 1-6, 2-6, 3-6, 4-6, 1-7, 2-7}`. -/
def figureSixGraph : SimpleGraph (Fin 8) where
  Adj u v := figureSixPair u v || figureSixPair v u
  symm := ⟨fun u v h ↦ by simp only [Bool.or_eq_true] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Adjacency characterization of `figureSixGraph`. -/
@[simp]
theorem figureSixGraph_adj (u v : Fin 8) :
    figureSixGraph.Adj u v ↔ (figureSixPair u v || figureSixPair v u) = true := by
  rfl

/-- Decidable adjacency instance for `figureSixGraph`. -/
instance instDecidableRelFigureSixGraphAdj : DecidableRel figureSixGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((figureSixPair u v || figureSixPair v u) = true))

/-- `figureSixGraph` has `14` edges, its complement contains the `4`-clique `{0, 5, 6, 7}` (hence
fails both `CliqueFree 3` and `Colorable 3`), so it is neither a solvable prime graph nor an MPG;
by contrast, `wagnerComplGraph` is an `8`-vertex non-reseminant base MPG. -/
theorem counterexample_figure_6_not_solvablePrimeGraph :
    figureSixGraph.edgeFinset.card = 14 ∧
      figureSixGraphᶜ.IsNClique 4 ({0, 5, 6, 7} : Finset (Fin 8)) ∧
      ¬ figureSixGraphᶜ.CliqueFree 3 ∧
      ¬ figureSixGraphᶜ.Colorable 3 ∧
      ¬ IsSolvablePrimeGraph figureSixGraph ∧
      ¬ IsMPG figureSixGraph ∧
      (IsMPG wagnerComplGraph ∧ IsBaseGraph wagnerComplGraph ∧
        ¬ IsReseminant wagnerComplGraph) := by
  have hedge : figureSixGraph.edgeFinset =
      ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(3, 5), s(4, 5),
        s(2, 5), s(1, 6), s(2, 6), s(3, 6), s(4, 6), s(1, 7), s(2, 7)} :
        Finset (Sym2 (Fin 8))) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff, figureSixGraph_adj]
    revert u v
    decide
  have h14 : figureSixGraph.edgeFinset.card = 14 := by rw [hedge]; decide
  have hcl4 : figureSixGraphᶜ.IsNClique 4 ({0, 5, 6, 7} : Finset (Fin 8)) := by
    refine ⟨?_, by decide⟩
    intro x hx y hy hxy
    revert x y hx hy hxy
    decide
  have hcl3 : figureSixGraphᶜ.IsNClique 3 ({0, 5, 6} : Finset (Fin 8)) := by
    refine ⟨?_, by decide⟩
    intro x hx y hy hxy
    revert x y hx hy hxy
    decide
  have hnotcf : ¬ figureSixGraphᶜ.CliqueFree 3 := fun hcf ↦ hcf _ hcl3
  have hnotcol : ¬ figureSixGraphᶜ.Colorable 3 := by
    rintro ⟨c⟩
    have hinj : Set.InjOn c ({0, 5, 6, 7} : Finset (Fin 8)) :=
      fun x hx y hy hxy ↦ by
        by_contra hne
        exact c.valid (hcl4.1 hx hy hne) hxy
    have hcard := Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ _) hinj
    have h4 : ({0, 5, 6, 7} : Finset (Fin 8)).card = 4 := by decide
    have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    omega
  have hnotp : ¬ IsSolvablePrimeGraph figureSixGraph :=
    fun hp ↦ hnotcf ((isSolvablePrimeGraph_iff _).mp hp).1
  have hnotmpg : ¬ IsMPG figureSixGraph := fun hmpg ↦ hnotp hmpg.isSolvablePrimeGraph
  exact ⟨h14, hcl4, hnotcf, hnotcol, hnotp, hnotmpg,
    isMPG_wagnerComplGraph, isBaseGraph_wagnerComplGraph, not_isReseminant_wagnerComplGraph⟩

/-! ### 6. Discrepancy 6 — Section 7 floor-formula vertex-count indexing (L974–979) -/

/-- At `n = 5`, the floor formula
$\lfloor n^4 / 240 + n^3 / 24 + 5 n^2 / 24 + (n / 16) (-1)^n + 25 n / 48 \rfloor + 1$ evaluates to
`16` (the count of reseminant graphs on `5 + 5 = 10` vertices) rather than `1` (the count of
reseminant graphs on `5` vertices). -/
theorem counterexample_kolenbrander_indexing :
    ⌊((5 : ℚ) ^ 4 / 240 + (5 : ℚ) ^ 3 / 24 + 5 * (5 : ℚ) ^ 2 / 24 +
        (5 : ℚ) / 16 * (-1 : ℚ) ^ 5 + 25 * (5 : ℚ) / 48)⌋ + 1 = (16 : ℤ) ∧
      Nat.card (ReseminantIsoClass (cycleGraph 5) 0) = 1 ∧
      Nat.card (ReseminantIsoClass (cycleGraph 5) 5) = 16 ∧
      ((Nat.card (ReseminantIsoClass (cycleGraph 5) 0) : ℤ) ≠
        ⌊((5 : ℚ) ^ 4 / 240 + (5 : ℚ) ^ 3 / 24 + 5 * (5 : ℚ) ^ 2 / 24 +
          (5 : ℚ) / 16 * (-1 : ℚ) ^ 5 + 25 * (5 : ℚ) / 48)⌋ + 1) := by
  have h5 : (Nat.card (ReseminantIsoClass (cycleGraph 5) 5) : ℤ) = 16 := by
    rw [card_reseminantIsoClass_odd_dvd_five (by omega) (by omega)]
    decide
  have h0 : Nat.card (ReseminantIsoClass (cycleGraph 5) 0) = 1 := by
    rw [card_reseminantIsoClass_even_dvd_five (by omega) (by omega)]
    decide
  have hfl : (Nat.card (ReseminantIsoClass (cycleGraph 5) 5) : ℤ) =
      ⌊((5 : ℚ) ^ 4 / 240 + (5 : ℚ) ^ 3 / 24 + 5 * (5 : ℚ) ^ 2 / 24 +
        (5 : ℚ) / 16 * (-1 : ℚ) ^ 5 + 25 * (5 : ℚ) / 48)⌋ + 1 :=
    card_reseminantIsoClass_eq_floor 5
  have hval : ⌊((5 : ℚ) ^ 4 / 240 + (5 : ℚ) ^ 3 / 24 + 5 * (5 : ℚ) ^ 2 / 24 +
      (5 : ℚ) / 16 * (-1 : ℚ) ^ 5 + 25 * (5 : ℚ) / 48)⌋ + 1 = (16 : ℤ) := by
    omega
  refine ⟨hval, h0, by omega, ?_⟩
  rw [h0, hval]
  omega

/-! ### 7. Discrepancy 7 — Corollaries 8.2 & 8.3 (L1011, L1018) -/

/-- For every even $k \ge 2$ (explicitly $k = 2$ and $k = 4$), the true count
`Nat.card (PDMPGDiffMPGClass k) = k / 2` exceeds `(k - 1) / 2` by $1$ because the equal-component
graph $K_{k/2} \sqcup K_{k/2}$ is included. -/
theorem counterexample_corollary_8_2_even :
    Nat.card (PDMPGDiffMPGClass 2) = 1 ∧ Nat.card (PDMPGDiffMPGClass 2) ≠ (2 - 1) / 2 ∧
      Nat.card (PDMPGDiffMPGClass 4) = 2 ∧ Nat.card (PDMPGDiffMPGClass 4) ≠ (4 - 1) / 2 ∧
      ∀ k : ℕ, 2 ≤ k → Even k → Nat.card (PDMPGDiffMPGClass k) ≠ (k - 1) / 2 := by
  refine ⟨by rw [card_pdmpgDiffMPGClass], by rw [card_pdmpgDiffMPGClass]; omega,
    by rw [card_pdmpgDiffMPGClass], by rw [card_pdmpgDiffMPGClass]; omega,
    fun k hk ⟨m, hm⟩ ↦ ?_⟩
  rw [card_pdmpgDiffMPGClass]
  omega

/-- At $k = 2$, `Nat.card (MCPGDiffMPGClass 2) = 1 ≠ (2 - 1) / 2`, and for every even $k \ge 4$
(explicitly $k = 4$, witnessing $B_{2,2}$), the true count
`Nat.card (MCPGDiffMPGClass k) = k / 2 - 1` exceeds `(k - 1) / 2 - 1` by $1$. -/
theorem counterexample_corollary_8_3_even :
    Nat.card (MCPGDiffMPGClass 2) = 1 ∧ Nat.card (MCPGDiffMPGClass 2) ≠ (2 - 1) / 2 ∧
      Nat.card (MCPGDiffMPGClass 4) = 1 ∧ Nat.card (MCPGDiffMPGClass 4) ≠ (4 - 1) / 2 - 1 ∧
      ∀ k : ℕ, 4 ≤ k → Even k → Nat.card (MCPGDiffMPGClass k) ≠ (k - 1) / 2 - 1 := by
  refine ⟨card_mcpgDiffMPGClass_of_two_or_three (Or.inl rfl),
    by rw [card_mcpgDiffMPGClass_of_two_or_three (Or.inl rfl)]; omega,
    by rw [card_mcpgDiffMPGClass_of_four_le (by omega)],
    by rw [card_mcpgDiffMPGClass_of_four_le (by omega)]; omega,
    fun k hk ⟨m, hm⟩ ↦ ?_⟩
  rw [card_mcpgDiffMPGClass_of_four_le hk]
  omega

/-! ### 8. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- `wagnerComplGraph` simultaneously satisfies `IsMPG`, `IsMCPG`, `IsPDMPG`,
`IsSolvablePrimeGraph`, `ediam = 2`, `IsHamiltonian`, `chromaticNumber compl = 3`,
`IsBaseGraph`, and `¬ IsReseminant`. -/
theorem witness_non_reseminant_mpg_eight :
    IsMPG wagnerComplGraph ∧ IsMCPG wagnerComplGraph ∧ IsPDMPG wagnerComplGraph ∧
      IsSolvablePrimeGraph wagnerComplGraph ∧ wagnerComplGraph.ediam = 2 ∧
      wagnerComplGraph.IsHamiltonian ∧ wagnerComplGraphᶜ.chromaticNumber = 3 ∧
      IsBaseGraph wagnerComplGraph ∧ ¬ IsReseminant wagnerComplGraph :=
  ⟨isMPG_wagnerComplGraph, isMPG_wagnerComplGraph.isMCPG,
    (isMPG_iff_isPDMPG_and_connected _).mp isMPG_wagnerComplGraph |>.1,
    isMPG_wagnerComplGraph.isSolvablePrimeGraph,
    ediam_eq_two_of_isMPG isMPG_wagnerComplGraph,
    isHamiltonian_of_isMPG isMPG_wagnerComplGraph,
    chromaticNumber_compl_eq_three_of_isMPG isMPG_wagnerComplGraph,
    isBaseGraph_wagnerComplGraph, not_isReseminant_wagnerComplGraph⟩

/-- `diameterTwoCounterexample` is a connected solvable prime graph strictly containing $B_{3,2}$
that satisfies `HasSharedBridgeSpanning _ 3 2` and is not Hamiltonian. -/
theorem witness_non_hamiltonian_non_bridge :
    diameterTwoCounterexample.Connected ∧ IsSolvablePrimeGraph diameterTwoCounterexample ∧
      HasSharedBridgeSpanning diameterTwoCounterexample 3 2 ∧
      ¬ diameterTwoCounterexample.IsHamiltonian := by
  have h46 := counterexample_lemma_4_6_converse
  have hbridge : HasSharedBridgeSpanning diameterTwoCounterexample 3 2 := by
    rw [hasSharedBridgeSpanning_iff]
    let e : (Fin 3 ⊕ Fin 2) ≃ Fin 5 :=
      { toFun := fun x ↦ match x with
          | .inl ⟨0, _⟩ => 0
          | .inl ⟨1, _⟩ => 3
          | .inl ⟨2, _⟩ => 4
          | .inr ⟨0, _⟩ => 1
          | .inr ⟨1, _⟩ => 2
        invFun := fun i ↦ match i with
          | ⟨0, _⟩ => .inl 0
          | ⟨1, _⟩ => .inr 0
          | ⟨2, _⟩ => .inr 1
          | ⟨3, _⟩ => .inl 1
          | ⟨4, _⟩ => .inl 2
        left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    refine ⟨e, fun x y hxy ↦ ?_, Or.inl fun i j hij ↦ ?_⟩
    · rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
        simp_all [e]
    · fin_cases i <;> fin_cases j <;> simp_all [e]
  have hnotHam : ¬ diameterTwoCounterexample.IsHamiltonian := by
    rw [not_isHamiltonian_iff_of_isSolvablePrimeGraph_four_le (by simp) h46.2.1]
    exact Or.inr ⟨3, 2, by omega, by omega, hbridge⟩
  exact ⟨h46.1, h46.2.1, hbridge, hnotHam⟩

/-- Both $B_{2,2}$ (`IsMCPG`) and $C_5$ (`IsMPG`) are self-complementary, and the number of
reseminant isomorphism classes on `n + 5` vertices equals `1, 1, 3, 16` at `n = 0, 1, 2, 5`. -/
theorem witness_self_complementary_and_reseminant_values :
    IsMCPG (completeBridgeGraph 2 2) ∧ (completeBridgeGraph 2 2).IsSelfComplementary ∧
      IsMPG (cycleGraph 5) ∧ (cycleGraph 5).IsSelfComplementary ∧
      Nat.card (ReseminantIsoClass (cycleGraph 5) 0) = 1 ∧
      Nat.card (ReseminantIsoClass (cycleGraph 5) 1) = 1 ∧
      Nat.card (ReseminantIsoClass (cycleGraph 5) 2) = 3 ∧
      Nat.card (ReseminantIsoClass (cycleGraph 5) 5) = 16 := by
  refine ⟨(isMCPG_completeBridgeGraph_iff (by omega) (by omega)).mpr (Or.inl ⟨by omega, by omega⟩),
    isSelfComplementary_completeBridgeGraph_two_two,
    isMPG_cycleGraph_five, isSelfComplementary_cycleGraph_five, ?_, ?_, ?_, ?_⟩
  · rw [card_reseminantIsoClass_even_dvd_five (by omega) (by omega)]; decide
  · rw [card_reseminantIsoClass_odd_not_dvd_five (by omega) (by omega)]; decide
  · rw [card_reseminantIsoClass_even_not_dvd_five (by omega) (by omega)]; decide
  · rw [card_reseminantIsoClass_odd_dvd_five (by omega) (by omega)]; decide

end Papers.arxiv_2011_10403
