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

public import Papers.arxiv_2012_08147.TournamentStepHelpers

/-!
# Complete Step Competition Graph Classification for Tournaments (Theorem 5.1)

This module formalizes Theorem 5.1 (, quoting Ahn 1999 for the sinkless
cases) in Section 5 of `arXiv:2012.08147v1` (Ji-Hwan Jung, Suh-Ryung Kim, and Hyesun Yoon,
*On competition indices and periods of multipartite tournaments*), including exact repairs and
finite counterexample/missing-branch witnesses for the two source discrepancy:

1. **Part (i) — $2$-step competition graphs $C^2(D)$**:
   `stepCompetitionGraph_two_of_isTournament` classifies $C^2(D)$ for every tournament `D` of order
   `n ≥ 2` across all six score-sequence regimes (`s_0 = 0 ∧ s_1 = 1`, `s_0 = 0 ∧ s_1 ≥ 2`,
   `s_0 = 1 ∧ s_1 ≥ 2`, `s_0 = s_1 = 1 ∧ s_2 ≥ 2`, the missing `s_0 = s_1 = s_2 = 1` branch
   yielding $K_n - C_3$, and `s_0 ≥ 2`).
2. **Part (ii) — $3$-step competition graphs $C^3(D)$**:
   `stepCompetitionGraph_three_of_isTournament` classifies $C^3(D)$ for every sinkless tournament
   `D` of order `n ≥ 2`, separating `s_0 = s_1 = 1 ∧ s_2 = s_3 = 2` (yielding $K_n - P_2$) from
   `5 ≤ n ∧ s_0 = s_1 = 1 ∧ 2 ≤ s_2 ∧ (3 ≤ s_2 ∨ 3 ≤ s_3)` (yielding $K_n$).
3. **Part (iii) — $m$-step competition graphs $C^m(D)$ for $m \ge 4$**:
   `stepCompetitionGraph_of_four_le_of_isTournament` proves $C^m(D) = K_n$ whenever `s_1 ≥ 2` or
   `s_2 ≥ 2` and $C^m(D) = K_n - C_3$ whenever `s_0 = s_1 = s_2 = 1`.
4. **Source discrepancy witnesses and non-vacuity**:
   `ahn_tournament_part_one_missing_case_witness` on `Fin 4` (score sequence `(1, 1, 1, 3)` with
   $C^2(D) = K_4 - C_3$) and `ahn_tournament_part_two_counterexample` on `Fin 5` (score sequence
   `(1, 1, 2, 3, 3)` with $C^3(D) = K_5 \ne K_5 - P_2$).

## Main declarations

- `Papers.arxiv_2012_08147.stepCompetitionGraph_two_of_isTournament`
- `Papers.arxiv_2012_08147.stepCompetitionGraph_three_of_isTournament`
- `Papers.arxiv_2012_08147.stepCompetitionGraph_of_four_le_of_isTournament`
- `Papers.arxiv_2012_08147.ahn_tournament_part_one_missing_case_witness`
- `Papers.arxiv_2012_08147.ahn_tournament_part_two_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2012.08147v1`), Section 5,
   (lines 989–1014):
  `stepCompetitionGraph_two_of_isTournament`, `stepCompetitionGraph_three_of_isTournament`,
  `stepCompetitionGraph_of_four_le_of_isTournament`, `ahn_tournament_part_one_missing_case_witness`,
  `ahn_tournament_part_two_counterexample`.

## Source discrepancy

- In Section 5,  (lines 989–1014 of `arXiv:2012.08147v1`, quoting Ahn 1999
  for parts (ii)–(iii) as noted on line 1016):
  1. Part (i) omits the score regime $s_1 = s_2 = s_3 = 1$ (e.g., score sequence `(1, 1, 1, 3)` on
     `Fin 4`), where $C^2(D)$ is $K_n - C_3$; see `ahn_tournament_part_one_missing_case_witness`
     and `stepCompetitionGraph_two_of_isTournament`.
  2. Part (ii) states $C^3(D) = K_n - P_2$ whenever $s_1 = s_2 = 1$ and $s_3 \ge 2$, whereas on
     `Fin 5` with score sequence `(1, 1, 2, 3, 3)` one has $C^3(D) = K_5$ rather than
     $K_5 - P_2$; see `ahn_tournament_part_two_counterexample`. In general, under
     $s_1 = s_2 = 1$ and $s_3 \ge 2$ (which forces $n \ge 4$), $C^3(D) = K_n - P_2$ holds when
     $s_3 = s_4 = 2$, while $C^3(D) = K_n$ whenever $n \ge 5$ and $(s_3 \ge 3 \lor s_4 \ge 3)$;
     see `stepCompetitionGraph_three_of_isTournament`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2012_08147

section AhnTournamentClassification

variable {V : Type*} [Fintype V]

private lemma stepCompetitionGraph_two_of_s0_zero_s1_one {n : ℕ} {D : Digraph V}
    (hD : D.IsTournament) {e : Fin n ≃ V} (hn : 2 ≤ n)
    (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 0)
    (hs₁ : D.outDegree (e ⟨1, by omega⟩) = 1) :
    stepCompetitionGraph D 2 = cliqueOn ({e ⟨0, by omega⟩, e ⟨1, by omega⟩}ᶜ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hsink₀ : D.IsSink (e i₀) := Digraph.isSink_iff_outDegree_eq_zero.mpr hs₀
  obtain ⟨w₁, hw₁_set, hw₁_adj⟩ := outNeighborSet_eq_singleton_of_outDegree_eq_one hs₁
  have hw₁_eq : w₁ = e i₀ := by
    by_contra hne
    have hadj₀ : D.Adj (e i₁) (e i₀) :=
      (hD.adj_or_adj (e.injective.ne (by simp [i₀, i₁]))).resolve_right (hsink₀.not_adj _)
    exact hne (Set.mem_singleton_iff.mp (hw₁_set ▸ Digraph.mem_outNeighborSet_iff.mpr hadj₀)).symm
  subst hw₁_eq
  ext u v
  rw [stepCompetitionGraph_adj, cliqueOn_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, huw, hvw⟩
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · obtain ⟨z, huz, _⟩ := isStepPrey_two_iff.mp huw
        exact hsink₀.not_adj z huz
      · have hz := (isStepPrey_two_unique_of_outNeighborSet_eq_singleton hw₁_set).mp huw
        exact hsink₀.not_adj w hz
    · rintro (rfl | rfl)
      · obtain ⟨z, hvz, _⟩ := isStepPrey_two_iff.mp hvw
        exact hsink₀.not_adj z hvz
      · have hz := (isStepPrey_two_unique_of_outNeighborSet_eq_singleton hw₁_set).mp hvw
        exact hsink₀.not_adj w hz
  · rintro ⟨hu_mem, hv_mem⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hu_mem hv_mem
    have hu_adj₁ : D.Adj u (e i₁) :=
      adj_of_outNeighborSet_eq_singleton hD hw₁_set hu_mem.2 hu_mem.1
    have hv_adj₁ : D.Adj v (e i₁) :=
      adj_of_outNeighborSet_eq_singleton hD hw₁_set hv_mem.2 hv_mem.1
    exact ⟨e i₀, isStepPrey_two_iff.mpr ⟨e i₁, hu_adj₁, hw₁_adj⟩,
      isStepPrey_two_iff.mpr ⟨e i₁, hv_adj₁, hw₁_adj⟩⟩

private lemma stepCompetitionGraph_two_of_s0_zero_s1_ge_two {n : ℕ} {D : Digraph V}
    (hD : D.IsTournament) {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn : 2 ≤ n)
    (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 0)
    (hs₁ : 2 ≤ D.outDegree (e ⟨1, by omega⟩)) :
    stepCompetitionGraph D 2 = cliqueOn ({e ⟨0, by omega⟩}ᶜ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hsink₀ : D.IsSink (e i₀) := Digraph.isSink_iff_outDegree_eq_zero.mpr hs₀
  have hdeg_two : ∀ x : V, x ≠ e i₀ → 2 ≤ D.outDegree x := fun x hx ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : j.1 ≠ 0 := Fin.val_ne_of_ne fun heq ↦ hx (congrArg e heq)
    exact hs₁.trans (he (Fin.le_iff_val_le_val.mpr (show 1 ≤ j.1 by omega)))
  ext u v
  rw [stepCompetitionGraph_adj, cliqueOn_adj]
  refine and_congr_right fun huv ↦ ⟨?_, ?_⟩
  · rintro ⟨_, huw, hvw⟩
    refine ⟨fun hu₀ ↦ ?_, fun hv₀ ↦ ?_⟩
    · subst hu₀; obtain ⟨z, huz, _⟩ := isStepPrey_two_iff.mp huw; exact hsink₀.not_adj z huz
    · subst hv₀; obtain ⟨z, hvz, _⟩ := isStepPrey_two_iff.mp hvw; exact hsink₀.not_adj z hvz
  · rintro ⟨hu₀, hv₀⟩
    exact (stepCompetitionGraph_two_adj_of_two_le_outDegree hD huv
      (hdeg_two u hu₀) (hdeg_two v hv₀)).2

private lemma stepCompetitionGraph_two_of_s0_one_s1_ge_two {n : ℕ} {D : Digraph V}
    (hD : D.IsTournament) {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn : 2 ≤ n)
    (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 1)
    (hs₁ : 2 ≤ D.outDegree (e ⟨1, by omega⟩)) :
    stepCompetitionGraph D 2 = ⊤ ∨
      (∃ f : Fin 2 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 2) f) ∨
      (∃ f : Fin 3 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 3) f) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hdeg_two : ∀ x : V, x ≠ e i₀ → 2 ≤ D.outDegree x := fun x hx ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : j.1 ≠ 0 := Fin.val_ne_of_ne fun heq ↦ hx (congrArg e heq)
    exact hs₁.trans (he (Fin.le_iff_val_le_val.mpr (show 1 ≤ j.1 by omega)))
  obtain ⟨y, hy_set, hy_adj⟩ := outNeighborSet_eq_singleton_of_outDegree_eq_one hs₀
  have hy_deg : 2 ≤ D.outDegree y := hdeg_two y (hD.isLoopless.ne_of_adj hy_adj).symm
  let M : Set V := {x : V | x ≠ e i₀ ∧ ¬ (stepCompetitionGraph D 2).Adj (e i₀) x}
  have hM_le : M.ncard ≤ 2 := by
    by_contra hgt
    obtain ⟨x₁, x₂, x₃, hx₁M, hx₂M, hx₃M, h12, h13, h23⟩ :=
      (Set.two_lt_ncard_iff (Set.toFinite _)).mp (by omega : 2 < M.ncard)
    exact not_three_not_adj_stepCompetitionGraph_two_of_outDegree_eq_one hD hy_set hy_deg
      hx₁M.1 hx₂M.1 hx₃M.1 h12 h13 h23 hx₁M.2 hx₂M.2 hx₃M.2
  have hadj_other : ∀ u v : V, u ≠ v → u ≠ e i₀ → v ≠ e i₀ →
      (stepCompetitionGraph D 2).Adj u v := fun u v huv hu hv ↦
    stepCompetitionGraph_two_adj_of_two_le_outDegree hD huv (hdeg_two u hu) (hdeg_two v hv)
  interval_cases hM_card : M.ncard
  · left
    have hM_empty : M = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hM_card
    ext u v; simp only [SimpleGraph.top_adj]; refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
    by_cases hu : u = e i₀
    · subst hu; by_contra hnot; have hvm : v ∈ M := ⟨huv.symm, hnot⟩; rwa [hM_empty] at hvm
    · by_cases hv : v = e i₀
      · subst hv; by_contra hnot
        have hum : u ∈ M := ⟨huv, fun h ↦ hnot h.symm⟩; rwa [hM_empty] at hum
      · exact hadj_other u v huv hu hv
  · right; left
    obtain ⟨x₁, hx₁_eq⟩ := Set.ncard_eq_one.mp hM_card
    have hx₁M : x₁ ∈ M := hx₁_eq.symm ▸ Set.mem_singleton x₁
    refine topMinusCopy_pathGraph_two_eq hx₁M.1.symm (stepCompetitionGraph D 2) fun u v ↦ ?_
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨huv, hnot_pair⟩ ↦ ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [hx₁M.2 hadj, hx₁M.2 hadj.symm]
    · by_cases hu : u = e i₀
      · subst hu; by_contra hnot
        exact hnot_pair (.inl ⟨rfl, Set.mem_singleton_iff.mp (hx₁_eq ▸ (⟨huv.symm, hnot⟩ : v ∈ M))⟩)
      · by_cases hv : v = e i₀
        · subst hv; by_contra hnot
          exact hnot_pair (.inr ⟨Set.mem_singleton_iff.mp
            (hx₁_eq ▸ (⟨huv, fun hs ↦ hnot hs.symm⟩ : u ∈ M)), rfl⟩)
        · exact hadj_other u v huv hu hv
  · right; right
    obtain ⟨x₁, x₂, hx₁₂, hx_eq⟩ := Set.ncard_eq_two.mp hM_card
    have hx₁M : x₁ ∈ M := hx_eq.symm ▸ Set.mem_insert x₁ {x₂}
    have hx₂M : x₂ ∈ M := hx_eq.symm ▸ Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂)
    refine topMinusCopy_pathGraph_three_eq hx₁M.1 hx₁₂ hx₂M.1.symm
      (stepCompetitionGraph D 2) fun u v ↦ ?_
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨huv, hnot_path⟩ ↦ ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hx₁M.2 hadj.symm, hx₁M.2 hadj, hx₂M.2 hadj, hx₂M.2 hadj.symm]
    · by_cases hu : u = e i₀
      · subst hu; by_contra hnot
        have hvM : v ∈ M := ⟨huv.symm, hnot⟩
        rw [hx_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hvM
        rcases hvM with rfl | rfl
        exacts [hnot_path (.inr (.inl ⟨rfl, rfl⟩)), hnot_path (.inr (.inr (.inl ⟨rfl, rfl⟩)))]
      · by_cases hv : v = e i₀
        · subst hv; by_contra hnot
          have huM : u ∈ M := ⟨huv, fun hs ↦ hnot hs.symm⟩
          rw [hx_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at huM
          rcases huM with rfl | rfl
          exacts [hnot_path (.inl ⟨rfl, rfl⟩), hnot_path (.inr (.inr (.inr ⟨rfl, rfl⟩)))]
        · exact hadj_other u v huv hu hv

private lemma stepCompetitionGraph_two_of_s0_s1_one_s2_ge_two_aux {D : Digraph V}
    (hD : D.IsTournament) {a b y : V} (hab_ne : a ≠ b) (hby_ne : b ≠ y) (hay_ne : a ≠ y)
    (ha_set : D.outNeighborSet a = {b}) (hy_set : D.outNeighborSet b = {y})
    (hby_adj : D.Adj b y) (hdeg_two' : ∀ x : V, x ≠ a → x ≠ b → 2 ≤ D.outDegree x)
    (hnot_ab : ¬ (stepCompetitionGraph D 2).Adj a b)
    (hnot_ay : ¬ (stepCompetitionGraph D 2).Adj a y)
    (hadj_ax : ∀ x : V, x ≠ a → x ≠ b → x ≠ y → (stepCompetitionGraph D 2).Adj a x)
    (hadj_by : (stepCompetitionGraph D 2).Adj b y)
    (hadj_out : ∀ u v : V, u ≠ v → u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      (stepCompetitionGraph D 2).Adj u v) :
    (∃ f : Fin 3 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 3) f) ∨
      (∃ f : Fin 4 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 4) f) := by
  have hy_deg : 2 ≤ D.outDegree y := hdeg_two' y hay_ne.symm hby_ne.symm
  by_cases hex_x : ∃ x : V, x ≠ a ∧ x ≠ b ∧ x ≠ y ∧ ¬ (stepCompetitionGraph D 2).Adj b x
  · right
    obtain ⟨x₀, hx₀a, hx₀b, hx₀y, hnot_bx₀⟩ := hex_x
    have hx₀_uniq : ∀ x : V, x ≠ a → x ≠ b → x ≠ y →
        ¬ (stepCompetitionGraph D 2).Adj b x → x = x₀ := fun x hxa hxb hxy hnx ↦
      unique_not_adj_stepCompetitionGraph_two_outside_triple hD ha_set hy_set hy_deg
        hxa hxb hx₀a hx₀b hnx hnot_bx₀
    refine topMinusCopy_pathGraph_four_eq hay_ne.symm hby_ne.symm hx₀y.symm hab_ne hx₀a.symm
      hx₀b.symm (stepCompetitionGraph D 2) fun u v ↦ ?_
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨huv, hnot_path⟩ ↦ ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hnot_ay hadj.symm, hnot_ay hadj, hnot_ab hadj, hnot_ab hadj.symm,
        hnot_bx₀ hadj, hnot_bx₀ hadj.symm]
    · by_cases hua : u = a
      · subst hua
        by_cases hvb : v = b
        · exact (hnot_path (.inr (.inr (.inl ⟨rfl, hvb⟩)))).elim
        · by_cases hvy : v = y
          · exact (hnot_path (.inr (.inl ⟨rfl, hvy⟩))).elim
          · exact hadj_ax v huv.symm hvb hvy
      · by_cases hva : v = a
        · subst hva
          by_cases hub : u = b
          · exact (hnot_path (.inr (.inr (.inr (.inl ⟨hub, rfl⟩))))).elim
          · by_cases huy : u = y
            · exact (hnot_path (.inl ⟨huy, rfl⟩)).elim
            · exact (hadj_ax u huv hub huy).symm
        · by_cases hub : u = b
          · subst hub
            by_cases hvy : v = y
            · exact hvy ▸ hadj_by
            · by_contra hnot
              exact hnot_path (.inr (.inr (.inr (.inr (.inl
                ⟨rfl, hx₀_uniq v hva huv.symm hvy hnot⟩)))))
          · by_cases hvb : v = b
            · subst hvb
              by_cases huy : u = y
              · exact huy ▸ hadj_by.symm
              · by_contra hnot
                exact hnot_path (.inr (.inr (.inr (.inr (.inr
                  ⟨hx₀_uniq u hua huv huy fun hs ↦ hnot hs.symm, rfl⟩)))))
            · exact hadj_out u v huv hua hub hva hvb
  · left
    push Not at hex_x
    refine topMinusCopy_pathGraph_three_eq hay_ne.symm hby_ne.symm hab_ne
      (stepCompetitionGraph D 2) fun u v ↦ ?_
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨huv, hnot_path⟩ ↦ ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hnot_ay hadj.symm, hnot_ay hadj, hnot_ab hadj, hnot_ab hadj.symm]
    · by_cases hua : u = a
      · subst hua
        by_cases hvb : v = b
        · exact (hnot_path (.inr (.inr (.inl ⟨rfl, hvb⟩)))).elim
        · by_cases hvy : v = y
          · exact (hnot_path (.inr (.inl ⟨rfl, hvy⟩))).elim
          · exact hadj_ax v huv.symm hvb hvy
      · by_cases hva : v = a
        · subst hva
          by_cases hub : u = b
          · exact (hnot_path (.inr (.inr (.inr ⟨hub, rfl⟩)))).elim
          · by_cases huy : u = y
            · exact (hnot_path (.inl ⟨huy, rfl⟩)).elim
            · exact (hadj_ax u huv hub huy).symm
        · by_cases hub : u = b
          · subst hub
            by_cases hvy : v = y
            · exact hvy ▸ hadj_by
            · exact hex_x v hva huv.symm hvy
          · by_cases hvb : v = b
            · subst hvb
              by_cases huy : u = y
              · exact huy ▸ hadj_by.symm
              · exact (hex_x u hua huv huy).symm
            · exact hadj_out u v huv hua hub hva hvb

private lemma stepCompetitionGraph_two_of_s0_s1_one_s2_ge_two {n : ℕ} {D : Digraph V}
    (hD : D.IsTournament) {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn₃ : 3 ≤ n)
    (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 1)
    (hs₁ : D.outDegree (e ⟨1, by omega⟩) = 1)
    (hs₂ : 2 ≤ D.outDegree (e ⟨2, by omega⟩)) :
    (∃ f : Fin 3 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 3) f) ∨
      (∃ f : Fin 4 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 4) f) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hdeg_two : ∀ x : V, x ≠ e i₀ → x ≠ e i₁ → 2 ≤ D.outDegree x := fun x hx₀ hx₁ ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : j.1 ≠ 0 := Fin.val_ne_of_ne fun heq ↦ hx₀ (congrArg e heq)
    have h1 : j.1 ≠ 1 := Fin.val_ne_of_ne fun heq ↦ hx₁ (congrArg e heq)
    exact hs₂.trans (he (Fin.le_iff_val_le_val.mpr (show 2 ≤ j.1 by omega)))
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
  have ha_prey : ∀ w : V, IsStepPrey D 2 a w ↔ w = y := fun w ↦ by
    rw [isStepPrey_two_unique_of_outNeighborSet_eq_singleton ha_set]
    exact ⟨fun hbw ↦ Set.mem_singleton_iff.mp (hy_set ▸ Digraph.mem_outNeighborSet_iff.mpr hbw),
      fun hwy ↦ hwy ▸ hby_adj⟩
  have hnot_ab : ¬ (stepCompetitionGraph D 2).Adj a b := by
    rintro ⟨-, w, haw, hbw⟩
    have hwy : w = y := (ha_prey w).mp haw
    subst hwy
    exact hD.isLoopless.not_adj_self w
      ((isStepPrey_two_unique_of_outNeighborSet_eq_singleton hy_set).mp hbw)
  have hnot_ay : ¬ (stepCompetitionGraph D 2).Adj a y := by
    rintro ⟨-, w, haw, hyw⟩
    have hwy : w = y := (ha_prey w).mp haw
    subst hwy
    obtain ⟨z, hyz, hzy⟩ := isStepPrey_two_iff.mp hyw
    exact hD.isOriented.not_adj_symm hyz hzy
  have hadj_ax : ∀ x : V, x ≠ a → x ≠ b → x ≠ y → (stepCompetitionGraph D 2).Adj a x :=
    fun x hxa hxb hxy ↦ ⟨hxa.symm, y, (ha_prey y).mpr rfl,
      isStepPrey_two_iff.mpr ⟨b, adj_of_outNeighborSet_eq_singleton hD hy_set hxb hxy, hby_adj⟩⟩
  have hadj_by : (stepCompetitionGraph D 2).Adj b y :=
    stepCompetitionGraph_two_adj_of_adj_of_two_le_outDegree hD hby_adj
      (hdeg_two' y hay_ne.symm hby_ne.symm)
  have hadj_out : ∀ u v : V, u ≠ v → u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      (stepCompetitionGraph D 2).Adj u v := fun u v huv hua hub hva hvb ↦
    stepCompetitionGraph_two_adj_of_two_le_outDegree hD huv
      (hdeg_two' u hua hub) (hdeg_two' v hva hvb)
  exact stepCompetitionGraph_two_of_s0_s1_one_s2_ge_two_aux hD hab_ne hby_ne hay_ne ha_set hy_set
    hby_adj hdeg_two' hnot_ab hnot_ay hadj_ax hadj_by hadj_out

/-- Complete classification of the `2`-step competition graph $C^2(D)$ of any tournament `D` of
order `n ≥ 2` with score-sequence labeling `e : Fin n ≃ V`. -/
theorem stepCompetitionGraph_two_of_isTournament {n : ℕ} {D : Digraph V} (hD : D.IsTournament)
    {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn : 2 ≤ n) :
    (D.outDegree (e ⟨0, by omega⟩) = 0 ∧ D.outDegree (e ⟨1, by omega⟩) = 1 →
      stepCompetitionGraph D 2 = cliqueOn ({e ⟨0, by omega⟩, e ⟨1, by omega⟩}ᶜ)) ∧
    (D.outDegree (e ⟨0, by omega⟩) = 0 ∧ 2 ≤ D.outDegree (e ⟨1, by omega⟩) →
      stepCompetitionGraph D 2 = cliqueOn ({e ⟨0, by omega⟩}ᶜ)) ∧
    (D.outDegree (e ⟨0, by omega⟩) = 1 ∧ 2 ≤ D.outDegree (e ⟨1, by omega⟩) →
      stepCompetitionGraph D 2 = ⊤ ∨
        (∃ f : Fin 2 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 2) f) ∨
        (∃ f : Fin 3 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 3) f)) ∧
    (∀ hn₃ : 3 ≤ n,
      D.outDegree (e ⟨0, by omega⟩) = 1 ∧
        D.outDegree (e ⟨1, by omega⟩) = 1 ∧
        2 ≤ D.outDegree (e ⟨2, by omega⟩) →
      (∃ f : Fin 3 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 3) f) ∨
        (∃ f : Fin 4 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.pathGraph 4) f)) ∧
    (∀ hn₃ : 3 ≤ n,
      D.outDegree (e ⟨0, by omega⟩) = 1 ∧
        D.outDegree (e ⟨1, by omega⟩) = 1 ∧
        D.outDegree (e ⟨2, by omega⟩) = 1 →
      ∃ f : Fin 3 ↪ V, stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.cycleGraph 3) f) ∧
    (2 ≤ D.outDegree (e ⟨0, by omega⟩) → stepCompetitionGraph D 2 = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hs₀, hs₁⟩
    exact stepCompetitionGraph_two_of_s0_zero_s1_one hD hn hs₀ hs₁
  · rintro ⟨hs₀, hs₁⟩
    exact stepCompetitionGraph_two_of_s0_zero_s1_ge_two hD he hn hs₀ hs₁
  · rintro ⟨hs₀, hs₁⟩
    exact stepCompetitionGraph_two_of_s0_one_s1_ge_two hD he hn hs₀ hs₁
  · intro hn₃ ⟨hs₀, hs₁, hs₂⟩
    exact stepCompetitionGraph_two_of_s0_s1_one_s2_ge_two hD he hn₃ hs₀ hs₁ hs₂
  · intro hn₃ ⟨hs₀, hs₁, hs₂⟩
    exact stepCompetitionGraph_eq_topMinusCopy_cycleGraph_three_of_three_ones hD hn₃
      hs₀ hs₁ hs₂ le_rfl
  · intro hs₀
    have hdeg_two : ∀ x : V, 2 ≤ D.outDegree x := fun x ↦ by
      obtain ⟨j, rfl⟩ := e.surjective x
      exact hs₀.trans (he (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)))
    ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.ne, fun huv ↦
      stepCompetitionGraph_two_adj_of_two_le_outDegree hD huv (hdeg_two u) (hdeg_two v)⟩

private lemma stepCompetitionGraph_three_of_s0_one_s1_ge_two {n : ℕ} {D : Digraph V}
    (hD : D.IsTournament) {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn : 2 ≤ n)
    (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 1)
    (hs₁ : 2 ≤ D.outDegree (e ⟨1, by omega⟩)) :
    stepCompetitionGraph D 3 = ⊤ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hsinkless : ∀ x : V, ¬ D.IsSink x := fun x hx ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : D.outDegree (e j) = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hx
    have h1 : 1 ≤ D.outDegree (e i₀) := by have h' : D.outDegree (e i₀) = 1 := hs₀; omega
    have hge : 1 ≤ D.outDegree (e j) := h1.trans (he (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)))
    omega
  have hdeg_two : ∀ x : V, x ≠ e i₀ → 2 ≤ D.outDegree x := fun x hx ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : j.1 ≠ 0 := Fin.val_ne_of_ne fun heq ↦ hx (congrArg e heq)
    exact hs₁.trans (he (Fin.le_iff_val_le_val.mpr (show 1 ≤ j.1 by omega)))
  obtain ⟨y, hy_set, hy_adj⟩ := outNeighborSet_eq_singleton_of_outDegree_eq_one hs₀
  have hy_deg : 2 ≤ D.outDegree y := hdeg_two y (hD.isLoopless.ne_of_adj hy_adj).symm
  have hadj3_v : ∀ x : V, x ≠ e i₀ → (stepCompetitionGraph D 3).Adj (e i₀) x := by
    intro x hx
    by_cases h2 : (stepCompetitionGraph D 2).Adj (e i₀) x
    · exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega) h2
    · have hadj_vy : (stepCompetitionGraph D 2).Adj (e i₀) y :=
        stepCompetitionGraph_two_adj_of_adj_of_two_le_outDegree hD hy_adj hy_deg
      have hxy : x ≠ y := fun heq ↦ h2 (heq ▸ hadj_vy)
      have hxv_adj : D.Adj x (e i₀) := adj_of_outNeighborSet_eq_singleton hD hy_set hx hxy
      have hy_ncard : 2 ≤ (D.outNeighborSet y).ncard := by rwa [← D.outDegree_eq_ncard]
      obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (D.outNeighborSet y).ncard)
      rw [Digraph.mem_outNeighborSet_iff] at hw₁ hw₂
      rcases hD.adj_or_adj hw_ne with hw₁₂ | hw₂₁
      · exact ⟨hx.symm, w₂, isStepPrey_three_iff.mpr ⟨y, w₁, hy_adj, hw₁, hw₁₂⟩,
          isStepPrey_three_iff.mpr ⟨e i₀, y, hxv_adj, hy_adj, hw₂⟩⟩
      · exact ⟨hx.symm, w₁, isStepPrey_three_iff.mpr ⟨y, w₂, hy_adj, hw₂, hw₂₁⟩,
          isStepPrey_three_iff.mpr ⟨e i₀, y, hxv_adj, hy_adj, hw₁⟩⟩
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  by_cases hu : u = e i₀
  · subst hu; exact hadj3_v v huv.symm
  · by_cases hv : v = e i₀
    · subst hv; exact (hadj3_v u huv).symm
    · exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
        (stepCompetitionGraph_two_adj_of_two_le_outDegree hD huv (hdeg_two u hu) (hdeg_two v hv))

private lemma adj3_ay_of_s2_or_s3_ge_three {D : Digraph V} (hD : D.IsTournament)
    {a b y w₀ : V} (hab_ne : a ≠ b) (hay_ne : a ≠ y) (hby_ne : b ≠ y)
    (hw₀a : w₀ ≠ a) (hw₀b : w₀ ≠ b) (hw₀y : w₀ ≠ y)
    (ha_set : D.outNeighborSet a = {b}) (hy_set : D.outNeighborSet b = {y})
    (hab_adj : D.Adj a b) (hby_adj : D.Adj b y) (hya_adj : D.Adj y a)
    (hyw₀ : D.Adj y w₀) (hw₀a_adj : D.Adj w₀ a)
    (hdeg_y_or_w₀ : 3 ≤ D.outDegree y ∨ 3 ≤ D.outDegree w₀) :
    (stepCompetitionGraph D 3).Adj a y := by
  rcases hdeg_y_or_w₀ with hy3 | hw₀_deg3
  · have hncard_minus : 2 ≤ (D.outNeighborSet y \ {a}).ncard := by
      have hsub_a : ({a} : Set V) ⊆ D.outNeighborSet y := Set.singleton_subset_iff.mpr hya_adj
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub_a (Set.toFinite _)
      rw [Set.ncard_singleton, ← D.outDegree_eq_ncard] at hadd
      omega
    obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (D.outNeighborSet y \ {a}).ncard)
    rw [Set.mem_sdiff, Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff] at hz₁ hz₂
    have hz₁b : z₁ ≠ b := fun h ↦ hD.isOriented.not_adj_symm hby_adj (h ▸ hz₁.1)
    have hz₂b : z₂ ≠ b := fun h ↦ hD.isOriented.not_adj_symm hby_adj (h ▸ hz₂.1)
    rcases hD.adj_or_adj hz_ne with hz₁₂ | hz₂₁
    · exact ⟨hay_ne, a, isStepPrey_three_iff.mpr ⟨b, y, hab_adj, hby_adj, hya_adj⟩,
        isStepPrey_three_iff.mpr ⟨z₁, z₂, hz₁.1, hz₁₂,
          adj_of_outNeighborSet_eq_singleton hD ha_set hz₂.2 hz₂b⟩⟩
    · exact ⟨hay_ne, a, isStepPrey_three_iff.mpr ⟨b, y, hab_adj, hby_adj, hya_adj⟩,
        isStepPrey_three_iff.mpr ⟨z₂, z₁, hz₂.1, hz₂₁,
          adj_of_outNeighborSet_eq_singleton hD ha_set hz₁.2 hz₁b⟩⟩
  · have hsub_ab : ({a, b} : Set V) ⊆ D.outNeighborSet w₀ := by
      rintro z (rfl | rfl)
      exacts [hw₀a_adj, adj_of_outNeighborSet_eq_singleton hD hy_set hw₀b hw₀y]
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub_ab (Set.toFinite _)
    rw [Set.ncard_pair hab_ne, ← D.outDegree_eq_ncard] at hadd
    obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (by omega : 0 < (D.outNeighborSet w₀ \ {a, b}).ncard)
    rw [Set.mem_sdiff, Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hq
    exact ⟨hay_ne, a, isStepPrey_three_iff.mpr ⟨b, y, hab_adj, hby_adj, hya_adj⟩,
      isStepPrey_three_iff.mpr ⟨w₀, q, hyw₀, hq.1,
        adj_of_outNeighborSet_eq_singleton hD ha_set hq.2.1 hq.2.2⟩⟩

private lemma stepCompetitionGraph_three_of_s2_or_s3_ge_three {n : ℕ} {D : Digraph V}
    (hD : D.IsTournament) {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn₅ : 5 ≤ n)
    (hs₀ : D.outDegree (e ⟨0, by omega⟩) = 1)
    (hs₁ : D.outDegree (e ⟨1, by omega⟩) = 1)
    (hs₂ : 2 ≤ D.outDegree (e ⟨2, by omega⟩))
    (hbig : 3 ≤ D.outDegree (e ⟨2, by omega⟩) ∨ 3 ≤ D.outDegree (e ⟨3, by omega⟩)) :
    stepCompetitionGraph D 3 = ⊤ := by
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
  have hs₃_ge : 3 ≤ D.outDegree (e i₃) := by
    rcases hbig with hs₂₃ | hs₃
    exacts [hs₂₃.trans (he (Fin.le_iff_val_le_val.mpr (by decide : (2 : ℕ) ≤ 3))), hs₃]
  have hdeg_two : ∀ x : V, x ≠ e i₀ → x ≠ e i₁ → 2 ≤ D.outDegree x := fun x hx₀ hx₁ ↦ by
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : j.1 ≠ 0 := Fin.val_ne_of_ne fun heq ↦ hx₀ (congrArg e heq)
    have h1 : j.1 ≠ 1 := Fin.val_ne_of_ne fun heq ↦ hx₁ (congrArg e heq)
    exact hs₂.trans (he (Fin.le_iff_val_le_val.mpr (show 2 ≤ j.1 by omega)))
  have hdeg_three : ∀ x : V, x ≠ e i₀ → x ≠ e i₁ → x ≠ e i₂ → 3 ≤ D.outDegree x :=
    fun x hx₀ hx₁ hx₂ ↦ by
      obtain ⟨j, rfl⟩ := e.surjective x
      have h0 : j.1 ≠ 0 := Fin.val_ne_of_ne fun heq ↦ hx₀ (congrArg e heq)
      have h1 : j.1 ≠ 1 := Fin.val_ne_of_ne fun heq ↦ hx₁ (congrArg e heq)
      have h2 : j.1 ≠ 2 := Fin.val_ne_of_ne fun heq ↦ hx₂ (congrArg e heq)
      exact hs₃_ge.trans (he (Fin.le_iff_val_le_val.mpr (show 3 ≤ j.1 by omega)))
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
  have hya_adj : D.Adj y a := adj_of_outNeighborSet_eq_singleton hD ha_set hay_ne.symm hby_ne.symm
  have hex_yw : ∃ w : V, w ≠ a ∧ w ≠ b ∧ w ≠ y ∧ D.Adj y w := by
    have hy_deg : 2 ≤ D.outDegree y := hdeg_two' y hay_ne.symm hby_ne.symm
    rw [D.outDegree_eq_ncard] at hy_deg
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (D.outNeighborSet y).ncard)
    by_cases hw₁a : w₁ = a
    · exact ⟨w₂, fun h ↦ hw_ne (hw₁a.trans h.symm),
        fun h ↦ hD.isOriented.not_adj_symm hby_adj (h ▸ hw₂),
        (hD.isLoopless.ne_of_adj hw₂).symm, hw₂⟩
    · exact ⟨w₁, hw₁a, fun h ↦ hD.isOriented.not_adj_symm hby_adj (h ▸ hw₁),
        (hD.isLoopless.ne_of_adj hw₁).symm, hw₁⟩
  obtain ⟨w₀, hw₀a, hw₀b, hw₀y, hyw₀⟩ := hex_yw
  have hw₀a_adj : D.Adj w₀ a := adj_of_outNeighborSet_eq_singleton hD ha_set hw₀a hw₀b
  have hadj_ab3 : (stepCompetitionGraph D 3).Adj a b :=
    ⟨hab_ne, a, isStepPrey_three_iff.mpr ⟨b, y, hab_adj, hby_adj, hya_adj⟩,
      isStepPrey_three_iff.mpr ⟨y, w₀, hby_adj, hyw₀, hw₀a_adj⟩⟩
  have hdeg_y_or_w₀ : 3 ≤ D.outDegree y ∨ 3 ≤ D.outDegree w₀ := by
    by_cases hy3 : 3 ≤ D.outDegree y
    · exact .inl hy3
    · right
      have hy_eq_i₂ : y = e i₂ := by
        by_contra hne_y₂
        have hy_not : y ∉ ({e i₀, e i₁} : Set V) := by
          rw [← hab_pair]; simp [hay_ne.symm, hby_ne.symm]
        exact hy3 (hdeg_three y (fun h ↦ hy_not (.inl h)) (fun h ↦ hy_not (.inr h)) hne_y₂)
      have hw₀_not : w₀ ∉ ({e i₀, e i₁} : Set V) := by rw [← hab_pair]; simp [hw₀a, hw₀b]
      exact hdeg_three w₀ (fun h ↦ hw₀_not (.inl h)) (fun h ↦ hw₀_not (.inr h)) (hy_eq_i₂ ▸ hw₀y)
  have hadj_ay3 : (stepCompetitionGraph D 3).Adj a y :=
    adj3_ay_of_s2_or_s3_ge_three hD hab_ne hay_ne hby_ne hw₀a hw₀b hw₀y ha_set hy_set
      hab_adj hby_adj hya_adj hyw₀ hw₀a_adj hdeg_y_or_w₀
  have hadj_bx3 : ∀ x : V, x ≠ b → (stepCompetitionGraph D 3).Adj b x := fun x hxb ↦ by
    by_cases hxa : x = a
    · exact hxa ▸ hadj_ab3.symm
    · by_cases h2 : (stepCompetitionGraph D 2).Adj b x
      · exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega) h2
      · have hadj_by2 : (stepCompetitionGraph D 2).Adj b y :=
          stepCompetitionGraph_two_adj_of_adj_of_two_le_outDegree hD hby_adj
            (hdeg_two' y hay_ne.symm hby_ne.symm)
        have hxb_adj : D.Adj x b :=
          adj_of_outNeighborSet_eq_singleton hD hy_set hxb (fun h ↦ h2 (h ▸ hadj_by2))
        exact ⟨hxb.symm, a, isStepPrey_three_iff.mpr ⟨y, w₀, hby_adj, hyw₀, hw₀a_adj⟩,
          isStepPrey_three_iff.mpr ⟨b, y, hxb_adj, hby_adj, hya_adj⟩⟩
  have hadj_ax2 : ∀ x : V, x ≠ a → x ≠ b → x ≠ y → (stepCompetitionGraph D 2).Adj a x :=
    fun x hxa hxb hxy ↦ ⟨hxa.symm, y, isStepPrey_two_iff.mpr ⟨b, hab_adj, hby_adj⟩,
      isStepPrey_two_iff.mpr ⟨b, adj_of_outNeighborSet_eq_singleton hD hy_set hxb hxy, hby_adj⟩⟩
  ext u v; simp only [SimpleGraph.top_adj]; refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
  by_cases hua : u = a
  · subst hua
    by_cases hvb : v = b
    · exact hvb ▸ hadj_ab3
    · by_cases hvy : v = y
      · exact hvy ▸ hadj_ay3
      · exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
          (hadj_ax2 v huv.symm hvb hvy)
  · by_cases hva : v = a
    · subst hva
      by_cases hub : u = b
      · exact hub ▸ hadj_ab3.symm
      · by_cases huy : u = y
        · exact huy ▸ hadj_ay3.symm
        · exact (stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
            (hadj_ax2 u huv hub huy)).symm
    · by_cases hub : u = b
      · subst hub; exact hadj_bx3 v huv.symm
      · by_cases hvb : v = b
        · subst hvb; exact (hadj_bx3 u huv).symm
        · exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega)
            (stepCompetitionGraph_two_adj_of_two_le_outDegree hD huv
              (hdeg_two' u hua hub) (hdeg_two' v hva hvb))

/-- Complete characterization of the `3`-step competition graph $C^3(D)$ of any sinkless
tournament `D` of order `n ≥ 2` with score-sequence labeling `e : Fin n ≃ V`:
- if `s_0 = 1 ∧ 2 ≤ s_1` or `2 ≤ s_0`, then $C^3(D) = K_n$;
- if `3 ≤ n` and `s_0 = s_1 = s_2 = 1`, then $C^3(D) = K_n - C_3$;
- if `4 ≤ n`, `s_0 = s_1 = 1`, and `s_2 = s_3 = 2`, then $C^3(D) = K_n - P_2$;
- if `5 ≤ n`, `s_0 = s_1 = 1`, `2 ≤ s_2`, and `3 ≤ s_2 ∨ 3 ≤ s_3`, then $C^3(D) = K_n$. -/
theorem stepCompetitionGraph_three_of_isTournament {n : ℕ} {D : Digraph V} (hD : D.IsTournament)
    {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn : 2 ≤ n) :
    ((D.outDegree (e ⟨0, by omega⟩) = 1 ∧ 2 ≤ D.outDegree (e ⟨1, by omega⟩)) ∨
        2 ≤ D.outDegree (e ⟨0, by omega⟩) →
      stepCompetitionGraph D 3 = ⊤) ∧
    (∀ hn₃ : 3 ≤ n,
      D.outDegree (e ⟨0, by omega⟩) = 1 ∧
        D.outDegree (e ⟨1, by omega⟩) = 1 ∧
        D.outDegree (e ⟨2, by omega⟩) = 1 →
      ∃ f : Fin 3 ↪ V, stepCompetitionGraph D 3 = topMinusCopy (SimpleGraph.cycleGraph 3) f) ∧
    (∀ hn₄ : 4 ≤ n,
      D.outDegree (e ⟨0, by omega⟩) = 1 ∧
        D.outDegree (e ⟨1, by omega⟩) = 1 ∧
        D.outDegree (e ⟨2, by omega⟩) = 2 ∧
        D.outDegree (e ⟨3, by omega⟩) = 2 →
      ∃ f : Fin 2 ↪ V, stepCompetitionGraph D 3 = topMinusCopy (SimpleGraph.pathGraph 2) f) ∧
    (∀ hn₅ : 5 ≤ n,
      D.outDegree (e ⟨0, by omega⟩) = 1 ∧
        D.outDegree (e ⟨1, by omega⟩) = 1 ∧
        2 ≤ D.outDegree (e ⟨2, by omega⟩) ∧
        (3 ≤ D.outDegree (e ⟨2, by omega⟩) ∨ 3 ≤ D.outDegree (e ⟨3, by omega⟩)) →
      stepCompetitionGraph D 3 = ⊤) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (⟨hs₀, hs₁⟩ | hs₀)
    · exact stepCompetitionGraph_three_of_s0_one_s1_ge_two hD he hn hs₀ hs₁
    · have hs0_pos : 1 ≤ D.outDegree (e i₀) := by have h' : 2 ≤ D.outDegree (e i₀) := hs₀; omega
      have hsinkless : ∀ x : V, ¬ D.IsSink x := fun x hx ↦ by
        obtain ⟨j, rfl⟩ := e.surjective x
        have h0 : D.outDegree (e j) = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hx
        have hge : 1 ≤ D.outDegree (e j) :=
          hs0_pos.trans (he (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)))
        omega
      have htop2 := (stepCompetitionGraph_two_of_isTournament hD he hn).2.2.2.2.2 hs₀
      ext u v
      simp only [SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
      have hadj2 : (stepCompetitionGraph D 2).Adj u v := by simp [htop2, huv]
      exact stepCompetitionGraph_adj_of_two_le_of_sinkless hsinkless (by omega) hadj2
  · intro hn₃ ⟨hs₀, hs₁, hs₂⟩
    exact stepCompetitionGraph_eq_topMinusCopy_cycleGraph_three_of_three_ones hD hn₃
      hs₀ hs₁ hs₂ (by omega)
  · intro hn₄ ⟨hs₀, hs₁, hs₂, hs₃⟩
    exact (stepCompetitionGraph_three_and_four_of_s2_s3_eq_two hD he hn₄ hs₀ hs₁ hs₂ hs₃).1
  · intro hn₅ ⟨hs₀, hs₁, hs₂, hbig⟩
    exact stepCompetitionGraph_three_of_s2_or_s3_ge_three hD he hn₅ hs₀ hs₁ hs₂ hbig

/-- Complete characterization of the `m`-step competition graph $C^m(D)$ for all `m ≥ 4` on any
sinkless tournament `D` of order `n ≥ 2` with score-sequence labeling `e : Fin n ≃ V`:
- if `s_0 = 1 ∧ 2 ≤ s_1`, or `3 ≤ n ∧ s_0 = s_1 = 1 ∧ 2 ≤ s_2`, or `2 ≤ s_0`, then
  `stepCompetitionGraph D m = ⊤`;
- if `3 ≤ n` and `s_0 = s_1 = s_2 = 1`, then `stepCompetitionGraph D m` equals $K_n - C_3$. -/
theorem stepCompetitionGraph_of_four_le_of_isTournament {n : ℕ} {D : Digraph V}
    (hD : D.IsTournament) {e : Fin n ≃ V} (he : IsScoreSequence D e) (hn : 2 ≤ n)
    {m : ℕ} (hm : 4 ≤ m) :
    ((D.outDegree (e ⟨0, by omega⟩) = 1 ∧ 2 ≤ D.outDegree (e ⟨1, by omega⟩)) ∨
        (∃ hn₃ : 3 ≤ n,
          D.outDegree (e ⟨0, by omega⟩) = 1 ∧
            D.outDegree (e ⟨1, by omega⟩) = 1 ∧
            2 ≤ D.outDegree (e ⟨2, hn₃⟩)) ∨
        2 ≤ D.outDegree (e ⟨0, by omega⟩) →
      stepCompetitionGraph D m = ⊤) ∧
    (∀ hn₃ : 3 ≤ n,
      D.outDegree (e ⟨0, by omega⟩) = 1 ∧
        D.outDegree (e ⟨1, by omega⟩) = 1 ∧
        D.outDegree (e ⟨2, by omega⟩) = 1 →
      ∃ f : Fin 3 ↪ V, stepCompetitionGraph D m = topMinusCopy (SimpleGraph.cycleGraph 3) f) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hsinkless_of_s0 : 1 ≤ D.outDegree (e i₀) → ∀ x : V, ¬ D.IsSink x := by
    intro hs0 x hx
    obtain ⟨j, rfl⟩ := e.surjective x
    have h0 : D.outDegree (e j) = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hx
    have hge : 1 ≤ D.outDegree (e j) := hs0.trans (he (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)))
    omega
  have htop_of_top3 : 1 ≤ D.outDegree (e i₀) → stepCompetitionGraph D 3 = ⊤ →
      stepCompetitionGraph D m = ⊤ := by
    intro hs0 htop3
    have hle := stepCompetitionGraph_mono_of_forall_not_isSink (hsinkless_of_s0 hs0)
      (by omega : 1 ≤ 3) (by omega : 3 ≤ m)
    rw [htop3] at hle
    exact top_unique hle
  refine ⟨?_, fun hn₃ h111 ↦
    stepCompetitionGraph_eq_topMinusCopy_cycleGraph_three_of_three_ones hD hn₃
      h111.1 h111.2.1 h111.2.2 (by omega)⟩
  rintro (⟨hs0, hs1⟩ | ⟨hn₃, hs₀, hs₁, hs₂⟩ | hs0)
  · have hs0_pos : 1 ≤ D.outDegree (e i₀) := by have h' : D.outDegree (e i₀) = 1 := hs0; omega
    exact htop_of_top3 hs0_pos
      ((stepCompetitionGraph_three_of_isTournament hD he hn).1 (.inl ⟨hs0, hs1⟩))
  · have hn₄ : 4 ≤ n := by
      by_contra hlt4
      have hn_eq3 : n = 3 := by omega
      have hcardV : Fintype.card V = 3 := by simpa [hn_eq3] using (Fintype.card_congr e).symm
      have harc : ∑ v : V, D.outDegree v = 3 := by
        rw [D.sum_outDegree_eq_arcCount, hD.arcCount_eq_choose_two, hcardV]; decide
      have hsum_e : ∑ j : Fin n, D.outDegree (e j) = 3 :=
        (e.sum_comp (fun v ↦ D.outDegree v)).trans harc
      subst hn_eq3
      rw [Fin.sum_univ_three] at hsum_e
      change D.outDegree (e ⟨0, by decide⟩) + D.outDegree (e ⟨1, by decide⟩) +
        D.outDegree (e ⟨2, by decide⟩) = 3 at hsum_e
      omega
    have hs0_pos : 1 ≤ D.outDegree (e i₀) := by have h' : D.outDegree (e i₀) = 1 := hs₀; omega
    have hsinkless := hsinkless_of_s0 hs0_pos
    let i₃ : Fin n := ⟨3, by omega⟩
    by_cases h22 : D.outDegree (e ⟨2, hn₃⟩) = 2 ∧ D.outDegree (e i₃) = 2
    · have htop4 : stepCompetitionGraph D 4 = ⊤ :=
        (stepCompetitionGraph_three_and_four_of_s2_s3_eq_two hD he hn₄ hs₀ hs₁ h22.1 h22.2).2
      have hle := stepCompetitionGraph_mono_of_forall_not_isSink hsinkless (by omega : 1 ≤ 4) hm
      rw [htop4] at hle
      exact top_unique hle
    · have hor3 : 3 ≤ D.outDegree (e ⟨2, hn₃⟩) ∨ 3 ≤ D.outDegree (e i₃) := by
        have hmono23 : D.outDegree (e ⟨2, hn₃⟩) ≤ D.outDegree (e i₃) :=
          he (Fin.le_iff_val_le_val.mpr (by decide : (2 : ℕ) ≤ 3))
        omega
      have hn₅ : 5 ≤ n := by
        by_contra hlt5
        have hn_eq4 : n = 4 := by omega
        have hcardV : Fintype.card V = 4 := by simpa [hn_eq4] using (Fintype.card_congr e).symm
        have harc : ∑ v : V, D.outDegree v = 6 := by
          rw [D.sum_outDegree_eq_arcCount, hD.arcCount_eq_choose_two, hcardV]; decide
        have hsum_e : ∑ j : Fin n, D.outDegree (e j) = 6 :=
          (e.sum_comp (fun v ↦ D.outDegree v)).trans harc
        have hs₃_ge : 3 ≤ D.outDegree (e i₃) := by
          rcases hor3 with h | h
          exacts [h.trans (he (Fin.le_iff_val_le_val.mpr (by decide : (2 : ℕ) ≤ 3))), h]
        subst hn_eq4
        rw [Fin.sum_univ_four] at hsum_e
        change D.outDegree (e ⟨0, by decide⟩) + D.outDegree (e ⟨1, by decide⟩) +
          D.outDegree (e ⟨2, by decide⟩) + D.outDegree (e ⟨3, by decide⟩) = 6 at hsum_e
        change 3 ≤ D.outDegree (e ⟨3, by decide⟩) at hs₃_ge
        omega
      exact htop_of_top3 hs0_pos
        ((stepCompetitionGraph_three_of_isTournament hD he hn).2.2.2 hn₅ ⟨hs₀, hs₁, hs₂, hor3⟩)
  · have hs0_pos : 1 ≤ D.outDegree (e i₀) := by have h' : 2 ≤ D.outDegree (e i₀) := hs0; omega
    exact htop_of_top3 hs0_pos
      ((stepCompetitionGraph_three_of_isTournament hD he hn).1 (.inr hs0))

end AhnTournamentClassification

section DiscrepancyAndWitnesses

/-- Finite tournament witness on `Fin 4` with score sequence `(1, 1, 1, 3)` (generated by a
directed `3`-cycle `0 → 1 → 2 → 0` beaten by `3`), showing that when `s_0 = s_1 = s_2 = 1` the
`2`-step competition graph is $K_4 - C_3$. -/
theorem ahn_tournament_part_one_missing_case_witness :
    ∃ (D : Digraph (Fin 4)) (e : Fin 4 ≃ Fin 4),
      D.IsTournament ∧ IsScoreSequence D e ∧
        D.outDegree (e 0) = 1 ∧ D.outDegree (e 1) = 1 ∧
        D.outDegree (e 2) = 1 ∧ D.outDegree (e 3) = 3 ∧
        ∃ f : Fin 3 ↪ Fin 4,
          stepCompetitionGraph D 2 = topMinusCopy (SimpleGraph.cycleGraph 3) f := by
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v ≠ 3)⟩
  have hD : D.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun v hv ↦ by fin_cases v <;> simp [D] at hv, fun u v hne ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [D] at hne ⊢
  have hdeg : ∀ i : Fin 4, D.outDegree i = if i = 3 then 3 else 1 := by
    intro i
    rw [D.outDegree_eq_card_filter]
    fin_cases i <;> decide
  have he : IsScoreSequence D (Equiv.refl (Fin 4)) := by
    intro i j hij
    simp only [Equiv.refl_apply, hdeg]
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨D, Equiv.refl _, hD, he, by simp [hdeg], by simp [hdeg], by simp [hdeg], by simp [hdeg],
    (stepCompetitionGraph_two_of_isTournament hD he (by decide)).2.2.2.2.1 (by decide)
      ⟨by simp [hdeg], by simp [hdeg], by simp [hdeg]⟩⟩

/-- Finite tournament witness on `Fin 5` with score sequence `(1, 1, 2, 3, 3)` (`s_0 = s_1 = 1`
and `s_2 = 2 ≥ 2`) whose `3`-step competition graph is $K_5$ (`stepCompetitionGraph D 3 = ⊤`),
showing that `s_0 = s_1 = 1 ∧ 2 ≤ s_2` does not force $C^3(D) = K_n - P_2$. -/
theorem ahn_tournament_part_two_counterexample :
    ∃ (D : Digraph (Fin 5)) (e : Fin 5 ≃ Fin 5),
      D.IsTournament ∧ IsScoreSequence D e ∧
        D.outDegree (e 0) = 1 ∧ D.outDegree (e 1) = 1 ∧
        D.outDegree (e 2) = 2 ∧ D.outDegree (e 3) = 3 ∧ D.outDegree (e 4) = 3 ∧
        stepCompetitionGraph D 3 = ⊤ ∧
        ¬ ∃ f : Fin 2 ↪ Fin 5,
          stepCompetitionGraph D 3 = topMinusCopy (SimpleGraph.pathGraph 2) f := by
  let D : Digraph (Fin 5) :=
    ⟨fun u v ↦
      (u = 0 ∧ v = 1) ∨
      (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ (v = 0 ∨ v = 3)) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
      (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 2))⟩
  have hD : D.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun v hv ↦ by fin_cases v <;> simp [D] at hv, fun u v hne ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [D] at hne ⊢
  have hdeg0 : D.outDegree 0 = 1 := by rw [D.outDegree_eq_card_filter]; decide
  have hdeg1 : D.outDegree 1 = 1 := by rw [D.outDegree_eq_card_filter]; decide
  have hdeg2 : D.outDegree 2 = 2 := by rw [D.outDegree_eq_card_filter]; decide
  have hdeg3 : D.outDegree 3 = 3 := by rw [D.outDegree_eq_card_filter]; decide
  have hdeg4 : D.outDegree 4 = 3 := by rw [D.outDegree_eq_card_filter]; decide
  have he : IsScoreSequence D (Equiv.refl (Fin 5)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [Equiv.refl_apply, hdeg0, hdeg1, hdeg2, hdeg3, hdeg4] at hij ⊢
  have htop3 : stepCompetitionGraph D 3 = ⊤ :=
    (stepCompetitionGraph_three_of_isTournament hD he (by decide)).2.2.2 (by decide)
      ⟨by simpa using hdeg0, by simpa using hdeg1, by simp [hdeg2], .inr (by simp [hdeg3])⟩
  refine ⟨D, Equiv.refl _, hD, he, by simpa using hdeg0, by simpa using hdeg1,
    by simpa using hdeg2, by simpa using hdeg3, by simpa using hdeg4, htop3, ?_⟩
  rintro ⟨f, hf⟩
  rw [htop3] at hf
  have hadj : (⊤ : SimpleGraph (Fin 5)).Adj (f 0) (f 1) := f.injective.ne (by decide)
  rw [hf, topMinusCopy_adj] at hadj
  exact hadj.2 ⟨0, 1, by decide, rfl, rfl⟩

end DiscrepancyAndWitnesses

end Papers.arxiv_2012_08147
