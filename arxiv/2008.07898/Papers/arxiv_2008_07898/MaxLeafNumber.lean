module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MaxLeafSubdivision
public import Papers.arxiv_2008_07898.Defs
public import Papers.arxiv_2008_07898.DistanceToClusterMod

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# MESP Structural Theory for Maximum Leaf Number (Section 3.6 of arXiv:2008.07898)

This module formalizes the structural results of Subsection 3.6 of Kučera–Suchý
(`arXiv:2008.07898`, `main.tex:1083–1127`):
- Lemma `th:max-leaf-number-subdivision` (`maxLeafNumber_subdivision`, recalling
  `PaperLib.SimpleGraph.exists_simple_subdivision_card_lt_four_mul_maxLeafNum`).
- Lemma `th:max-leaf-number--p-from-pi` (`maxLeaf_unique_shortest_path`): for any `{s, t} ⊆ V`
  and `L ⊆ C`, there is at most one shortest `s`-`t` path `P` with `P ∩ C = L`.
- Corollary (`card_shortest_path_sets_le_maxLeaf`): at most `2^(4ℓ) · n²` distinct shortest paths.
- Operation-count bound for Theorem `thm:max-leaf` (`max_leaf_ops_bound`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Lemma `th:max-leaf-number-subdivision`, Uniqueness, and Counting Bound -/

/-- **Lemma `th:max-leaf-number-subdivision` (Bouland, `main.tex:1099–1102`)**:
every finite connected simple graph `G` on at least `2` vertices with maximum leaf number `ℓ` is a
subdivision of a connected simple graph `H` on a core subset `C ⊆ V` with `|C| < 4ℓ`. -/
theorem maxLeafNumber_subdivision {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hConn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ (C : Finset V) (H : SimpleGraph (C : Set V)),
      IsGraphSubdivision G (C : Set V) H ∧ H.Connected ∧ C.card < 4 * maxLeafNum G := by
  classical
  exact exists_simple_subdivision_card_lt_four_mul_maxLeafNum G hConn hcard

/-- In a simple path `r`, any two simple paths between the same endpoints whose edges lie in
`r.edges` must coincide. -/
private lemma unique_isPath_of_edges_subset_path {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (r : G.Walk x y), r.IsPath →
      ∀ {u v : V} (p₁ p₂ : G.Walk u v), p₁.IsPath → p₂.IsPath →
        (∀ e ∈ p₁.edges, e ∈ r.edges) → (∀ e ∈ p₂.edges, e ∈ r.edges) → p₁ = p₂ := by
  classical
  intro x y r hr
  induction r with
  | nil =>
    intro u v p₁ p₂ _ _ h1 h2
    cases p₁ with
    | nil =>
      cases p₂ with
      | nil => rfl
      | @cons _ w _ _ _ => exact absurd (h2 s(u, w) List.mem_cons_self) List.not_mem_nil
    | @cons _ w _ _ _ => exact absurd (h1 s(u, w) List.mem_cons_self) List.not_mem_nil
  | @cons x y z hxy r' ih =>
    have hr' : r'.IsPath := Walk.IsPath.of_cons hr
    have hx_not : x ∉ r'.support := (List.nodup_cons.mp hr.support_nodup).1
    have hnot_inc : ∀ e ∈ r'.edges, x ∉ e := fun e he hx => by
      have := Walk.mem_support_of_mem_edges he hx
      exact hx_not this
    have h_not_mem_r' : ∀ {a b : V} (p : G.Walk a b), p.IsPath →
        (∀ e ∈ p.edges, e ∈ (Walk.cons hxy r').edges) → a ≠ x → b ≠ x →
        ∀ e ∈ p.edges, e ∈ r'.edges := by
      intro a b p hp hsub ha hb
      -- Show `x ∉ p.support`, hence no edge of `p` is `s(x, y)`!
      have hx_not_p : x ∉ p.support := by
        intro hxp
        -- If `x` is an internal vertex of `p`, then `p` has two distinct edges incident to `x`!
        have h1 : (p.takeUntil x hxp).length ≥ 1 := by
          cases ht : p.takeUntil x hxp with
          | nil => exact (ha rfl).elim
          | cons _ _ => simp
        have h2 : (p.dropUntil x hxp).length ≥ 1 := by
          cases hd : p.dropUntil x hxp with
          | nil => exact (hb rfl).elim
          | cons _ _ => simp
        let p_in := (p.takeUntil x hxp).reverse
        cases hin : p_in with
        | nil =>
          have h0 : (p.takeUntil x hxp).length = 0 := by
            have := congrArg Walk.length hin
            simp only [p_in, Walk.length_reverse, Walk.length_nil] at this
            exact this
          omega
        | @cons _ w₁ _ hxw1 _ =>
          cases hout : p.dropUntil x hxp with
          | nil =>
            have h0 : (p.dropUntil x hxp).length = 0 := by
              have := congrArg Walk.length hout
              simp only [Walk.length_nil] at this
              exact this
            omega
          | @cons _ w₂ _ hxw2 _ =>
            have he1 : s(x, w₁) ∈ p.edges := by
              have hm : s(x, w₁) ∈ p_in.edges := by simp [hin]
              rw [Walk.edges_reverse, List.mem_reverse] at hm
              exact (Walk.edges_takeUntil_subset_edges p hxp) hm
            have he2 : s(x, w₂) ∈ p.edges := by
              have hm : s(x, w₂) ∈ (p.dropUntil x hxp).edges := by simp [hout]
              exact (Walk.edges_dropUntil_subset_edges p hxp) hm
            have hw1 : w₁ = y := by
              rcases List.mem_cons.mp (hsub _ he1) with heq | hr'e
              · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
                · exact h
                · exact (hxw1.ne h.symm).elim
              · exact (hnot_inc _ hr'e (Sym2.mem_iff.mpr (Or.inl rfl))).elim
            have hw2 : w₂ = y := by
              rcases List.mem_cons.mp (hsub _ he2) with heq | hr'e
              · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
                · exact h
                · exact (hxw2.ne h.symm).elim
              · exact (hnot_inc _ hr'e (Sym2.mem_iff.mpr (Or.inl rfl))).elim
            -- `w₁ = y = w₂` contradicts `p.IsPath`!
            have hnd := hp.support_nodup
            have hspec := congrArg Walk.support (Walk.take_spec p hxp)
            rw [Walk.support_append] at hspec; rw [← hspec] at hnd
            have hw1_in : w₁ ∈ (p.takeUntil x hxp).support := by
              have : w₁ ∈ p_in.support := by simp [hin]
              simpa [p_in, Walk.support_reverse] using this
            have hw2_in : w₂ ∈ (p.dropUntil x hxp).support.tail := by simp [hout]
            exact (List.nodup_append.mp hnd).2.2 w₁ hw1_in w₂ hw2_in (hw1.trans hw2.symm)
      intro e he
      rcases List.mem_cons.mp (hsub e he) with rfl | he'
      · exfalso; exact hx_not_p (Walk.mem_support_of_mem_edges he (Sym2.mem_iff.mpr (Or.inl rfl)))
      · exact he'
    intro u v p₁ p₂ hp₁ hp₂ hsub₁ hsub₂
    by_cases hu : u = x <;> by_cases hv : v = x
    · subst hu; subst hv
      cases p₁ with
      | nil =>
        cases p₂ with
        | nil => rfl
        | cons _ _ => simp at hp₂
      | cons _ _ => simp at hp₁
    · subst hu
      cases p₁ with
      | nil => exact (hv rfl).elim
      | @cons _ w₁ _ hxw1 q₁ =>
        cases p₂ with
        | nil => exact (hv rfl).elim
        | @cons _ w₂ _ hxw2 q₂ =>
          have hw1 : w₁ = y := by
            rcases List.mem_cons.mp (hsub₁ s(u, w₁) List.mem_cons_self) with heq | hr'e
            · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact (hxw1.ne h.symm).elim
            · exact (hnot_inc _ hr'e (Sym2.mem_iff.mpr (Or.inl rfl))).elim
          have hw2 : w₂ = y := by
            rcases List.mem_cons.mp (hsub₂ s(u, w₂) List.mem_cons_self) with heq | hr'e
            · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact (hxw2.ne h.symm).elim
            · exact (hnot_inc _ hr'e (Sym2.mem_iff.mpr (Or.inl rfl))).elim
          subst hw1; subst hw2
          have hq1_e : ∀ e ∈ q₁.edges, e ∈ r'.edges :=
            h_not_mem_r' q₁ (Walk.IsPath.of_cons hp₁)
              (fun e he => hsub₁ e (List.mem_cons_of_mem _ he))
              (fun h => (List.nodup_cons.mp hp₁.support_nodup).1 (h ▸ Walk.start_mem_support q₁)) hv
          have hq2_e : ∀ e ∈ q₂.edges, e ∈ r'.edges :=
            h_not_mem_r' q₂ (Walk.IsPath.of_cons hp₂)
              (fun e he => hsub₂ e (List.mem_cons_of_mem _ he))
              (fun h => (List.nodup_cons.mp hp₂.support_nodup).1 (h ▸ Walk.start_mem_support q₂)) hv
          rw [ih hr' q₁ q₂ (Walk.IsPath.of_cons hp₁) (Walk.IsPath.of_cons hp₂) hq1_e hq2_e]
    · subst hv
      have hrev := ih hr' p₁.reverse p₂.reverse
      -- Apply the `u = x, v ≠ x` case to `p₁.reverse` and `p₂.reverse`!
      have hrev1 : ∀ e ∈ p₁.reverse.edges, e ∈ (Walk.cons hxy r').edges := fun e he => by
        rw [Walk.edges_reverse, List.mem_reverse] at he; exact hsub₁ e he
      have hrev2 : ∀ e ∈ p₂.reverse.edges, e ∈ (Walk.cons hxy r').edges := fun e he => by
        rw [Walk.edges_reverse, List.mem_reverse] at he; exact hsub₂ e he
      have hr_eq : p₁.reverse = p₂.reverse := by
        cases hr1 : p₁.reverse with
        | nil => exact (hu rfl).elim
        | @cons _ w₁ _ hxw1 q₁ =>
          cases hr2 : p₂.reverse with
          | nil => exact (hu rfl).elim
          | @cons _ w₂ _ hxw2 q₂ =>
            have hw1 : w₁ = y := by
              rcases List.mem_cons.mp (hrev1 s(v, w₁) (by rw [hr1]; exact List.mem_cons_self))
                with heq | hr'e
              · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
                · exact h
                · exact (hxw1.ne h.symm).elim
              · exact (hnot_inc _ hr'e (Sym2.mem_iff.mpr (Or.inl rfl))).elim
            have hw2 : w₂ = y := by
              rcases List.mem_cons.mp (hrev2 s(v, w₂) (by rw [hr2]; exact List.mem_cons_self))
                with heq | hr'e
              · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
                · exact h
                · exact (hxw2.ne h.symm).elim
              · exact (hnot_inc _ hr'e (Sym2.mem_iff.mpr (Or.inl rfl))).elim
            subst hw1; subst hw2
            have hp1r : (Walk.cons hxw1 q₁).IsPath := hr1 ▸ hp₁.reverse
            have hp2r : (Walk.cons hxw2 q₂).IsPath := hr2 ▸ hp₂.reverse
            have hq1_e : ∀ e ∈ q₁.edges, e ∈ r'.edges :=
              h_not_mem_r' q₁ (Walk.IsPath.of_cons hp1r)
                (fun e he => hrev1 e (by simp [hr1, he]))
                (fun h => (List.nodup_cons.mp
                  hp1r.support_nodup).1 (h ▸ Walk.start_mem_support q₁)) hu
            have hq2_e : ∀ e ∈ q₂.edges, e ∈ r'.edges :=
              h_not_mem_r' q₂ (Walk.IsPath.of_cons hp2r)
                (fun e he => hrev2 e (by simp [hr2, he]))
                (fun h => (List.nodup_cons.mp
                  hp2r.support_nodup).1 (h ▸ Walk.start_mem_support q₂)) hu
            rw [ih hr' q₁ q₂ (Walk.IsPath.of_cons hp1r) (Walk.IsPath.of_cons hp2r) hq1_e hq2_e]
      simpa using congrArg Walk.reverse hr_eq
    · exact ih hr' p₁ p₂ hp₁ hp₂
        (h_not_mem_r' p₁ hp₁ hsub₁ hu hv) (h_not_mem_r' p₂ hp₂ hsub₂ hu hv)

/-- Uniqueness of core-avoiding simple paths between arbitrary endpoints `a, b : V` (extending
`SubdivisionWitness.unique_path_avoiding_core` when `a ∉ C` or `b ∉ C`). -/
theorem unique_path_avoiding_core_general {V : Type*} {G : SimpleGraph V} {C : Set V}
    {H : SimpleGraph C} (W : SubdivisionWitness G C H) {a b : V}
    {p₁ p₂ : G.Walk a b} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hint₁ : ∀ w ∈ p₁.support, w ≠ a → w ≠ b → w ∉ C)
    (hint₂ : ∀ w ∈ p₂.support, w ≠ a → w ≠ b → w ∉ C) : p₁ = p₂ := by
  have hedge_sub : ∀ {u v : V} (p : G.Walk u v), p.IsPath → u ∉ C →
      (∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ C) →
      ∀ (c₁ c₂ : C) (h : H.Adj c₁ c₂), u ∈ (W.path h).support →
        ∀ e ∈ p.edges, e ∈ (W.path h).edges := by
    intro u v p
    induction p with
    | nil => intros; simp at *
    | @cons u x v hux q ih =>
      intro hp huC hint c₁ c₂ h hu_mem e he
      have hu1 : u ≠ c₁.1 := fun heq => huC (heq ▸ c₁.2)
      have hu2 : u ≠ c₂.1 := fun heq => huC (heq ▸ c₂.2)
      obtain ⟨d₁, d₂, h', he'⟩ := (W.adj_iff u x).mp hux
      have hu_mem' : u ∈ (W.path h').support :=
        Walk.mem_support_of_mem_edges he' (Sym2.mem_iff.mpr (Or.inl rfl))
      have hu1' : u ≠ d₁.1 := fun heq => huC (heq ▸ d₁.2)
      have hu2' : u ≠ d₂.1 := fun heq => huC (heq ▸ d₂.2)
      have hsym : s(c₁, c₂) = s(d₁, d₂) := by
        by_contra hne
        exact W.internal_disjoint h h' hne u hu_mem hu1 hu2 hu_mem' hu1' hu2'
      have hmem_ed : ∀ e', e' ∈ (W.path h').edges ↔ e' ∈ (W.path h).edges := fun e' => by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Iff.rfl
        · rw [W.path_symm h, Walk.edges_reverse, List.mem_reverse]
      have hsux : s(u, x) ∈ (W.path h).edges := (hmem_ed _).mp he'
      rcases List.mem_cons.mp he with rfl | heq
      · exact hsux
      · have hx_mem : x ∈ (W.path h).support :=
          Walk.mem_support_of_mem_edges hsux (Sym2.mem_iff.mpr (Or.inr rfl))
        cases hq : q with
        | nil => simp [hq] at heq
        | cons _ _ =>
          have hxv : x ≠ v := by
            intro heq'; subst heq'
            have := (Walk.IsPath.of_cons hp).support_nodup
            rw [hq] at this; exact (List.nodup_cons.mp this).1 (Walk.end_mem_support _)
          have hxC : x ∉ C := hint x (by simp [hq]) hux.ne.symm hxv
          have hq_int : ∀ w ∈ q.support, w ≠ x → w ≠ v → w ∉ C := fun w hw hwx hwv =>
            hint w (List.mem_cons_of_mem _ hw)
              (fun hwu => (List.nodup_cons.mp hp.support_nodup).1 (hwu ▸ hw)) hwv
          exact ih (Walk.IsPath.of_cons hp) hxC (hq ▸ hq_int) c₁ c₂ h hx_mem e (hq ▸ heq)
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
  · exact W.unique_path_avoiding_core p₁ p₂ hp₁ hp₂ hint₁ hint₂
  · -- `a ∈ C, b ∉ C`: reverse both paths!
    obtain ⟨c₁, c₂, h, hb_mem⟩ := W.mem_of_notMem b hb
    have hr1 := hedge_sub p₁.reverse hp₁.reverse hb
      (fun w hw hwb hwa =>
          hint₁ w (by simpa [Walk.support_reverse] using hw) hwa hwb) c₁ c₂ h hb_mem
    have hr2 := hedge_sub p₂.reverse hp₂.reverse hb
      (fun w hw hwb hwa =>
          hint₂ w (by simpa [Walk.support_reverse] using hw) hwa hwb) c₁ c₂ h hb_mem
    have hrev := unique_isPath_of_edges_subset_path (W.path h) (W.path_isPath h)
      p₁.reverse p₂.reverse hp₁.reverse hp₂.reverse hr1 hr2
    simpa using congrArg Walk.reverse hrev
  · obtain ⟨c₁, c₂, h, ha_mem⟩ := W.mem_of_notMem a ha
    exact unique_isPath_of_edges_subset_path (W.path h) (W.path_isPath h) p₁ p₂ hp₁ hp₂
      (hedge_sub p₁ hp₁ ha hint₁ c₁ c₂ h ha_mem) (hedge_sub p₂ hp₂ ha hint₂ c₁ c₂ h ha_mem)
  · obtain ⟨c₁, c₂, h, ha_mem⟩ := W.mem_of_notMem a ha
    exact unique_isPath_of_edges_subset_path (W.path h) (W.path_isPath h) p₁ p₂ hp₁ hp₂
      (hedge_sub p₁ hp₁ ha hint₁ c₁ c₂ h ha_mem) (hedge_sub p₂ hp₂ ha hint₂ c₁ c₂ h ha_mem)

/-- **Lemma `th:max-leaf-number--p-from-pi` (`main.tex:1107–1118`)**:
given a subdivision witness of `G` on core `C`, endpoints `s, t : V`, and subset `L ⊆ C`, there is
at most one shortest `s`-`t` path `p` with `{x | x ∈ p.support} ∩ C = L`. -/
theorem maxLeaf_unique_shortest_path {V : Type*} {G : SimpleGraph V} {C : Set V}
    {H : SimpleGraph C} (W : SubdivisionWitness G C H) {s t : V} {L : Set V}
    {p₁ p₂ : G.Walk s t} (hp₁ : IsShortestPath G p₁) (hp₂ : IsShortestPath G p₂)
    (hL₁ : {x | x ∈ p₁.support} ∩ C = L) (hL₂ : {x | x ∈ p₂.support} ∩ C = L) :
    p₁ = p₂ := by
  classical
  let qC : V → Bool := fun z => decide (z ∈ C)
  have hfilter_eq : p₁.support.filter qC = p₂.support.filter qC := by
    have hmem : ∀ z, z ∈ p₁.support.filter qC ↔ z ∈ p₂.support.filter qC := fun z => by
      simp only [List.mem_filter, qC, decide_eq_true_eq]
      change (z ∈ {x | x ∈ p₁.support} ∩ C) ↔ (z ∈ {x | x ∈ p₂.support} ∩ C)
      rw [hL₁, hL₂]
    have hnd1 := hp₁.isPath.support_nodup.filter qC
    have hnd2 := hp₂.isPath.support_nodup.filter qC
    have hord1 :=
        (hp₁.support_pairwise_dist_lt G).sublist (List.filter_sublist :
          (p₁.support.filter qC).Sublist p₁.support)
    have hord2 :=
        (hp₂.support_pairwise_dist_lt G).sublist (List.filter_sublist :
          (p₂.support.filter qC).Sublist p₂.support)
    have hperm := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem
    -- Strictly increasing in `G.dist s` determines the list uniquely!
    have huniq : ∀ (l₁ l₂ : List V), l₁.Perm l₂ →
        l₁.Pairwise (fun a b => G.dist s a < G.dist s b) →
        l₂.Pairwise (fun a b => G.dist s a < G.dist s b) → l₁ = l₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ hp _ _; exact (List.perm_nil.mp hp.symm).symm
      | cons a l₁ ih =>
        intro l₂ hp ho1 ho2
        cases l₂ with
        | nil => exact absurd (List.perm_nil.mp hp) (List.cons_ne_nil _ _)
        | cons b l₂ =>
          have hab : a = b := by
            by_contra hne
            have ha_in : a ∈ l₂ :=
              (List.mem_cons.mp (hp.subset List.mem_cons_self)).resolve_left hne
            have hb_in : b ∈ l₁ :=
              (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).resolve_left (Ne.symm hne)
            have h1 := (List.pairwise_cons.mp ho1).1 b hb_in
            have h2 := (List.pairwise_cons.mp ho2).1 a ha_in
            omega
          subst hab
          exact congrArg (List.cons a) (ih l₂ hp.cons_inv
            (List.pairwise_cons.mp ho1).2 (List.pairwise_cons.mp ho2).2)
    exact huniq _ _ hperm hord1 hord2
  -- Induct on `k = (p₁.support.filter qC).length`!
  suffices ∀ (k : ℕ) {a b : V} (q₁ q₂ : G.Walk a b),
      q₁.IsPath → q₂.IsPath → q₁.support.filter qC = q₂.support.filter qC →
      (q₁.support.filter qC).length = k → q₁ = q₂ from
    this _ p₁ p₂ hp₁.isPath hp₂.isPath hfilter_eq rfl
  intro k; induction k with
  | zero =>
    intro a b q₁ q₂ hq₁ hq₂ hfeq hlen
    have hnil1 : q₁.support.filter qC = [] := List.eq_nil_of_length_eq_zero hlen
    have hnil2 : q₂.support.filter qC = [] := hfeq ▸ hnil1
    refine unique_path_avoiding_core_general W hq₁ hq₂ (fun w hw _ _ hwC => ?_)
      (fun w hw _ _ hwC => ?_)
    · have : w ∈ q₁.support.filter qC := List.mem_filter.mpr ⟨hw, decide_eq_true hwC⟩
      rw [hnil1] at this; simp at this
    · have : w ∈ q₂.support.filter qC := List.mem_filter.mpr ⟨hw, decide_eq_true hwC⟩
      rw [hnil2] at this; simp at this
  | succ k ih =>
    intro a b q₁ q₂ hq₁ hq₂ hfeq hlen
    have hne1 : q₁.support.filter qC ≠ [] := fun h => by simp [h] at hlen
    have hne2 : q₂.support.filter qC ≠ [] := hfeq ▸ hne1
    let c := (q₁.support.filter qC).head hne1
    have hc_eq : (q₂.support.filter qC).head hne2 = c := by
      have hhead_cong : ∀ (l₁ l₂ : List V) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
          l₁ = l₂ → l₁.head h1 = l₂.head h2 := by
        rintro _ _ _ _ rfl; rfl
      exact hhead_cong _ _ hne2 hne1 hfeq.symm
    have hc1 : c ∈ q₁.support := (List.mem_filter.mp (List.head_mem hne1)).1
    have hc2 : c ∈ q₂.support := (List.mem_filter.mp (hc_eq ▸ List.head_mem hne2)).1
    obtain ⟨hpre1, hdrop1⟩ := filter_takeUntil_head_eq_nil hq₁ qC hne1
    obtain ⟨hpre2, hdrop2⟩ := filter_takeUntil_head_eq_nil hq₂ qC hne2
    -- `(q₁.takeUntil c hc1)` and `(q₂.takeUntil c hc2)` have no internal vertices in `C`!
    have htake_eq : q₁.takeUntil c hc1 = q₂.takeUntil c hc2 := by
      refine unique_path_avoiding_core_general W (hq₁.takeUntil hc1) (hq₂.takeUntil hc2)
        (fun w hw _ hwc hwC => ?_) (fun w hw _ hwc hwC => ?_)
      · have hdl := List.dropLast_append_getLast (Walk.support_ne_nil (q₁.takeUntil c hc1))
        rw [Walk.getLast_support] at hdl
        have hwd : w ∈ (q₁.takeUntil c hc1).support.dropLast := by
          rw [← hdl, List.mem_append] at hw; exact hw.resolve_right (by simpa using hwc)
        have : w ∈ (q₁.takeUntil c hc1).support.dropLast.filter qC :=
          List.mem_filter.mpr ⟨hwd, decide_eq_true hwC⟩
        rw [hpre1] at this; simp at this
      · have hdl := List.dropLast_append_getLast (Walk.support_ne_nil (q₂.takeUntil c hc2))
        rw [Walk.getLast_support] at hdl
        have hwd : w ∈ (q₂.takeUntil c hc2).support.dropLast := by
          rw [← hdl, List.mem_append] at hw; exact hw.resolve_right (by simpa using hwc)
        have : w ∈ (q₂.takeUntil c hc2).support.dropLast.filter qC :=
          List.mem_filter.mpr ⟨hwd, decide_eq_true hwC⟩
        have hp2 : (q₂.takeUntil c hc2).support.dropLast.filter qC = [] := by
          have hcong : ∀ (x y : V) (hx : x ∈ q₂.support) (hy : y ∈ q₂.support), x = y →
              (q₂.takeUntil x hx).support.dropLast.filter qC =
                (q₂.takeUntil y hy).support.dropLast.filter qC := by
            rintro _ _ _ _ rfl; rfl
          exact (hcong c _ hc2 _ hc_eq.symm).trans hpre2
        rw [hp2] at this; simp at this
    -- And `(q₁.dropUntil c hc1)` vs `(q₂.dropUntil c hc2)`: peel off `c` via `support.tail`!
    have hdrop_eq : q₁.dropUntil c hc1 = q₂.dropUntil c hc2 := by
      have hfeq_d : (q₁.dropUntil c hc1).support.filter qC =
          (q₂.dropUntil c hc2).support.filter qC := by
        rw [hdrop1]
        have hdrop2' : (q₂.dropUntil c hc2).support.filter qC = q₂.support.filter qC := by
          have hcong : ∀ (x y : V) (hx : x ∈ q₂.support) (hy : y ∈ q₂.support), x = y →
              (q₂.dropUntil x hx).support.filter qC = (q₂.dropUntil y hy).support.filter qC := by
            rintro _ _ _ _ rfl; rfl
          exact (hcong c _ hc2 _ hc_eq.symm).trans hdrop2
        rw [hdrop2', hfeq]
      have hqCc : qC c = true := (List.mem_filter.mp (List.head_mem hne1)).2
      have hhead_d1 : (q₁.dropUntil c hc1).support.filter qC =
          c :: (q₁.dropUntil c hc1).support.tail.filter qC := by
        conv_lhs => rw [walk_support_eq_cons]
        simp only [List.filter_cons, hqCc, ↓reduceIte]
      have hhead_d2 : (q₂.dropUntil c hc2).support.filter qC =
          c :: (q₂.dropUntil c hc2).support.tail.filter qC := by
        conv_lhs => rw [walk_support_eq_cons]
        simp only [List.filter_cons, hqCc, ↓reduceIte]
      have hr_feq : (q₁.dropUntil c hc1).support.tail.filter qC =
          (q₂.dropUntil c hc2).support.tail.filter qC := by
        rw [hhead_d1, hhead_d2] at hfeq_d; exact (List.cons.inj hfeq_d).2
      have hr_len : ((q₁.dropUntil c hc1).support.tail.filter qC).length = k := by
        have := congrArg List.length hhead_d1; rw [hdrop1, hlen] at this; simp at this; omega
      cases hr1f : (q₁.dropUntil c hc1).support.tail.filter qC with
      | nil =>
        have hr2f : (q₂.dropUntil c hc2).support.tail.filter qC = [] := hr1f ▸ hr_feq.symm
        refine unique_path_avoiding_core_general W (hq₁.dropUntil hc1) (hq₂.dropUntil hc2)
          (fun w hw hwc _ hwC => ?_) (fun w hw hwc _ hwC => ?_)
        · rw [walk_support_eq_cons] at hw
          have hwr : w ∈ (q₁.dropUntil c hc1).support.tail :=
            (List.mem_cons.mp hw).resolve_left hwc
          have : w ∈ (q₁.dropUntil c hc1).support.tail.filter qC :=
            List.mem_filter.mpr ⟨hwr, decide_eq_true hwC⟩
          rw [hr1f] at this; simp at this
        · rw [walk_support_eq_cons] at hw
          have hwr : w ∈ (q₂.dropUntil c hc2).support.tail :=
            (List.mem_cons.mp hw).resolve_left hwc
          have : w ∈ (q₂.dropUntil c hc2).support.tail.filter qC :=
            List.mem_filter.mpr ⟨hwr, decide_eq_true hwC⟩
          rw [hr2f] at this; simp at this
      | cons d l₂ =>
        have hl1 : q₁.support.filter qC = [] ++ c :: d :: l₂ := by
          rw [← hdrop1, hhead_d1, hr1f]; rfl
        have hl2 : q₂.support.filter qC = [] ++ c :: d :: l₂ := hfeq ▸ hl1
        have hsc1 := filter_split_consec hq₁ qC hl1
        have hsc2 := filter_split_consec hq₂ qC hl2
        have hd_in1 : d ∈ (q₁.dropUntil c hc1).support := by
          have : d ∈ (q₁.dropUntil c hc1).support.filter qC := by rw [hhead_d1, hr1f]; simp
          exact (List.mem_filter.mp this).1
        have hd_in2 : d ∈ (q₂.dropUntil c hc2).support := by
          have : d ∈ (q₂.dropUntil c hc2).support.filter qC := by
            rw [hhead_d2, ← hr_feq, hr1f]; simp
          exact (List.mem_filter.mp this).1
        have hcd_eq : (q₁.dropUntil c hc1).takeUntil d hd_in1 =
          (q₂.dropUntil c hc2).takeUntil d hd_in2 := by
          refine unique_path_avoiding_core_general W ((hq₁.dropUntil hc1).takeUntil hd_in1)
            ((hq₂.dropUntil hc2).takeUntil hd_in2)
            (fun w hw hwc hwd hwC => ?_) (fun w hw hwc hwd hwC => ?_)
          · have hdl := List.dropLast_append_getLast
              (Walk.support_ne_nil ((q₁.dropUntil c hc1).takeUntil d hd_in1))
            rw [Walk.getLast_support] at hdl
            have hwd' : w ∈ ((q₁.dropUntil c hc1).takeUntil d hd_in1).support.dropLast := by
              rw [← hdl, List.mem_append] at hw; exact hw.resolve_right (by simpa using hwd)
            have hm : w ∈
              ((q₁.dropUntil c hc1).takeUntil d hd_in1).support.dropLast.filter qC :=
              List.mem_filter.mpr ⟨hwd', decide_eq_true hwC⟩
            have hfa : ((q₁.dropUntil c hc1).takeUntil d hd_in1).support.dropLast.filter qC =
              [c] := hsc1.1
            rw [hfa] at hm; exact hwc (List.mem_singleton.mp hm)
          · have hdl := List.dropLast_append_getLast
              (Walk.support_ne_nil ((q₂.dropUntil c hc2).takeUntil d hd_in2))
            rw [Walk.getLast_support] at hdl
            have hwd' : w ∈ ((q₂.dropUntil c hc2).takeUntil d hd_in2).support.dropLast := by
              rw [← hdl, List.mem_append] at hw; exact hw.resolve_right (by simpa using hwd)
            have hm : w ∈
              ((q₂.dropUntil c hc2).takeUntil d hd_in2).support.dropLast.filter qC :=
              List.mem_filter.mpr ⟨hwd', decide_eq_true hwC⟩
            have hfa : ((q₂.dropUntil c hc2).takeUntil d hd_in2).support.dropLast.filter qC =
              [c] := hsc2.1
            rw [hfa] at hm; exact hwc (List.mem_singleton.mp hm)
        have hdb_eq : (q₁.dropUntil c hc1).dropUntil d hd_in1 =
          (q₂.dropUntil c hc2).dropUntil d hd_in2 := by
          refine ih _ _ ((hq₁.dropUntil hc1).dropUntil hd_in1)
            ((hq₂.dropUntil hc2).dropUntil hd_in2) ?_ ?_
          · have h1 : ((q₁.dropUntil c hc1).dropUntil d hd_in1).support.filter qC = d :: l₂ :=
            hsc1.2
            have h2 : ((q₂.dropUntil c hc2).dropUntil d hd_in2).support.filter qC = d :: l₂ :=
              hsc2.2
            rw [h1, h2]
          · have h1 : ((q₁.dropUntil c hc1).dropUntil d hd_in1).support.filter qC = d :: l₂ :=
            hsc1.2
            rw [h1, ← hr1f]; exact hr_len
        rw [← Walk.take_spec (q₁.dropUntil c hc1) hd_in1,
          ← Walk.take_spec (q₂.dropUntil c hc2) hd_in2, hcd_eq, hdb_eq]
    rw [← Walk.take_spec q₁ hc1, ← Walk.take_spec q₂ hc2, htake_eq, hdrop_eq]

/-- **Corollary (`main.tex:1120–1122`)**: a finite connected simple graph `G` with maximum leaf
number `ℓ` has at most `2^(4ℓ) · n²` distinct shortest paths (as vertex sets). -/
theorem card_shortest_path_sets_le_maxLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hConn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (@Finset.filter (Finset V) (fun S : Finset V =>
      ∃ (s t : V) (p : G.Walk s t), IsShortestPath G p ∧ p.support.toFinset = S)
      (Classical.decPred _) Finset.univ).card ≤
      2 ^ (4 * maxLeafNum G) * (Fintype.card V) ^ 2 := by
  classical
  have : Nonempty V := hConn.nonempty
  obtain ⟨C, H, hSub, _, hCcard⟩ := maxLeafNumber_subdivision hConn hcard
  obtain ⟨W⟩ := isGraphSubdivision_iff.mp hSub
  let T := Finset.univ.filter fun S : Finset V =>
    ∃ (s t : V) (p : G.Walk s t), IsShortestPath G p ∧ p.support.toFinset = S
  let f : Finset V → Finset V × V × V := fun S =>
    if h : S ∈ T then
      let hex := (Finset.mem_filter.mp h).2
      (S ∩ C, hex.choose, hex.choose_spec.choose)
    else (∅, Classical.arbitrary V, Classical.arbitrary V)
  have hsub : T.image f ⊆ C.powerset ×ˢ (Finset.univ ×ˢ Finset.univ) := by
    intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    simp only [f, dite_eq_left hS, Finset.mem_product, Finset.mem_powerset, Finset.mem_univ,
      and_true]
    exact Finset.inter_subset_right
  have hinj : Set.InjOn f (T : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ hfeq
    have hS₁' : S₁ ∈ T := Finset.mem_coe.mp hS₁
    have hS₂' : S₂ ∈ T := Finset.mem_coe.mp hS₂
    simp only [f, dite_eq_left hS₁', dite_eq_left hS₂', Prod.mk.injEq] at hfeq
    obtain ⟨hinter, hs, ht⟩ := hfeq
    obtain ⟨p₁, hp₁, hsup₁⟩ := (Finset.mem_filter.mp hS₁').2.choose_spec.choose_spec
    obtain ⟨p₂, hp₂, hsup₂⟩ := (Finset.mem_filter.mp hS₂').2.choose_spec.choose_spec
    have hL : {x | x ∈ p₁.support} ∩ (C : Set V) = {x | x ∈ p₂.support} ∩ (C : Set V) := by
      ext x
      have h1 : x ∈ S₁ ∩ C ↔ x ∈ {z | z ∈ p₁.support} ∩ (C : Set V) := by
        simp [← hsup₁]
      have h2 : x ∈ S₂ ∩ C ↔ x ∈ {z | z ∈ p₂.support} ∩ (C : Set V) := by
        simp [← hsup₂]
      rw [← h1, ← h2, hinter]
    have hpeq : ∀ {s₁ t₁ s₂ t₂ : V} (q₁ : G.Walk s₁ t₁) (q₂ : G.Walk s₂ t₂),
        s₁ = s₂ → t₁ = t₂ → IsShortestPath G q₁ → IsShortestPath G q₂ →
        {x | x ∈ q₁.support} ∩ (C : Set V) = {x | x ∈ q₂.support} ∩ (C : Set V) →
        q₁.support.toFinset = q₂.support.toFinset := by
      rintro _ _ _ _ q₁ q₂ rfl rfl hq₁ hq₂ hLq
      rw [maxLeaf_unique_shortest_path W hq₁ hq₂ rfl hLq.symm]
    rw [← hsup₁, ← hsup₂, hpeq p₁ p₂ hs ht hp₁ hp₂ hL]
  have hcard_T : T.card ≤ 2 ^ C.card * (Fintype.card V) ^ 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card hsub).trans ?_
    simp [Finset.card_product, Finset.card_powerset, sq]
  have hT_eq : (@Finset.filter (Finset V) (fun S : Finset V =>
      ∃ (s t : V) (p : G.Walk s t), IsShortestPath G p ∧ p.support.toFinset = S)
      (Classical.decPred _) Finset.univ).card = T.card := by
    congr 1; ext S; simp [T]
  rw [hT_eq]
  exact hcard_T.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_of_lt hCcard)))

/-- **Theorem `thm:max-leaf` (`main.tex:1089–1092`) — Operation-count bound**:
checking at most `2^(4ℓ) · n²` shortest paths in `O(n)` time each takes `16^ℓ · n³` operations. -/
theorem max_leaf_ops_bound (ℓ n : ℕ) :
    2 ^ (4 * ℓ) * n ^ 2 * n = 16 ^ ℓ * n ^ 3 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
  ring


end Papers.arxiv_2008_07898
