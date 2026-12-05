module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avraham N. Trahtman, "Some new Features and
   Algorithms for the Study of DFA", arXiv:2011.05575, https://arxiv.org/abs/2011.05575.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
import Mathlib.Data.Finset.Max

/-!
# Single-Edge Flip Lemmas for Finite Functional Graphs (`arXiv:2011.05575`)

This auxiliary module provides the finite functional-graph single-edge flip lemmas used in
`Papers.arxiv_2011_05575.RoadColoring` to prove Trahtman's Road Coloring Theorem (**Theorem 1**,
`main.tex:241-247`) and the generalized $k$-synchronizing coloring theorem (`main.tex:268-291`).

## Main definitions

- `Papers.arxiv_2011_05575.cycRoot`: cyclic entry vertex `f^[transientDepth f x] x`.
- `Papers.arxiv_2011_05575.cycSet`: finite set of periodic vertices of `f`.
- `Papers.arxiv_2011_05575.maxDepth`: maximum transient depth of `f` over `V`.

## Main results

- `Papers.arxiv_2011_05575.transientDepth_update_disjoint_orbit`: flipping an edge from outside
  `x`'s forward orbit into `x` increases transient depth by `1`.
- `Papers.arxiv_2011_05575.flip_inside_subtree`: flipping an edge inside a non-cyclic subtree
  strictly increases `|cycSet|` while preserving depths of other trees.
- `Papers.arxiv_2011_05575.cycle_flip_forces_dist`: optimality under `(maxDepth, |cycSet|)`
  forces any cycle-to-max-leaf edge `y → x₁` to satisfy `f^[h + 1] y = cycRoot f x₁`.
- `Papers.arxiv_2011_05575.pred_flip_contradiction`: optimality forbids flipping the cyclic
  predecessor `p₁` of a maximal root `r₁` to any target `w ≠ r₁`.
- `Papers.arxiv_2011_05575.reattach_level_one`: reattaching a level-1 vertex to another cyclic
  vertex preserves all periodic points and all transient depths.
-/

public section

namespace Papers.arxiv_2011_05575

universe u

variable {V : Type u}

/-- Cyclic entry vertex of `x` under `f`. -/
noncomputable def cycRoot [Finite V] (f : V → V) (x : V) : V :=
  f^[Cslib.FunctionalGraph.transientDepth f x] x

theorem cycRoot_eq [Finite V] (f : V → V) (x : V) :
    cycRoot f x = f^[Cslib.FunctionalGraph.transientDepth f x] x := by
  rfl

/-- Finset of cyclic (periodic) vertices of `f`. -/
noncomputable def cycSet [Fintype V] (f : V → V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x ∈ Function.periodicPts f

/-- Maximum transient depth of `f` over `V`. -/
noncomputable def maxDepth [Fintype V] (f : V → V) : ℕ :=
  Finset.univ.sup fun x => Cslib.FunctionalGraph.transientDepth f x

theorem maxDepth_eq_of_forall_transientDepth_eq [Fintype V] {f g : V → V}
    (h : ∀ x : V, Cslib.FunctionalGraph.transientDepth f x =
      Cslib.FunctionalGraph.transientDepth g x) :
    maxDepth f = maxDepth g :=
  Finset.sup_congr rfl fun x _ => h x

theorem mem_cycSet_iff [Fintype V] (f : V → V) (x : V) :
    x ∈ cycSet f ↔ x ∈ Function.periodicPts f := by
  classical
  simp [cycSet]

theorem transientDepth_le_maxDepth [Fintype V] (f : V → V) (x : V) :
    Cslib.FunctionalGraph.transientDepth f x ≤ maxDepth f :=
  Finset.le_sup (f := fun y => Cslib.FunctionalGraph.transientDepth f y) (Finset.mem_univ x)

theorem exists_maxDepth_attained [Fintype V] [Nonempty V] (f : V → V) :
    ∃ x : V, Cslib.FunctionalGraph.transientDepth f x = maxDepth f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun y => Cslib.FunctionalGraph.transientDepth f y)
  exact ⟨x, hx.symm⟩

theorem cycRoot_mem_periodicPts [Finite V] (f : V → V) (x : V) :
    cycRoot f x ∈ Function.periodicPts f :=
  Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f x

theorem cycRoot_iterate [Finite V] (f : V → V) (x : V) (k : ℕ)
    (hk : k ≤ Cslib.FunctionalGraph.transientDepth f x) :
    cycRoot f (f^[k] x) = cycRoot f x := by
  dsimp only [cycRoot]
  rw [Cslib.FunctionalGraph.transientDepth_iterate, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hk]

theorem iterate_mod_of_isPeriodicPt {f : V → V} {p : ℕ} {x : V}
    (hp : Function.IsPeriodicPt f p x) (t : ℕ) :
    f^[t % p] x = f^[t] x :=
  hp.iterate_mod_apply t

/-- If `v ∈ periodicPts f` reaches `u` in `m` steps (`f^[m] v = u`), then `u` reaches `v`. -/
theorem exists_iterate_eq_of_periodicPt_reach {f : V → V} {v u : V} {m : ℕ}
    (hv : v ∈ Function.periodicPts f) (hm : f^[m] v = u) :
    ∃ t : ℕ, f^[t] u = v := by
  obtain ⟨p, hp_pos, hfp⟩ := hv
  let q := p * (m / p + 1)
  have hmq : m ≤ q := le_of_lt (Nat.lt_mul_div_succ m hp_pos)
  refine ⟨q - m, ?_⟩
  rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hmq]
  exact hfp.trans_dvd (Nat.dvd_mul_right p _)

theorem iterate_update_eq_of_forall_ne [DecidableEq V] (f : V → V) (u w x : V) :
    ∀ k : ℕ, (∀ j < k, f^[j] x ≠ u) → (Function.update f u w)^[k] x = f^[k] x
  | 0, _ => rfl
  | k + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := iterate_update_eq_of_forall_ne f u w x k fun j hj => h j (Nat.lt_succ_of_lt hj)
    rw [ih]
    exact Function.update_of_ne (h k (Nat.lt_succ_self k)) _ _

theorem mem_periodicPts_of_iterate_mem [Finite V] (f : V → V) {x : V}
    (hx : x ∈ Function.periodicPts f) (k : ℕ) : f^[k] x ∈ Function.periodicPts f := by
  rw [Cslib.FunctionalGraph.iterate_mem_periodicPts_iff,
    Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hx]
  exact Nat.zero_le _

theorem transientDepth_eq_of_first_periodic [Finite V] (f : V → V) (x : V) (d : ℕ)
    (hper : f^[d] x ∈ Function.periodicPts f)
    (hnot : ∀ j < d, f^[j] x ∉ Function.periodicPts f) :
    Cslib.FunctionalGraph.transientDepth f x = d := by
  have hle : Cslib.FunctionalGraph.transientDepth f x ≤ d :=
    (Cslib.FunctionalGraph.iterate_mem_periodicPts_iff f x d).mp hper
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  exact hnot _ hlt (Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f x)

theorem periodicPts_subset_update_of_not_mem [Finite V] [DecidableEq V] (f : V → V) {u : V} (w : V)
    (hu : u ∉ Function.periodicPts f) :
    Function.periodicPts f ⊆ Function.periodicPts (Function.update f u w) := by
  intro c hc
  obtain ⟨k, hk_pos, hfk⟩ := hc
  refine ⟨k, hk_pos, ?_⟩
  change (Function.update f u w)^[k] c = c
  rw [iterate_update_eq_of_forall_ne f u w c k]
  · exact hfk
  · intro j _ heq
    exact hu (heq ▸ mem_periodicPts_of_iterate_mem f ⟨k, hk_pos, hfk⟩ j)

theorem mem_periodicPts_update_imp [DecidableEq V] (f : V → V) (u w x : V)
    (hx : x ∈ Function.periodicPts (Function.update f u w)) :
    x ∈ Function.periodicPts f ∨ ∃ k : ℕ, (Function.update f u w)^[k] x = u := by
  by_cases hhit : ∃ k : ℕ, (Function.update f u w)^[k] x = u
  · exact Or.inr hhit
  · left
    push Not at hhit
    obtain ⟨p, hp_pos, hfp⟩ := hx
    have hagree : ∀ k : ℕ, (Function.update f u w)^[k] x = f^[k] x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hne : (Function.update f u w)^[k] x ≠ u := hhit k
        rw [ih] at hne ⊢
        exact Function.update_of_ne hne _ _
    exact ⟨p, hp_pos, (hagree p).symm.trans hfp⟩

theorem not_mem_periodicPts_of_lt_depth [Finite V] (f : V → V) (x : V) {j : ℕ}
    (hj : j < Cslib.FunctionalGraph.transientDepth f x) :
    f^[j] x ∉ Function.periodicPts f := by
  rw [Cslib.FunctionalGraph.iterate_mem_periodicPts_iff]
  omega

/-- **Flip Lemma 1 (Disjoint forward orbit):** if `y` is never visited by `x`'s forward `f`-orbit,
setting `f' = update f y x` preserves `transientDepth` of `x`, and if `transientDepth f x > 0`
yields `transientDepth f' y = transientDepth f x + 1`. -/
theorem transientDepth_update_disjoint_orbit [Finite V] [DecidableEq V] (f : V → V) {x y : V}
    (hdisj : ∀ k : ℕ, f^[k] x ≠ y)
    (hx_pos : 0 < Cslib.FunctionalGraph.transientDepth f x) :
    Cslib.FunctionalGraph.transientDepth (Function.update f y x) y =
      Cslib.FunctionalGraph.transientDepth f x + 1 := by
  let f' := Function.update f y x
  have hx_agree : ∀ k : ℕ, f'^[k] x = f^[k] x := fun k =>
    iterate_update_eq_of_forall_ne f y x x k fun j _ => hdisj j
  have hper_x : ∀ k : ℕ, f^[k] x ∈ Function.periodicPts f' ↔ f^[k] x ∈ Function.periodicPts f := by
    intro k
    have hfk_agree : ∀ m : ℕ, f'^[m] (f^[k] x) = f^[m] (f^[k] x) := fun m => by
      conv_lhs => rw [← hx_agree k, ← Function.iterate_add_apply, hx_agree (m + k),
        Function.iterate_add_apply]
    constructor
    · rintro ⟨p, hp_pos, hp⟩
      exact ⟨p, hp_pos, (hfk_agree p).symm.trans hp⟩
    · rintro ⟨p, hp_pos, hp⟩
      exact ⟨p, hp_pos, (hfk_agree p).trans hp⟩
  have hy_not_per : y ∉ Function.periodicPts f' := by
    intro hy
    have hx_per : x ∈ Function.periodicPts f' := by
      have h1 := mem_periodicPts_of_iterate_mem f' hy 1
      have hfy : f' y = x := Function.update_self y x f
      simpa [hfy] using h1
    have hx_per_f : x ∈ Function.periodicPts f := (hper_x 0).mp hx_per
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hx_per_f
    omega
  refine transientDepth_eq_of_first_periodic f' y
      (Cslib.FunctionalGraph.transientDepth f x + 1) ?_ ?_
  · rw [Function.iterate_succ_apply]
    have hfy : f' y = x := Function.update_self y x f
    rw [hfy, hx_agree]
    exact (hper_x _).mpr (Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f x)
  · intro j hj
    cases j with
    | zero => simpa using hy_not_per
    | succ j =>
      rw [Function.iterate_succ_apply]
      have hfy : f' y = x := Function.update_self y x f
      rw [hfy, hx_agree, hper_x]
      exact not_mem_periodicPts_of_lt_depth f x (by omega)

/-- **Flip Lemma 2 (Shortcut inside a non-cyclic subtree):** if `u ∉ periodicPts f` and
`f^[k] w = u`, then `f' = update f u w` strictly enlarges `cycSet` while preserving
the transient depth of any `x₂` with `cycRoot f x₂ ≠ cycRoot f u`. -/
theorem flip_inside_subtree [Fintype V] [DecidableEq V] (f : V → V) {u w : V}
    (hu : u ∉ Function.periodicPts f) (hreach : ∃ k : ℕ, f^[k] w = u)
    {x₂ : V} (hroot_ne : cycRoot f x₂ ≠ cycRoot f u) :
    (cycSet f).card < (cycSet (Function.update f u w)).card ∧
      Cslib.FunctionalGraph.transientDepth (Function.update f u w) x₂ =
        Cslib.FunctionalGraph.transientDepth f x₂ := by
  classical
  let f' := Function.update f u w
  obtain ⟨k, -, hfk, hmin⟩ := Cslib.FunctionalGraph.exists_first_visit f (· = u) w hreach
  have hper_u : Function.IsPeriodicPt f' (k + 1) u := by
    change f'^[k + 1] u = u
    rw [Function.iterate_succ_apply]
    have hfu : f' u = w := Function.update_self u w f
    rw [hfu, iterate_update_eq_of_forall_ne f u w w k fun j hj => hmin j hj, hfk]
  have hu_per' : u ∈ Function.periodicPts f' := ⟨k + 1, Nat.succ_pos k, hper_u⟩
  have hsub : cycSet f ⊂ cycSet f' := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, (mem_cycSet_iff f' u).mpr hu_per', fun h => hu ((mem_cycSet_iff f u).mp h)⟩
    · intro v hv
      exact (mem_cycSet_iff f' v).mpr
        (periodicPts_subset_update_of_not_mem f w hu ((mem_cycSet_iff f v).mp hv))
  refine ⟨Finset.card_lt_card hsub, ?_⟩
  have hnew_root : ∀ v : V, v ∈ Function.periodicPts f' → v ∉ Function.periodicPts f →
      cycRoot f v = cycRoot f u := by
    intro v hv' hv
    rcases mem_periodicPts_update_imp f u w v hv' with h | ⟨m, hm⟩
    · exact absurd h hv
    · obtain ⟨t, ht⟩ := exists_iterate_eq_of_periodicPt_reach hv' hm
      have hmod_eq : f'^[t % (k + 1)] u = v := (iterate_mod_of_isPeriodicPt hper_u t).trans ht
      have hr_lt : t % (k + 1) < k + 1 := Nat.mod_lt t (Nat.succ_pos k)
      cases hr_eq : t % (k + 1) with
      | zero =>
        rw [hr_eq, Function.iterate_zero_apply] at hmod_eq
        rw [← hmod_eq]
      | succ j =>
        rw [hr_eq] at hmod_eq hr_lt
        have hj_lt : j < k := by omega
        have hstep : f'^[j + 1] u = f^[j] w := by
          rw [Function.iterate_succ_apply]
          have hfu : f' u = w := Function.update_self u w f
          rw [hfu, iterate_update_eq_of_forall_ne f u w w j fun i hi => hmin i (lt_trans hi hj_lt)]
        have hv_eq : v = f^[j] w := hmod_eq.symm.trans hstep
        have hreach_u : f^[k - j] v = u := by
          rw [hv_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hj_lt), hfk]
        have hle_dep : k - j ≤ Cslib.FunctionalGraph.transientDepth f v := by
          by_contra hlt
          push Not at hlt
          have : u ∈ Function.periodicPts f := by
            rw [← hreach_u, Cslib.FunctionalGraph.iterate_mem_periodicPts_iff]
            omega
          exact hu this
        have hroot_eq := cycRoot_iterate f v (k - j) hle_dep
        rw [hreach_u] at hroot_eq
        exact hroot_eq.symm
  have hx₂_ne_u : ∀ j < Cslib.FunctionalGraph.transientDepth f x₂, f^[j] x₂ ≠ u :=
    fun j hj heq => by
    have hr := cycRoot_iterate f x₂ j (le_of_lt hj)
    rw [heq] at hr
    exact hroot_ne hr.symm
  refine transientDepth_eq_of_first_periodic f' x₂ (Cslib.FunctionalGraph.transientDepth f x₂) ?_ ?_
  · rw [iterate_update_eq_of_forall_ne f u w x₂ _ hx₂_ne_u]
    exact periodicPts_subset_update_of_not_mem f w hu
      (Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f x₂)
  · intro j hj hper'
    rw [iterate_update_eq_of_forall_ne f u w x₂ j fun i hi => hx₂_ne_u i (lt_trans hi hj)] at hper'
    have hnot_f := not_mem_periodicPts_of_lt_depth f x₂ hj
    have hr1 := hnew_root (f^[j] x₂) hper' hnot_f
    have hr2 := cycRoot_iterate f x₂ j (le_of_lt hj)
    exact hroot_ne (hr2.symm.trans hr1)

/-- Cyclic distance on a cycle of `f`: if `r₁ ∈ periodicPts f` reaches `y`, then `f^[d₁] r₁ = y`
for some `d₁ < cycleLength f r₁`. -/
theorem exists_cycle_dist [Finite V] (f : V → V) {r₁ y : V}
    (hr₁ : r₁ ∈ Function.periodicPts f) (hy_reach : ∃ t : ℕ, f^[t] r₁ = y) :
    ∃ d₁ < Cslib.FunctionalGraph.cycleLength f r₁, f^[d₁] r₁ = y := by
  obtain ⟨t, ht⟩ := hy_reach
  have hper : Function.IsPeriodicPt f (Cslib.FunctionalGraph.cycleLength f r₁) r₁ := by
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hr₁
    have hp := Cslib.FunctionalGraph.isPeriodicPt_cycleLength f r₁
    rwa [h0, Function.iterate_zero_apply] at hp
  refine ⟨t % Cslib.FunctionalGraph.cycleLength f r₁,
    Nat.mod_lt t (Cslib.FunctionalGraph.cycleLength_pos f r₁), ?_⟩
  exact (iterate_mod_of_isPeriodicPt hper t).trans ht

/-- **Flip Lemma 3 (Cycle-to-max-leaf flip):** let `h = transientDepth f x₁ ≥ 1`,
`r₁ = cycRoot f x₁`, and let `y` lie on `r₁`'s cycle. Assuming `f` is optimal for
`(maxDepth f, (cycSet f).card)` and `x₂` has `transientDepth f x₂ = h` with `cycRoot f x₂ ≠ r₁`,
we must have `f^[h + 1] y = r₁`. -/
theorem cycle_flip_forces_dist [Fintype V] [DecidableEq V] (f : V → V)
    {x₁ x₂ y : V} {h : ℕ} (hh_pos : 0 < h)
    (hh_max : maxDepth f = h)
    (hx₁ : Cslib.FunctionalGraph.transientDepth f x₁ = h)
    (hx₂ : Cslib.FunctionalGraph.transientDepth f x₂ = h)
    (hroot_ne : cycRoot f x₂ ≠ cycRoot f x₁)
    (hy_on : ∃ t : ℕ, f^[t] (cycRoot f x₁) = y)
    (hopt_y : maxDepth (Function.update f y x₁) ≤ maxDepth f ∧
      (maxDepth (Function.update f y x₁) = maxDepth f →
        (cycSet (Function.update f y x₁)).card ≤ (cycSet f).card)) :
    f^[h + 1] y = cycRoot f x₁ := by
  classical
  let r₁ := cycRoot f x₁
  let r₂ := cycRoot f x₂
  have hr₁_per : r₁ ∈ Function.periodicPts f := cycRoot_mem_periodicPts f x₁
  have hr₂_per : r₂ ∈ Function.periodicPts f := cycRoot_mem_periodicPts f x₂
  set c := Cslib.FunctionalGraph.cycleLength f r₁
  have hc_pos : 0 < c := Cslib.FunctionalGraph.cycleLength_pos f r₁
  have hper_r₁ : Function.IsPeriodicPt f c r₁ := by
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hr₁_per
    have hp := Cslib.FunctionalGraph.isPeriodicPt_cycleLength f r₁
    rwa [h0, Function.iterate_zero_apply] at hp
  obtain ⟨d₁, hd₁_lt, hd₁_eq⟩ := exists_cycle_dist f hr₁_per hy_on
  set d₂ := c - d₁
  have hd₂_pos : 0 < d₂ := by omega
  have hfd₂_y : f^[d₂] y = r₁ := by
    rw [← hd₁_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hd₁_lt)]
    exact hper_r₁
  have hy_per : y ∈ Function.periodicPts f := by
    rw [← hd₁_eq]; exact mem_periodicPts_of_iterate_mem f hr₁_per d₁
  have hcyc_inj : ∀ i j : ℕ, i < c → j < c → f^[i] r₁ = f^[j] r₁ → i = j := by
    intro i j hi hj heq
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hr₁_per
    have hinj := Cslib.FunctionalGraph.orbit_prefix_injective f r₁
    have hi' : i < Cslib.FunctionalGraph.transientDepth f r₁ + c := by omega
    have hj' : j < Cslib.FunctionalGraph.transientDepth f r₁ + c := by omega
    exact congrArg Fin.val (hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq)
  let f' := Function.update f y x₁
  let P : Finset V := (Finset.range h).image fun j => f^[j] x₁
  let B : Finset V := (Finset.range (d₁ + 1)).image fun j => f^[j] r₁
  let A : Finset V := (Finset.Ico 1 d₂).image fun j => f^[j] y
  have hP_not_per : ∀ v ∈ P, v ∉ Function.periodicPts f := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact not_mem_periodicPts_of_lt_depth f x₁ (by rw [hx₁]; exact Finset.mem_range.mp hj)
  have hP_card : P.card = h := by
    have hinj : Set.InjOn (fun j => f^[j] x₁) (Finset.range h : Set ℕ) := by
      intro i hi j hj heq
      have hi' : i < h := Finset.mem_range.mp hi
      have hj' : j < h := Finset.mem_range.mp hj
      have hdep := congrArg (Cslib.FunctionalGraph.transientDepth f) heq
      rw [Cslib.FunctionalGraph.transientDepth_iterate,
        Cslib.FunctionalGraph.transientDepth_iterate, hx₁] at hdep
      omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hA_card : A.card = d₂ - 1 := by
    have hinj : Set.InjOn (fun j => f^[j] y) (Finset.Ico 1 d₂ : Set ℕ) := by
      intro i hi j hj heq
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      have hi_lt : d₁ + i < c := by omega
      have hj_lt : d₁ + j < c := by omega
      have heq' : f^[d₁ + i] r₁ = f^[d₁ + j] r₁ := by
        rw [Nat.add_comm d₁ i, Nat.add_comm d₁ j, Function.iterate_add_apply,
          Function.iterate_add_apply, hd₁_eq]
        exact heq
      have := hcyc_inj (d₁ + i) (d₁ + j) hi_lt hj_lt heq'
      omega
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have hA_sub_per : ∀ v ∈ A, v ∈ Function.periodicPts f := by
    intro v hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact mem_periodicPts_of_iterate_mem f hy_per j
  have hf'_P : ∀ j ≤ h, f'^[j] x₁ = f^[j] x₁ := fun j hj =>
    iterate_update_eq_of_forall_ne f y x₁ x₁ j fun i hi heq =>
      not_mem_periodicPts_of_lt_depth f x₁ (by rw [hx₁]; omega) (heq ▸ hy_per)
  have hf'_B : ∀ j ≤ d₁, f'^[j] r₁ = f^[j] r₁ := fun j hj =>
    iterate_update_eq_of_forall_ne f y x₁ r₁ j fun i hi heq => by
      have := hcyc_inj i d₁ (by omega) hd₁_lt (heq.trans hd₁_eq.symm)
      omega
  have hx₁_per' : Function.IsPeriodicPt f' (h + d₁ + 1) x₁ := by
    change f'^[h + d₁ + 1] x₁ = x₁
    have hsplit : h + d₁ + 1 = 1 + (d₁ + h) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hf'_P h le_rfl]
    have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
    rw [hx₁_r₁, hf'_B d₁ le_rfl, hd₁_eq, Function.iterate_one]
    exact Function.update_self y x₁ f
  have hP_sub_per' : ∀ v ∈ P, v ∈ Function.periodicPts f' := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [← hf'_P j (le_of_lt (Finset.mem_range.mp hj))]
    exact mem_periodicPts_of_iterate_mem f' ⟨h + d₁ + 1, by omega, hx₁_per'⟩ j
  have hB_sub_per' : ∀ v ∈ B, v ∈ Function.periodicPts f' := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hj_le : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hreach : f'^[j + h] x₁ = f^[j] r₁ := by
      rw [Function.iterate_add_apply, hf'_P h le_rfl]
      have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
      rw [hx₁_r₁, hf'_B j hj_le]
    rw [← hreach]
    exact mem_periodicPts_of_iterate_mem f' ⟨h + d₁ + 1, by omega, hx₁_per'⟩ (j + h)
  have hA_orbit : ∀ k : ℕ, 1 ≤ k → k < d₂ →
      ∀ j ≤ d₂ - k, f'^[j] (f^[k] y) = f^[k + j] y := by
    intro k hk1 hk2 j hj
    have heq : f'^[j] (f^[k] y) = f^[j] (f^[k] y) := by
      refine iterate_update_eq_of_forall_ne f y x₁ (f^[k] y) j fun i hi heq => ?_
      rw [← Function.iterate_add_apply, ← hd₁_eq, ← Function.iterate_add_apply] at heq
      have hlt : i + k + d₁ < c := by omega
      have := hcyc_inj (i + k + d₁) d₁ hlt hd₁_lt (by simpa [Nat.add_assoc] using heq)
      omega
    rw [heq, ← Function.iterate_add_apply, Nat.add_comm j k]
  have hper_diff_sub : ∀ v : V, v ∈ Function.periodicPts f → v ∉ A →
      v ∈ Function.periodicPts f' := by
    intro v hv hnotA
    by_cases hsame : ∃ t : ℕ, f^[t] r₁ = v
    · obtain ⟨t, ht_lt, ht_eq⟩ := exists_cycle_dist f hr₁_per hsame
      by_cases hle : t ≤ d₁
      · exact hB_sub_per' v (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), ht_eq⟩)
      · exfalso
        apply hnotA
        refine Finset.mem_image.mpr ⟨t - d₁, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [← hd₁_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), ht_eq]
    · obtain ⟨p, hp_pos, hfp⟩ := hv
      refine ⟨p, hp_pos, ?_⟩
      change f'^[p] v = v
      rw [iterate_update_eq_of_forall_ne f y x₁ v p]
      · exact hfp
      · intro j _ heq
        apply hsame
        obtain ⟨t, ht⟩ := exists_iterate_eq_of_periodicPt_reach ⟨p, hp_pos, hfp⟩ heq
        exact ⟨t + d₁, by rw [Function.iterate_add_apply, hd₁_eq, ht]⟩
  have hstep_x₁_y : f'^[h + d₁] x₁ = y := by
    rw [Nat.add_comm h d₁, Function.iterate_add_apply, hf'_P h le_rfl]
    have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
    rw [hx₁_r₁, hf'_B d₁ le_rfl, hd₁_eq]
  have hper'_sub : ∀ v : V, v ∈ Function.periodicPts f' →
      v ∈ Function.periodicPts f ∨ v ∈ P := by
    intro v hv'
    rcases mem_periodicPts_update_imp f y x₁ v hv' with h | ⟨m, hm⟩
    · exact Or.inl h
    · obtain ⟨t, ht⟩ := exists_iterate_eq_of_periodicPt_reach hv' hm
      have hx₁_reach_v : f'^[t + (h + d₁)] x₁ = v := by
        rw [Function.iterate_add_apply, hstep_x₁_y, ht]
      have hmod : f'^[(t + (h + d₁)) % (h + d₁ + 1)] x₁ = v :=
        (iterate_mod_of_isPeriodicPt hx₁_per' _).trans hx₁_reach_v
      set r := (t + (h + d₁)) % (h + d₁ + 1)
      have hr_lt : r < h + d₁ + 1 := Nat.mod_lt _ (by omega)
      by_cases hrh : r < h
      · right
        rw [← hmod, hf'_P r (le_of_lt hrh)]
        exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrh, rfl⟩
      · left
        have hstep_B : f'^[r] x₁ = f^[r - h] r₁ := by
          have : r = (r - h) + h := by omega
          conv_lhs => rw [this]
          rw [Function.iterate_add_apply, hf'_P h le_rfl]
          have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
          rw [hx₁_r₁, hf'_B (r - h) (by omega)]
        rw [← hmod, hstep_B]
        exact mem_periodicPts_of_iterate_mem f hr₁_per (r - h)
  have hA_disj_per' : ∀ v ∈ A, v ∉ Function.periodicPts f' := by
    intro v hv hv'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hreach_r₁ : f'^[d₂ - k] (f^[k] y) = r₁ := by
      rw [hA_orbit k hk1 hk2 (d₂ - k) le_rfl, Nat.add_sub_cancel' (le_of_lt hk2), hfd₂_y]
    have hreach_y : f'^[d₁ + (d₂ - k)] (f^[k] y) = y := by
      rw [Function.iterate_add_apply, hreach_r₁, hf'_B d₁ le_rfl, hd₁_eq]
    obtain ⟨t, ht⟩ := exists_iterate_eq_of_periodicPt_reach hv' hreach_y
    have hx₁_reach : f'^[t + (h + d₁)] x₁ = f^[k] y := by
      rw [Function.iterate_add_apply, hstep_x₁_y, ht]
    have hmod : f'^[(t + (h + d₁)) % (h + d₁ + 1)] x₁ = f^[k] y :=
      (iterate_mod_of_isPeriodicPt hx₁_per' _).trans hx₁_reach
    set r := (t + (h + d₁)) % (h + d₁ + 1)
    have hr_lt : r < h + d₁ + 1 := Nat.mod_lt _ (by omega)
    by_cases hrh : r < h
    · have : f^[k] y ∈ P := by
        rw [← hmod, hf'_P r (le_of_lt hrh)]
        exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrh, rfl⟩
      exact hP_not_per _ this (mem_periodicPts_of_iterate_mem f hy_per k)
    · have hstep_B : f'^[r] x₁ = f^[r - h] r₁ := by
        have : r = (r - h) + h := by omega
        conv_lhs => rw [this]
        rw [Function.iterate_add_apply, hf'_P h le_rfl]
        have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
        rw [hx₁_r₁, hf'_B (r - h) (by omega)]
      have heq : f^[r - h] r₁ = f^[k + d₁] r₁ := by
        rw [← hstep_B, hmod, ← hd₁_eq, ← Function.iterate_add_apply]
      have := hcyc_inj (r - h) (k + d₁) (by omega) (by omega) heq
      omega
  have hcycSet_eq : cycSet f' = (cycSet f \ A) ∪ P := by
    ext v
    simp only [mem_cycSet_iff, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hv'
      rcases hper'_sub v hv' with hv | hvP
      · exact Or.inl ⟨hv, fun hvA => hA_disj_per' v hvA hv'⟩
      · exact Or.inr hvP
    · rintro (⟨hv, hnotA⟩ | hvP)
      · exact hper_diff_sub v hv hnotA
      · exact hP_sub_per' v hvP
  have hcard_cyc' : (cycSet f').card + (d₂ - 1) = (cycSet f).card + h := by
    have hdisj : Disjoint (cycSet f \ A) P := Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hP_not_per v hv2 ((mem_cycSet_iff f v).mp (Finset.mem_sdiff.mp hv1).1)
    have hA_sub : A ⊆ cycSet f := fun v hv => (mem_cycSet_iff f v).mpr (hA_sub_per v hv)
    rw [hcycSet_eq, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hA_sub,
      hA_card, hP_card]
    have hle : d₂ - 1 ≤ (cycSet f).card := by rw [← hA_card]; exact Finset.card_le_card hA_sub
    omega
  have hd₂_le : d₂ ≤ h + 1 := by
    by_contra hgt
    push Not at hgt
    have hdep_fy : Cslib.FunctionalGraph.transientDepth f' (f y) = d₂ - 1 := by
      refine transientDepth_eq_of_first_periodic f' (f y) (d₂ - 1) ?_ ?_
      · have h1 := hA_orbit 1 (by omega) (by omega) (d₂ - 1) le_rfl
        simp only [Function.iterate_one] at h1
        rw [h1, Nat.add_sub_cancel' (by omega), hfd₂_y]
        exact hB_sub_per' r₁ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
      · intro j hj
        have h1 := hA_orbit 1 (by omega) (by omega) j (le_of_lt hj)
        simp only [Function.iterate_one] at h1
        rw [h1]
        exact hA_disj_per' _ (Finset.mem_image.mpr
          ⟨1 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
    have hle := (transientDepth_le_maxDepth f' (f y)).trans hopt_y.1
    omega
  have hP₂_disj : ∀ j < h, f^[j] x₂ ≠ y ∧ f^[j] x₂ ∉ Function.periodicPts f' := by
    intro j hj
    have hnot_f := not_mem_periodicPts_of_lt_depth f x₂ (by rw [hx₂]; exact hj)
    refine ⟨fun heq => hnot_f (heq ▸ hy_per), fun hper' => ?_⟩
    rcases hper'_sub _ hper' with hf | hP
    · exact hnot_f hf
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hP
      have hi' : i < h := Finset.mem_range.mp hi
      have hr1 := cycRoot_iterate f x₁ i (by rw [hx₁]; omega)
      have hr2 := cycRoot_iterate f x₂ j (by rw [hx₂]; omega)
      rw [heq] at hr1
      exact hroot_ne (hr2.symm.trans hr1)
  have hf'_x₂ : ∀ j ≤ h, f'^[j] x₂ = f^[j] x₂ := fun j hj =>
    iterate_update_eq_of_forall_ne f y x₁ x₂ j fun i hi => (hP₂_disj i (by omega)).1
  have hr₂_not_A : r₂ ∉ A := by
    intro hr₂A
    obtain ⟨k, hk, hk_eq⟩ := Finset.mem_image.mp hr₂A
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hdep_x₂ : Cslib.FunctionalGraph.transientDepth f' x₂ = h + (d₂ - k) := by
      refine transientDepth_eq_of_first_periodic f' x₂ (h + (d₂ - k)) ?_ ?_
      · rw [Nat.add_comm h (d₂ - k), Function.iterate_add_apply, hf'_x₂ h le_rfl]
        have hx₂_r₂ : f^[h] x₂ = r₂ := by rw [← hx₂]; rfl
        rw [hx₂_r₂, ← hk_eq, hA_orbit k hk1 hk2 (d₂ - k) le_rfl,
          Nat.add_sub_cancel' (le_of_lt hk2), hfd₂_y]
        exact hB_sub_per' r₁ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
      · intro j hj
        by_cases hjh : j < h
        · rw [hf'_x₂ j (le_of_lt hjh)]
          exact (hP₂_disj j hjh).2
        · have hj_eq : j = (j - h) + h := by omega
          rw [hj_eq, Function.iterate_add_apply, hf'_x₂ h le_rfl]
          have hx₂_r₂ : f^[h] x₂ = r₂ := by rw [← hx₂]; rfl
          rw [hx₂_r₂, ← hk_eq, hA_orbit k hk1 hk2 (j - h) (by omega)]
          exact hA_disj_per' _ (Finset.mem_image.mpr
            ⟨k + (j - h), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
    have hle := (transientDepth_le_maxDepth f' x₂).trans hopt_y.1
    omega
  have hdep_x₂ : Cslib.FunctionalGraph.transientDepth f' x₂ = h := by
    refine transientDepth_eq_of_first_periodic f' x₂ h ?_ ?_
    · rw [hf'_x₂ h le_rfl]
      have hx₂_r₂ : f^[h] x₂ = r₂ := by rw [← hx₂]; rfl
      rw [hx₂_r₂]
      exact hper_diff_sub r₂ hr₂_per hr₂_not_A
    · intro j hj
      rw [hf'_x₂ j (le_of_lt hj)]
      exact (hP₂_disj j hj).2
  have hmax_eq : maxDepth f' = maxDepth f := by
    apply le_antisymm hopt_y.1
    rw [hh_max, ← hdep_x₂]
    exact transientDepth_le_maxDepth f' x₂
  have hcyc_le : (cycSet f').card ≤ (cycSet f).card := hopt_y.2 hmax_eq
  have hd₂_eq : d₂ = h + 1 := by omega
  rwa [← hd₂_eq]

/-- **Flip Lemma 4 (`p₁`-Singleton Lemma):** if `f` maximizes `(maxDepth f, (cycSet f).card)` and
has two distinct maximal-height cyclic roots `r₁ ≠ r₂`, then the cyclic predecessor `p₁` of `r₁`
cannot be flipped to any other target `w ≠ r₁` without violating optimality. -/
theorem pred_flip_contradiction [Fintype V] [DecidableEq V] (f : V → V)
    {x₁ x₂ p₁ w : V} {h : ℕ}
    (hh_max : maxDepth f = h)
    (hx₁ : Cslib.FunctionalGraph.transientDepth f x₁ = h)
    (hx₂ : Cslib.FunctionalGraph.transientDepth f x₂ = h)
    (hroot_ne : cycRoot f x₂ ≠ cycRoot f x₁)
    (hp₁_per : p₁ ∈ Function.periodicPts f)
    (hfp₁ : f p₁ = cycRoot f x₁)
    (hw_ne : w ≠ cycRoot f x₁)
    (hopt_p : maxDepth (Function.update f p₁ w) ≤ maxDepth f ∧
      (maxDepth (Function.update f p₁ w) = maxDepth f →
        (cycSet (Function.update f p₁ w)).card ≤ (cycSet f).card)) :
    False := by
  classical
  let r₁ := cycRoot f x₁
  let r₂ := cycRoot f x₂
  let f' := Function.update f p₁ w
  have hr₁_per : r₁ ∈ Function.periodicPts f := cycRoot_mem_periodicPts f x₁
  have hr₂_per : r₂ ∈ Function.periodicPts f := cycRoot_mem_periodicPts f x₂
  set c := Cslib.FunctionalGraph.cycleLength f r₁
  have hc_pos : 0 < c := Cslib.FunctionalGraph.cycleLength_pos f r₁
  have hcyc_inj : ∀ i j : ℕ, i < c → j < c → f^[i] r₁ = f^[j] r₁ → i = j := by
    intro i j hi hj heq
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hr₁_per
    have hinj := Cslib.FunctionalGraph.orbit_prefix_injective f r₁
    exact congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq)
  have hp₁_eq : f^[c - 1] r₁ = p₁ := by
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hp₁_per
    have hfp₁' : f p₁ = r₁ := hfp₁
    have hc_p₁ : Cslib.FunctionalGraph.cycleLength f p₁ = c := by
      have hmin1 := Cslib.FunctionalGraph.minimalPeriod_iterate f p₁ (a := 1) (by omega)
      have hminr := Cslib.FunctionalGraph.cycleLength_eq_minimalPeriod_of_mem_periodicPts f hr₁_per
      simp only [Function.iterate_one] at hmin1
      rw [hfp₁'] at hmin1
      exact hmin1.symm.trans hminr.symm
    have h1 : f^[c] p₁ = p₁ := by
      have hp := Cslib.FunctionalGraph.isPeriodicPt_cycleLength f p₁
      rwa [h0, Function.iterate_zero_apply, hc_p₁] at hp
    have hstep : f^[c - 1] r₁ = f^[c] p₁ := by
      rw [← hfp₁', ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hc_pos]
    exact hstep.trans h1
  by_cases hreach_p₁ : ∃ k : ℕ, f^[k] w = p₁
  · let u := cycRoot f w
    have hu_per : u ∈ Function.periodicPts f := cycRoot_mem_periodicPts f w
    have hu_on_C₁ : ∃ t : ℕ, f^[t] r₁ = u := by
      obtain ⟨k, hk⟩ := hreach_p₁
      have hle : Cslib.FunctionalGraph.transientDepth f w ≤ k :=
        (Cslib.FunctionalGraph.iterate_mem_periodicPts_iff f w k).mp (hk ▸ hp₁_per)
      have hu_to_p₁ : f^[k - Cslib.FunctionalGraph.transientDepth f w] u = p₁ := by
        dsimp only [u, cycRoot]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hk]
      have hstep : f^[(k - Cslib.FunctionalGraph.transientDepth f w) + 1] u = r₁ := by
        rw [Function.iterate_succ_apply', hu_to_p₁, hfp₁]
      exact exists_iterate_eq_of_periodicPt_reach hu_per hstep
    obtain ⟨t, ht_lt, ht_eq⟩ := exists_cycle_dist f hr₁_per hu_on_C₁
    by_cases hu_r₁ : u = r₁
    · set Lw := Cslib.FunctionalGraph.transientDepth f w with hLw_def
      have hLw_pos : 0 < Lw := by
        by_contra h0
        have hLw0 : Lw = 0 := by omega
        have : w = r₁ := by
          have : u = f^[0] w := by dsimp only [u, cycRoot]; rw [← hLw_def, hLw0]
          simpa [hu_r₁] using this.symm
        exact hw_ne this
      have hf'_W : ∀ j ≤ Lw, f'^[j] w = f^[j] w := fun j hj =>
        iterate_update_eq_of_forall_ne f p₁ w w j fun i hi heq =>
          not_mem_periodicPts_of_lt_depth f w (by omega) (heq ▸ hp₁_per)
      have hf'_C : ∀ j ≤ c - 1, f'^[j] r₁ = f^[j] r₁ := fun j hj =>
        iterate_update_eq_of_forall_ne f p₁ w r₁ j fun i hi heq => by
          have := hcyc_inj i (c - 1) (by omega) (by omega) (heq.trans hp₁_eq.symm)
          omega
      have hw_per' : Function.IsPeriodicPt f' (Lw + c) w := by
        change f'^[Lw + c] w = w
        have hsp : Lw + c = 1 + ((c - 1) + Lw) := by omega
        rw [hsp, Function.iterate_add_apply, Function.iterate_add_apply, hf'_W Lw le_rfl]
        have hw_r₁ : f^[Lw] w = r₁ := hu_r₁
        rw [hw_r₁, hf'_C (c - 1) le_rfl, hp₁_eq, Function.iterate_one]
        exact Function.update_self p₁ w f
      have hper_sub : Function.periodicPts f ⊆ Function.periodicPts f' := by
        intro v hv
        by_cases hon : ∃ j, f^[j] r₁ = v
        · obtain ⟨j, hj_lt, hj_eq⟩ := exists_cycle_dist f hr₁_per hon
          have hr : f'^[j + Lw] w = v := by
            rw [Function.iterate_add_apply, hf'_W Lw le_rfl]
            have hw_r₁ : f^[Lw] w = r₁ := hu_r₁
            rw [hw_r₁, hf'_C j (by omega), hj_eq]
          rw [← hr]
          exact mem_periodicPts_of_iterate_mem f' ⟨Lw + c, by omega, hw_per'⟩ (j + Lw)
        · obtain ⟨p, hp_pos, hfp⟩ := hv
          refine ⟨p, hp_pos, ?_⟩
          change f'^[p] v = v
          rw [iterate_update_eq_of_forall_ne f p₁ w v p]
          · exact hfp
          · intro j _ heq
            apply hon
            obtain ⟨q, hq⟩ := exists_iterate_eq_of_periodicPt_reach ⟨p, hp_pos, hfp⟩ heq
            exact ⟨q + (c - 1), by rw [Function.iterate_add_apply, hp₁_eq, hq]⟩
      have hcyc_lt : (cycSet f).card < (cycSet f').card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
        · intro v hv
          exact (mem_cycSet_iff f' v).mpr (hper_sub ((mem_cycSet_iff f v).mp hv))
        · exact ⟨w, (mem_cycSet_iff f' w).mpr ⟨Lw + c, by omega, hw_per'⟩, fun hv =>
            not_mem_periodicPts_of_lt_depth f w (j := 0) (by rw [← hLw_def]; exact hLw_pos)
              (by simpa using (mem_cycSet_iff f w).mp hv)⟩
      have hnew_root : ∀ v : V, v ∈ Function.periodicPts f' → v ∉ Function.periodicPts f →
          cycRoot f v = r₁ := by
        intro v hv' hv
        rcases mem_periodicPts_update_imp f p₁ w v hv' with h | ⟨m, hm⟩
        · exact absurd h hv
        · obtain ⟨q, hq⟩ := exists_iterate_eq_of_periodicPt_reach hv' hm
          have hw_v : f'^[q + (c - 1 + Lw)] w = v := by
            have h1 : f'^[c - 1 + Lw] w = p₁ := by
              rw [Function.iterate_add_apply, hf'_W Lw le_rfl]
              have hw_r₁ : f^[Lw] w = r₁ := hu_r₁
              rw [hw_r₁, hf'_C (c - 1) le_rfl, hp₁_eq]
            rw [Function.iterate_add_apply, h1, hq]
          have hmod : f'^[(q + (c - 1 + Lw)) % (Lw + c)] w = v :=
            (iterate_mod_of_isPeriodicPt hw_per' _).trans hw_v
          set j := (q + (c - 1 + Lw)) % (Lw + c)
          have hj_lt : j < Lw + c := Nat.mod_lt _ (by omega)
          by_cases hjl : j < Lw
          · rw [← hmod, hf'_W j (le_of_lt hjl)]
            exact (cycRoot_iterate f w j (le_of_lt hjl)).trans hu_r₁
          · exfalso
            apply hv
            have hj_eq : j = (j - Lw) + Lw := by omega
            rw [← hmod, hj_eq, Function.iterate_add_apply, hf'_W Lw le_rfl]
            have hw_r₁ : f^[Lw] w = r₁ := hu_r₁
            rw [hw_r₁, hf'_C (j - Lw) (by omega)]
            exact mem_periodicPts_of_iterate_mem f hr₁_per (j - Lw)
      have hdep_x₂ : Cslib.FunctionalGraph.transientDepth f' x₂ = h := by
        have hne_p₁ : ∀ j < h, f^[j] x₂ ≠ p₁ := fun j hj heq =>
          not_mem_periodicPts_of_lt_depth f x₂ (by rw [hx₂]; exact hj) (heq ▸ hp₁_per)
        refine transientDepth_eq_of_first_periodic f' x₂ h ?_ ?_
        · rw [iterate_update_eq_of_forall_ne f p₁ w x₂ h hne_p₁]
          have hx₂_r₂ : f^[h] x₂ = r₂ := by rw [← hx₂]; rfl
          rw [hx₂_r₂]
          exact hper_sub hr₂_per
        · intro j hj hper'
          rw [iterate_update_eq_of_forall_ne f p₁ w x₂ j
            fun i hi => hne_p₁ i (lt_trans hi hj)] at hper'
          have hnot_f := not_mem_periodicPts_of_lt_depth f x₂ (by rw [hx₂]; exact hj)
          have hr1 := hnew_root (f^[j] x₂) hper' hnot_f
          have hr2 := cycRoot_iterate f x₂ j (by rw [hx₂]; exact le_of_lt hj)
          exact hroot_ne (hr2.symm.trans hr1)
      have hmax_eq : maxDepth f' = maxDepth f := by
        apply le_antisymm hopt_p.1
        rw [hh_max, ← hdep_x₂]
        exact transientDepth_le_maxDepth f' x₂
      have hcyc_le : (cycSet f').card ≤ (cycSet f).card := hopt_p.2 hmax_eq
      omega
    · have ht_pos : 0 < t := by
        cases t with
        | zero => exact absurd ht_eq.symm hu_r₁
        | succ _ => exact Nat.succ_pos _
      set Lw := Cslib.FunctionalGraph.transientDepth f w
      have hf'_W : ∀ j ≤ Lw, f'^[j] w = f^[j] w := fun j hj =>
        iterate_update_eq_of_forall_ne f p₁ w w j fun i hi heq =>
          not_mem_periodicPts_of_lt_depth f w (by omega) (heq ▸ hp₁_per)
      have hf'_C : ∀ j ≤ c - 1, f'^[j] r₁ = f^[j] r₁ := fun j hj =>
        iterate_update_eq_of_forall_ne f p₁ w r₁ j fun i hi heq => by
          have := hcyc_inj i (c - 1) (by omega) (by omega) (heq.trans hp₁_eq.symm)
          omega
      have hf'_uC : ∀ j ≤ c - 1 - t, f'^[j] u = f^[t + j] r₁ := fun j hj => by
        rw [← ht_eq, ← hf'_C t (by omega), ← Function.iterate_add_apply, Nat.add_comm j t,
          hf'_C (t + j) (by omega)]
      have hw_per' : Function.IsPeriodicPt f' (Lw + (c - t)) w := by
        change f'^[Lw + (c - t)] w = w
        have hsp : Lw + (c - t) = 1 + ((c - 1 - t) + Lw) := by omega
        rw [hsp, Function.iterate_add_apply, Function.iterate_add_apply, hf'_W Lw le_rfl]
        have hw_u : f^[Lw] w = u := rfl
        rw [hw_u, hf'_uC (c - 1 - t) le_rfl]
        have hidx : t + (c - 1 - t) = c - 1 := by omega
        rw [hidx, hp₁_eq, Function.iterate_one]
        exact Function.update_self p₁ w f
      have hne_p₁_x₁ : ∀ j < h, f^[j] x₁ ≠ p₁ := fun j hj heq =>
        not_mem_periodicPts_of_lt_depth f x₁ (by rw [hx₁]; exact hj) (heq ▸ hp₁_per)
      have hf'_x₁ : ∀ j ≤ h, f'^[j] x₁ = f^[j] x₁ := fun j hj =>
        iterate_update_eq_of_forall_ne f p₁ w x₁ j fun i hi => hne_p₁_x₁ i (by omega)
      have hnot_per'_arc : ∀ j < t, f^[j] r₁ ∉ Function.periodicPts f' := by
        intro j hj hv'
        have hreach_p : f'^[c - 1 - j] (f^[j] r₁) = p₁ := by
          rw [← hf'_C j (by omega), ← Function.iterate_add_apply,
            Nat.sub_add_cancel (by omega), hf'_C (c - 1) le_rfl, hp₁_eq]
        obtain ⟨q, hq⟩ := exists_iterate_eq_of_periodicPt_reach hv' hreach_p
        have hw_reach : f'^[q + ((c - 1 - t) + Lw)] w = f^[j] r₁ := by
          have h1 : f'^[(c - 1 - t) + Lw] w = p₁ := by
            rw [Function.iterate_add_apply, hf'_W Lw le_rfl]
            have hw_u : f^[Lw] w = u := rfl
            rw [hw_u, hf'_uC (c - 1 - t) le_rfl]
            have hidx : t + (c - 1 - t) = c - 1 := by omega
            rw [hidx, hp₁_eq]
          rw [Function.iterate_add_apply, h1, hq]
        have hmod : f'^[(q + ((c - 1 - t) + Lw)) % (Lw + (c - t))] w = f^[j] r₁ :=
          (iterate_mod_of_isPeriodicPt hw_per' _).trans hw_reach
        set idx := (q + ((c - 1 - t) + Lw)) % (Lw + (c - t))
        have hidx_lt : idx < Lw + (c - t) := Nat.mod_lt _ (by omega)
        by_cases hidxL : idx < Lw
        · rw [hf'_W idx (le_of_lt hidxL)] at hmod
          exact not_mem_periodicPts_of_lt_depth f w hidxL
            (hmod ▸ mem_periodicPts_of_iterate_mem f hr₁_per j)
        · have hidx_eq : idx = (idx - Lw) + Lw := by omega
          rw [hidx_eq, Function.iterate_add_apply, hf'_W Lw le_rfl] at hmod
          have hw_u : f^[Lw] w = u := rfl
          rw [hw_u, hf'_uC (idx - Lw) (by omega)] at hmod
          have := hcyc_inj (t + (idx - Lw)) j (by omega) (by omega) hmod
          omega
      have hdep_x₁ : Cslib.FunctionalGraph.transientDepth f' x₁ = h + t := by
        refine transientDepth_eq_of_first_periodic f' x₁ (h + t) ?_ ?_
        · rw [Nat.add_comm h t, Function.iterate_add_apply, hf'_x₁ h le_rfl]
          have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
          rw [hx₁_r₁, hf'_C t (by omega), ht_eq]
          have hw_u' : f'^[Lw] w = u := hf'_W Lw le_rfl
          rw [← hw_u']
          exact mem_periodicPts_of_iterate_mem f' ⟨Lw + (c - t), by omega, hw_per'⟩ Lw
        · intro j hj hper'
          by_cases hjh : j < h
          · rw [hf'_x₁ j (le_of_lt hjh)] at hper'
            have hr₁_per' : r₁ ∈ Function.periodicPts f' := by
              have hstep : f'^[h - j] (f^[j] x₁) = r₁ := by
                rw [← hf'_x₁ j (le_of_lt hjh), ← Function.iterate_add_apply,
                  Nat.sub_add_cancel (le_of_lt hjh), hf'_x₁ h le_rfl]
                rw [← hx₁]; rfl
              rw [← hstep]
              exact mem_periodicPts_of_iterate_mem f' hper' (h - j)
            exact hnot_per'_arc 0 ht_pos hr₁_per'
          · have hj_eq : j = (j - h) + h := by omega
            rw [hj_eq, Function.iterate_add_apply, hf'_x₁ h le_rfl] at hper'
            have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
            rw [hx₁_r₁, hf'_C (j - h) (by omega)] at hper'
            exact hnot_per'_arc (j - h) (by omega) hper'
      have hle := (transientDepth_le_maxDepth f' x₁).trans hopt_p.1
      omega
  · push Not at hreach_p₁
    have hw_agree : ∀ k : ℕ, f'^[k] w = f^[k] w := fun k =>
      iterate_update_eq_of_forall_ne f p₁ w w k fun j _ => hreach_p₁ j
    have hne_p₁_x₁ : ∀ j < h, f^[j] x₁ ≠ p₁ := fun j hj heq =>
      not_mem_periodicPts_of_lt_depth f x₁ (by rw [hx₁]; exact hj) (heq ▸ hp₁_per)
    have hf'_x₁ : ∀ j ≤ h, f'^[j] x₁ = f^[j] x₁ := fun j hj =>
      iterate_update_eq_of_forall_ne f p₁ w x₁ j fun i hi => hne_p₁_x₁ i (by omega)
    have hf'_C : ∀ j ≤ c - 1, f'^[j] r₁ = f^[j] r₁ := fun j hj =>
      iterate_update_eq_of_forall_ne f p₁ w r₁ j fun i hi heq => by
        have := hcyc_inj i (c - 1) (by omega) (by omega) (heq.trans hp₁_eq.symm)
        omega
    have hp₁_not_per' : p₁ ∉ Function.periodicPts f' := by
      rintro ⟨p, hp_pos, hfp⟩
      change f'^[p] p₁ = p₁ at hfp
      have h1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
      rw [h1, Function.iterate_succ_apply] at hfp
      have hfp₁' : f' p₁ = w := Function.update_self p₁ w f
      rw [hfp₁', hw_agree] at hfp
      exact hreach_p₁ (p - 1) hfp
    have hreach_p₁' : f'^[h + (c - 1)] x₁ = p₁ := by
      rw [Nat.add_comm h (c - 1), Function.iterate_add_apply, hf'_x₁ h le_rfl]
      have hx₁_r₁ : f^[h] x₁ = r₁ := by rw [← hx₁]; rfl
      rw [hx₁_r₁, hf'_C (c - 1) le_rfl, hp₁_eq]
    have hgt : h + (c - 1) < Cslib.FunctionalGraph.transientDepth f' x₁ := by
      by_contra hle
      push Not at hle
      have : p₁ ∈ Function.periodicPts f' := by
        rw [← hreach_p₁', Cslib.FunctionalGraph.iterate_mem_periodicPts_iff]
        exact hle
      exact hp₁_not_per' this
    have hle := (transientDepth_le_maxDepth f' x₁).trans hopt_p.1
    omega

/-- **Flip Lemma 5 (Reattaching a level-1 vertex to a cyclic vertex):** if `z₁ ∉ periodicPts f`
has `transientDepth f z₁ = 1` and `w ∈ periodicPts f`, then `f' = update f z₁ w` preserves
`periodicPts`, preserves `transientDepth` of EVERY vertex, and redirects `cycRoot` of `z₁`-branch
vertices to `w`. -/
theorem reattach_level_one [Finite V] [DecidableEq V] (f : V → V) {z₁ w : V}
    (hz₁ : Cslib.FunctionalGraph.transientDepth f z₁ = 1)
    (hw : w ∈ Function.periodicPts f) :
    Function.periodicPts (Function.update f z₁ w) = Function.periodicPts f ∧
      (∀ v : V, Cslib.FunctionalGraph.transientDepth (Function.update f z₁ w) v =
        Cslib.FunctionalGraph.transientDepth f v) ∧
      (∀ x : V, ∀ h : ℕ, 0 < h → Cslib.FunctionalGraph.transientDepth f x = h →
        f^[h - 1] x = z₁ → (Function.update f z₁ w)^[h] x = w) := by
  let f' := Function.update f z₁ w
  have hz₁_not_per : z₁ ∉ Function.periodicPts f := by
    rw [← Cslib.FunctionalGraph.transientDepth_eq_zero_iff]
    omega
  have hper_eq : Function.periodicPts f' = Function.periodicPts f := by
    apply Set.Subset.antisymm
    · intro v hv'
      rcases mem_periodicPts_update_imp f z₁ w v hv' with hv | ⟨m, hm⟩
      · exact hv
      · exfalso
        have hz₁_per' : z₁ ∈ Function.periodicPts f' := by
          rw [← hm]; exact mem_periodicPts_of_iterate_mem f' hv' m
        obtain ⟨p, hp_pos, hfp⟩ := hz₁_per'
        change f'^[p] z₁ = z₁ at hfp
        have h1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
        rw [h1, Function.iterate_succ_apply] at hfp
        have hf'z : f' z₁ = w := Function.update_self z₁ w f
        rw [hf'z, iterate_update_eq_of_forall_ne f z₁ w w (p - 1) (fun j _ heq =>
          hz₁_not_per (heq ▸ mem_periodicPts_of_iterate_mem f hw j))] at hfp
        exact hz₁_not_per (hfp ▸ mem_periodicPts_of_iterate_mem f hw (p - 1))
    · exact periodicPts_subset_update_of_not_mem f w hz₁_not_per
  have hdep_eq : ∀ v : V, Cslib.FunctionalGraph.transientDepth f' v =
      Cslib.FunctionalGraph.transientDepth f v := by
    intro v
    set d := Cslib.FunctionalGraph.transientDepth f v with hd_def
    have hne_before : ∀ j < d - 1, f^[j] v ≠ z₁ := fun j hj heq => by
      have h1 := congrArg (Cslib.FunctionalGraph.transientDepth f) heq
      rw [Cslib.FunctionalGraph.transientDepth_iterate, hz₁] at h1
      omega
    refine transientDepth_eq_of_first_periodic f' v d ?_ ?_
    · rw [hper_eq]
      cases hd_eq : d with
      | zero =>
        have h0 := Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f v
        rw [← hd_def, hd_eq] at h0
        simpa using h0
      | succ d' =>
        rw [Function.iterate_succ_apply',
          iterate_update_eq_of_forall_ne f z₁ w v d' (fun j hj => hne_before j (by omega))]
        by_cases hhit : f^[d'] v = z₁
        · have hf'z : f' z₁ = w := Function.update_self z₁ w f
          rw [hhit, hf'z]; exact hw
        · have hf'ne : f' (f^[d'] v) = f (f^[d'] v) := Function.update_of_ne hhit _ _
          rw [hf'ne, ← Function.iterate_succ_apply' f d' v]
          have h0 := Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f v
          rwa [← hd_def, hd_eq] at h0
    · intro j hj
      rw [hper_eq]
      rw [iterate_update_eq_of_forall_ne f z₁ w v j (fun i hi => hne_before i (by omega))]
      exact not_mem_periodicPts_of_lt_depth f v hj
  refine ⟨hper_eq, hdep_eq, ?_⟩
  intro x h hh_pos hx hz₁_eq
  have hne_before : ∀ j < h - 1, f^[j] x ≠ z₁ := fun j hj heq => by
    have h1 := congrArg (Cslib.FunctionalGraph.transientDepth f) heq
    rw [Cslib.FunctionalGraph.transientDepth_iterate, hx, hz₁] at h1
    omega
  have h1 : h = (h - 1) + 1 := (Nat.sub_add_cancel hh_pos).symm
  conv_lhs => rw [h1]
  rw [Function.iterate_succ_apply', iterate_update_eq_of_forall_ne f z₁ w x (h - 1) hne_before,
    hz₁_eq]
  exact Function.update_self z₁ w f

end Papers.arxiv_2011_05575
