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

public import Papers.arxiv_2011_05575.Defs
import Papers.arxiv_2011_05575.FunctionalFlips
import Papers.arxiv_2011_05575.Stability
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Quotient

/-!
# Road Coloring Theorem and $k$-Synchronizing Coloring (`arXiv:2011.05575`)

This module proves **Theorem 1** (, `main.tex:241-247`, Trahtman's Road Coloring
Theorem) and the generalized **$k$-synchronizing coloring characterization** (Subsection 3.1,
`main.tex:268-291`) of Avraham N. Trahtman, *Some new Features and Algorithms for the Study of DFA*
(`arXiv:2011.05575`), completely under standard Lean axioms.

## Main results

- `Papers.arxiv_2011_05575.exists_coloring_with_stablePair`: every finite strongly connected
  constant-outdegree multigraph that is not a single directed cycle admits a coloring with a
  nontrivial stable pair.
- `Papers.arxiv_2011_05575.hasKSynchronizingColoring_iff`: a finite strongly connected
  constant-outdegree multigraph (with positive outdegree and nonempty vertex set) admits a
  $k$-synchronizing coloring iff its cycle-length gcd is at most `k`.
- `Papers.arxiv_2011_05575.minimal_kSynchronizing_eq_cycleGcd`: the minimal `k` admitting a
  $k$-synchronizing coloring equals `G.cycleGcd` (`main.tex:284-286`).
- `Papers.arxiv_2011_05575.theorem_1_road_coloring`: **Theorem 1** (`main.tex:241-247`): a
  finite strongly connected multigraph with constant outdegree has a synchronizing coloring iff
  `G.cycleGcd = 1`.
-/

public section

namespace Papers.arxiv_2011_05575

universe u v

/-! ### Existence of a coloring with a nontrivial stable pair -/

section StablePairExistence

variable {V : Type u} {E : Type v}

/-- Extend any spanning functional map `f : V → V` of `G` (satisfying
`∀ x, G.toDigraph.Adj x (f x)`) to a complete coloring `c : G.CompleteColoring (Fin d)` whose
`0`-transitions equal `f`. -/
private theorem exists_completeColoring_extending_fun [Finite E] {G : Multidigraph V E}
    {d : ℕ} (hd : G.HasConstantOutdegree d) (hd_pos : 0 < d)
    (f : V → V) (hf : ∀ x : V, G.toDigraph.Adj x (f x)) :
    ∃ c : G.CompleteColoring (Fin d), ∀ x : V, c.toFLTS.tr x ⟨0, hd_pos⟩ = f x := by
  classical
  obtain ⟨c₀⟩ := Multidigraph.exists_completeColoring_of_hasConstantOutdegree hd
  have hedge : ∀ x : V, ∃ e : E, G.src e = x ∧ G.tgt e = f x := fun x =>
    (G.toDigraph_adj).mp (hf x)
  choose e₀ he₀_src he₀_tgt using hedge
  let a₀ : Fin d := ⟨0, hd_pos⟩
  let swapAt : V → Equiv.Perm (Fin d) := fun x => Equiv.swap (c₀.color (e₀ x)) a₀
  let c : G.CompleteColoring (Fin d) :=
    { color := fun e => swapAt (G.src e) (c₀.color e)
      deterministic := by
        intro e₁ e₂ hsrc hcol
        rw [hsrc] at hcol
        exact c₀.deterministic hsrc ((swapAt (G.src e₂)).injective hcol)
      complete := by
        intro x a
        obtain ⟨e, hsrc, hca⟩ := c₀.complete x ((swapAt x).symm a)
        refine ⟨e, hsrc, ?_⟩
        rw [hsrc, hca]
        exact (swapAt x).apply_symm_apply a }
  refine ⟨c, fun x => ?_⟩
  have hcol : c.color (e₀ x) = a₀ := by
    change swapAt (G.src (e₀ x)) (c₀.color (e₀ x)) = a₀
    rw [he₀_src x]
    exact Equiv.swap_apply_left _ _
  exact (c.toFLTS_tr_eq_tgt (e := e₀ x) (he₀_src x) hcol).trans (he₀_tgt x)

/-- Reverse-BFS spanning in-tree rooted at a vertex `r` with a self-loop `r → r`. -/
private theorem exists_unique_max_root_of_selfLoop [Fintype V]
    {G : Multidigraph V E} (hSC : G.IsStronglyConnected)
    (hcard : 2 ≤ Fintype.card V) {r : V} (hloop : G.toDigraph.Adj r r) :
    ∃ (f : V → V) (h : ℕ) (x₀ : V),
      (∀ x : V, G.toDigraph.Adj x (f x)) ∧
      0 < h ∧
      (∀ x : V, Cslib.FunctionalGraph.transientDepth f x ≤ h) ∧
      Cslib.FunctionalGraph.transientDepth f x₀ = h ∧
      (∀ x : V, Cslib.FunctionalGraph.transientDepth f x = h → f^[h] x = r) := by
  classical
  have hSC' := (Multidigraph.isStronglyConnected_iff G).mp hSC
  have hex_dist : ∀ x : V, ∃ n : ℕ, ∃ p : G.Walk x r, p.length = n := fun x =>
    let ⟨p⟩ := hSC' x r; ⟨p.length, p, rfl⟩
  let dist : V → ℕ := fun x => Nat.find (hex_dist x)
  have hdist_spec : ∀ x : V, ∃ p : G.Walk x r, p.length = dist x := fun x =>
    Nat.find_spec (hex_dist x)
  have hdist_min : ∀ {x : V} (p : G.Walk x r), dist x ≤ p.length := fun p =>
    Nat.find_min' (hex_dist _) ⟨p, rfl⟩
  have hdist_r : dist r = 0 := Nat.eq_zero_of_le_zero (hdist_min (.nil r))
  have hdist_pos : ∀ {x : V}, x ≠ r → 0 < dist x := fun {x} hxr => by
    obtain ⟨p, hp⟩ := hdist_spec x
    cases p with
    | nil _ => exact absurd rfl hxr
    | cons _ _ _ q => rw [← hp]; exact Nat.succ_pos _
  have hex_next : ∀ x : V, ∃ y : V, G.toDigraph.Adj x y ∧
      (x = r → y = r) ∧ (x ≠ r → dist y + 1 = dist x) := by
    intro x
    by_cases hxr : x = r
    · subst hxr; exact ⟨x, hloop, fun _ => rfl, fun h => absurd rfl h⟩
    · obtain ⟨p, hp⟩ := hdist_spec x
      cases p with
      | nil _ => exact absurd rfl hxr
      | cons e hsrc htgt q =>
        rename_i y
        refine ⟨y, (G.toDigraph_adj).mpr ⟨e, hsrc, htgt⟩, fun h => absurd h hxr, fun _ => ?_⟩
        have hle : dist y ≤ q.length := hdist_min q
        have hge : dist x ≤ dist y + 1 := by
          obtain ⟨q', hq'⟩ := hdist_spec y
          have := hdist_min (Multidigraph.Walk.cons e hsrc htgt q')
          simp only [Multidigraph.Walk.length_cons, hq'] at this
          exact this
        simp only [Multidigraph.Walk.length_cons] at hp
        omega
  choose f hf_adj hf_r hf_dec using hex_next
  have hfr : f r = r := hf_r r rfl
  have hreach_r : ∀ n : ℕ, ∀ x : V, dist x = n → f^[n] x = r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hxr : x = r := by
        by_contra hne; have := hdist_pos hne; omega
      simp [hxr]
    | succ n ih =>
      intro x hx
      have hxr : x ≠ r := fun h => by rw [h, hdist_r] at hx; exact Nat.zero_ne_add_one n hx
      have hdec := hf_dec x hxr
      rw [Function.iterate_succ_apply]
      exact ih (f x) (by omega)
  have hper_eq : ∀ x : V, x ∈ Function.periodicPts f ↔ x = r := by
    intro x
    constructor
    · intro hx
      by_contra hxr
      obtain ⟨p, hp_pos, hfp⟩ := hx
      let m := p * (dist x / p + 1)
      have hle : dist x ≤ m := le_of_lt (Nat.lt_mul_div_succ (dist x) hp_pos)
      have h1 : f^[m] x = x := hfp.trans_dvd (Nat.dvd_mul_right p _)
      have h2 : f^[m] x = r := by
        have hm_eq : m = (m - dist x) + dist x := (Nat.sub_add_cancel hle).symm
        rw [hm_eq, Function.iterate_add_apply, hreach_r (dist x) x rfl]
        have hfr_iter : ∀ k : ℕ, f^[k] r = r := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, hfr]
        exact hfr_iter _
      exact hxr (h1.symm.trans h2)
    · intro hx
      rw [hx]
      refine ⟨1, Nat.one_pos, ?_⟩
      change f^[1] r = r
      simpa using hfr
  have hdep_eq : ∀ x : V, Cslib.FunctionalGraph.transientDepth f x = dist x := by
    intro x
    refine transientDepth_eq_of_first_periodic f x (dist x) ?_ ?_
    · rw [hper_eq]; exact hreach_r (dist x) x rfl
    · intro j hj
      rw [hper_eq]
      intro hEq
      have hdrop : ∀ k : ℕ, ∀ y : V, dist y ≤ k + dist (f^[k] y) := by
        intro k
        induction k with
        | zero => intro y; simp
        | succ k ih =>
          intro y
          by_cases hyr : y = r
          · rw [hyr, hdist_r]; exact Nat.zero_le _
          · rw [Function.iterate_succ_apply]
            have h1 := ih (f y)
            have h2 := hf_dec y hyr
            omega
      have := hdrop j x
      rw [hEq, hdist_r] at this
      omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_maxDepth_attained f
  have hmax_pos : 0 < maxDepth f := by
    have hex_ne : ∃ y : V, y ≠ r := by
      by_contra hall
      push Not at hall
      have hle1 : Fintype.card V ≤ 1 := by
        have hsub : (Finset.univ : Finset V) ⊆ {r} := fun v _ => Finset.mem_singleton.mpr (hall v)
        simpa using Finset.card_le_card hsub
      omega
    obtain ⟨y, hyr⟩ := hex_ne
    have h1 := hdist_pos hyr
    rw [← hdep_eq y] at h1
    exact lt_of_lt_of_le h1 (transientDepth_le_maxDepth f y)
  refine ⟨f, maxDepth f, x₀, hf_adj, hmax_pos, transientDepth_le_maxDepth f, hx₀, ?_⟩
  intro x hx
  have hmem := Cslib.FunctionalGraph.iterate_transientDepth_mem_periodicPts f x
  rw [hx] at hmem
  exact (hper_eq _).mp hmem

/-- **Main Stable-Pair Existence Theorem (Trahtman 2009 / Béal–Perrin 2008):**
Every finite strongly connected multigraph `G` with constant outdegree `d ≥ 1` that is not a
single directed cycle (some vertex has at least two distinct out-neighbors) admits a complete
coloring possessing a nontrivial stable pair `(p, q)` with `p ≠ q`. -/
theorem exists_coloring_with_stablePair [Finite V] [Finite E]
    {G : Multidigraph V E} {d : ℕ}
    (hSC : G.IsStronglyConnected) (hd : G.HasConstantOutdegree d) (hd_pos : 0 < d)
    (hbranch : ∃ u v₁ v₂ : V, G.toDigraph.Adj u v₁ ∧ G.toDigraph.Adj u v₂ ∧ v₁ ≠ v₂) :
    ∃ (c : G.CompleteColoring (Fin d)) (p q : V), p ≠ q ∧ StablePair c.toFLTS p q := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : DecidableEq V := Classical.decEq V
  obtain ⟨u₀, v₁, v₂, huv₁, huv₂, hv₁₂⟩ := hbranch
  have hcard2 : 2 ≤ Fintype.card V := by
    have hsub : ({v₁, v₂} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : ({v₁, v₂} : Finset V).card = 2 := Finset.card_pair hv₁₂
    exact h2 ▸ Finset.card_le_card hsub
  have _ : Nonempty V := ⟨u₀⟩
  have hSC_flts : ∀ c : G.CompleteColoring (Fin d),
      ∀ x y : V, ∃ w : List (Fin d), c.toFLTS.mtr x w = y := fun c x y => by
    obtain ⟨p⟩ := (Multidigraph.isStronglyConnected_iff G).mp hSC x y
    induction p with
    | nil x => exact ⟨[], rfl⟩
    | cons e hsrc htgt _ ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨c.color e :: w, ?_⟩
      change c.toFLTS.mtr (c.toFLTS.tr _ (c.color e)) w = _
      rw [c.toFLTS_tr_eq_tgt hsrc rfl, htgt, hw]
  -- Case 1: `G` has a self-loop.
  by_cases hloop : ∃ r : V, G.toDigraph.Adj r r
  · obtain ⟨r, hr⟩ := hloop
    obtain ⟨f, h, x₀, hf_adj, hh_pos, hh_le, hx₀, huniq⟩ :=
      exists_unique_max_root_of_selfLoop hSC hcard2 hr
    obtain ⟨c, hc⟩ := exists_completeColoring_extending_fun hd hd_pos f hf_adj
    have hfun : (fun y => c.toFLTS.tr y ⟨0, hd_pos⟩) = f := funext hc
    obtain ⟨p, q, hpq, hstab⟩ :=
      exists_stablePair_of_unique_max_root c.toFLTS (hSC_flts c) ⟨0, hd_pos⟩ h hh_pos
        (hfun ▸ hh_le) r x₀ (hfun ▸ hx₀) (hfun ▸ huniq)
    exact ⟨c, p, q, hpq, hstab⟩
  -- Case 2: `G` has no self-loops.
  push Not at hloop
  let SF : Finset (V → V) := Finset.univ.filter fun f => ∀ x : V, G.toDigraph.Adj x (f x)
  have hSF_ne : SF.Nonempty := by
    obtain ⟨c₀⟩ := Multidigraph.exists_completeColoring_of_hasConstantOutdegree hd
    refine ⟨fun x => c₀.toFLTS.tr x ⟨0, hd_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro x
    exact (G.toDigraph_adj).mpr ⟨c₀.edgeOf x ⟨0, hd_pos⟩, c₀.src_edgeOf x ⟨0, hd_pos⟩,
      (c₀.toFLTS_tr x ⟨0, hd_pos⟩).symm⟩
  have hex_pos_depth : ∃ f₀ ∈ SF, 0 < maxDepth f₀ := by
    obtain ⟨f₀, hf₀⟩ := hSF_ne
    by_cases h0 : 0 < maxDepth f₀
    · exact ⟨f₀, hf₀, h0⟩
    · have hbi : Function.Bijective f₀ := by
        have hsurj : Function.Surjective f₀ := fun y => by
          have hy0 : Cslib.FunctionalGraph.transientDepth f₀ y = 0 :=
            Nat.eq_zero_of_le_zero ((transientDepth_le_maxDepth f₀ y).trans (by omega))
          obtain ⟨p, hp_pos, hfp⟩ :=
            (Cslib.FunctionalGraph.transientDepth_eq_zero_iff f₀ y).mp hy0
          refine ⟨f₀^[p - 1] y, ?_⟩
          rw [← Function.iterate_succ_apply' f₀ (p - 1) y, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hp_pos]
          exact hfp
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      have hv_alt : ∃ v' : V, G.toDigraph.Adj u₀ v' ∧ v' ≠ f₀ u₀ := by
        by_cases h1 : v₁ = f₀ u₀
        · exact ⟨v₂, huv₂, fun h2 => hv₁₂ (h1.trans h2.symm)⟩
        · exact ⟨v₁, huv₁, h1⟩
      obtain ⟨v', hv'_adj, hv'_ne⟩ := hv_alt
      let f₁ := Function.update f₀ u₀ v'
      have hf₁_mem : f₁ ∈ SF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by
        by_cases hx : x = u₀
        · subst hx; simpa [f₁] using hv'_adj
        · dsimp only [f₁]; rw [Function.update_of_ne hx]; exact (Finset.mem_filter.mp hf₀).2 x⟩
      have hf₁_not_inj : ¬ Function.Injective f₁ := by
        obtain ⟨u', hu'⟩ := hbi.2 v'
        have hu'_ne : u' ≠ u₀ := fun h => hv'_ne (by rw [← hu', h])
        intro hinj
        have hEq : f₁ u' = f₁ u₀ := by simp [f₁, Function.update_of_ne hu'_ne, hu']
        exact hu'_ne (hinj hEq)
      have hpos1 : 0 < maxDepth f₁ := by
        by_contra hnot
        have hbi1 : Function.Injective f₁ := by
          have hsurj1 : Function.Surjective f₁ := fun y => by
            have hy0 : Cslib.FunctionalGraph.transientDepth f₁ y = 0 :=
              Nat.eq_zero_of_le_zero ((transientDepth_le_maxDepth f₁ y).trans (by omega))
            obtain ⟨p, hp_pos, hfp⟩ :=
              (Cslib.FunctionalGraph.transientDepth_eq_zero_iff f₁ y).mp hy0
            refine ⟨f₁^[p - 1] y, ?_⟩
            rw [← Function.iterate_succ_apply' f₁ (p - 1) y, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hp_pos]
            exact hfp
          exact Finite.injective_iff_surjective.mpr hsurj1
        exact hf₁_not_inj hbi1
      exact ⟨f₁, hf₁_mem, hpos1⟩
  let score : (V → V) → ℕ := fun f => maxDepth f * (Fintype.card V + 1) + (cycSet f).card
  obtain ⟨f, hf_mem, hf_max⟩ := Finset.exists_max_image SF score hSF_ne
  have hf_adj : ∀ x : V, G.toDigraph.Adj x (f x) := (Finset.mem_filter.mp hf_mem).2
  have hf_opt : ∀ g ∈ SF, maxDepth g ≤ maxDepth f ∧
      (maxDepth g = maxDepth f → (cycSet g).card ≤ (cycSet f).card) := by
    intro g hg
    have hle := hf_max g hg
    dsimp only [score] at hle
    have hc_g : (cycSet g).card < Fintype.card V + 1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
    have hc_f : (cycSet f).card < Fintype.card V + 1 := Nat.lt_succ_of_le (Finset.card_le_univ _)
    constructor
    · by_contra hgt
      push Not at hgt
      have : (maxDepth f + 1) * (Fintype.card V + 1) ≤ maxDepth g * (Fintype.card V + 1) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · intro heq
      rw [heq] at hle
      omega
  have hh_pos : 0 < maxDepth f := by
    obtain ⟨f₀, hf₀_mem, hf₀_pos⟩ := hex_pos_depth
    exact lt_of_lt_of_le hf₀_pos (hf_opt f₀ hf₀_mem).1
  set h := maxDepth f with hh_def
  obtain ⟨x₁, hx₁⟩ := exists_maxDepth_attained f
  have hfinish_of_uniq : ∀ g ∈ SF, ∀ (r : V) (x₀ : V),
      0 < maxDepth g → Cslib.FunctionalGraph.transientDepth g x₀ = maxDepth g →
      (∀ x : V, Cslib.FunctionalGraph.transientDepth g x = maxDepth g → g^[maxDepth g] x = r) →
      ∃ (c : G.CompleteColoring (Fin d)) (p q : V), p ≠ q ∧ StablePair c.toFLTS p q := by
    intro g hg r x₀ hg_pos hx₀ huniq
    obtain ⟨c, hc⟩ := exists_completeColoring_extending_fun hd hd_pos g (Finset.mem_filter.mp hg).2
    have hfun : (fun y => c.toFLTS.tr y ⟨0, hd_pos⟩) = g := funext hc
    obtain ⟨p, q, hpq, hstab⟩ :=
      exists_stablePair_of_unique_max_root c.toFLTS (hSC_flts c) ⟨0, hd_pos⟩ (maxDepth g) hg_pos
        (hfun ▸ transientDepth_le_maxDepth g) r x₀ (hfun ▸ hx₀) (hfun ▸ huniq)
    exact ⟨c, p, q, hpq, hstab⟩
  let r₁ := cycRoot f x₁
  by_cases huniq_f : ∀ x : V, Cslib.FunctionalGraph.transientDepth f x = h → f^[h] x = r₁
  · exact hfinish_of_uniq f hf_mem r₁ x₁ hh_pos hx₁ huniq_f
  push Not at huniq_f
  obtain ⟨x₂, hx₂, hroot_ne'⟩ := huniq_f
  have hroot_ne : cycRoot f x₂ ≠ cycRoot f x₁ := by
    rw [cycRoot_eq, hx₂]; exact hroot_ne'
  have hopt_upd : ∀ (g : V → V), g ∈ SF → score g = score f →
      ∀ {u w : V}, G.toDigraph.Adj u w →
        maxDepth (Function.update g u w) ≤ maxDepth g ∧
        (maxDepth (Function.update g u w) = maxDepth g →
          (cycSet (Function.update g u w)).card ≤ (cycSet g).card) := by
    intro g hg hsg u w huw
    have hmem : Function.update g u w ∈ SF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by
      by_cases hx : x = u
      · subst hx; simpa using huw
      · rw [Function.update_of_ne hx]; exact (Finset.mem_filter.mp hg).2 x⟩
    have hle := hf_max _ hmem
    rw [← hsg] at hle
    dsimp only [score] at hle
    have hc1 : (cycSet (Function.update g u w)).card < Fintype.card V + 1 :=
      Nat.lt_succ_of_le (Finset.card_le_univ _)
    have hc2 : (cycSet g).card < Fintype.card V + 1 :=
      Nat.lt_succ_of_le (Finset.card_le_univ _)
    constructor
    · by_contra hgt
      push Not at hgt
      have : (maxDepth g + 1) * (Fintype.card V + 1) ≤
          maxDepth (Function.update g u w) * (Fintype.card V + 1) :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · intro heq
      rw [heq] at hle
      omega
  have hincoming : ∀ (g : V → V), g ∈ SF → score g = score f → maxDepth g = h →
      ∀ {a₁ a₂ y : V},
        Cslib.FunctionalGraph.transientDepth g a₁ = h →
        Cslib.FunctionalGraph.transientDepth g a₂ = h →
        cycRoot g a₂ ≠ cycRoot g a₁ →
        G.toDigraph.Adj y a₁ →
        y ∈ Function.periodicPts g ∧ g^[h + 1] y = cycRoot g a₁ := by
    intro g hg hsg hmg a₁ a₂ y ha₁ ha₂ hrne hy_adj
    have hopt_y := hopt_upd g hg hsg hy_adj
    have hy_orbit : ∃ k : ℕ, g^[k] a₁ = y := by
      by_contra hnot
      push Not at hnot
      have hdep := transientDepth_update_disjoint_orbit g hnot (by omega)
      have hle := (transientDepth_le_maxDepth (Function.update g y a₁) y).trans hopt_y.1
      omega
    obtain ⟨k, hk⟩ := hy_orbit
    have hy_per : y ∈ Function.periodicPts g := by
      by_contra hnot_per
      have hroot_y : cycRoot g y = cycRoot g a₁ := by
        have hk_lt : k < Cslib.FunctionalGraph.transientDepth g a₁ := by
          by_contra hge
          push Not at hge
          exact hnot_per (hk ▸ (Cslib.FunctionalGraph.iterate_mem_periodicPts_iff g a₁ k).mpr hge)
        rw [← hk]
        exact cycRoot_iterate g a₁ k (le_of_lt hk_lt)
      have ⟨hcyc_lt, hdep_a₂⟩ := flip_inside_subtree g hnot_per ⟨k, hk⟩
        (hroot_y.symm ▸ hrne)
      have hmax_eq : maxDepth (Function.update g y a₁) = maxDepth g := by
        apply le_antisymm hopt_y.1
        rw [hmg, ← ha₂, ← hdep_a₂]
        exact transientDepth_le_maxDepth _ a₂
      have := hopt_y.2 hmax_eq
      omega
    have hy_on : ∃ t : ℕ, g^[t] (cycRoot g a₁) = y := by
      have hk_ge : Cslib.FunctionalGraph.transientDepth g a₁ ≤ k :=
        (Cslib.FunctionalGraph.iterate_mem_periodicPts_iff g a₁ k).mp (hk ▸ hy_per)
      refine ⟨k - Cslib.FunctionalGraph.transientDepth g a₁, ?_⟩
      rw [cycRoot_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hk_ge, hk]
    exact ⟨hy_per, cycle_flip_forces_dist g hh_pos hmg ha₁ ha₂ hrne hy_on hopt_y⟩
  have hr₁_per : r₁ ∈ Function.periodicPts f := cycRoot_mem_periodicPts f x₁
  set c₁ := Cslib.FunctionalGraph.cycleLength f r₁
  have hc₁_pos : 0 < c₁ := Cslib.FunctionalGraph.cycleLength_pos f r₁
  let p₁ : V := f^[c₁ - 1] r₁
  have hp₁_per : p₁ ∈ Function.periodicPts f := mem_periodicPts_of_iterate_mem f hr₁_per (c₁ - 1)
  have hfp₁ : f p₁ = r₁ := by
    dsimp only [p₁]
    rw [← Function.iterate_succ_apply' f (c₁ - 1) r₁, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hc₁_pos]
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hr₁_per
    have hp := Cslib.FunctionalGraph.isPeriodicPt_cycleLength f r₁
    rwa [h0, Function.iterate_zero_apply] at hp
  have hp₁_only : ∀ w : V, G.toDigraph.Adj p₁ w → w = r₁ := by
    intro w hw_adj
    by_contra hw_ne
    exact pred_flip_contradiction f hh_def.symm hx₁ hx₂ hroot_ne hp₁_per hfp₁ hw_ne
      (hopt_upd f hf_mem rfl hw_adj)
  let z₁ : V := f^[h - 1] x₁
  have hz₁_dep : Cslib.FunctionalGraph.transientDepth f z₁ = 1 := by
    dsimp only [z₁]
    rw [Cslib.FunctionalGraph.transientDepth_iterate, hx₁]
    omega
  have hz₁_ne_p₁ : z₁ ≠ p₁ := fun heq => by
    have h0 := Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts f hp₁_per
    rw [← heq, hz₁_dep] at h0
    exact Nat.one_ne_zero h0
  by_cases hz₁_only : ∀ w : V, G.toDigraph.Adj z₁ w → w = r₁
  · obtain ⟨c⟩ := Multidigraph.exists_completeColoring_of_hasConstantOutdegree hd
    refine ⟨c, z₁, p₁, hz₁_ne_p₁, (stablePair_iff c.toFLTS z₁ p₁).mpr fun u => ?_⟩
    have hstep_same : ∀ a : Fin d, c.toFLTS.tr z₁ a = c.toFLTS.tr p₁ a := fun a => by
      have hz_adj : G.toDigraph.Adj z₁ (c.toFLTS.tr z₁ a) :=
        (G.toDigraph_adj).mpr ⟨c.edgeOf z₁ a, c.src_edgeOf z₁ a, (c.toFLTS_tr z₁ a).symm⟩
      have hp_adj : G.toDigraph.Adj p₁ (c.toFLTS.tr p₁ a) :=
        (G.toDigraph_adj).mpr ⟨c.edgeOf p₁ a, c.src_edgeOf p₁ a, (c.toFLTS_tr p₁ a).symm⟩
      rw [hz₁_only _ hz_adj, hp₁_only _ hp_adj]
    cases u with
    | nil =>
      refine ⟨[⟨0, hd_pos⟩], ?_⟩
      change c.toFLTS.tr z₁ ⟨0, hd_pos⟩ = c.toFLTS.tr p₁ ⟨0, hd_pos⟩
      exact hstep_same ⟨0, hd_pos⟩
    | cons a u' =>
      refine ⟨[], ?_⟩
      simp only [List.append_nil]
      change c.toFLTS.mtr (c.toFLTS.tr z₁ a) u' = c.toFLTS.mtr (c.toFLTS.tr p₁ a) u'
      rw [hstep_same a]
  · push Not at hz₁_only
    obtain ⟨w, hw_adj, hw_ne⟩ := hz₁_only
    have hopt_z := hopt_upd f hf_mem rfl hw_adj
    have hz₁_not_per : z₁ ∉ Function.periodicPts f := by
      rw [← Cslib.FunctionalGraph.transientDepth_eq_zero_iff]; omega
    have hw_not_z₁ : ∀ k : ℕ, f^[k] w ≠ z₁ := by
      intro k hk
      have hroot_z₁ : cycRoot f z₁ = r₁ := cycRoot_iterate f x₁ (h - 1) (by omega)
      have ⟨hcyc_lt, hdep_x₂⟩ := flip_inside_subtree f hz₁_not_per ⟨k, hk⟩ (x₂ := x₂)
        (by rw [hroot_z₁]; exact hroot_ne)
      have hmax_eq : maxDepth (Function.update f z₁ w) = maxDepth f := by
        apply le_antisymm hopt_z.1
        rw [← hh_def, ← hx₂, ← hdep_x₂]
        exact transientDepth_le_maxDepth _ x₂
      have := hopt_z.2 hmax_eq
      omega
    have hw_per : w ∈ Function.periodicPts f := by
      by_contra hnot_per
      have hLw_pos : 0 < Cslib.FunctionalGraph.transientDepth f w :=
        Nat.pos_of_ne_zero fun h0 =>
          hnot_per ((Cslib.FunctionalGraph.transientDepth_eq_zero_iff f w).mp h0)
      let f' := Function.update f z₁ w
      have hdep_z₁ : Cslib.FunctionalGraph.transientDepth f' z₁ =
          Cslib.FunctionalGraph.transientDepth f w + 1 :=
        transientDepth_update_disjoint_orbit f hw_not_z₁ hLw_pos
      have hne_before : ∀ j < h - 1, f^[j] x₁ ≠ z₁ := fun j hj heq => by
        have h1 := congrArg (Cslib.FunctionalGraph.transientDepth f) heq
        rw [Cslib.FunctionalGraph.transientDepth_iterate, hx₁, hz₁_dep] at h1
        omega
      have hf'_z₁ : f'^[h - 1] x₁ = z₁ :=
        iterate_update_eq_of_forall_ne f z₁ w x₁ (h - 1) hne_before
      have hdep_x₁ : Cslib.FunctionalGraph.transientDepth f' x₁ =
          h + Cslib.FunctionalGraph.transientDepth f w := by
        have h1 := Cslib.FunctionalGraph.transientDepth_iterate f' x₁ (h - 1)
        rw [hf'_z₁, hdep_z₁] at h1
        omega
      have hle := (transientDepth_le_maxDepth f' x₁).trans hopt_z.1
      omega
    let f' := Function.update f z₁ w
    have hf'_mem : f' ∈ SF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => by
      by_cases hx : x = z₁
      · subst hx; simpa [f'] using hw_adj
      · dsimp only [f']; rw [Function.update_of_ne hx]; exact hf_adj x⟩
    obtain ⟨hper_eq, hdep_eq, hroot_x₁'⟩ := reattach_level_one f hz₁_dep hw_per
    have hmax_f' : maxDepth f' = h :=
      (maxDepth_eq_of_forall_transientDepth_eq hdep_eq).trans hh_def.symm
    have hcyc_f' : cycSet f' = cycSet f := by
      ext v
      rw [mem_cycSet_iff, mem_cycSet_iff, hper_eq]
    have hscore_f' : score f' = score f := by
      dsimp only [score]
      rw [hmax_f', ← hh_def, hcyc_f']
    have hx₁_f' : Cslib.FunctionalGraph.transientDepth f' x₁ = h := (hdep_eq x₁).trans hx₁
    have hroot_f'_x₁ : cycRoot f' x₁ = w := by
      rw [cycRoot_eq, hx₁_f']
      exact hroot_x₁' x₁ h hh_pos hx₁ rfl
    by_cases huniq_f' : ∀ x : V, Cslib.FunctionalGraph.transientDepth f' x = h → f'^[h] x = w
    · exact hfinish_of_uniq f' hf'_mem w x₁ (hmax_f'.symm ▸ hh_pos) (hmax_f'.symm ▸ hx₁_f')
        (hmax_f'.symm ▸ huniq_f')
    push Not at huniq_f'
    obtain ⟨x₃, hx₃_f', hroot_ne3'⟩ := huniq_f'
    have hroot_ne3 : cycRoot f' x₃ ≠ cycRoot f' x₁ := by
      rw [hroot_f'_x₁, cycRoot_eq, hx₃_f']; exact hroot_ne3'
    have hex_in : ∃ y : V, G.toDigraph.Adj y x₁ := by
      have hex_ne : ∃ v : V, v ≠ x₁ := by
        by_contra hall
        push Not at hall
        have hle1 : Fintype.card V ≤ 1 := by
          have hsub : (Finset.univ : Finset V) ⊆ {x₁} :=
            fun v _ => Finset.mem_singleton.mpr (hall v)
          simpa using Finset.card_le_card hsub
        omega
      obtain ⟨v, hv⟩ := hex_ne
      obtain ⟨p⟩ := (Multidigraph.isStronglyConnected_iff G).mp hSC v x₁
      have hlast : ∀ {a b : V} (q : G.Walk a b), a ≠ b → ∃ y : V, G.toDigraph.Adj y b := by
        intro a b q hab
        induction q with
        | nil _ => exact absurd rfl hab
        | cons e hsrc htgt r ih =>
          rename_i a' c' b'
          by_cases hcb : c' = b'
          · subst hcb; exact ⟨a', (G.toDigraph_adj).mpr ⟨e, hsrc, htgt⟩⟩
          · exact ih hcb
      exact hlast p hv
    obtain ⟨y, hy_adj⟩ := hex_in
    obtain ⟨hy_per, hf_y⟩ := hincoming f hf_mem rfl hh_def.symm hx₁ hx₂ hroot_ne hy_adj
    obtain ⟨_, hf'_y⟩ := hincoming f' hf'_mem hscore_f' hmax_f' hx₁_f' hx₃_f' hroot_ne3 hy_adj
    have hagree_y : f'^[h + 1] y = f^[h + 1] y :=
      iterate_update_eq_of_forall_ne f z₁ w y (h + 1) fun j _ heq =>
        hz₁_not_per (heq ▸ mem_periodicPts_of_iterate_mem f hy_per j)
    rw [hroot_f'_x₁] at hf'_y
    exact absurd (hf'_y.symm.trans (hagree_y.trans hf_y)) hw_ne

end StablePairExistence

/-! ### Strong induction: $k$-synchronizing Road Coloring Theorem and Theorem 1 -/

section RoadColoringTheorems

variable {V : Type u} {E : Type v}

private theorem exists_outEdge_of_pos_outdegree {G : Multidigraph V E} {d : ℕ}
    (hd : G.HasConstantOutdegree d) (hd_pos : 0 < d) (x : V) :
    ∃ e : E, G.src e = x := by
  have hcard : Nat.card {e : E // G.src e = x} = d := (G.hasConstantOutdegree_iff d).mp hd x
  have hne : Nonempty {e : E // G.src e = x} := by
    by_contra h
    have h0 : Nat.card {e : E // G.src e = x} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp h))
    omega
  obtain ⟨⟨e, he⟩⟩ := hne
  exact ⟨e, he⟩

/-- If every vertex of a finite strongly connected constant-outdegree (`d ≥ 1`) multigraph `G` has
only one distinct out-neighbor, then `G` is a single directed cycle of length `Fintype.card V`, so
`G.cycleGcd = Fintype.card V`. -/
private theorem cycleGcd_eq_card_of_unique_outNeighbor [Fintype V]
    {G : Multidigraph V E} {d : ℕ}
    (hSC : G.IsStronglyConnected) (hd : G.HasConstantOutdegree d) (hd_pos : 0 < d)
    (huniq : ∀ u v₁ v₂ : V, G.toDigraph.Adj u v₁ → G.toDigraph.Adj u v₂ → v₁ = v₂) :
    G.cycleGcd = Fintype.card V := by
  classical
  by_cases hemp : IsEmpty V
  · have hc0 : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [hc0]
    have hno : G.cycleLengths = ∅ := by
      ext n
      rw [Multidigraph.mem_cycleLengths_iff]
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, x, -, -⟩
      exact hemp.false x
    exact zero_dvd_iff.mp ((G.dvd_cycleGcd_iff 0).mpr fun n hn => by rw [hno] at hn; exact hn.elim)
  have _ : Nonempty V := not_isEmpty_iff.mp hemp
  have hex_out : ∀ x : V, ∃ y : V, G.toDigraph.Adj x y := fun x => by
    obtain ⟨e, he⟩ := exists_outEdge_of_pos_outdegree hd hd_pos x
    exact ⟨G.tgt e, (G.toDigraph_adj).mpr ⟨e, he, rfl⟩⟩
  choose g hg_adj using hex_out
  have hwalk_eq : ∀ {x y : V} (p : G.Walk x y), g^[p.length] x = y := by
    intro x y p
    induction p with
    | nil x => rfl
    | cons e hsrc htgt q ih =>
      rw [Multidigraph.Walk.length_cons, Function.iterate_succ_apply]
      have h1 : g _ = _ := huniq _ (g _) _ (hg_adj _) ((G.toDigraph_adj).mpr ⟨e, hsrc, htgt⟩)
      rw [h1]
      exact ih
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hreach_all : ∀ y : V, ∃ k : ℕ, g^[k] v₀ = y := fun y => by
    obtain ⟨p⟩ := (Multidigraph.isStronglyConnected_iff G).mp hSC v₀ y
    exact ⟨p.length, hwalk_eq p⟩
  have hv₀_per : v₀ ∈ Function.periodicPts g := by
    obtain ⟨p⟩ := (Multidigraph.isStronglyConnected_iff G).mp hSC (g v₀) v₀
    refine ⟨p.length + 1, Nat.succ_pos _, ?_⟩
    change g^[p.length + 1] v₀ = v₀
    rw [Function.iterate_succ_apply]
    exact hwalk_eq p
  have hdep0 : Cslib.FunctionalGraph.transientDepth g v₀ = 0 :=
    Cslib.FunctionalGraph.transientDepth_eq_zero_of_mem_periodicPts g hv₀_per
  set m := Cslib.FunctionalGraph.cycleLength g v₀
  have hm_pos : 0 < m := Cslib.FunctionalGraph.cycleLength_pos g v₀
  have hper_m : Function.IsPeriodicPt g m v₀ := by
    have hp := Cslib.FunctionalGraph.isPeriodicPt_cycleLength g v₀
    rwa [hdep0, Function.iterate_zero_apply] at hp
  have hbij : Function.Bijective (fun i : Fin m => g^[i.val] v₀) := by
    refine ⟨?_, ?_⟩
    · intro i j heq
      have hinj := Cslib.FunctionalGraph.orbit_prefix_injective g v₀
      have hi : i.val < Cslib.FunctionalGraph.transientDepth g v₀ + m := by omega
      have hj : j.val < Cslib.FunctionalGraph.transientDepth g v₀ + m := by omega
      have hval : (⟨i.val, hi⟩ :
          Fin (Cslib.FunctionalGraph.transientDepth g v₀ + m)) = ⟨j.val, hj⟩ :=
        hinj heq
      exact Fin.ext (by simpa [Fin.ext_iff] using hval)
    · intro y
      obtain ⟨k, hk⟩ := hreach_all y
      refine ⟨⟨k % m, Nat.mod_lt k hm_pos⟩, ?_⟩
      exact (iterate_mod_of_isPeriodicPt hper_m k).trans hk
  have hm_eq_card : m = Fintype.card V := by
    simpa [Fintype.card_fin] using Fintype.card_of_bijective hbij
  have hdvd1 : m ∣ G.cycleGcd := by
    rw [G.dvd_cycleGcd_iff]
    intro n hn
    rw [Multidigraph.mem_cycleLengths_iff] at hn
    obtain ⟨hpos, x, p, hlen⟩ := hn
    obtain ⟨k, hk⟩ := hreach_all x
    have hgx : g^[n] x = x := by rw [← hlen]; exact hwalk_eq p
    have hgv₀ : g^[k + n] v₀ = g^[k] v₀ := by
      rw [Nat.add_comm k n, Function.iterate_add_apply, hk, hgx]
    have hiff := Cslib.FunctionalGraph.iterate_apply_eq_iterate_apply_iff g v₀ (a := k) (b := k + n)
      (by omega)
    have h2 := (hiff.mp hgv₀.symm).2
    simpa [Nat.add_sub_cancel_left] using h2
  have hm_mem : m ∈ G.cycleLengths := by
    have hex_walk : ∀ k : ℕ, ∃ p : G.Walk v₀ (g^[k] v₀), p.length = k := by
      intro k
      induction k with
      | zero => exact ⟨.nil v₀, rfl⟩
      | succ k ih =>
        obtain ⟨p, hp⟩ := ih
        obtain ⟨e, hsrc, htgt⟩ := (G.toDigraph_adj).mp (hg_adj (g^[k] v₀))
        have hstep : ∃ q : G.Walk (g^[k] v₀) (g^[k + 1] v₀), q.length = 1 := by
          rw [Function.iterate_succ_apply']
          exact ⟨.cons e hsrc htgt (.nil _), rfl⟩
        obtain ⟨q, hq⟩ := hstep
        exact ⟨p.append q, by rw [Multidigraph.Walk.length_append, hp, hq]⟩
    have hex_closed : ∃ p : G.Walk v₀ v₀, p.length = m :=
      (fun {w : V} (hw : w = v₀) (h : ∃ p : G.Walk v₀ w, p.length = m) => hw ▸ h)
        hper_m (hex_walk m)
    obtain ⟨p, hp⟩ := hex_closed
    exact (G.mem_cycleLengths_iff m).mpr ⟨hm_pos, v₀, p, hp⟩
  have hdvd2 : G.cycleGcd ∣ m := G.cycleGcd_dvd_of_mem_cycleLengths hm_mem
  rw [← hm_eq_card]
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Strong induction on `n = Nat.card V` for universe-homogeneous edge types `E : Type u`. -/
private theorem exists_kSynchronizing_of_cycleGcd_le_sameUniv :
    ∀ (n : ℕ) {V E : Type u} [Finite V] [Finite E]
      (G : Multidigraph V E) (d k : ℕ),
      Nat.card V = n →
      G.IsStronglyConnected →
      G.HasConstantOutdegree d →
      0 < d →
      G.cycleGcd ≤ k →
      ∃ c : G.CompleteColoring (Fin d), c.IsKSynchronizing k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E _ _ G d k hcardV hSC hd hd_pos hgk
    classical
    have _ : Fintype V := Fintype.ofFinite V
    by_cases hbranch : ∃ u v₁ v₂ : V, G.toDigraph.Adj u v₁ ∧ G.toDigraph.Adj u v₂ ∧ v₁ ≠ v₂
    · obtain ⟨c, p, q, hpq_ne, hstab⟩ := exists_coloring_with_stablePair hSC hd hd_pos hbranch
      let hr := isCongruence_stabilityClosure c.toFLTS
      let GQ := quotientMultidigraph c.toFLTS hr
      have hSC_Q : GQ.IsStronglyConnected := quotientMultidigraph_isStronglyConnected c hr hSC
      have hd_Q : GQ.HasConstantOutdegree d := by
        simpa [Nat.card_fin] using quotientMultidigraph_hasConstantOutdegree c.toFLTS hr
      have hgcd_Q : GQ.cycleGcd = G.cycleGcd :=
        quotientMultidigraph_cycleGcd_eq_of_stability hSC c
      have hcard_lt : Nat.card (QuotientState hr) < n := by
        rw [← hcardV, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hmk_eq : Quotient.mk hr.toSetoid p = Quotient.mk hr.toSetoid q :=
          (hr.mk_eq_mk_iff).mpr ((stabilityClosure_iff_stablePair c.toFLTS p q).mpr hstab)
        have hsurj : (Finset.univ.image (Quotient.mk hr.toSetoid)) = Finset.univ := by
          ext r
          simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact Quotient.inductionOn r fun x => ⟨x, rfl⟩
        have hsub : (Finset.univ.image (Quotient.mk hr.toSetoid)) ⊆
            (Finset.univ.erase q).image (Quotient.mk hr.toSetoid) := by
          intro r hr_mem
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hr_mem
          by_cases hxq : x = q
          · subst hxq
            exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpq_ne, Finset.mem_univ p⟩, hmk_eq⟩
          · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxq, Finset.mem_univ x⟩, rfl⟩
        calc Fintype.card (QuotientState hr)
            = (Finset.univ.image (Quotient.mk hr.toSetoid)).card := by rw [hsurj]; rfl
          _ ≤ ((Finset.univ.erase q).image (Quotient.mk hr.toSetoid)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.erase q).card := Finset.card_image_le
          _ < (Finset.univ : Finset V).card := Finset.card_erase_lt_of_mem (Finset.mem_univ q)
      obtain ⟨cQ, hcQ⟩ := ih (Nat.card (QuotientState hr)) hcard_lt GQ d k rfl
        hSC_Q hd_Q hd_pos (hgcd_Q.symm ▸ hgk)
      exact ⟨liftRecoloring c hr cQ, liftRecoloring_isKSynchronizing c cQ hcQ⟩
    · push Not at hbranch
      have hgcd_eq : G.cycleGcd = Fintype.card V :=
        cycleGcd_eq_card_of_unique_outNeighbor hSC hd hd_pos hbranch
      obtain ⟨c⟩ := Multidigraph.exists_completeColoring_of_hasConstantOutdegree hd
      refine ⟨c, (Multidigraph.CompleteColoring.isKSynchronizing_iff c k).mpr
        ⟨[⟨0, hd_pos⟩], (isKSynchronizingWord_iff c.toFLTS k _).mpr
          ⟨List.cons_ne_nil _ _, Finset.univ, by simpa [← hgcd_eq] using hgk,
            fun _ => Finset.mem_univ _⟩⟩⟩

/-- Universe-polymorphic wrapper: any `G : Multidigraph V E` with constant outdegree `d > 0`
admits a `k`-synchronizing coloring whenever `G.cycleGcd ≤ k`. -/
private theorem exists_kSynchronizing_of_cycleGcd_le [Finite V] [Finite E]
    {G : Multidigraph V E} {d k : ℕ}
    (hSC : G.IsStronglyConnected) (hd : G.HasConstantOutdegree d) (hd_pos : 0 < d)
    (hgk : G.cycleGcd ≤ k) :
    ∃ c : G.CompleteColoring (Fin d), c.IsKSynchronizing k := by
  -- Use `c₀` to present `G` as a multigraph with edge type `V × Fin d : Type u`, apply the
  -- same-universe induction, and transport the resulting coloring back along `c₀`.
  obtain ⟨c₀⟩ := Multidigraph.exists_completeColoring_of_hasConstantOutdegree hd
  let G' : Multidigraph V (V × Fin d) :=
    { src := fun e => e.1
      tgt := fun e => c₀.toFLTS.tr e.1 e.2 }
  have hwalk_to : ∀ {x y : V} (p : G.Walk x y), ∃ q : G'.Walk x y, q.length = p.length := by
    intro x y p
    induction p with
    | nil x => exact ⟨.nil x, rfl⟩
    | cons e hsrc htgt _ ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨.cons (G.src e, c₀.color e) hsrc
        (by change c₀.toFLTS.tr (G.src e) (c₀.color e) = _; rw [c₀.toFLTS_tr_eq_tgt rfl rfl, htgt])
        q, by simp [hq]⟩
  have hwalk_from : ∀ {x y : V} (p : G'.Walk x y), ∃ q : G.Walk x y, q.length = p.length := by
    intro x y p
    induction p with
    | nil x => exact ⟨.nil x, rfl⟩
    | cons e hsrc htgt _ ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨.cons (c₀.edgeOf e.1 e.2) ((c₀.src_edgeOf e.1 e.2).trans hsrc)
        (by rw [← c₀.toFLTS_tr e.1 e.2]; exact htgt) q, by simp [hq]⟩
  have hSC' : G'.IsStronglyConnected := (Multidigraph.isStronglyConnected_iff G').mpr fun x y => by
    obtain ⟨p⟩ := (Multidigraph.isStronglyConnected_iff G).mp hSC x y
    obtain ⟨q, -⟩ := hwalk_to p
    exact ⟨q⟩
  have hd' : G'.HasConstantOutdegree d := (G'.hasConstantOutdegree_iff d).mpr fun x => by
    let e_eq : {e : V × Fin d // e.1 = x} ≃ Fin d :=
      { toFun := fun e => e.1.2
        invFun := fun a => ⟨(x, a), rfl⟩
        left_inv := fun ⟨⟨x', a⟩, hx⟩ => by subst hx; rfl
        right_inv := fun _ => rfl }
    simpa [Nat.card_fin] using Nat.card_congr e_eq
  have hgcd' : G'.cycleGcd = G.cycleGcd := by
    have hcyc_eq : G'.cycleLengths = G.cycleLengths := by
      ext n
      rw [Multidigraph.mem_cycleLengths_iff, Multidigraph.mem_cycleLengths_iff]
      constructor
      · rintro ⟨hpos, x, p, hlen⟩
        obtain ⟨q, hq⟩ := hwalk_from p
        exact ⟨hpos, x, q, hq.trans hlen⟩
      · rintro ⟨hpos, x, p, hlen⟩
        obtain ⟨q, hq⟩ := hwalk_to p
        exact ⟨hpos, x, q, hq.trans hlen⟩
    apply Nat.dvd_antisymm
    · rw [G.dvd_cycleGcd_iff]
      intro n hn
      exact G'.cycleGcd_dvd_of_mem_cycleLengths (hcyc_eq.symm ▸ hn)
    · rw [G'.dvd_cycleGcd_iff]
      intro n hn
      exact G.cycleGcd_dvd_of_mem_cycleLengths (hcyc_eq ▸ hn)
  obtain ⟨c', hc'⟩ := exists_kSynchronizing_of_cycleGcd_le_sameUniv (Nat.card V) G' d k rfl
    hSC' hd' hd_pos (hgcd'.symm ▸ hgk)
  let c : G.CompleteColoring (Fin d) :=
    { color := fun e => c'.color (G.src e, c₀.color e)
      deterministic := by
        intro e₁ e₂ hsrc hcol
        have heq := c'.deterministic (by change G.src e₁ = G.src e₂; exact hsrc) hcol
        exact c₀.deterministic hsrc (congrArg Prod.snd heq)
      complete := by
        intro x a
        obtain ⟨⟨x', b⟩, hx, hcol⟩ := c'.complete x a
        change x' = x at hx
        subst x'
        obtain ⟨e, hsrc, hcb⟩ := c₀.complete x b
        refine ⟨e, hsrc, ?_⟩
        simpa [hsrc, hcb] using hcol }
  have htr_eq : ∀ (x : V) (a : Fin d), c.toFLTS.tr x a = c'.toFLTS.tr x a := fun x a => by
    let b := (c'.edgeOf x a).2
    have hx : (c'.edgeOf x a).1 = x := c'.src_edgeOf x a
    have hcol : c'.color (x, b) = a := by
      have := c'.color_edgeOf x a
      rwa [← Prod.mk.eta (p := c'.edgeOf x a), hx] at this
    have hsrc := c₀.src_edgeOf x b
    have hcb := c₀.color_edgeOf x b
    have h1 := c.toFLTS_tr_eq_tgt (e := c₀.edgeOf x b) hsrc
      (by change c'.color (G.src (c₀.edgeOf x b), c₀.color (c₀.edgeOf x b)) = a
          rw [hsrc, hcb, hcol])
    have h2 : c'.toFLTS.tr x a = c₀.toFLTS.tr x b := by
      rw [c'.toFLTS_tr x a]
      change c₀.toFLTS.tr (c'.edgeOf x a).1 b = c₀.toFLTS.tr x b
      rw [hx]
    rw [h1, h2, c₀.toFLTS_tr x b]
  have hmtr_eq : ∀ (x : V) (s : List (Fin d)), c.toFLTS.mtr x s = c'.toFLTS.mtr x s := by
    intro x s
    induction s generalizing x with
    | nil => rfl
    | cons a s ih =>
      change c.toFLTS.mtr (c.toFLTS.tr x a) s = c'.toFLTS.mtr (c'.toFLTS.tr x a) s
      rw [htr_eq x a, ih]
  refine ⟨c, (Multidigraph.CompleteColoring.isKSynchronizing_iff c k).mpr ?_⟩
  obtain ⟨s, hs⟩ := (Multidigraph.CompleteColoring.isKSynchronizing_iff c' k).mp hc'
  obtain ⟨hs_ne, S, hSk, hmem⟩ := (isKSynchronizingWord_iff c'.toFLTS k s).mp hs
  exact ⟨s, (isKSynchronizingWord_iff c.toFLTS k s).mpr
    ⟨hs_ne, S, hSk, fun x => by rw [hmtr_eq x s]; exact hmem x⟩⟩

/-- **Generalized ($k$-synchronizing) Road Coloring Theorem (Subsection 3.1, `main.tex:268-291`):**
Let `G` be a finite strongly connected directed multigraph of constant outdegree `d > 0` on a
nonempty vertex set. Then `G` admits a $k$-synchronizing coloring if and only if
`G.cycleGcd ≤ k`. -/
theorem hasKSynchronizingColoring_iff [Finite V] [Finite E] [Nonempty V]
    {G : Multidigraph V E} {d : ℕ}
    (hSC : G.IsStronglyConnected) (hd : G.HasConstantOutdegree d) (hd_pos : 0 < d) (k : ℕ) :
    G.HasKSynchronizingColoring k ↔ G.cycleGcd ≤ k := by
  constructor
  · intro hk
    rw [Multidigraph.hasKSynchronizingColoring_iff] at hk
    obtain ⟨d', c, hc⟩ := hk
    rw [Multidigraph.CompleteColoring.isKSynchronizing_iff] at hc
    obtain ⟨s, hs⟩ := hc
    obtain ⟨-, hcard_le⟩ := (isKSynchronizingWord_iff_ncard_le c.toFLTS k s).mp hs
    have hg_pos : 0 < G.cycleGcd := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨e, he⟩ := exists_outEdge_of_pos_outdegree hd hd_pos v₀
      obtain ⟨q⟩ := (Multidigraph.isStronglyConnected_iff G).mp hSC (G.tgt e) v₀
      exact G.cycleGcd_pos_of_nonempty_cycleLengths
        ⟨_, (G.mem_cycleLengths_iff _).mpr ⟨by simp, v₀, .cons e he rfl q, rfl⟩⟩
    exact (cycleGcd_le_graphImage_ncard hSC hg_pos c s).trans hcard_le
  · intro hgk
    rw [Multidigraph.hasKSynchronizingColoring_iff]
    obtain ⟨c, hc⟩ := exists_kSynchronizing_of_cycleGcd_le hSC hd hd_pos hgk
    exact ⟨d, c, hc⟩

/-- **Minimal $k$ for $k$-synchronizing coloring (`main.tex:284-286`):**
For any finite strongly connected directed multigraph of constant outdegree `d > 0` on a nonempty
vertex set, the minimal value of `k` admitting a $k$-synchronizing coloring is `G.cycleGcd`. -/
theorem minimal_kSynchronizing_eq_cycleGcd [Finite V] [Finite E] [Nonempty V]
    {G : Multidigraph V E} {d : ℕ}
    (hSC : G.IsStronglyConnected) (hd : G.HasConstantOutdegree d) (hd_pos : 0 < d) :
    G.HasKSynchronizingColoring G.cycleGcd ∧
      ∀ k : ℕ, G.HasKSynchronizingColoring k → G.cycleGcd ≤ k :=
  ⟨(hasKSynchronizingColoring_iff hSC hd hd_pos G.cycleGcd).mpr le_rfl,
    fun k hk => (hasKSynchronizingColoring_iff hSC hd hd_pos k).mp hk⟩

/-- **Theorem 1 (`main.tex:241-247`, , Trahtman's Road Coloring Theorem):**
Let every vertex of a finite strongly connected directed multigraph `Γ` have the same number of
outgoing edges. Then `Γ` has a synchronizing coloring if and only if the greatest common divisor
of lengths of all its cycles is `1`. -/
theorem theorem_1_road_coloring [Finite V] [Finite E] {G : Multidigraph V E}
    (hSC : G.IsStronglyConnected) (hd : ∃ d : ℕ, G.HasConstantOutdegree d) :
    G.HasSynchronizingColoring ↔ G.cycleGcd = 1 := by
  obtain ⟨d, hd⟩ := hd
  by_cases hemp : IsEmpty V
  · constructor
    · intro hsync
      rw [Multidigraph.hasSynchronizingColoring_iff] at hsync
      obtain ⟨d', c, hc⟩ := hsync
      rw [Multidigraph.CompleteColoring.isSynchronizing_iff] at hc
      obtain ⟨s, hs⟩ := hc
      obtain ⟨-, q, -⟩ := (isSynchronizingWord_iff c.toFLTS s).mp hs
      exact (hemp.false q).elim
    · intro h1
      have hno : G.cycleLengths = ∅ := by
        ext n
        rw [Multidigraph.mem_cycleLengths_iff]
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, x, -, -⟩
        exact hemp.false x
      have h0 : G.cycleGcd = 0 :=
        zero_dvd_iff.mp ((G.dvd_cycleGcd_iff 0).mpr fun n hn => by rw [hno] at hn; exact hn.elim)
      omega
  have _ : Nonempty V := not_isEmpty_iff.mp hemp
  by_cases hd0 : d = 0
  · subst hd0
    constructor
    · intro hsync
      rw [Multidigraph.hasSynchronizingColoring_iff] at hsync
      obtain ⟨d', c, hc⟩ := hsync
      rw [Multidigraph.CompleteColoring.isSynchronizing_iff] at hc
      obtain ⟨s, hs⟩ := hc
      obtain ⟨hs_ne, -⟩ := (isSynchronizingWord_iff c.toFLTS s).mp hs
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hd'_eq : d' = 0 := by
        have h1 := (c.hasConstantOutdegree |> (G.hasConstantOutdegree_iff _).mp) v₀
        have h2 := ((G.hasConstantOutdegree_iff 0).mp hd) v₀
        rw [Nat.card_fin] at h1
        exact h1.symm.trans h2
      cases s with
      | nil => exact absurd rfl hs_ne
      | cons a _ => exact Fin.elim0 (hd'_eq ▸ a)
    · intro h1
      have hemp_E : IsEmpty E := ⟨fun e => by
        have h0 := ((G.hasConstantOutdegree_iff 0).mp hd) (G.src e)
        have hpos : 0 < Nat.card {e' : E // G.src e' = G.src e} :=
          Nat.card_pos_iff.mpr ⟨⟨⟨e, rfl⟩⟩, inferInstance⟩
        omega⟩
      have hno : G.cycleLengths = ∅ := by
        ext n
        rw [Multidigraph.mem_cycleLengths_iff]
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hpos, x, p, hlen⟩
        cases p with
        | nil _ => simp at hlen; omega
        | cons e _ _ _ => exact hemp_E.false e
      have h0 : G.cycleGcd = 0 :=
        zero_dvd_iff.mp ((G.dvd_cycleGcd_iff 0).mpr fun n hn => by rw [hno] at hn; exact hn.elim)
      omega
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hg_pos : 0 < G.cycleGcd := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨e, he⟩ := exists_outEdge_of_pos_outdegree hd hd_pos v₀
    obtain ⟨q⟩ := (Multidigraph.isStronglyConnected_iff G).mp hSC (G.tgt e) v₀
    exact G.cycleGcd_pos_of_nonempty_cycleLengths
      ⟨_, (G.mem_cycleLengths_iff _).mpr ⟨by simp, v₀, .cons e he rfl q, rfl⟩⟩
  have hsync_iff_k1 : G.HasSynchronizingColoring ↔ G.HasKSynchronizingColoring 1 := by
    rw [Multidigraph.hasSynchronizingColoring_iff, Multidigraph.hasKSynchronizingColoring_iff]
    constructor
    · rintro ⟨d', c, hc⟩
      rw [Multidigraph.CompleteColoring.isSynchronizing_iff] at hc
      obtain ⟨s, hs⟩ := hc
      exact ⟨d', c, (Multidigraph.CompleteColoring.isKSynchronizing_iff c 1).mpr
        ⟨s, (isKSynchronizingWord_one_iff c.toFLTS s).mpr hs⟩⟩
    · rintro ⟨d', c, hc⟩
      rw [Multidigraph.CompleteColoring.isKSynchronizing_iff] at hc
      obtain ⟨s, hs⟩ := hc
      exact ⟨d', c, (Multidigraph.CompleteColoring.isSynchronizing_iff c).mpr
        ⟨s, (isKSynchronizingWord_one_iff c.toFLTS s).mp hs⟩⟩
  rw [hsync_iff_k1, hasKSynchronizingColoring_iff hSC hd hd_pos 1]
  omega

end RoadColoringTheorems

end Papers.arxiv_2011_05575
