module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salwa Faour, Fabian Kuhn, "Approximate
   Bipartite Vertex Cover in the CONGEST Model", arXiv:2011.10014,
   https://arxiv.org/abs/2011.10014. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10014.ClusteringDetDefs
public import Papers.arxiv_2011_10014.ClusteringGivenCore
public import Papers.arxiv_2011_10014.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Guarantees for Lemma 4.3: Termination, Separation, Congestion, and Density

Establishes all four main guarantees of the pure deterministic Rozhoň–Ghaffari state machine
(`rgRunAll` from `ClusteringDetDefs`) on `{0, 1}`-edge-weighted graphs:
1. Weight-doubling phase termination (`rgRunPhase_all_inactive`),
2. Bit-by-bit `3`-hop separation (`rgRunPhase_bit_sep`),
3. Per-phase edge-congestion growth `≤ 2` (`rgRunPhase_edgeTrees_growth`), and
4. Potential-function dead-weight bound (`rgRunPhase_deadWeight_le`),
assembling them into `rgRunAll_spec` (producing a `(1 - λ)`-dense, `3`-hop separated,
`(2 * b, 2 * b * S_steps)`-routable clustering).

## Main definitions

* `Papers.arxiv_2011_10014.deadWeight`: total vertex weight of unclustered vertices.

## Main results

* `Papers.arxiv_2011_10014.rgRunPhase_all_inactive`: after `M_thr * (2 * clog₂(n + 2))` steps,
  no blue cluster remains active.
* `Papers.arxiv_2011_10014.rgRunPhase_bit_sep`: at the end of phase `i`, living clusters
  differing in any bit `≤ i` are `3`-hop separated.
* `Papers.arxiv_2011_10014.rgRunPhase_edgeTrees_growth`: each edge's tree list grows by at most
  `2` clusters per phase.
* `Papers.arxiv_2011_10014.rgRunPhase_deadWeight_le`: `M_thr * deadWeight` grows by at most
  `∑ ν(u)` per phase.
* `Papers.arxiv_2011_10014.rgRunAll_spec`: full `(1 - λ)`-dense, `3`-hop separated,
  `(2 * b, 2 * b * S_steps)`-routable clustering guarantee.
-/

public section

namespace Papers.arxiv_2011_10014

open Cslib.Distributed.LocalGraph SimpleGraph

/-! ### Step Monotonicity & Weight Growth Helpers -/

private theorem rgStep_blue_monotone {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {i stepLvl M_thr : ℕ} {cfg : V → RGNode} {u : V} {c : ℕ}
    (hcl : (cfg u).cluster = some c) (hblue : c.testBit i = false) :
    (rgStep N i stepLvl M_thr cfg u).cluster = some c := by
  have hnot_red : isLivingRed i (cfg u) = false := by simp [isLivingRed_eq, hcl, hblue]
  have hch : rgPropChoice N i cfg u = none := by simp [rgPropChoice_eq, hnot_red]
  rw [rgStep_cluster, hch, hcl]

private theorem rgStep_inactive_blue_stays {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (N : PortNumbering G) {i stepLvl M_thr : ℕ} {cfg : V → RGNode}
    {u : V} {c : ℕ} (hcl : (cfg u).cluster = some c) (hblue : c.testBit i = false)
    (hact : (cfg u).active = false) :
    (rgStep N i stepLvl M_thr cfg u).cluster = some c ∧
    (rgStep N i stepLvl M_thr cfg u).active = false := by
  have hnot_red : isLivingRed i (cfg u) = false := by simp [isLivingRed_eq, hcl, hblue]
  have hch : rgPropChoice N i cfg u = none := by simp [rgPropChoice_eq, hnot_red]
  rw [rgStep_cluster, rgStep_active, hch]; simp [hact, hcl]

private theorem rgStep_dead_stays {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {i stepLvl M_thr : ℕ} {cfg : V → RGNode} {u : V}
    (hcl : (cfg u).cluster = none) :
    (rgStep N i stepLvl M_thr cfg u).cluster = none := by
  have hnot_red : isLivingRed i (cfg u) = false := by simp [isLivingRed_eq, hcl]
  have hch : rgPropChoice N i cfg u = none := by simp [rgPropChoice_eq, hnot_red]
  rw [rgStep_cluster, hch, hcl]

private theorem rgStep_weight_growth {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) {i stepLvl M_thr : ℕ} {cfg : V → RGNode}
    {c : ℕ} (hblue : c.testBit i = false)
    (hacc : rgAccept N i M_thr cfg c = true) :
    rgClusterWeight cfg c + rgPropWeight N i cfg c ≤
      rgClusterWeight (rgStep N i stepLvl M_thr cfg) c := by
  rw [rgClusterWeight_eq, rgClusterWeight_eq, rgPropWeight_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hcu : (cfg u).cluster = some c
  · have hnot_red : isLivingRed i (cfg u) = false := by simp [isLivingRed_eq, hcu, hblue]
    have hch : rgPropChoice N i cfg u = none := by simp [rgPropChoice_eq, hnot_red]
    have hcu' : (rgStep N i stepLvl M_thr cfg u).cluster = some c :=
      rgStep_blue_monotone N hcu hblue
    have hw_eq : (rgStep N i stepLvl M_thr cfg u).weight = (cfg u).weight := rfl
    simp [hcu, hch, hcu', hw_eq]
  · by_cases hpr : (rgPropChoice N i cfg u).map (fun t ↦ t.2.1) = some c
    · cases hch : rgPropChoice N i cfg u with
      | none => simp [hch] at hpr
      | some tr =>
        rcases tr with ⟨bh, c', p⟩
        simp only [hch, Option.map_some, Option.some.injEq] at hpr
        subst hpr
        have hcu' : (rgStep N i stepLvl M_thr cfg u).cluster = some c' := by
          rw [rgStep_cluster, hch]; simp [hacc]
        have hw_eq : (rgStep N i stepLvl M_thr cfg u).weight = (cfg u).weight := rfl
        simp [hcu, hcu', hw_eq]
    · simp [hcu, hpr]

/-! ### Phase Termination & Bit-`i` Separation -/

private theorem rgRunPhasePrefix_inv {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput) {i M_thr S_steps : ℕ}
    {cfg : V → RGNode} (hinv0 : RGInvariant N x i (2 * (i * S_steps)) cfg) :
    ∀ s, RGInvariant N x i (2 * (i * S_steps + s)) (rgRunPhasePrefix N i M_thr S_steps cfg s) := by
  intro s
  induction s with
  | zero =>
    rw [rgRunPhasePrefix_zero, add_zero]; exact rgStartPhase_inv N x hinv0 hinv0.prefix_sep
  | succ s ih =>
    have heq : 2 * (i * S_steps + (s + 1)) = 2 * (i * S_steps + s) + 2 := by ring
    rw [heq]; exact rgStep_inv N x ih

/-- Weight-doubling termination: after `S_steps = M_thr * (2 * Nat.clog 2 (n + 2))` steps (with
`1 ≤ M_thr`), no vertex remains active in bit-phase `i`. -/
theorem rgRunPhase_all_inactive {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput)
    {n i M_thr : ℕ} (hcard : Fintype.card V = n) (hM1 : 1 ≤ M_thr)
    {cfg : V → RGNode}
    (hinv0 : RGInvariant N x i (2 * (i * (M_thr * (2 * Nat.clog 2 (n + 2))))) cfg) :
    let S_steps := M_thr * (2 * Nat.clog 2 (n + 2))
    ∀ u : V, (rgRunPhase N i M_thr S_steps cfg u).active = false := by
  classical
  set L := Nat.clog 2 (n + 2)
  set S_steps := M_thr * (2 * L)
  let cur := rgRunPhasePrefix N i M_thr S_steps cfg
  have hcur_inv := rgRunPhasePrefix_inv N x (M_thr := M_thr) hinv0
  dsimp only
  intro u
  by_contra hact
  have hact_t : (cur S_steps u).active = true := by
    cases h : (cur S_steps u).active
    · exact absurd h hact
    · rfl
  obtain ⟨c, hcl_end, hblue⟩ := (hcur_inv S_steps).active_blue u hact_t
  have hall_act : ∀ s ≤ S_steps,
      (∃ w : V, (cur s w).cluster = some c ∧ (cur s w).active = true) ∧
      (s < S_steps → rgAccept N i M_thr (cur s) c = true) := by
    intro s hs
    have hback : ∀ k ≤ S_steps,
        ∃ w : V, (cur (S_steps - k) w).cluster = some c ∧ (cur (S_steps - k) w).active = true := by
      intro k
      induction k with
      | zero => intro _; exact ⟨u, by simpa using hcl_end, by simpa using hact_t⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hcw, hactw⟩ := ih (by omega)
        have heq_idx : S_steps - k = (S_steps - (k + 1)) + 1 := by omega
        rw [heq_idx] at hcw hactw
        dsimp only [cur] at hcw hactw
        rw [rgRunPhasePrefix_succ, rgStep_cluster] at hcw
        rw [rgRunPhasePrefix_succ, rgStep_active] at hactw
        cases hch : rgPropChoice N i (cur (S_steps - (k + 1))) w with
        | some tr =>
          rcases tr with ⟨bh, c', p⟩
          rw [hch] at hcw hactw; dsimp only at hcw hactw
          split_ifs at hcw with hacc
          · rcases Option.some.inj hcw with rfl
            obtain ⟨z, hactz, hcz, _⟩ := rgPropChoice_target_active N i _ hch
            exact ⟨z, hcz, hactz⟩
          · cases hcw; exact absurd hactw hacc
        | none =>
          rw [hch] at hcw hactw; dsimp only at hcw hactw
          split_ifs at hactw with hact0
          · exact ⟨w, hcw, hact0⟩
          · exact absurd hactw hact0
    have hex_s := hback (S_steps - s) (by omega)
    rw [Nat.sub_sub_self hs] at hex_s
    refine ⟨hex_s, fun hlt ↦ ?_⟩
    obtain ⟨w, hcw, hactw⟩ := hback (S_steps - (s + 1)) (by omega)
    rw [Nat.sub_sub_self (by omega)] at hcw hactw
    dsimp only [cur] at hcw hactw
    rw [rgRunPhasePrefix_succ, rgStep_cluster] at hcw
    rw [rgRunPhasePrefix_succ, rgStep_active] at hactw
    cases hch : rgPropChoice N i (cur s) w with
    | some tr =>
      rcases tr with ⟨bh, c', p⟩
      rw [hch] at hcw hactw; dsimp only at hcw hactw
      split_ifs at hcw with hacc
      · rcases Option.some.inj hcw with rfl; exact hactw
      · cases hcw; exact absurd hactw hacc
    | none =>
      rw [hch] at hcw hactw; dsimp only at hcw hactw
      split_ifs at hactw with hact0
      · rw [hcw] at hactw; exact hactw
      · exact absurd hactw hact0
  have hW0_pos : 1 ≤ rgClusterWeight (cur 0) c := by
    obtain ⟨w, hcw, _⟩ := (hall_act 0 (Nat.zero_le _)).1
    have hpw := (hcur_inv 0).pos_weight w c hcw
    rw [rgClusterWeight_eq]
    have hle := Finset.single_le_sum (f := fun v ↦
      if (cur 0 v).cluster = some c then (cur 0 v).weight else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
    rw [ite_eq_left hcw] at hle
    exact Nat.succ_le_of_lt (lt_of_lt_of_le hpw hle)
  have hgrow : ∀ s ≤ S_steps,
      ((1 : ℝ) + 1 / (M_thr : ℝ)) ^ s ≤ (rgClusterWeight (cur s) c : ℝ) := by
    intro s hs
    induction s with
    | zero =>
      simpa using (show (1 : ℝ) ≤ (rgClusterWeight (cur 0) c : ℝ) by exact_mod_cast hW0_pos)
    | succ s ih =>
      have hacc : rgAccept N i M_thr (cur s) c = true := (hall_act s (by omega)).2 (by omega)
      have hacc_p := of_decide_eq_true hacc
      have hstep_nat :
          rgClusterWeight (cur s) c + rgPropWeight N i (cur s) c ≤
            rgClusterWeight (cur (s + 1)) c :=
        rgStep_weight_growth N hblue hacc
      have hmul_nat :
          (M_thr + 1) * rgClusterWeight (cur s) c ≤
            M_thr * rgClusterWeight (cur (s + 1)) c := by
        have h1 : rgClusterWeight (cur s) c ≤ M_thr * rgPropWeight N i (cur s) c := hacc_p.2
        have h2 : M_thr * (rgClusterWeight (cur s) c + rgPropWeight N i (cur s) c) ≤
            M_thr * rgClusterWeight (cur (s + 1)) c := Nat.mul_le_mul_left M_thr hstep_nat
        linarith
      have hM_pos : (0 : ℝ) < (M_thr : ℝ) := by exact_mod_cast hM1
      have hstep_R :
          ((1 : ℝ) + 1 / (M_thr : ℝ)) * (rgClusterWeight (cur s) c : ℝ) ≤
            (rgClusterWeight (cur (s + 1)) c : ℝ) := by
        have hmul_R : ((M_thr : ℝ) + 1) * (rgClusterWeight (cur s) c : ℝ) ≤
            (M_thr : ℝ) * (rgClusterWeight (cur (s + 1)) c : ℝ) := by exact_mod_cast hmul_nat
        have hdiv : ((1 : ℝ) + 1 / (M_thr : ℝ)) = ((M_thr : ℝ) + 1) / (M_thr : ℝ) := by
          field_simp
        rw [hdiv, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
        linarith
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans hstep_R
  have hW_le_n2 : rgClusterWeight (cur S_steps) c ≤ n * n := by
    calc rgClusterWeight (cur S_steps) c
        ≤ ∑ v : V, (cur S_steps v).weight := Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega
      _ ≤ ∑ _v : V, n := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [(hcur_inv S_steps).static v |>.2.2]
          have h1 := nodeWeightOf_le (G.degree v) (x v).edgeWeight
          have h2 : G.degree v ≤ n := by
            rw [← hcard, ← Finset.card_univ]
            exact Finset.card_le_card (Finset.subset_univ (G.neighborFinset v))
          omega
      _ = n * n := by simp [hcard]
  have hbern : (2 : ℝ) ^ (2 * L) ≤ ((1 : ℝ) + 1 / (M_thr : ℝ)) ^ S_steps := by
    have hM_pos : (0 : ℝ) < (M_thr : ℝ) := by exact_mod_cast hM1
    have h1 : (2 : ℝ) ≤ ((1 : ℝ) + 1 / (M_thr : ℝ)) ^ M_thr := by
      have hge : (-2 : ℝ) ≤ 1 / (M_thr : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (M_thr : ℝ) := by positivity
        linarith
      have hb := one_add_mul_le_pow hge M_thr
      have hmul : (M_thr : ℝ) * (1 / (M_thr : ℝ)) = 1 := by field_simp
      linarith
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 (2 * L)
    rwa [← pow_mul] at hpow
  have h2pow_gt : (n * n : ℝ) < (2 : ℝ) ^ (2 * L) := by
    have hn2 : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have hsq : (n + 2) ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hn2 2
    have h2eq : (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
    have hlt : n * n < 2 ^ (2 * L) := by rw [← h2eq]; nlinarith
    exact_mod_cast hlt
  have hW_R : (rgClusterWeight (cur S_steps) c : ℝ) ≤ (n * n : ℝ) := by exact_mod_cast hW_le_n2
  linarith [hgrow S_steps le_rfl]

/-- Bit-`i` separation at the end of phase `i`: after all blue clusters become inactive, any living
blue vertex and living red vertex are at hop-distance at least `3` in `G`. -/
theorem rgRunPhase_bit_sep {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput)
    {n i M_thr : ℕ} (hcard : Fintype.card V = n) (hM1 : 1 ≤ M_thr)
    {cfg : V → RGNode}
    (hinv0 : RGInvariant N x i (2 * (i * (M_thr * (2 * Nat.clog 2 (n + 2))))) cfg) :
    let S_steps := M_thr * (2 * Nat.clog 2 (n + 2))
    let cfg_end := rgRunPhase N i M_thr S_steps cfg
    ∀ u v c₁ c₂, (cfg_end u).cluster = some c₁ → (cfg_end v).cluster = some c₂ →
      (∃ j < i + 1, c₁.testBit j ≠ c₂.testBit j) → (3 : ℕ∞) ≤ G.edist u v := by
  set L := Nat.clog 2 (n + 2)
  set S_steps := M_thr * (2 * L)
  let cur := rgRunPhasePrefix N i M_thr S_steps cfg
  have hcur_inv := rgRunPhasePrefix_inv N x (M_thr := M_thr) hinv0
  have hall_inact := rgRunPhase_all_inactive N x hcard hM1 hinv0
  dsimp only
  intro u v c₁ c₂ hu hv ⟨j, hj, hbit_ne⟩
  by_cases hj_lt : j < i
  · exact (hcur_inv S_steps).prefix_sep u v c₁ c₂ hu hv ⟨j, hj_lt, hbit_ne⟩
  · have hji : j = i := by omega
    rw [hji] at hbit_ne
    suffices hdir : ∀ a b ca cb, (cur S_steps a).cluster = some ca →
        (cur S_steps b).cluster = some cb → ca.testBit i = false → cb.testBit i = true →
        (3 : ℕ∞) ≤ G.edist a b by
      cases h1 : c₁.testBit i <;> cases h2 : c₂.testBit i
      · rw [h1, h2] at hbit_ne; exact absurd rfl hbit_ne
      · exact hdir u v c₁ c₂ hu hv h1 h2
      · rw [SimpleGraph.edist_comm]; exact hdir v u c₂ c₁ hv hu h2 h1
      · rw [h1, h2] at hbit_ne; exact absurd rfl hbit_ne
    intro a b ca cb ha hb hca hcb
    have hb_all : ∀ s ≤ S_steps, (cur s b).cluster = some cb := by
      have hback : ∀ k ≤ S_steps, (cur (S_steps - k) b).cluster = some cb := by
        intro k
        induction k with
        | zero => intro _; simpa using hb
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have heq : S_steps - k = (S_steps - (k + 1)) + 1 := by omega
          rw [heq] at hprev
          dsimp only [cur] at hprev
          rw [rgRunPhasePrefix_succ, rgStep_cluster] at hprev
          cases hch : rgPropChoice N i (cur (S_steps - (k + 1))) b with
          | some tr =>
            rcases tr with ⟨bh, c', p⟩
            rw [hch] at hprev; dsimp only at hprev
            split_ifs at hprev with hacc
            rcases Option.some.inj hprev with rfl
            obtain ⟨w, hactw, hcw, _⟩ := rgPropChoice_target_active N i _ hch
            obtain ⟨c'', hcw', hbl⟩ := (hcur_inv _).active_blue w hactw
            rw [hcw] at hcw'; rcases Option.some.inj hcw' with rfl
            rw [hbl] at hcb; cases hcb
          | none =>
            rw [hch] at hprev; exact hprev
      intro s hs
      simpa only [Nat.sub_sub_self hs] using hback (S_steps - s) (by omega)
    have hex_act : ∃ s < S_steps, (cur s a).cluster = some ca ∧ (cur s a).active = true := by
      have hstep_back : ∀ k ≤ S_steps,
          (∃ s < S_steps, (cur s a).cluster = some ca ∧ (cur s a).active = true) ∨
          (cur (S_steps - k) a).cluster = some ca := by
        intro k
        induction k with
        | zero => intro _; exact Or.inr (by simpa using ha)
        | succ k ih =>
          intro hk
          rcases ih (by omega) with hex | hcur_k
          · exact Or.inl hex
          · have heq : S_steps - k = (S_steps - (k + 1)) + 1 := by omega
            rw [heq] at hcur_k
            dsimp only [cur] at hcur_k
            rw [rgRunPhasePrefix_succ, rgStep_cluster] at hcur_k
            cases hch : rgPropChoice N i (cur (S_steps - (k + 1))) a with
            | some tr =>
              rcases tr with ⟨bh, c', p⟩
              rw [hch] at hcur_k; dsimp only at hcur_k
              split_ifs at hcur_k with hacc
              rcases Option.some.inj hcur_k with rfl
              have hact_next : (cur (S_steps - k) a).active = true := by
                rw [heq]; dsimp only [cur]; rw [rgRunPhasePrefix_succ, rgStep_active, hch]
                exact hacc
              have hlt : S_steps - k < S_steps := by
                by_contra hge
                have heqS : S_steps - k = S_steps := by omega
                rw [heqS] at hact_next
                have hf := hall_inact a
                change (rgRunPhase N i M_thr S_steps cfg a).active = true at hact_next
                rw [hf] at hact_next; cases hact_next
              have hcl_next : (cur (S_steps - k) a).cluster = some c' := by
                rw [heq]; dsimp only [cur]; rw [rgRunPhasePrefix_succ, rgStep_cluster, hch]
                simp [hacc]
              exact Or.inl ⟨S_steps - k, hlt, hcl_next, hact_next⟩
            | none =>
              rw [hch] at hcur_k; exact Or.inr hcur_k
      rcases hstep_back S_steps le_rfl with hex | ha0
      · exact hex
      · rw [Nat.sub_self] at ha0
        have hact0 : (cur 0 a).active = true := by
          dsimp only [cur] at ha0 ⊢
          rw [rgRunPhasePrefix_zero, rgStartPhase_cluster] at ha0
          rw [rgRunPhasePrefix_zero, rgStartPhase_active, ha0]; simp [hca]
        have hSpos : 0 < S_steps := by
          have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by
            have hp : n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
            rw [h] at hp; omega
          exact Nat.mul_pos hM1 (by omega)
        exact ⟨0, hSpos, ha0, hact0⟩
    obtain ⟨s, hs_lt, hsa_cl, hsa_act⟩ := hex_act
    by_contra hlt3
    push Not at hlt3
    have hred_b : isLivingRed i (cur s b) = true := by
      simp [isLivingRed_eq, hb_all s (by omega), hcb]
    have hprop_some : (rgPropChoice N i (cur s) b).isSome := by
      have hne_ab : a ≠ b := fun h ↦ by
        subst h; rw [ha] at hb; rcases Option.some.inj hb with rfl; rw [hca] at hcb; cases hcb
      have hed_ne_top : G.edist a b ≠ ⊤ := ne_top_of_lt hlt3
      have hreach : G.Reachable a b := SimpleGraph.reachable_of_edist_ne_top hed_ne_top
      have hdist_lt : G.dist a b < 3 := by
        rw [← hreach.coe_dist_eq_edist] at hlt3
        exact_mod_cast hlt3
      obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
      have hp_pos : 0 < p.length := by
        rw [hp_len]
        exact Nat.pos_of_ne_zero fun h0 ↦
          hne_ab ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.1 h0).resolve_right
            (not_not.2 hreach))
      have hcase : G.Adj b a ∨ ∃ m : V, G.Adj b m ∧ G.Adj m a := by
        cases p with
        | nil => simp at hp_pos
        | cons hadj1 p1 =>
          cases p1 with
          | nil => exact Or.inl hadj1.symm
          | cons hadj2 p2 =>
            cases p2 with
            | nil => exact Or.inr ⟨_, hadj2.symm, hadj1.symm⟩
            | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hp_len; omega
      rw [rgPropChoice_eq, ite_eq_left hred_b]
      rcases hcase with hadj | ⟨m, hbm, hma⟩
      · have hb1 : (rgBest1 N (cur s) b).isSome :=
          minPortCid_isSome (q := N.port b ⟨a, hadj⟩) (c := ca)
            (by simp [rgAdv1_eq, hsa_act, hsa_cl])
        cases h1 : rgBest1 N (cur s) b with
        | none => simp [h1] at hb1
        | some _ => simp
      · have hmb1 : (rgBest1 N (cur s) m).isSome :=
          minPortCid_isSome (q := N.port m ⟨a, hma⟩) (c := ca)
            (by simp [rgAdv1_eq, hsa_act, hsa_cl])
        cases hm1 : rgBest1 N (cur s) m with
        | none => simp [hm1] at hmb1
        | some cm =>
          have hb2 : (rgBest2 N (cur s) b).isSome :=
            minPortCid_isSome (q := N.port b ⟨m, hbm⟩) (c := cm.1) (by simp [hm1])
          cases h1 : rgBest1 N (cur s) b with
          | some _ => simp
          | none =>
            cases h2 : rgBest2 N (cur s) b with
            | none => simp [h2] at hb2
            | some _ => simp
    have hb_next := hb_all (s + 1) (by omega)
    dsimp only [cur] at hb_next
    rw [rgRunPhasePrefix_succ, rgStep_cluster] at hb_next
    cases hch : rgPropChoice N i (cur s) b with
    | none => simp [hch] at hprop_some
    | some tr =>
      rcases tr with ⟨bh, c', p⟩
      rw [hch] at hb_next; dsimp only at hb_next
      split_ifs at hb_next with hacc
      rcases Option.some.inj hb_next with rfl
      obtain ⟨w, hactw, hcw, _⟩ := rgPropChoice_target_active N i _ hch
      obtain ⟨c'', hcw', hbl⟩ := (hcur_inv s).active_blue w hactw
      rw [hcw] at hcw'; rcases Option.some.inj hcw' with rfl
      rw [hbl] at hcb; cases hcb

/-! ### Edge-Congestion Growth and Potential-Function Dead-Weight Bound -/

/-- Every edge newly added to `edgeTrees` during bit-phase `i` belongs to a blue cluster
containing at least one of its two endpoints at the end of phase `i`; hence each edge's tree list
grows by at most `2` entries per phase. -/
theorem rgRunPhase_edgeTrees_growth {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput)
    {i M_thr S_steps : ℕ} {cfg : V → RGNode}
    (hinv0 : RGInvariant N x i (2 * (i * S_steps)) cfg) (u : V) (p : Fin (G.degree u)) :
    ((rgRunPhase N i M_thr S_steps cfg u).edgeTrees p.val).length ≤
      ((cfg u).edgeTrees p.val).length + 2 := by
  let cur := rgRunPhasePrefix N i M_thr S_steps cfg
  have hcur_inv := rgRunPhasePrefix_inv N x (M_thr := M_thr) hinv0
  let w := ((N.port u).symm p).1
  let p_rev := (N.port w ⟨u, ((N.port u).symm p).2.symm⟩).val
  have hmem_grow : ∀ s c, c ∈ (cur s u).edgeTrees p.val →
      c ∈ (cfg u).edgeTrees p.val ∨
        (c.testBit i = false ∧ ((cur s u).cluster = some c ∨ (cur s w).cluster = some c)) := by
    intro s
    induction s with
    | zero => intro c hc; exact Or.inl hc
    | succ s ih =>
      intro c hc
      have hpw_new := (hcur_inv (s + 1)).edge_trees u p
      have hpw_old := (hcur_inv s).edge_trees u p
      by_cases hold : c ∈ (cur s u).edgeTrees p.val
      · rcases ih c hold with h0 | ⟨hblue, hcl⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hblue, ?_⟩
          rcases hcl with hu | hw
          · exact Or.inl (rgStep_blue_monotone N hu hblue)
          · exact Or.inr (rgStep_blue_monotone N hw hblue)
      · have hpar := (hpw_new.2 c).1 hc
        have hnot_old : (cur s u).treeParent c ≠ some p.val ∧
            (cur s w).treeParent c ≠ some p_rev := by
          have h := mt (hpw_old.2 c).2 hold
          push Not at h; exact h
        have hadd_endpoint : ∀ (z y : V) (pz : Fin (G.degree z)),
            ((N.port z).symm pz).1 = y →
            (rgStep N i (2 * (i * S_steps + s)) M_thr (cur s) z).treeParent c = some pz.val →
            (cur s z).treeParent c ≠ some pz.val →
            c.testBit i = false ∧
              ((rgStep N i (2 * (i * S_steps + s)) M_thr (cur s) z).cluster = some c ∨
               (rgStep N i (2 * (i * S_steps + s)) M_thr (cur s) y).cluster = some c) := by
          intro z y pz hy hpar' hne_old
          rw [rgStep_treeParent] at hpar'
          cases hza : rgAddedParent N i (2 * (i * S_steps + s)) M_thr (cur s) z with
          | none => rw [hza] at hpar'; exact absurd hpar' hne_old
          | some tr =>
            rcases tr with ⟨c₀, p₀, lvl₀⟩
            rw [hza] at hpar'; dsimp only at hpar'
            split_ifs at hpar' with heq
            · subst heq
              rcases Option.some.inj hpar' with rfl
              rw [rgAddedParent_eq] at hza
              cases hch : rgPropChoice N i (cur s) z with
              | some triple =>
                rcases triple with ⟨bh, c', p'⟩
                rw [hch] at hza
                cases bh <;> dsimp only at hza <;> split_ifs at hza with hcd
                · rcases Option.some.inj hza with heq1
                  rcases Prod.mk.inj heq1 with ⟨rfl, _⟩
                  rcases Bool.and_eq_true_iff.1 hcd with ⟨hacc, _⟩
                  obtain ⟨v', hactv, hcv, _⟩ := rgPropChoice_target_active N i _ hch
                  obtain ⟨c'', hcv', hbl⟩ := (hcur_inv s).active_blue v' hactv
                  rw [hcv] at hcv'; rcases Option.some.inj hcv' with rfl
                  refine ⟨hbl, Or.inl ?_⟩
                  rw [rgStep_cluster, hch]; simp [hacc]
                · rcases Option.some.inj hza with heq1
                  rcases Prod.mk.inj heq1 with ⟨rfl, _⟩
                  rcases Bool.and_eq_true_iff.1 hcd with ⟨hacc, _⟩
                  obtain ⟨v', hactv, hcv, _⟩ := rgPropChoice_target_active N i _ hch
                  obtain ⟨c'', hcv', hbl⟩ := (hcur_inv s).active_blue v' hactv
                  rw [hcv] at hcv'; rcases Option.some.inj hcv' with rfl
                  refine ⟨hbl, Or.inl ?_⟩
                  rw [rgStep_cluster, hch]; simp [hacc]
              | none =>
                rw [hch] at hza; dsimp only at hza
                split_ifs at hza
                cases hb1 : rgBest1 N (cur s) z with
                | none => simp [hb1] at hza
                | some cp =>
                  rcases cp with ⟨c', p'⟩
                  rw [hb1] at hza; dsimp only at hza
                  split_ifs at hza with hcd
                  rcases Option.some.inj hza with heq1
                  rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
                  rcases Prod.mk.inj heq2 with ⟨rfl, _⟩
                  obtain ⟨hp_b, hact_y, hcl_y⟩ := rgBest1_spec N (cur s) hb1
                  have hy_eq : ((N.port z).symm ⟨pz.val, hp_b⟩).1 = y := by
                    simpa only [Fin.eta] using hy
                  rw [hy_eq] at hact_y hcl_y
                  obtain ⟨c'', hcy', hbl⟩ := (hcur_inv s).active_blue y hact_y
                  rw [hcl_y] at hcy'; rcases Option.some.inj hcy' with rfl
                  exact ⟨hbl, Or.inr (rgStep_blue_monotone N hcl_y hbl)⟩
            · exact absurd hpar' hne_old
        rcases hpar with hu_par | hw_par
        · exact Or.inr (hadd_endpoint u w p rfl hu_par hnot_old.1)
        · let prev_fin : Fin (G.degree w) := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
          have hu_eq : ((N.port w).symm prev_fin).1 = u := by simp [prev_fin]
          rcases hadd_endpoint w u prev_fin hu_eq hw_par hnot_old.2 with ⟨hbl, h1 | h2⟩
          · exact Or.inr ⟨hbl, Or.inr h1⟩
          · exact Or.inr ⟨hbl, Or.inl h2⟩
  have hnd_new : ((cur S_steps u).edgeTrees p.val).Nodup :=
    ((hcur_inv S_steps).edge_trees u p).1.imp fun h ↦ Nat.ne_of_lt h
  have hnd_old : ((cfg u).edgeTrees p.val).Nodup :=
    (hinv0.edge_trees u p).1.imp fun h ↦ Nat.ne_of_lt h
  change ((cur S_steps u).edgeTrees p.val).length ≤ ((cfg u).edgeTrees p.val).length + 2
  rw [← List.toFinset_card_of_nodup hnd_new, ← List.toFinset_card_of_nodup hnd_old]
  let E : Finset ℕ := (cur S_steps u).cluster.toFinset ∪ (cur S_steps w).cluster.toFinset
  have hsub : ((cur S_steps u).edgeTrees p.val).toFinset ⊆
      ((cfg u).edgeTrees p.val).toFinset ∪ E := by
    intro c hc
    rw [List.mem_toFinset] at hc
    rcases hmem_grow S_steps c hc with h0 | ⟨_, hu | hw⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.2 h0)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [hu]))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [hw]))
  have hE_le : E.card ≤ 2 := by
    have h1 : ((cur S_steps u).cluster.toFinset).card ≤ 1 := by
      cases (cur S_steps u).cluster <;> simp
    have h2 : ((cur S_steps w).cluster.toFinset).card ≤ 1 := by
      cases (cur S_steps w).cluster <;> simp
    exact (Finset.card_union_le _ _).trans (by omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Total weight of unclustered (dead) vertices. -/
@[expose] def deadWeight {V : Type*} [Fintype V] (cfg : V → RGNode) : ℕ :=
  ∑ u : V, if (cfg u).cluster = none then (cfg u).weight else 0

private def inactiveBlueWeight {V : Type*} [Fintype V] (i : ℕ) (cfg : V → RGNode) : ℕ :=
  ∑ u : V, match (cfg u).cluster with
    | some c => if !c.testBit i && !(cfg u).active then (cfg u).weight else 0
    | none => 0

/-- Dead-weight bound per phase:
`M_thr * deadWeight (after phase i) ≤ M_thr * deadWeight (before) + ∑ ν(u)`. -/
theorem rgRunPhase_deadWeight_le {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (x : V → WeightedClusterInput)
    {i M_thr S_steps : ℕ} {cfg : V → RGNode}
    (hinv0 : RGInvariant N x i (2 * (i * S_steps)) cfg) :
    M_thr * deadWeight (rgRunPhase N i M_thr S_steps cfg) ≤
      M_thr * deadWeight cfg + ∑ u : V, (cfg u).weight := by
  classical
  let cur := rgRunPhasePrefix N i M_thr S_steps cfg
  have hcur_inv := rgRunPhasePrefix_inv N x (M_thr := M_thr) hinv0
  have hstep_pot : ∀ s,
      M_thr * deadWeight (cur (s + 1)) + inactiveBlueWeight i (cur s) ≤
        M_thr * deadWeight (cur s) + inactiveBlueWeight i (cur (s + 1)) := by
    intro s
    let Rej : Finset ℕ :=
      (Finset.univ.image fun r : V ↦ (x r).uid).filter fun c ↦
        (∃ w : V, (cur s w).cluster = some c ∧ (cur s w).active = true) ∧
        rgAccept N i M_thr (cur s) c = false
    have hdead_step :
        deadWeight (cur (s + 1)) ≤
          deadWeight (cur s) + ∑ c ∈ Rej, rgPropWeight N i (cur s) c := by
      have hsplit : deadWeight (cur (s + 1)) =
          deadWeight (cur s) +
            ∑ u : V, if (cur s u).cluster ≠ none ∧ (cur (s + 1) u).cluster = none
              then (cur s u).weight else 0 := by
        dsimp only [deadWeight]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hw_eq : (cur (s + 1) u).weight = (cur s u).weight := rfl
        rw [hw_eq]
        by_cases h0 : (cur s u).cluster = none
        · have h1 : (cur (s + 1) u).cluster = none :=
            rgStep_dead_stays N (i := i) (stepLvl := 2 * (i * S_steps + s)) (M_thr := M_thr) h0
          simp [h0, h1]
        · by_cases h1 : (cur (s + 1) u).cluster = none <;> simp [h0, h1]
      rw [hsplit]
      refine Nat.add_le_add_left ?_ _
      have hle_sum :
          (∑ u : V, if (cur s u).cluster ≠ none ∧ (cur (s + 1) u).cluster = none
              then (cur s u).weight else 0) ≤
          ∑ u : V, ∑ c ∈ Rej,
            if (rgPropChoice N i (cur s) u).map (fun t ↦ t.2.1) = some c
              then (cur s u).weight else 0 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        split_ifs with hdie
        · rcases hdie with ⟨hne, hnone⟩
          dsimp only [cur] at hnone
          rw [rgRunPhasePrefix_succ, rgStep_cluster] at hnone
          cases hch : rgPropChoice N i (cur s) u with
          | none =>
            rw [hch] at hnone; exact absurd hnone hne
          | some tr =>
            rcases tr with ⟨bh, c, p⟩
            rw [hch] at hnone; dsimp only at hnone
            split_ifs at hnone with hacc
            have hacc_f : rgAccept N i M_thr (cur s) c = false := Bool.eq_false_iff.2 hacc
            obtain ⟨w, hactw, hcw, _⟩ := rgPropChoice_target_active N i _ hch
            obtain ⟨r, hr⟩ := (hcur_inv s).cluster_uid w c hcw
            have hcRej : c ∈ Rej :=
              Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩,
                ⟨w, hcw, hactw⟩, hacc_f⟩
            have hsing := Finset.single_le_sum (f := fun c' ↦
              if (rgPropChoice N i (cur s) u).map (fun t ↦ t.2.1) = some c'
                then (cur s u).weight else 0) (fun _ _ ↦ Nat.zero_le _) hcRej
            simpa [hch] using hsing
        · exact Nat.zero_le _
      exact hle_sum.trans (by rw [Finset.sum_comm]; rfl)
    have hrej_le :
        M_thr * ∑ c ∈ Rej, rgPropWeight N i (cur s) c ≤
          ∑ c ∈ Rej, rgClusterWeight (cur s) c := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      rcases (Finset.mem_filter.1 hc).2 with ⟨⟨w, hcw, _⟩, hacc_f⟩
      have hWpos : 0 < rgClusterWeight (cur s) c := by
        have hpw := (hcur_inv s).pos_weight w c hcw
        rw [rgClusterWeight_eq]
        have hle := Finset.single_le_sum (f := fun v ↦
          if (cur s v).cluster = some c then (cur s v).weight else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
        rw [ite_eq_left hcw] at hle
        exact lt_of_lt_of_le hpw hle
      rw [rgAccept_eq] at hacc_f
      have hnot := of_decide_eq_false hacc_f
      push Not at hnot
      exact Nat.le_of_lt (hnot hWpos)
    have hinact_step :
        inactiveBlueWeight i (cur s) + ∑ c ∈ Rej, rgClusterWeight (cur s) c ≤
          inactiveBlueWeight i (cur (s + 1)) := by
      dsimp only [inactiveBlueWeight]
      simp_rw [rgClusterWeight_eq]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hw_eq : (cur (s + 1) u).weight = (cur s u).weight := rfl
      cases hcu : (cur s u).cluster with
      | none =>
        have hsum0 : (∑ c ∈ Rej, if (none : Option ℕ) = some c then (cur s u).weight else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by simp
        rw [hsum0]; simp
      | some c₀ =>
        by_cases hcRej : c₀ ∈ Rej
        · have hsum_eq :
              (∑ c ∈ Rej, if some c₀ = some c then (cur s u).weight else 0) =
                (cur s u).weight := by
            rw [Finset.sum_eq_single c₀]
            · simp
            · intro c _ hne; simp [hne.symm]
            · intro h; exact absurd hcRej h
          rcases (Finset.mem_filter.1 hcRej).2 with ⟨⟨w, hcw, hactw⟩, hacc_f⟩
          have hact_u : (cur s u).active = true := by
            rw [(hcur_inv s).active_sync u w c₀ hcu hcw]; exact hactw
          obtain ⟨c', hcu', hbl⟩ := (hcur_inv s).active_blue u hact_u
          rw [hcu] at hcu'; rcases Option.some.inj hcu' with rfl
          have hnot_red : isLivingRed i (cur s u) = false := by simp [isLivingRed_eq, hcu, hbl]
          have hch : rgPropChoice N i (cur s) u = none := by simp [rgPropChoice_eq, hnot_red]
          have hu_next : (cur (s + 1) u).cluster = some c₀ ∧
              (cur (s + 1) u).active = false := by
            change (rgStep N i (2 * (i * S_steps + s)) M_thr (cur s) u).cluster = some c₀ ∧
              (rgStep N i (2 * (i * S_steps + s)) M_thr (cur s) u).active = false
            rw [rgStep_cluster, rgStep_active, hch]; simp [hact_u, hcu, hacc_f]
          rw [hsum_eq, hu_next.1, hw_eq]
          simp [hact_u, hbl, hu_next.2]
        · have hsum0 :
              (∑ c ∈ Rej, if some c₀ = some c then (cur s u).weight else 0) = 0 :=
            Finset.sum_eq_zero fun c hc ↦ by
              have hne : c₀ ≠ c := fun h ↦ hcRej (h ▸ hc)
              simp [hne]
          rw [hsum0, add_zero]
          by_cases hbl : c₀.testBit i = false
          · by_cases hact : (cur s u).active = false
            · obtain ⟨hcu', hact'⟩ := rgStep_inactive_blue_stays N hcu hbl hact
              have hcu'' : (cur (s + 1) u).cluster = some c₀ := hcu'
              have hact'' : (cur (s + 1) u).active = false := hact'
              rw [hcu'', hw_eq]
              simp [hbl, hact, hact'']
            · have hact_t : (cur s u).active = true := by
                cases h : (cur s u).active
                · exact absurd h hact
                · rfl
              simp [hbl, hact_t]
          · have hbl_t : c₀.testBit i = true := by
              cases h : c₀.testBit i
              · exact absurd h hbl
              · rfl
            simp [hbl_t]
    have hmul := Nat.mul_le_mul_left M_thr hdead_step
    rw [Nat.mul_add] at hmul
    omega
  have htele : ∀ s,
      M_thr * deadWeight (cur s) + inactiveBlueWeight i (cur 0) ≤
        M_thr * deadWeight (cur 0) + inactiveBlueWeight i (cur s) := by
    intro s
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      have hs := hstep_pot s
      omega
  have h0_inact : inactiveBlueWeight i (cur 0) = 0 := by
    dsimp only [inactiveBlueWeight, cur]
    rw [rgRunPhasePrefix_zero]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [rgStartPhase_cluster, rgStartPhase_active]
    have hpt : ∀ (oc : Option ℕ),
        (match oc with
         | some c =>
           if (!c.testBit i && !(match oc with | some c => !c.testBit i | none => false)) = true
             then (rgStartPhase i (cfg u)).weight else 0
         | none => 0) = 0 := fun oc ↦ by
      cases oc with
      | none => rfl
      | some c => cases c.testBit i <;> simp
    exact hpt (cfg u).cluster
  have h0_dead : deadWeight (cur 0) = deadWeight cfg := rfl
  have hS_inact : inactiveBlueWeight i (cur S_steps) ≤ ∑ u : V, (cfg u).weight := by
    dsimp only [inactiveBlueWeight]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hw_eq : (cur S_steps u).weight = (cfg u).weight := by
      rw [(hcur_inv S_steps).static u |>.2.2, (hinv0.static u).2.2]
    rw [hw_eq]
    cases (cur S_steps u).cluster with
    | none => exact Nat.zero_le _
    | some c => dsimp only; split_ifs <;> omega
  have hfin := htele S_steps
  rw [h0_inact, h0_dead, add_zero] at hfin
  exact hfin.trans (Nat.add_le_add_left hS_inact _)

/-! ### Building a `RoutableClustering` from `rgRunAll` -/

private theorem testBit_eq_false_of_lt_two_pow {a k : ℕ} (h : a < 2 ^ k) :
    a.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

private theorem exists_testBit_ne_of_lt_two_pow {b c₁ c₂ : ℕ}
    (h₁ : c₁ < 2 ^ b) (h₂ : c₂ < 2 ^ b) (hne : c₁ ≠ c₂) :
    ∃ j < b, c₁.testBit j ≠ c₂.testBit j := by
  by_contra hall
  push Not at hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < b
  · exact hall j hj
  · have hle : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le h₁ hle),
        testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le h₂ hle)]

private def rgTreeParentV {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) (c : ℕ) (v : V) : Option V :=
  match (cfg v).treeParent c with
  | some p => if hp : p < G.degree v then some ((N.port v).symm ⟨p, hp⟩).1 else none
  | none => none

private def rgTreeDepthAux {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (cfg : V → RGNode) (c : ℕ) (r : V) : ℕ → V → ℕ
  | 0, _ => 0
  | f + 1, v =>
    if v = r then 0
    else match rgTreeParentV N cfg c v with
      | some p => rgTreeDepthAux N cfg c r f p + 1
      | none => 0

private theorem rgTreeDepthAux_eq_of_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (N : PortNumbering G) (x : V → WeightedClusterInput)
    {i stepLvl : ℕ} {cfg : V → RGNode} (hinv : RGInvariant N x i stepLvl cfg) (r : V) :
    ∀ (lvl : ℕ) (v : V), (cfg v).treeIn (x r).uid = true → (cfg v).treeLevel (x r).uid = lvl →
      ∀ f ≥ lvl,
        rgTreeDepthAux N cfg (x r).uid r f v = rgTreeDepthAux N cfg (x r).uid r lvl v ∧
        rgTreeDepthAux N cfg (x r).uid r lvl v ≤ lvl := by
  intro lvl
  induction lvl using Nat.strong_induction_on with
  | _ lvl ih =>
    intro v hv hlvl f hf
    by_cases hvr : v = r
    · subst hvr
      have h0 : lvl = 0 := by rw [← hlvl]; exact (hinv.tree_root v).2.2
      subst h0
      cases f with
      | zero => simp [rgTreeDepthAux]
      | succ f => simp [rgTreeDepthAux]
    · obtain ⟨p, hpar, hwin, hwlvl, _⟩ := hinv.tree_parent r v hv hvr
      let w := ((N.port v).symm p).1
      have hparV : rgTreeParentV N cfg (x r).uid v = some w := by
        dsimp only [rgTreeParentV]; rw [hpar]; dsimp only; rw [dite_eq_left p.isLt]
      have hwlvl_lt : (cfg w).treeLevel (x r).uid < lvl := hlvl ▸ hwlvl
      have hlvl_pos : 0 < lvl := Nat.pos_of_ne_zero (by omega)
      have hf_pos : 0 < f := by omega
      obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf_pos)
      obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlvl_pos)
      have hih1 := ih ((cfg w).treeLevel (x r).uid) hwlvl_lt w hwin rfl f' (by omega)
      have hih2 := ih ((cfg w).treeLevel (x r).uid) hwlvl_lt w hwin rfl l' (by omega)
      have hstep_f : rgTreeDepthAux N cfg (x r).uid r (f' + 1) v =
          rgTreeDepthAux N cfg (x r).uid r f' w + 1 := by
        simp [rgTreeDepthAux, hvr, hparV]
      have hstep_l : rgTreeDepthAux N cfg (x r).uid r lvl v =
          rgTreeDepthAux N cfg (x r).uid r l' w + 1 := by
        conv_lhs => rw [hl']
        simp [rgTreeDepthAux, hvr, hparV]
      rw [hstep_f, hstep_l, hih1.1, hih2.1]
      exact ⟨rfl, by omega⟩

/-- Full specification of the deterministic `b`-phase Rozhoň–Ghaffari state machine `rgRunAll`:
produces a `(1 - λ)`-dense, `3`-hop separated, `(2 * b, 2 * b * S_steps)`-routable clustering
whose `LocalClusteringOutput` is `(cfg u).cluster` and `(cfg u).edgeTrees`. -/
theorem rgRunAll_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [G.LocallyFinite] (N : PortNumbering G) {n c_id b M_thr : ℕ} {lam : ℝ}
    (hcard : Fintype.card V = n) (hn_pos : 0 < n)
    {uid : V → ℕ} (huid : ValidIDs c_id uid)
    (hb_fit : (n + 2) ^ c_id ≤ 2 ^ b)
    (hM1 : 1 ≤ M_thr) (hlam0 : 0 < lam)
    (hM_ge : 2 * (b : ℝ) / lam ≤ (M_thr : ℝ))
    {w : Sym2 V → ℝ} (hw01 : ∀ e ∈ G.edgeFinset, w e = 0 ∨ w e = 1) :
    let S_steps := M_thr * (2 * Nat.clog 2 (n + 2))
    let cfg := rgRunAll N M_thr S_steps (mkWeightedClusterInput N uid w) b
    let clOut : V → LocalClusteringOutput :=
      fun u ↦ { cluster := (cfg u).cluster, treeEdgeCids := (cfg u).edgeTrees }
    ∃ RC : RoutableClustering G (2 * b) (2 * b * S_steps),
      IsLambdaDense G w (1 - lam) RC.cluster ∧
      IsHopSeparated G 3 RC.cluster ∧
      (∀ cid ∈ RC.clusterIds, cid < (n + 2) ^ c_id) ∧
      RealizesRoutableClustering N RC clOut := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let v₀ : V := Classical.arbitrary V
  set L := Nat.clog 2 (n + 2)
  set S_steps := M_thr * (2 * L)
  let x := mkWeightedClusterInput N uid w
  have hinj : Function.Injective fun u ↦ (x u).uid := huid.1
  let run := rgRunAll N M_thr S_steps x
  have hphase : ∀ k : ℕ,
      RGInvariant N x k (2 * (k * S_steps)) (run k) ∧
      (∀ u (p : Fin (G.degree u)), ((run k u).edgeTrees p.val).length ≤ 2 * k) ∧
      M_thr * deadWeight (run k) ≤ k * ∑ u : V, nodeWeightOf (G.degree u) (x u).edgeWeight := by
    intro k
    induction k with
    | zero =>
      refine ⟨by dsimp only [run]; rw [rgRunAll_zero, zero_mul, mul_zero]
                 exact rgInitNode_inv N x hinj,
        fun u p ↦ by dsimp only [run]; rw [rgRunAll_zero, rgInitNode_edgeTrees]; simp, ?_⟩
      have h0 : deadWeight (run 0) = 0 := by
        dsimp only [deadWeight, run]
        rw [rgRunAll_zero]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [rgInitNode_cluster, rgInitNode_weight]
        by_cases hw : 0 < nodeWeightOf (G.degree u) (x u).edgeWeight
        · simp [hw]
        · simp [hw]; omega
      rw [h0]; simp
    | succ k ih =>
      obtain ⟨hinv_k, hcong_k, hdead_k⟩ := ih
      have hinv_next_pre : RGInvariant N x k (2 * ((k + 1) * S_steps)) (run (k + 1)) := by
        have hstep_inv : ∀ s, RGInvariant N x k (2 * (k * S_steps + s))
            (rgRunPhasePrefix N k M_thr S_steps (run k) s) := by
          intro s
          induction s with
          | zero =>
            rw [rgRunPhasePrefix_zero, add_zero]
            exact rgStartPhase_inv N x hinv_k hinv_k.prefix_sep
          | succ s ihs =>
            have heq : 2 * (k * S_steps + (s + 1)) = 2 * (k * S_steps + s) + 2 := by ring
            rw [heq]; exact rgStep_inv N x ihs
        have heq : 2 * ((k + 1) * S_steps) = 2 * (k * S_steps + S_steps) := by ring
        rw [heq]; exact hstep_inv S_steps
      have hsep_next := rgRunPhase_bit_sep N x hcard hM1 hinv_k
      have hinv_next : RGInvariant N x (k + 1) (2 * ((k + 1) * S_steps)) (run (k + 1)) :=
        { static := hinv_next_pre.static
          pos_weight := hinv_next_pre.pos_weight
          cluster_uid := hinv_next_pre.cluster_uid
          tree_uid := hinv_next_pre.tree_uid
          active_blue := fun u hact ↦ by
            have hf := rgRunPhase_all_inactive N x hcard hM1 hinv_k u
            change (rgRunPhase N k M_thr S_steps (run k) u).active = true at hact
            rw [hf] at hact; cases hact
          active_sync := hinv_next_pre.active_sync
          cluster_in_tree := hinv_next_pre.cluster_in_tree
          tree_root := hinv_next_pre.tree_root
          tree_out := hinv_next_pre.tree_out
          tree_parent := hinv_next_pre.tree_parent
          tree_level_le := hinv_next_pre.tree_level_le
          edge_trees := hinv_next_pre.edge_trees
          prefix_sep := hsep_next }
      have hcong_next : ∀ u (p : Fin (G.degree u)),
          ((run (k + 1) u).edgeTrees p.val).length ≤ 2 * (k + 1) := fun u p ↦
        (rgRunPhase_edgeTrees_growth N x hinv_k u p).trans
          (by have := hcong_k u p; omega)
      have hdead_next : M_thr * deadWeight (run (k + 1)) ≤
          (k + 1) * ∑ u : V, nodeWeightOf (G.degree u) (x u).edgeWeight := by
        have hph := rgRunPhase_deadWeight_le N x (M_thr := M_thr) hinv_k
        have hsum_eq : (∑ u : V, (run k u).weight) =
            ∑ u : V, nodeWeightOf (G.degree u) (x u).edgeWeight :=
          Finset.sum_congr rfl fun u _ ↦ (hinv_k.static u).2.2
        rw [hsum_eq] at hph
        have hmul_eq : (k + 1) * ∑ u : V, nodeWeightOf (G.degree u) (x u).edgeWeight =
            k * ∑ u : V, nodeWeightOf (G.degree u) (x u).edgeWeight +
              ∑ u : V, nodeWeightOf (G.degree u) (x u).edgeWeight := by ring
        change M_thr * deadWeight (rgRunPhase N k M_thr S_steps (run k)) ≤ _
        omega
      exact ⟨hinv_next, hcong_next, hdead_next⟩
  obtain ⟨hinv_b, hcong_b, hdead_b⟩ := hphase b
  set cfg := run b
  let emptyTree : RoutingTree G :=
    { nodes := ∅
      root := v₀
      parent := fun _ ↦ none
      depth := fun _ ↦ 0
      root_mem := fun h ↦ by simp at h
      parent_root := rfl
      depth_root := rfl
      parent_spec := fun v hv _ ↦ by simp at hv }
  let treeOf (cid : ℕ) : RoutingTree G :=
    if hex : ∃ r : V, uid r = cid then
      let r := Classical.choose hex
      have hr : (x r).uid = cid := Classical.choose_spec hex
      { nodes := Finset.univ.filter fun v ↦ (cfg v).treeIn cid = true
        root := r
        parent := fun v ↦ rgTreeParentV N cfg cid v
        depth := fun v ↦ rgTreeDepthAux N cfg cid r ((cfg v).treeLevel cid) v
        root_mem := fun _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ r, hr ▸ (hinv_b.tree_root r).1⟩
        parent_root := by
          dsimp only [rgTreeParentV]; rw [← hr, (hinv_b.tree_root r).2.1]
        depth_root := by
          rw [← hr, (hinv_b.tree_root r).2.2]; rfl
        parent_spec := fun v hv hne ↦ by
          have hv_in : (cfg v).treeIn (x r).uid = true := hr ▸ (Finset.mem_filter.1 hv).2
          obtain ⟨p, hpar, hwin, hwlvl, _⟩ := hinv_b.tree_parent r v hv_in hne
          let w := ((N.port v).symm p).1
          have hparV : rgTreeParentV N cfg cid v = some w := by
            dsimp only [rgTreeParentV]; rw [← hr, hpar]; dsimp only; rw [dite_eq_left p.isLt]
          have hlvl_pos : 0 < (cfg v).treeLevel (x r).uid := by omega
          obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlvl_pos)
          have hih := rgTreeDepthAux_eq_of_ge N x hinv_b r ((cfg w).treeLevel (x r).uid)
            w hwin rfl l' (by change (cfg ((N.port v).symm p).1).treeLevel (x r).uid ≤ l'; omega)
          have hstep : rgTreeDepthAux N cfg (x r).uid r ((cfg v).treeLevel (x r).uid) v =
              rgTreeDepthAux N cfg (x r).uid r l' w + 1 := by
            conv_lhs => rw [hl']
            have hparV' : rgTreeParentV N cfg (x r).uid v = some w := hr ▸ hparV
            simp [rgTreeDepthAux, hne, hparV']
          refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hr ▸ hwin⟩, hparV,
            ((N.port v).symm p).2, ?_⟩
          rw [← hr, hstep, hih.1] }
    else emptyTree
  have huses_iff : ∀ u (p : Fin (G.degree u)) (cid : ℕ),
      cid ∈ (cfg u).edgeTrees p.val ↔
        cid ∈ Finset.univ.image uid ∧ (treeOf cid).usesEdge s(u, ((N.port u).symm p).1) := by
    intro u p cid
    let w := ((N.port u).symm p).1
    rw [(hinv_b.edge_trees u p).2 cid]
    have hpar_to_uses : ∀ (a z : V) (pa : Fin (G.degree a)),
        ((N.port a).symm pa).1 = z → (cfg a).treeParent cid = some pa.val →
        ∃ r : V, uid r = cid ∧
          a ∈ (treeOf cid).nodes ∧ z ∈ (treeOf cid).nodes ∧ (treeOf cid).parent a = some z := by
      intro a z pa hz hpar
      have ha_in : (cfg a).treeIn cid = true := by
        by_contra hf
        have hfalse : (cfg a).treeIn cid = false := Bool.eq_false_iff.2 hf
        rw [hinv_b.tree_out a cid hfalse] at hpar; cases hpar
      obtain ⟨r, hr⟩ := hinv_b.tree_uid a cid ha_in
      have hex : ∃ r' : V, uid r' = cid := ⟨r, hr⟩
      have ha_ne : a ≠ r := fun h ↦ by
        subst h; rw [← hr, (hinv_b.tree_root a).2.1] at hpar; cases hpar
      obtain ⟨pa', hpar', hzin, _, _⟩ := hinv_b.tree_parent r a (hr ▸ ha_in) ha_ne
      have hpeq : pa' = pa := Fin.ext (Option.some.inj (hpar'.symm.trans (hr ▸ hpar)))
      subst hpeq
      have hparV : rgTreeParentV N cfg cid a = some z := by
        dsimp only [rgTreeParentV]; rw [hpar]; dsimp only; rw [dite_eq_left pa'.isLt, hz]
      refine ⟨r, hr, ?_, ?_, ?_⟩
      · simp [treeOf, hex, ha_in]
      · simp [treeOf, hex, hz ▸ hr ▸ hzin]
      · simp [treeOf, hex, hparV]
    constructor
    · rintro (hu_par | hw_par)
      · obtain ⟨r, hr, hu_n, hw_n, hparV⟩ := hpar_to_uses u w p rfl hu_par
        exact ⟨Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩,
          ⟨u, w, rfl, hu_n, hw_n, Or.inl hparV⟩⟩
      · let prev_fin : Fin (G.degree w) := N.port w ⟨u, ((N.port u).symm p).2.symm⟩
        have hu_eq : ((N.port w).symm prev_fin).1 = u := by simp [prev_fin]
        obtain ⟨r, hr, hw_n, hu_n, hparV⟩ := hpar_to_uses w u prev_fin hu_eq hw_par
        exact ⟨Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩,
          ⟨u, w, rfl, hu_n, hw_n, Or.inr hparV⟩⟩
    · rintro ⟨hmem_id, a, b, hs_eq, _, _, hpar_ab⟩
      rcases Finset.mem_image.1 hmem_id with ⟨r, -, hr⟩
      have hex : ∃ r' : V, uid r' = cid := ⟨r, hr⟩
      have hpar_eq : ∀ z y, (treeOf cid).parent z = some y →
          ∃ pz : Fin (G.degree z), ((N.port z).symm pz).1 = y ∧
            (cfg z).treeParent cid = some pz.val := by
        intro z y hzy
        simp only [treeOf, hex, ↓reduceDIte] at hzy
        dsimp only [rgTreeParentV] at hzy
        cases hpz : (cfg z).treeParent cid with
        | none => simp [hpz] at hzy
        | some q =>
          simp only [hpz] at hzy
          split_ifs at hzy with hq
          exact ⟨⟨q, hq⟩, Option.some.inj hzy, rfl⟩
      have hsym_eq : (a = u ∧ b = w) ∨ (a = w ∧ b = u) := Sym2.eq_iff.1 hs_eq.symm
      rcases hpar_ab with hab | hba
      · obtain ⟨pa, hpa_eq, hpa_par⟩ := hpar_eq a b hab
        rcases hsym_eq with ⟨hau, hbw⟩ | ⟨haw, hbu⟩
        · subst hau; subst hbw
          have hp_eq : pa = p := (N.port a).symm.injective (Subtype.ext hpa_eq)
          exact Or.inl (hp_eq ▸ hpa_par)
        · subst haw; subst hbu
          have hp_eq : pa = N.port w ⟨b, ((N.port b).symm p).2.symm⟩ :=
            (N.port w).symm.injective (Subtype.ext (by simpa using hpa_eq))
          exact Or.inr (by rw [hpa_par, hp_eq])
      · obtain ⟨pb, hpb_eq, hpb_par⟩ := hpar_eq b a hba
        rcases hsym_eq with ⟨hau, hbw⟩ | ⟨haw, hbu⟩
        · subst hau; subst hbw
          have hp_eq : pb = N.port w ⟨a, ((N.port a).symm p).2.symm⟩ :=
            (N.port w).symm.injective (Subtype.ext (by simpa using hpb_eq))
          exact Or.inr (by rw [hpb_par, hp_eq])
        · subst haw; subst hbu
          have hp_eq : pb = p := (N.port b).symm.injective (Subtype.ext hpb_eq)
          exact Or.inl (hp_eq ▸ hpb_par)
  let RC : RoutableClustering G (2 * b) (2 * b * S_steps) :=
    { cluster := fun u ↦ (cfg u).cluster
      clusterIds := Finset.univ.image uid
      tree := treeOf
      mem_clusterIds := fun v cid hcl ↦ by
        obtain ⟨r, hr⟩ := hinv_b.cluster_uid v cid hcl
        exact Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩
      subset_tree := fun v cid hcl ↦ by
        obtain ⟨r, hr⟩ := hinv_b.cluster_uid v cid hcl
        have hex : ∃ r' : V, uid r' = cid := ⟨r, hr⟩
        simp [treeOf, hex, hinv_b.cluster_in_tree v cid hcl]
      height_le := fun cid hcid v hv ↦ by
        rcases Finset.mem_image.1 hcid with ⟨r, -, hr⟩
        have hex : ∃ r' : V, uid r' = cid := ⟨r, hr⟩
        have hr' : Classical.choose hex = r := huid.1 ((Classical.choose_spec hex).trans hr.symm)
        simp only [treeOf, hex, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [hr', ← hr]
        have hxr : (x r).uid = uid r := rfl
        have hv' : (cfg v).treeIn (x r).uid = true := by rwa [hxr, hr]
        have hle1 := (rgTreeDepthAux_eq_of_ge N x hinv_b r ((cfg v).treeLevel (x r).uid)
          v hv' rfl ((cfg v).treeLevel (x r).uid) le_rfl).2
        have hle2 := hinv_b.tree_level_le v (x r).uid hv'
        rw [hxr] at hle1 hle2
        have hmul : 2 * b * S_steps = 2 * (b * S_steps) := by ring
        omega
      congestion_le := fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
          let p : Fin (G.degree u) := N.port u ⟨v, hadj⟩
          have hw_eq : ((N.port u).symm p).1 = v := by simp [p]
          have hnd := ((hinv_b.edge_trees u p).1).imp fun h ↦ Nat.ne_of_lt h
          have hfilt_eq :
              ((Finset.univ.image uid).filter fun cid ↦ (treeOf cid).usesEdge s(u, v)) =
                ((cfg u).edgeTrees p.val).toFinset := by
            ext cid
            simp only [Finset.mem_filter, List.mem_toFinset]
            rw [← hw_eq]
            exact (huses_iff u p cid).symm
          rw [hfilt_eq, List.toFinset_card_of_nodup hnd]
          exact hcong_b u p }
  refine ⟨RC, ?_, ?_, ?_, ?_⟩
  · dsimp only [RC]
    rw [isLambdaDense_iff]
    have hunc := unclustered_edgeWeight_le_sum_dead_nodeWeight N uid hw01 (fun u ↦ (cfg u).cluster)
    have hhand := sum_nodeWeightOf_eq_two_mul_totalEdgeWeight N uid hw01
    have hdead_eq :
        (deadWeight cfg : ℝ) =
          ∑ u ∈ Finset.univ.filter fun u ↦ (cfg u).cluster = none,
            (nodeWeightOf (G.degree u) (x u).edgeWeight : ℝ) := by
      dsimp only [deadWeight]
      rw [Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp [(hinv_b.static u).2.2]
    have hdead_R : (M_thr : ℝ) * (deadWeight cfg : ℝ) ≤ (b : ℝ) * (2 * totalEdgeWeight G w) := by
      have h1 : (M_thr : ℝ) * (deadWeight cfg : ℝ) ≤
          (b : ℝ) * ∑ u : V, (nodeWeightOf (G.degree u) (x u).edgeWeight : ℝ) := by
        exact_mod_cast hdead_b
      have hhand' : (∑ u : V, (nodeWeightOf (G.degree u) (x u).edgeWeight : ℝ)) =
          2 * totalEdgeWeight G w := hhand
      rw [hhand'] at h1
      exact h1
    have hM_pos : (0 : ℝ) < (M_thr : ℝ) := by exact_mod_cast hM1
    have hW_nn : 0 ≤ totalEdgeWeight G w := by
      rw [totalEdgeWeight_eq_sum]
      refine Finset.sum_nonneg fun e he ↦ ?_
      rcases hw01 e he with h0 | h1 <;> linarith
    have h2b_le : (b : ℝ) * 2 ≤ lam * (M_thr : ℝ) := by
      have h1 := (div_le_iff₀ hlam0).1 hM_ge
      linarith
    have hdead_le : (deadWeight cfg : ℝ) ≤ lam * totalEdgeWeight G w := by
      have hmul : (M_thr : ℝ) * (deadWeight cfg : ℝ) ≤
          (M_thr : ℝ) * (lam * totalEdgeWeight G w) := by
        calc (M_thr : ℝ) * (deadWeight cfg : ℝ)
            ≤ (b : ℝ) * (2 * totalEdgeWeight G w) := hdead_R
          _ = ((b : ℝ) * 2) * totalEdgeWeight G w := by ring
          _ ≤ (lam * (M_thr : ℝ)) * totalEdgeWeight G w :=
              mul_le_mul_of_nonneg_right h2b_le hW_nn
          _ = (M_thr : ℝ) * (lam * totalEdgeWeight G w) := by ring
      exact le_of_mul_le_mul_left hmul hM_pos
    linarith
  · intro u v c₁ c₂ hu hv hne
    obtain ⟨r₁, hr₁⟩ := hinv_b.cluster_uid u c₁ hu
    obtain ⟨r₂, hr₂⟩ := hinv_b.cluster_uid v c₂ hv
    have hc₁_lt : c₁ < 2 ^ b := by
      have h1 : uid r₁ < (n + 2) ^ c_id := by simpa only [← hcard] using huid.2 r₁
      rw [← hr₁]; exact lt_of_lt_of_le h1 hb_fit
    have hc₂_lt : c₂ < 2 ^ b := by
      have h2 : uid r₂ < (n + 2) ^ c_id := by simpa only [← hcard] using huid.2 r₂
      rw [← hr₂]; exact lt_of_lt_of_le h2 hb_fit
    exact hinv_b.prefix_sep u v c₁ c₂ hu hv (exists_testBit_ne_of_lt_two_pow hc₁_lt hc₂_lt hne)
  · intro cid hcid
    rcases Finset.mem_image.1 hcid with ⟨r, -, rfl⟩
    simpa only [← hcard] using huid.2 r
  · refine ⟨fun _ ↦ rfl, fun u p ↦ ?_⟩
    refine ⟨((hinv_b.edge_trees u p).1).imp fun h ↦ Nat.ne_of_lt h, hcong_b u p, fun cid ↦ ?_⟩
    exact huses_iff u p cid

end Papers.arxiv_2011_10014
