module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Thomas
   Watson, "Nondeterministic and Randomized Boolean Hierarchies in Communication Complexity",
   lipics-icalp-2020-92, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.92. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_92.Lifting
import CslibFrontier.Computability.Communication.Lifting.Simulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-to-Communication Lifting for `P_‖^{NP[q]}` (Theorem 4.(ii))

This file proves Theorem 4.(ii) of Pitassi, Shirley, and Watson (ICALP 2020): for `m = n ^ 20`,
`P_‖^{NP[q]cc}(f ∘ g^n) = P_‖^{NP[q]dt}(f) · Θ(log n)`.

Following §5.3, we first combine the Raz–McKenzie deterministic lifting simulation at density
`τ = n ^ 17` (`0.85`-density for `m = n ^ 20`) with Algorithm 1 (`lemma22_simulation_on`) at
every leaf of the simulated `P^{NP(q)[1]cc}` protocol, obtaining the big-`Ω` lifting bound for
`P^{NP(q)[1]}`. Combining this with Lemma 11 (`lemma11_npCc`, `lemma11_npDt`) and the
`Lifting.ofDecisionTree` + `exists_npCc_lift_dnf` upper bound yields Theorem 4.(ii) and the
combined Theorem 4.

## Main results

* `Papers.lipics_icalp_2020_92.pOneNpqDtComplexity_mul_log_le_pOneNpqCcComplexity`:
  big-`Ω` lifting for `P^{NP(q)[1]}`.
* `Papers.lipics_icalp_2020_92.pParNpCcComplexity_lift_le`:
  big-`O` lifting for `P_‖^{NP[q]cc}`.
* `Papers.lipics_icalp_2020_92.theorem4_ii`: Theorem 4.(ii),
  `P_‖^{NP[q]cc}(f ∘ g^n) = P_‖^{NP[q]dt}(f) · Θ(log n)`.
* `Papers.lipics_icalp_2020_92.theorem4`: combined Theorem 4 (both parts (i) and (ii)).
-/

public section

namespace Papers.lipics_icalp_2020_92

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Logic.PL Finset

/-! ### Leaf-preserving Raz–McKenzie simulation at `τ = n ^ 17`, `m = n ^ 20` -/

/-- At `m = n ^ 20` and `τ = n ^ 17` (`n ≥ 4`), `4 * τ ≤ (m / τ) ^ 6`, so Bob's deficiency is at
most `13 * st.t` bits. -/
private theorem good_two_pow_le_thirteen {n c : ℕ} {O : Type*}
    {R : (Fin n → Bool) → O → Prop}
    {p : Protocol (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool) O}
    {st : SimState n (n ^ 20)}
    (hn : 4 ≤ n) (h : st.Good ((n ^ 17 : ℕ) : ℝ) c R p) :
    (2 : ℝ) ^ (#st.Jᶜ * n ^ 20) ≤ (2 : ℝ) ^ (13 * st.t) * #st.Y := by
  have h1 := h.pow_le
  have hτ0 : (0 : ℝ) < ((n ^ 17 : ℕ) : ℝ) := by positivity
  have hratio : (((n ^ 20 : ℕ) : ℝ) / ((n ^ 17 : ℕ) : ℝ)) = (n : ℝ) ^ 3 := by
    rw [div_eq_iff hτ0.ne']
    push_cast
    ring
  have h2 : 4 * ((n ^ 17 : ℕ) : ℝ) ≤ (((n ^ 20 : ℕ) : ℝ) / ((n ^ 17 : ℕ) : ℝ)) ^ 6 := by
    rw [hratio]
    have hnat : 4 * n ^ 17 ≤ (n ^ 3) ^ 6 := by
      calc 4 * n ^ 17 ≤ n * n ^ 17 := Nat.mul_le_mul_right _ hn
        _ = (n ^ 3) ^ 6 := by ring
    exact_mod_cast hnat
  have h3 : (4 * ((n ^ 17 : ℕ) : ℝ)) ^ #st.J ≤ (2 : ℝ) ^ (12 * st.t) := by
    calc (4 * ((n ^ 17 : ℕ) : ℝ)) ^ #st.J
        ≤ ((((n ^ 20 : ℕ) : ℝ) / ((n ^ 17 : ℕ) : ℝ)) ^ 6) ^ #st.J :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = ((((n ^ 20 : ℕ) : ℝ) / ((n ^ 17 : ℕ) : ℝ)) ^ #st.J) ^ 6 := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((4 : ℝ) ^ st.t) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
      _ = (2 : ℝ) ^ (12 * st.t) := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          rw [h4, ← pow_mul, ← pow_mul]
          congr 1; ring
  calc (2 : ℝ) ^ (#st.Jᶜ * n ^ 20)
      ≤ (2 : ℝ) ^ st.t * (4 * ((n ^ 17 : ℕ) : ℝ)) ^ #st.J * #st.Y := h.Y_large
    _ ≤ (2 : ℝ) ^ st.t * (2 : ℝ) ^ (12 * st.t) * #st.Y := by gcongr
    _ = (2 : ℝ) ^ (13 * st.t) * #st.Y := by
        rw [← pow_add]
        congr 2; omega

/-- Under the `τ = n ^ 17` invariants and `64 * n * (13 * c + 2) ≤ n ^ 17`, Alice's partition has
a good piece. -/
private theorem good_exists_goodPiece_pow17 {n c : ℕ} {O : Type*}
    {R : (Fin n → Bool) → O → Prop}
    {send : (Fin n → Fin (n ^ 20)) → Bool}
    {p₀ p₁ : Protocol (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool) O}
    {st : SimState n (n ^ 20)}
    (hn : 4 ≤ n)
    (hτc : 64 * (n : ℝ) * (13 * (c : ℝ) + 2) ≤ ((n ^ 17 : ℕ) : ℝ))
    (h : st.Good ((n ^ 17 : ℕ) : ℝ) c R (.alice send p₀ p₁)) :
    ∃ q ∈ partitionOf ((n ^ 17 : ℕ) : ℝ) st.Jᶜ (st.X.filter fun x => send x = bigHalf st.X send),
      GoodPiece ((n ^ 17 : ℕ) : ℝ) st.Y q := by
  have hτ : (0 : ℝ) < ((n ^ 17 : ℕ) : ℝ) := by positivity
  have hb := card_le_two_mul_card_filter_bigHalf st.X send
  have hXpos : (0 : ℝ) < #st.X := by exact_mod_cast card_pos.mpr h.X_nonempty
  have hne : (st.X.filter fun x => send x = bigHalf st.X send).Nonempty :=
    card_pos.1 (Nat.cast_pos.1 (by linarith only [hXpos, hb] :
      (0 : ℝ) < #(st.X.filter fun x => send x = bigHalf st.X send)))
  have hJ : (#st.Jᶜ : ℝ) ≤ n := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
  have ht : (st.t : ℝ) ≤ c := by exact_mod_cast (Nat.le_add_right _ _).trans h.budget
  exact exists_piece_forall_le_card_filter (X₀ := st.X) (D := 13 * st.t) hτ
    (isPartition_partitionOf hτ _ _) hne h.dense (filter_subset _ _) hb
    (fun x hx x' hx' i hi => h.X_fixed x (filter_subset _ _ hx) x' (filter_subset _ _ hx') i
      (by simpa using hi))
    (fun y hy y' hy' i hi => h.Y_fixed y hy y' hy' i (by simpa using hi))
    (good_two_pow_le_thirteen hn h)
    (by
      push_cast at hτc ⊢
      exact (by gcongr : _ ≤ 64 * (n : ℝ) * (13 * (c : ℝ) + 2)).trans hτc)

/-- Leaf-preserving Raz–McKenzie simulation decision tree: identical to `Lifting.sim`, except
each leaf returns both the protocol output `o` and the final simulation state `st`. -/
private noncomputable def simWithState {n m : ℕ} {O : Type*} (τ : ℝ) :
    Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) O → SimState n m →
      DecisionTree (Fin n) (O × SimState n m)
  | .output o, st => .leaf (o, st)
  | .bob send p₀ p₁, st =>
    cond (bigHalf st.Y send) (simWithState τ p₁ (st.afterBob send))
      (simWithState τ p₀ (st.afterBob send))
  | .alice send p₀ p₁, st =>
    @dite _ (∃ q ∈ partitionOf τ st.Jᶜ (st.X.filter fun x => send x = bigHalf st.X send),
        GoodPiece τ st.Y q) (Classical.dec _)
      (fun h => DecisionTree.graft h.choose.I.toList
        (fun ρ' => cond (bigHalf st.X send) (simWithState τ p₁ (st.afterAlice h.choose ρ'))
          (simWithState τ p₀ (st.afterAlice h.choose ρ'))) st.ρ)
      fun _ => cond (bigHalf st.X send) (simWithState τ p₁ st) (simWithState τ p₀ st)

/-- Invariant preservation of `simWithState` at `τ = n ^ 17`, `m = n ^ 20`: every reached leaf
`(o, st')` satisfies `Good`, agrees with `z` on `st'.J`, lies inside `st.X × st.Y`, and has
`p.run x y = o` on all of `st'.X × st'.Y`. -/
private theorem eval_simWithState_pow17 {n c : ℕ} {O : Type*} (hn : 4 ≤ n)
    (hτc : 64 * (n : ℝ) * (13 * (c : ℝ) + 2) ≤ ((n ^ 17 : ℕ) : ℝ)) :
    ∀ (p : Protocol (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool) O)
      (st : SimState n (n ^ 20)),
      st.Good ((n ^ 17 : ℕ) : ℝ) c (fun _ _ => True) p →
      ∀ z : Fin n → Bool, (∀ i ∈ st.J, z i = st.ρ i) →
        let res := (simWithState ((n ^ 17 : ℕ) : ℝ) p st).eval z
        res.2.Good ((n ^ 17 : ℕ) : ℝ) c (fun _ _ => True) (.output res.1) ∧
        (∀ i ∈ res.2.J, z i = res.2.ρ i) ∧
        res.2.X ⊆ st.X ∧ res.2.Y ⊆ st.Y ∧
        (∀ x ∈ res.2.X, ∀ y ∈ res.2.Y, p.run x y = res.1) := by
  have hτ : (0 : ℝ) < ((n ^ 17 : ℕ) : ℝ) := by positivity
  intro p
  induction p with
  | output o =>
    intro st h z hz
    exact ⟨h, hz, subset_rfl, subset_rfl, fun _ _ _ _ => rfl⟩
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro st h z hz
    have hb : (st.afterBob send).Good ((n ^ 17 : ℕ) : ℝ) c (fun _ _ => True)
        (cond (bigHalf st.Y send) p₁ p₀) :=
      h.bob hτ _ (card_le_two_mul_card_filter_bigHalf _ _)
    dsimp only [simWithState]
    cases h' : bigHalf st.Y send
    · simp only [h', Bool.cond_false] at hb ⊢
      obtain ⟨hg, hz', hXsub, hYsub, hrun⟩ := ih₀ _ hb z hz
      refine ⟨hg, hz', hXsub, hYsub.trans (filter_subset _ _), fun x hx y hy => ?_⟩
      have hsy : send y = false := by
        simpa [SimState.afterBob, h'] using (mem_filter.mp (hYsub hy)).2
      simpa [Protocol.run_bob, hsy] using hrun x hx y hy
    · simp only [h', Bool.cond_true] at hb ⊢
      obtain ⟨hg, hz', hXsub, hYsub, hrun⟩ := ih₁ _ hb z hz
      refine ⟨hg, hz', hXsub, hYsub.trans (filter_subset _ _), fun x hx y hy => ?_⟩
      have hsy : send y = true := by
        simpa [SimState.afterBob, h'] using (mem_filter.mp (hYsub hy)).2
      simpa [Protocol.run_bob, hsy] using hrun x hx y hy
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro st h z hz
    have hq := good_exists_goodPiece_pow17 hn hτc h
    dsimp only [simWithState]
    rw [dite_eq_left_of_eq_true (eq_true hq), DecisionTree.eval_graft]
    obtain ⟨hqL, hgood⟩ := hq.choose_spec
    set q := hq.choose
    set ρ' : Fin n → Bool := fun j => if j ∈ q.I.toList then z j else st.ρ j
    have hz' : ∀ i ∈ (st.afterAlice q ρ').J, z i = (st.afterAlice q ρ').ρ i := by
      intro i hi
      simp only [SimState.afterAlice, mergeAnswers, mem_union] at hi ⊢
      split_ifs with hiI
      · simp [ρ', hiI]
      · exact hz i (hi.resolve_right hiI)
    have hb := h.afterAlice hτ hqL hgood ρ'
    have hL := isPartition_partitionOf hτ st.Jᶜ (st.X.filter fun x => send x = bigHalf st.X send)
    have hPsub : q.P ⊆ st.X.filter fun x => send x = bigHalf st.X send := hL.subset q hqL
    cases h' : bigHalf st.X send
    · simp only [h', Bool.cond_false] at hb ⊢
      obtain ⟨hg, hz'', hXsub, hYsub, hrun⟩ := ih₀ _ hb z hz'
      refine ⟨hg, hz'', (hXsub.trans hPsub).trans (filter_subset _ _),
        hYsub.trans (filter_subset _ _), fun x hx y hy => ?_⟩
      have hsx : send x = false := by
        simpa [h'] using (mem_filter.mp (hPsub (hXsub hx))).2
      simpa [Protocol.run_alice, hsx] using hrun x hx y hy
    · simp only [h', Bool.cond_true] at hb ⊢
      obtain ⟨hg, hz'', hXsub, hYsub, hrun⟩ := ih₁ _ hb z hz'
      refine ⟨hg, hz'', (hXsub.trans hPsub).trans (filter_subset _ _),
        hYsub.trans (filter_subset _ _), fun x hx y hy => ?_⟩
      have hsx : send x = true := by
        simpa [h'] using (mem_filter.mp (hPsub (hXsub hx))).2
      simpa [Protocol.run_alice, hsx] using hrun x hx y hy

private theorem four_pow_succ_add_le_aux {t d D : ℕ} (h : d + 1 ≤ D) :
    (4 : ℝ) ^ (t + 1 + d) ≤ (4 : ℝ) ^ (t + D) :=
  pow_le_pow_right₀ (by norm_num) (by omega)

/-- Depth bound for `simWithState` at `τ = n ^ 17`, `m = n ^ 20`:
`(n ^ 3) ^ (#st.J + depth) ≤ 4 ^ (st.t + p.depth)`. -/
private theorem pow_depth_simWithState_pow17 {n c : ℕ} {O : Type*} (hn : 4 ≤ n)
    (hτc : 64 * (n : ℝ) * (13 * (c : ℝ) + 2) ≤ ((n ^ 17 : ℕ) : ℝ)) :
    ∀ (p : Protocol (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool) O)
      (st : SimState n (n ^ 20)),
      st.Good ((n ^ 17 : ℕ) : ℝ) c (fun _ _ => True) p →
      (((n ^ 20 : ℕ) : ℝ) / ((n ^ 17 : ℕ) : ℝ)) ^
          (#st.J + (simWithState ((n ^ 17 : ℕ) : ℝ) p st).depth) ≤
        (4 : ℝ) ^ (st.t + p.depth) := by
  have hτ : (0 : ℝ) < ((n ^ 17 : ℕ) : ℝ) := by positivity
  have hM : (1 : ℝ) ≤ ((n ^ 20 : ℕ) : ℝ) / ((n ^ 17 : ℕ) : ℝ) := by
    rw [one_le_div hτ]
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num : 17 ≤ 20)
  intro p
  induction p with
  | output o =>
    intro st h
    simpa [simWithState, Protocol.depth] using h.pow_le
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro st h
    have hb : (st.afterBob send).Good ((n ^ 17 : ℕ) : ℝ) c (fun _ _ => True)
        (cond (bigHalf st.Y send) p₁ p₀) :=
      h.bob hτ _ (card_le_two_mul_card_filter_bigHalf _ _)
    rw [simWithState]
    cases h' : bigHalf st.Y send <;> simp only [h', Bool.cond_false, Bool.cond_true] at hb ⊢
    exacts [(ih₀ _ hb).trans (four_pow_succ_add_le_aux (by simp)),
      (ih₁ _ hb).trans (four_pow_succ_add_le_aux (by simp))]
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro st h
    have hq := good_exists_goodPiece_pow17 hn hτc h
    rw [simWithState, dite_eq_left_of_eq_true (eq_true hq)]
    obtain ⟨hqL, hgood⟩ := hq.choose_spec
    set q := hq.choose
    set k : (Fin n → Bool) → DecisionTree (Fin n) (O × SimState n (n ^ 20)) := fun ρ' =>
      cond (bigHalf st.X send) (simWithState ((n ^ 17 : ℕ) : ℝ) p₁ (st.afterAlice q ρ'))
        (simWithState ((n ^ 17 : ℕ) : ℝ) p₀ (st.afterAlice q ρ'))
    obtain ⟨ρ₀, -, hρ₀⟩ := exists_mem_eq_sup univ univ_nonempty fun ρ' => (k ρ').depth
    have hdepth := DecisionTree.depth_graft_le q.I.toList k st.ρ (d := (k ρ₀).depth)
      fun ρ' => hρ₀ ▸ le_sup (f := fun ρ' => (k ρ').depth) (mem_univ ρ')
    rw [length_toList] at hdepth
    have hJ : #(st.afterAlice q ρ₀).J = #st.J + #q.I :=
      card_union_of_disjoint (subset_compl_iff_disjoint_left.mp
        ((isPartition_partitionOf hτ st.Jᶜ
          (st.X.filter fun x => send x = bigHalf st.X send)).I_subset q hqL))
    have hb := h.afterAlice hτ hqL hgood ρ₀
    refine (pow_le_pow_right₀ hM (by omega : _ ≤ #st.J + #q.I + (k ρ₀).depth)).trans ?_
    cases h' : bigHalf st.X send <;> simp only [k, h', Bool.cond_false, Bool.cond_true] at hb ⊢
    exacts [(hJ ▸ ih₀ _ hb).trans (four_pow_succ_add_le_aux (by simp)),
      (hJ ▸ ih₁ _ hb).trans (four_pow_succ_add_le_aux (by simp))]

/-! ### Big-`Ω` lifting for `P^{NP(q)[1]}` -/

private theorem delta_all_false (q : ℕ) : delta q (fun _ => false) = false := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have hinit : Fin.init (fun _ : Fin (q + 1) => false) = fun _ : Fin q => false := rfl
    simp only [delta_succ_eq, hinit, ih]
    split_ifs <;> rfl

/-- Trivial depth-`n` `P^{NP(q)[1]dt}` decision tree with empty oracle queries at every leaf. -/
private theorem exists_pOneNpqDt_cost_le_n {n q : ℕ} (f : PartialQueryFun (Fin n)) :
    ∃ T : POneNPqDt q (Fin n), POneNPqDt.Computes T f ∧ POneNPqDt.cost T ≤ n := by
  obtain ⟨t, ht, hdepth⟩ := DecisionTree.exists_computes (fun z : Fin n → Bool => (f z).getD false)
  let T : POneNPqDt q (Fin n) := t.map fun b => ⟨b, fun _ => []⟩
  refine ⟨T, ?_, ?_⟩
  · intro z b hfz
    simp [POneNPqDt.eval_eq_xor, T, NPqDt.eval_eq_delta, delta_all_false, ht z, hfz]
  · have hsup0 : (⨆ z : Fin n → Bool, (NPqDt.cost (DecisionTree.eval T z).query : ℕ∞)) = 0 := by
      refine le_antisymm (iSup_le fun z => ?_) bot_le
      simp [T, NPqDt.cost_eq_sum]
    simp only [POneNPqDt.cost_eq_add_iSup, hsup0, add_zero, T, DecisionTree.depth_map]
    exact_mod_cast hdepth.trans_eq (Fintype.card_fin n)

/-- Main-regime simulation for `pOneNpqDtComplexity_mul_log_le_pOneNpqCcComplexity`
(`22 ≤ n`, `1 ≤ c_det + k_leaf ≤ n * log₂ n`). -/
private theorem pOneNpqDt_main_regime {n q : ℕ} (hn22 : 22 ≤ n)
    (f : PartialQueryFun (Fin n))
    (P : POneNPqCc q (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool))
    (hP : POneNPqCc.Computes P (liftPartial f (n ^ 20)))
    (k_leaf : ℕ)
    (hk_bound : ∀ x y, NPqCc.cost (Protocol.run P x y).query ≤ k_leaf)
    (hc1 : 1 ≤ P.depth + k_leaf) (hcle : P.depth + k_leaf ≤ n * Nat.log 2 n) :
    ∃ T_out : POneNPqDt q (Fin n), POneNPqDt.Computes T_out f ∧
      POneNPqDt.cost T_out * (Nat.log 2 n : ℕ∞) ≤
        ((84 * max 1 q * (P.depth + k_leaf) : ℕ) : ℕ∞) := by
  classical
  have : NeZero (n ^ 20) := ⟨by positivity⟩
  set c_det := P.depth
  set c := c_det + k_leaf
  have hn4 : 4 ≤ n := by omega
  have h13c : 13 * c_det ≤ n ^ 3 := by
    have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have hc_n2 : c_det ≤ n * n :=
      (by omega : c_det ≤ c).trans (hcle.trans (Nat.mul_le_mul_left n hlog_le))
    calc 13 * c_det ≤ 13 * (n * n) := Nat.mul_le_mul_left 13 hc_n2
      _ ≤ n * (n * n) := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ 3 := by ring
  have hτc : 64 * (n : ℝ) * (13 * (c_det : ℝ) + 2) ≤ ((n ^ 17 : ℕ) : ℝ) := by
    have hnat : 64 * n * (13 * c_det + 2) ≤ n ^ 17 := by
      have h1 : 13 * c_det + 2 ≤ n ^ 3 + n ^ 3 :=
        Nat.add_le_add h13c (by have := Nat.pow_le_pow_left hn4 3; omega)
      have h2 : 64 * n * (13 * c_det + 2) ≤ 128 * n ^ 4 := by
        calc 64 * n * (13 * c_det + 2) ≤ 64 * n * (n ^ 3 + n ^ 3) :=
              Nat.mul_le_mul_left _ h1
          _ = 128 * n ^ 4 := by ring
      have h3 : 128 ≤ n ^ 2 := by nlinarith
      have h4 : 128 * n ^ 4 ≤ n ^ 6 := by
        calc 128 * n ^ 4 ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_right _ h3
          _ = n ^ 6 := by ring
      exact (h2.trans h4).trans (Nat.pow_le_pow_right (by omega) (by norm_num : 6 ≤ 17))
    exact_mod_cast hnat
  have hτ0 : (0 : ℝ) < ((n ^ 17 : ℕ) : ℝ) := by positivity
  have hτm : ((n ^ 17 : ℕ) : ℝ) ≤ ((n ^ 20 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num : 17 ≤ 20)
  have hinit : (SimState.init n (n ^ 20)).Good ((n ^ 17 : ℕ) : ℝ) c_det (fun _ _ => True) P :=
    ⟨univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by positivity⟩⟩,
      by simp [SimState.init], by simp [SimState.init], by simp [SimState.init],
      isDense_univ hτ0.le hτm _,
      by simp [SimState.init, ← pow_mul, mul_comm],
      by simp [SimState.init], fun _ _ _ _ => trivial, by simp [SimState.init, c_det]⟩
  set T_sim := simWithState ((n ^ 17 : ℕ) : ℝ) P (SimState.init n (n ^ 20))
  have hlog_pos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
  let X := Fin n → Fin (n ^ 20)
  let Y := Fin n → Fin (n ^ 20) → Bool
  let leafProp (o : POneNPqCcLeaf q X Y) (st : SimState n (n ^ 20)) : Prop :=
    ∃ T_leaf : NPqDt q (Fin n),
      (∀ z : Fin n → Bool, (∀ i ∈ st.J, z i = st.ρ i) →
        ∀ b, f z = some b → xor o.negate (NPqDt.eval T_leaf z) = b) ∧
      NPqDt.cost T_leaf * Nat.log 2 n ≤ max 1 q * (k_leaf + 1)
  let convertLeaf (p : POneNPqCcLeaf q X Y × SimState n (n ^ 20)) : POneNPqDtLeaf q (Fin n) :=
    if h : leafProp p.1 p.2 then ⟨p.1.negate, h.choose⟩ else ⟨p.1.negate, fun _ => []⟩
  let T_out : POneNPqDt q (Fin n) := T_sim.map convertLeaf
  have hleafProp : ∀ z : Fin n → Bool, leafProp (T_sim.eval z).1 (T_sim.eval z).2 := by
    intro z
    obtain ⟨hgood, _, _, _, hrun⟩ :=
      eval_simWithState_pow17 hn4 hτc P (SimState.init n (n ^ 20)) hinit z (by simp [SimState.init])
    set o := (T_sim.eval z).1
    set st := (T_sim.eval z).2
    let f_leaf : PartialQueryFun (Fin n) := if o.negate then negPartialQuery f else f
    let G_leaf : PartialCommFun X Y := fun x y =>
      if x ∈ st.X ∧ y ∈ st.Y then liftPartial f_leaf (n ^ 20) x y else none
    have ho_comp : NPqCc.Computes o.query G_leaf := by
      intro x y b hG
      simp only [G_leaf] at hG
      split_ifs at hG with hxy
      have hfx : f (Lifting.ind x y) = some (xor o.negate b) := by
        cases hneg : o.negate <;> simp only [liftPartial_eq_ind, f_leaf, negPartialQuery_eq_map,
          hneg, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor] at hG ⊢
        · exact hG
        · cases hval : f (Lifting.ind x y) with
          | none => simp [hval] at hG
          | some b₀ =>
            simp only [hval, Option.map_some, Option.some.injEq] at hG
            subst hG; simp
      have hPx := hP x y (xor o.negate b) hfx
      have hrun_xy : Protocol.run P x y = o := hrun x hxy.1 y hxy.2
      simp only [POneNPqCc.eval_eq_xor, hrun_xy] at hPx
      cases hneg : o.negate <;> cases hev : NPqCc.eval o.query x y <;>
        cases b <;> simp [hneg, hev] at hPx ⊢
    have ho_cost : NPqCc.cost o.query ≤ k_leaf := by
      obtain ⟨x₀, hx₀⟩ := hgood.X_nonempty
      have hYne : st.Y.Nonempty := by
        rw [← Finset.card_pos]
        by_contra h0
        have hY0 : #st.Y = 0 := by omega
        have hYl := hgood.Y_large
        rw [hY0, Nat.cast_zero, mul_zero] at hYl
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (#st.Jᶜ * n ^ 20) by positivity]
      obtain ⟨y₀, hy₀⟩ := hYne
      have hrun0 : Protocol.run P x₀ y₀ = o := hrun x₀ hx₀ y₀ hy₀
      simpa [hrun0] using hk_bound x₀ y₀
    have hdl_le : dlqCcComplexity q G_leaf ≤ k_leaf := by
      calc dlqCcComplexity q G_leaf ≤ npqCcComplexity q G_leaf := (lemma19_cc q G_leaf).1
        _ ≤ NPqCc.cost o.query := iInf_le_of_le ⟨o.query, ho_comp⟩ le_rfl
        _ ≤ k_leaf := by exact_mod_cast ho_cost
    obtain ⟨L, hLcomp, hLcost⟩ := dlqCcComplexity_le_iff.mp hdl_le
    have hLcompOn : L.ComputesOn (liftPartial f_leaf (n ^ 20)) (st.X : Set _) (st.Y : Set _) := by
      intro x hx y hy b hf
      have hG : G_leaf x y = some b := by
        simp only [G_leaf, Finset.mem_coe.mp hx, Finset.mem_coe.mp hy, and_self, ↓reduceIte]
        exact hf
      exact hLcomp x trivial y trivial b hG
    have hLlen : L.length ≤ 2 ^ k_leaf :=
      L.length_le_two_pow_cost.trans (Nat.pow_le_pow_right (by norm_num) hLcost)
    have hYdef : (2 : ℝ) ^ (#st.Jᶜ * n ^ 20) ≤ (2 : ℝ) ^ (n ^ 3) * #st.Y := by
      have h13t : 13 * st.t ≤ n ^ 3 :=
        (Nat.mul_le_mul_left 13 ((Nat.le_add_right _ _).trans hgood.budget)).trans h13c
      calc (2 : ℝ) ^ (#st.Jᶜ * n ^ 20)
          ≤ (2 : ℝ) ^ (13 * st.t) * #st.Y := good_two_pow_le_thirteen hn4 hgood
        _ ≤ (2 : ℝ) ^ (n ^ 3) * #st.Y :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h13t) (Nat.cast_nonneg _)
    obtain ⟨LC, hLCcomp, hLCcost⟩ :=
      lemma22_simulation_on hn22 (by omega : k_leaf ≤ n * Nat.log 2 n) st.Jᶜ st.ρ f_leaf
        hgood.X_nonempty
        (fun x hx x' hx' i hi => hgood.X_fixed x hx x' hx' i (by simpa using hi))
        hgood.dense
        (fun y hy y' hy' i hi => hgood.Y_fixed y hy y' hy' i (by simpa using hi))
        hYdef
        (fun x hx y hy i hi => hgood.ind_eq x hx y hy i (by simpa using hi))
        L hLcompOn hLlen
    let f_on : PartialQueryFun (Fin n) := fun z' =>
      if ∀ i ∈ st.J, z' i = st.ρ i then f_leaf z' else none
    have hLC_on : LC.Computes f_on := by
      intro z' b hfon
      simp only [f_on] at hfon
      split_ifs at hfon with hz'
      exact hLCcomp z' (fun i hi => hz' i (by simpa using hi)) b hfon
    have hnp_le : npqDtComplexity q f_on ≤ (max 1 q * LC.cost : ℕ) := by
      calc npqDtComplexity q f_on
          ≤ (max 1 q : ℕ) * dlqDtComplexity q f_on := (lemma19_dt q f_on).2
        _ ≤ (max 1 q : ℕ) * (LC.cost : ℕ∞) :=
            mul_le_mul_right (dlqDtComplexity_le_iff.mpr ⟨LC, hLC_on, le_rfl⟩) _
        _ = ((max 1 q * LC.cost : ℕ) : ℕ∞) := by push_cast; rfl
    obtain ⟨T_leaf, hTleaf_comp, hTleaf_cost⟩ := npqDtComplexity_le_iff.mp hnp_le
    refine ⟨T_leaf, ?_, ?_⟩
    · intro z' hz' b hfz'
      have hfl : f_on z' = some (xor o.negate b) := by
        dsimp only [f_on]
        split_ifs
        cases hneg : o.negate <;> simp [f_leaf, hneg, negPartialQuery_eq_map, hfz']
      have hev := hTleaf_comp z' (xor o.negate b) hfl
      rw [hev]
      cases o.negate <;> cases b <;> rfl
    · calc NPqDt.cost T_leaf * Nat.log 2 n
          ≤ (max 1 q * LC.cost) * Nat.log 2 n := Nat.mul_le_mul_right _ hTleaf_cost
        _ = max 1 q * (LC.cost * Nat.log 2 n) := by ring
        _ ≤ max 1 q * (k_leaf + 1) := Nat.mul_le_mul_left _ hLCcost
  have hTout_comp : POneNPqDt.Computes T_out f := by
    intro z b hfz
    have hl := hleafProp z
    obtain ⟨_, hzJ, _, _, _⟩ :=
      eval_simWithState_pow17 hn4 hτc P (SimState.init n (n ^ 20)) hinit z (by simp [SimState.init])
    simp only [POneNPqDt.eval_eq_xor, T_out, DecisionTree.eval_map, convertLeaf, hl, ↓reduceDIte]
    exact hl.choose_spec.1 z hzJ b hfz
  have hdepth_bound : T_out.depth * Nat.log 2 n ≤ c_det := by
    have hpd := pow_depth_simWithState_pow17 hn4 hτc P (SimState.init n (n ^ 20)) hinit
    have hratio : (((n ^ 20 : ℕ) : ℝ) / ((n ^ 17 : ℕ) : ℝ)) = ((n ^ 3 : ℕ) : ℝ) := by
      rw [div_eq_iff hτ0.ne']; push_cast; ring
    simp only [SimState.init, card_empty, zero_add, hratio] at hpd
    have hnat_pow : (n ^ 3) ^ T_sim.depth ≤ 4 ^ c_det := by exact_mod_cast hpd
    have h2pow : 2 ^ (3 * (T_sim.depth * Nat.log 2 n)) ≤ 2 ^ (2 * c_det) := by
      calc 2 ^ (3 * (T_sim.depth * Nat.log 2 n))
          = ((2 ^ Nat.log 2 n) ^ 3) ^ T_sim.depth := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (n ^ 3) ^ T_sim.depth :=
            Nat.pow_le_pow_left
              (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 3) _
        _ ≤ 4 ^ c_det := hnat_pow
        _ = 2 ^ (2 * c_det) := by rw [pow_mul]; norm_num
    have hlin := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
    simp only [T_out, DecisionTree.depth_map]
    omega
  have hsup_le : (⨆ z : Fin n → Bool, (NPqDt.cost (DecisionTree.eval T_out z).query : ℕ∞)) ≤
      (((max 1 q * (k_leaf + 1)) / Nat.log 2 n : ℕ) : ℕ∞) := by
    refine iSup_le fun z => ?_
    have hl := hleafProp z
    simp only [T_out, DecisionTree.eval_map, convertLeaf, hl, ↓reduceDIte]
    exact_mod_cast (Nat.le_div_iff_mul_le hlog_pos).mpr hl.choose_spec.2
  have hcost_out : POneNPqDt.cost T_out ≤
      ((T_out.depth + (max 1 q * (k_leaf + 1)) / Nat.log 2 n : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, POneNPqDt.cost_eq_add_iSup]
    exact add_le_add le_rfl hsup_le
  have hmul_out : (T_out.depth + (max 1 q * (k_leaf + 1)) / Nat.log 2 n) * Nat.log 2 n ≤
      84 * max 1 q * c := by
    have h1 : ((max 1 q * (k_leaf + 1)) / Nat.log 2 n) * Nat.log 2 n ≤
        max 1 q * (k_leaf + 1) := Nat.div_mul_le_self _ _
    have hm1 : 1 ≤ max 1 q := le_max_left _ _
    have hcd : c_det ≤ max 1 q * c_det := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.add_mul]
    have h2 : c_det + max 1 q * (k_leaf + 1) ≤ max 1 q * (c + 1) := by
      have hck : c_det + (k_leaf + 1) = c + 1 := by omega
      calc c_det + max 1 q * (k_leaf + 1)
          ≤ max 1 q * c_det + max 1 q * (k_leaf + 1) := Nat.add_le_add_right hcd _
        _ = max 1 q * (c_det + (k_leaf + 1)) := by rw [← Nat.mul_add]
        _ = max 1 q * (c + 1) := by rw [hck]
    have h3 : max 1 q * (c + 1) ≤ 84 * max 1 q * c := by
      calc max 1 q * (c + 1) ≤ max 1 q * (84 * c) := Nat.mul_le_mul_left _ (by omega)
        _ = 84 * max 1 q * c := by ring
    omega
  refine ⟨T_out, hTout_comp, ?_⟩
  calc POneNPqDt.cost T_out * (Nat.log 2 n : ℕ∞)
      ≤ ((T_out.depth + (max 1 q * (k_leaf + 1)) / Nat.log 2 n : ℕ) : ℕ∞) *
          (Nat.log 2 n : ℕ∞) := mul_le_mul_left hcost_out _
    _ = (((T_out.depth + (max 1 q * (k_leaf + 1)) / Nat.log 2 n) * Nat.log 2 n : ℕ) : ℕ∞) := by
        push_cast; rfl
    _ ≤ ((84 * max 1 q * c : ℕ) : ℕ∞) := by exact_mod_cast hmul_out

/-- **Big-`Ω` lifting for `P^{NP(q)[1]}`** (all `n ≥ 2`, zero additive error):
`P^{NP(q)[1]dt}(f) · log₂ n ≤ 84 · max 1 q · P^{NP(q)[1]cc}(f ∘ g^n)` for `m = n ^ 20`. -/
theorem pOneNpqDtComplexity_mul_log_le_pOneNpqCcComplexity {n q : ℕ} (hn : 2 ≤ n)
    (f : PartialQueryFun (Fin n)) :
    pOneNpqDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
      (84 * max 1 q : ℕ) * pOneNpqCcComplexity q (liftPartial f (n ^ 20)) := by
  classical
  have : NeZero (n ^ 20) := ⟨by positivity⟩
  refine le_natCast_mul_pOneNpqCcComplexity (by have := le_max_left 1 q; omega) fun P hP => ?_
  let X := Fin n → Fin (n ^ 20)
  let Y := Fin n → Fin (n ^ 20) → Bool
  obtain ⟨k_leaf, hk_bound, hcost_eq⟩ : ∃ k_leaf : ℕ,
      (∀ x : X, ∀ y : Y, NPqCc.cost (Protocol.run P x y).query ≤ k_leaf) ∧
      ((P.depth + k_leaf : ℕ) : ℕ∞) ≤ POneNPqCc.cost P := by
    refine ⟨Finset.univ.sup fun xy : X × Y => NPqCc.cost (Protocol.run P xy.1 xy.2).query,
      fun x y => Finset.le_sup (f := fun xy : X × Y =>
        NPqCc.cost (Protocol.run P xy.1 xy.2).query) (Finset.mem_univ (x, y)), ?_⟩
    obtain ⟨⟨x₀, y₀⟩, _, hxy₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (X × Y))
      Finset.univ_nonempty (fun xy : X × Y => NPqCc.cost (Protocol.run P xy.1 xy.2).query)
    have hsup_ge : ((Finset.univ.sup fun xy : X × Y =>
          NPqCc.cost (Protocol.run P xy.1 xy.2).query : ℕ) : ℕ∞) ≤
        ⨆ x : X, ⨆ y : Y, (NPqCc.cost (Protocol.run P x y).query : ℕ∞) := by
      rw [hxy₀]
      exact le_iSup_of_le x₀ (le_iSup (fun y : Y =>
        (NPqCc.cost (Protocol.run P x₀ y).query : ℕ∞)) y₀)
    rw [Nat.cast_add, POneNPqCc.cost_eq_add_iSup]
    exact add_le_add le_rfl hsup_ge
  set c := P.depth + k_leaf
  have hgoal_of_c : pOneNpqDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
      ((84 * max 1 q * c : ℕ) : ℕ∞) →
      pOneNpqDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
        (84 * max 1 q : ℕ) * POneNPqCc.cost P := by
    intro h
    refine h.trans ?_
    calc ((84 * max 1 q * c : ℕ) : ℕ∞)
        = (84 * max 1 q : ℕ) * (c : ℕ∞) := by push_cast; rfl
      _ ≤ (84 * max 1 q : ℕ) * POneNPqCc.cost P := mul_le_mul_right hcost_eq _
  apply hgoal_of_c
  by_cases hc0 : c = 0
  · -- `c = 0`: `P` has depth `0` and all leaf rectangle lists are empty, so `f` is constant.
    have hdet0 : P.depth = 0 := by omega
    have hleaf0 : k_leaf = 0 := by omega
    cases P with
    | alice _ _ _ => simp [Protocol.depth] at hdet0
    | bob _ _ _ => simp [Protocol.depth] at hdet0
    | output leaf =>
      have hempty : ∀ i : Fin q, leaf.query i = [] := by
        intro i
        have hsum0 : ∑ j : Fin q, NPcc.cost (leaf.query j) = 0 := by
          have := hk_bound (fun _ => ⟨0, by positivity⟩) (fun _ _ => false)
          simp only [Protocol.run, NPqCc.cost_eq_sum] at this
          omega
        have hi0 : NPcc.cost (leaf.query i) = 0 := by
          have hle := Finset.single_le_sum (f := fun j : Fin q => NPcc.cost (leaf.query j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hlen : (leaf.query i).length + 1 ≤ 2 ^ 0 := NPcc.cost_le_iff.mp hi0.le
        exact List.eq_nil_of_length_eq_zero (by omega)
      let T : POneNPqDt q (Fin n) := .leaf ⟨leaf.negate, fun _ => []⟩
      have hTcomp : POneNPqDt.Computes T f := by
        intro z b hfz
        let x₀ : X := fun _ => ⟨0, by positivity⟩
        let y₀ : Y := fun i _ => z i
        have hind : Lifting.ind x₀ y₀ = z := by funext i; rfl
        have hPc := hP x₀ y₀ b (by simpa [liftPartial_eq_ind, hind] using hfz)
        have hneval : NPqCc.eval leaf.query x₀ y₀ = false := by
          simp only [NPqCc.eval_eq_delta]
          have hfun : (fun i : Fin q => NPcc.eval (leaf.query i) x₀ y₀) = fun _ => false := by
            funext i
            rw [hempty i, NPcc.eval_eq_false_iff]
            simp [NPcc.accepts_iff]
          rw [hfun, delta_all_false]
        have hPb : leaf.negate = b := by
          simpa [POneNPqCc.eval_eq_xor, Protocol.run, hneval] using hPc
        simp [POneNPqDt.eval_eq_xor, T, NPqDt.eval_eq_delta, delta_all_false, hPb]
      have hTcost : POneNPqDt.cost T = 0 := by
        simp [POneNPqDt.cost_eq_add_iSup, T, NPqDt.cost_eq_sum]
      have hle0 : pOneNpqDtComplexity q f ≤ 0 :=
        (pOneNpqDtComplexity_le_of_computes hTcomp).trans hTcost.le
      calc pOneNpqDtComplexity q f * (Nat.log 2 n : ℕ∞)
          ≤ 0 * (Nat.log 2 n : ℕ∞) := mul_le_mul_left hle0 _
        _ = 0 := zero_mul _
        _ ≤ _ := bot_le
  · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
    by_cases hn22 : 22 ≤ n
    · by_cases hcle : c ≤ n * Nat.log 2 n
      · obtain ⟨T_out, hTout_comp, hTout_cost⟩ :=
          pOneNpqDt_main_regime hn22 f P hP k_leaf hk_bound hc1 hcle
        exact (mul_le_mul_left (pOneNpqDtComplexity_le_of_computes hTout_comp)
          (Nat.log 2 n : ℕ∞)).trans hTout_cost
      · -- Large `c > n * log₂ n`: trivial depth-`n` `POneNPqDt` tree suffices.
        obtain ⟨T, hTcomp, hTcost⟩ := exists_pOneNpqDt_cost_le_n (q := q) f
        have hm1 : 1 ≤ max 1 q := le_max_left _ _
        have hmul : n * Nat.log 2 n ≤ 84 * max 1 q * c := by
          have h1 : n * Nat.log 2 n ≤ c := by omega
          have h2 : c ≤ 84 * max 1 q * c := Nat.le_mul_of_pos_left _ (by positivity)
          exact h1.trans h2
        calc pOneNpqDtComplexity q f * (Nat.log 2 n : ℕ∞)
            ≤ (n : ℕ∞) * (Nat.log 2 n : ℕ∞) :=
              mul_le_mul_left ((pOneNpqDtComplexity_le_of_computes hTcomp).trans hTcost) _
          _ = ((n * Nat.log 2 n : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ ((84 * max 1 q * c : ℕ) : ℕ∞) := by exact_mod_cast hmul
    · -- Small `2 ≤ n < 22`, `1 ≤ c`: `n * Nat.log 2 n ≤ 84 ≤ 84 * max 1 q * c`.
      obtain ⟨T, hTcomp, hTcost⟩ := exists_pOneNpqDt_cost_le_n (q := q) f
      have hlog4 : Nat.log 2 n ≤ 4 := by
        have : n < 2 ^ 5 := by omega
        exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) this)
      have hmul : n * Nat.log 2 n ≤ 84 * max 1 q * c := by
        have h1 : n * Nat.log 2 n ≤ 21 * 4 := Nat.mul_le_mul (by omega) hlog4
        have hm1 : 1 ≤ max 1 q := le_max_left _ _
        have h2 : 84 ≤ 84 * max 1 q * c := by nlinarith
        omega
      calc pOneNpqDtComplexity q f * (Nat.log 2 n : ℕ∞)
          ≤ (n : ℕ∞) * (Nat.log 2 n : ℕ∞) :=
            mul_le_mul_left ((pOneNpqDtComplexity_le_of_computes hTcomp).trans hTcost) _
        _ = ((n * Nat.log 2 n : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ ((84 * max 1 q * c : ℕ) : ℕ∞) := by exact_mod_cast hmul

/-! ### Big-`O` lifting for `P_‖^{NP[q]cc}` -/

/-- **Big-`O` lifting for `P_‖^{NP[q]cc}`** (`n ≥ 2`, all `q : ℕ`):
`P_‖^{NP[q]cc}(f ∘ g^n) ≤ 46 · P_‖^{NP[q]dt}(f) · log₂ n + q`. -/
theorem pParNpCcComplexity_lift_le {n q : ℕ} (hn : 2 ≤ n) (f : PartialQueryFun (Fin n)) :
    pParNpCcComplexity q (liftPartial f (n ^ 20)) ≤
      (46 : ℕ) * pParNpDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ) := by
  classical
  have hrhs : (46 : ℕ) * pParNpDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ) =
      ((46 * Nat.log 2 n : ℕ) : ℕ∞) * pParNpDtComplexity q f + (q : ℕ) := by
    push_cast; ring
  rw [hrhs]
  have hlog1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
  refine le_natCast_mul_add_pParNpDtComplexity (by omega) fun T hT => ?_
  let liftLeaf (l : PParNPdtLeaf q (Fin n)) :
      PParNPccLeaf q (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool) :=
    ⟨l.out, fun i => (exists_npCc_lift_dnf hn (l.queries i)).choose⟩
  let P : PParNPcc q (Fin n → Fin (n ^ 20)) (Fin n → Fin (n ^ 20) → Bool) :=
    Lifting.ofDecisionTree (T.map liftLeaf)
  have hcomp : PParNPcc.Computes P (liftPartial f (n ^ 20)) := by
    intro x y b hf
    have hev : PParNPcc.eval P x y = PParNPdt.eval T (Lifting.ind x y) := by
      simp only [PParNPcc.eval_eq_run, PParNPdt.eval_eq_eval, P, Lifting.run_ofDecisionTree,
        DecisionTree.eval_map, liftLeaf]
      congr 1
      funext i
      exact (exists_npCc_lift_dnf hn
        ((DecisionTree.eval T (Lifting.ind x y)).queries i)).choose_spec.1 x y
    rw [hev]
    exact hT (Lifting.ind x y) b hf
  refine (pParNpCcComplexity_le_of_computes hcomp).trans ?_
  have hclog_m : Nat.clog 2 (n ^ 20) + 1 ≤ 46 * Nat.log 2 n := by
    have hn_le : n ≤ 2 ^ (2 * Nat.log 2 n) := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      exact hlt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hm_le : n ^ 20 ≤ 2 ^ (40 * Nat.log 2 n) := by
      calc n ^ 20 ≤ (2 ^ (2 * Nat.log 2 n)) ^ 20 := Nat.pow_le_pow_left hn_le 20
        _ = 2 ^ (40 * Nat.log 2 n) := by rw [← pow_mul]; congr 1; ring
    have hclog40 : Nat.clog 2 (n ^ 20) ≤ 40 * Nat.log 2 n :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hm_le
    omega
  have hdepth : (P.depth : ℕ∞) ≤ (46 : ℕ) * (T.depth : ℕ∞) * (Nat.log 2 n : ℕ∞) := by
    have hnat : P.depth ≤ 46 * T.depth * Nat.log 2 n := by
      calc P.depth ≤ (T.map liftLeaf).depth * (Nat.clog 2 (n ^ 20) + 1) :=
            Lifting.depth_ofDecisionTree_le _
        _ = T.depth * (Nat.clog 2 (n ^ 20) + 1) := by simp
        _ ≤ T.depth * (46 * Nat.log 2 n) := Nat.mul_le_mul_left _ hclog_m
        _ = 46 * T.depth * Nat.log 2 n := by ring
    exact_mod_cast hnat
  have hsup : (⨆ x : Fin n → Fin (n ^ 20), ⨆ y : Fin n → Fin (n ^ 20) → Bool,
        (NPqCc.cost (Protocol.run P x y).queries : ℕ∞)) ≤
      (46 : ℕ) * (⨆ z : Fin n → Bool, (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞)) *
        (Nat.log 2 n : ℕ∞) + (q : ℕ) := by
    refine iSup_le fun x => iSup_le fun y => ?_
    set z := Lifting.ind x y
    have hleaf : NPqCc.cost (Protocol.run P x y).queries ≤
        46 * NPqDt.cost (DecisionTree.eval T z).queries * Nat.log 2 n + q := by
      simp only [P, Lifting.run_ofDecisionTree, DecisionTree.eval_map, liftLeaf, NPqCc.cost_eq_sum,
        NPqDt.cost_eq_sum, z]
      calc ∑ i : Fin q, NPcc.cost (exists_npCc_lift_dnf hn
            ((DecisionTree.eval T (Lifting.ind x y)).queries i)).choose
          ≤ ∑ i : Fin q, (46 * dnfWidth ((DecisionTree.eval T (Lifting.ind x y)).queries i) *
              Nat.log 2 n + 1) :=
            Finset.sum_le_sum fun i _ =>
              (exists_npCc_lift_dnf hn
                ((DecisionTree.eval T (Lifting.ind x y)).queries i)).choose_spec.2
        _ = (∑ i : Fin q, 46 * dnfWidth ((DecisionTree.eval T (Lifting.ind x y)).queries i) *
              Nat.log 2 n) + q := by simp [Finset.sum_add_distrib]
        _ = 46 * (∑ i : Fin q, dnfWidth ((DecisionTree.eval T (Lifting.ind x y)).queries i)) *
              Nat.log 2 n + q := by rw [Finset.mul_sum, Finset.sum_mul]
    calc (NPqCc.cost (Protocol.run P x y).queries : ℕ∞)
        ≤ (46 : ℕ) * (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞) *
            (Nat.log 2 n : ℕ∞) + (q : ℕ) := by exact_mod_cast hleaf
      _ ≤ (46 : ℕ) * (⨆ z' : Fin n → Bool, (NPqDt.cost (DecisionTree.eval T z').queries : ℕ∞)) *
            (Nat.log 2 n : ℕ∞) + (q : ℕ) := by
          gcongr
          exact le_iSup (fun z' : Fin n → Bool =>
            (NPqDt.cost (DecisionTree.eval T z').queries : ℕ∞)) z
  calc PParNPcc.cost P
      ≤ (46 : ℕ) * (T.depth : ℕ∞) * (Nat.log 2 n : ℕ∞) +
          ((46 : ℕ) * (⨆ z : Fin n → Bool, (NPqDt.cost (DecisionTree.eval T z).queries : ℕ∞)) *
            (Nat.log 2 n : ℕ∞) + (q : ℕ)) := add_le_add hdepth hsup
    _ = ((46 * Nat.log 2 n : ℕ) : ℕ∞) * PParNPdt.cost T + (q : ℕ) := by
        simp only [PParNPdt.cost_eq_add_iSup]
        push_cast; ring

/-! ### Theorem 4.(ii) and Combined Theorem 4 -/

/-- **Theorem 4.(ii)**: For every partial query function `f : {0,1}^n → {0,1}` (`n ≥ 2`) and every
constant `q : ℕ`, with index gadget `m = n ^ 20`:
* **Lower bound (`Ω`)**:
  `P_‖^{NP[q]dt}(f) · log₂ n ≤ 84 · max 1 q · max 1 (q · (q + 2)) · P_‖^{NP[q]cc}(f ∘ g^n)`.
* **Upper bound (`O`)**:
  `P_‖^{NP[q]cc}(f ∘ g^n) ≤ 46 · P_‖^{NP[q]dt}(f) · log₂ n + q`. -/
theorem theorem4_ii {n : ℕ} (hn : 2 ≤ n) (q : ℕ) (f : PartialQueryFun (Fin n)) :
    pParNpDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
        (84 * max 1 q * max 1 (q * (q + 2)) : ℕ) *
          pParNpCcComplexity q (liftPartial f (n ^ 20)) ∧
      pParNpCcComplexity q (liftPartial f (n ^ 20)) ≤
        (46 : ℕ) * pParNpDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ) := by
  refine ⟨?_, pParNpCcComplexity_lift_le hn f⟩
  have h11dt := (lemma11_npDt q f).1
  have h11cc := (lemma11_npCc q (liftPartial f (n ^ 20))).2
  have hone := pOneNpqDtComplexity_mul_log_le_pOneNpqCcComplexity (q := q) hn f
  calc pParNpDtComplexity q f * (Nat.log 2 n : ℕ∞)
      ≤ pOneNpqDtComplexity q f * (Nat.log 2 n : ℕ∞) := mul_le_mul_left h11dt _
    _ ≤ (84 * max 1 q : ℕ) * pOneNpqCcComplexity q (liftPartial f (n ^ 20)) := hone
    _ ≤ (84 * max 1 q : ℕ) *
          ((max 1 (q * (q + 2)) : ℕ) * pParNpCcComplexity q (liftPartial f (n ^ 20))) :=
        mul_le_mul_right h11cc _
    _ = ((84 * max 1 q * max 1 (q * (q + 2)) : ℕ) : ℕ∞) *
          pParNpCcComplexity q (liftPartial f (n ^ 20)) := by
        push_cast; ring

/-- **Theorem 4 (combined)**: Query-to-communication lifting theorems for both `NP(q)` and
`P_‖^{NP[q]}` with the index gadget `m = n ^ 20` (`n ≥ 2`). -/
theorem theorem4 {n : ℕ} (hn : 2 ≤ n) (q : ℕ) (f : PartialQueryFun (Fin n)) :
    (npqDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
        (84 * max 1 q : ℕ) * npqCcComplexity q (liftPartial f (n ^ 20)) ∧
      npqCcComplexity q (liftPartial f (n ^ 20)) ≤
        (46 : ℕ) * npqDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ)) ∧
    (pParNpDtComplexity q f * (Nat.log 2 n : ℕ∞) ≤
        (84 * max 1 q * max 1 (q * (q + 2)) : ℕ) *
          pParNpCcComplexity q (liftPartial f (n ^ 20)) ∧
      pParNpCcComplexity q (liftPartial f (n ^ 20)) ≤
        (46 : ℕ) * pParNpDtComplexity q f * (Nat.log 2 n : ℕ∞) + (q : ℕ)) :=
  ⟨theorem4_i hn q f, theorem4_ii hn q f⟩

end Papers.lipics_icalp_2020_92
