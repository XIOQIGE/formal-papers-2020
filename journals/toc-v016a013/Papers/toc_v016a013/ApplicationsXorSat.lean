module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Logics.Propositional.Tseitin
public import Papers.toc_v016a013.Defs
public import Papers.toc_v016a013.Models
public import Papers.toc_v016a013.ProofSystems
public import Papers.toc_v016a013.RectangleLifting
import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Logics.Propositional.Resolution.Tseitin
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary 3.2: Monotone Circuit Lower Bound for `3XOR-SAT` (`paper.md:109-111`)

This module formalizes the monotone `3XOR-SAT` function and proves Corollary 3.2 via Theorem 3.1:

* `threeXorEquiv` and `threeXorSat`: the monotone Boolean function on `2 * N ^ 3` input bits
  encoding all `3XOR` constraints over `N` variables, outputting `true` iff the selected subset of
  constraints is unsatisfiable (`monotone_threeXorSat`).
* `exists_deg3_expander_multigraph`: vertex-splitting transformation turning the degree-`≤ 120`
  expander multigraph from `Cslib.Logic.PL.Tseitin.exists_expander_tseitinFormula` into a connected
  degree-`≤ 3` multigraph on `120 * n₀` vertices and `≤ 239 * n₀` edges with balanced cut
  `≥ n₀ / (120 * 18000)`.
* `tseitinVertexSearch` and `conjWidth_cnfSearch_tseitin_le`: vertex-level Tseitin search problem
  whose conjunction-DAG width is within `+ 3` of the CNF search width of `CNF.tseitinFormula`.
* `rectDAG_tseitin_le_threeXorSat`: product reduction from `composeInd m (tseitinVertexSearch ...)`
  to `mKWSearch (threeXorSat N)` for any `N ≥ n_E * m + 1`.
* `corollary_3_2`: **Corollary 3.2** (`paper.md:110`): there exist `c > 0` and `N₀` such that for
  every `N ≥ N₀`, every monotone circuit computing `threeXorSat N` has size at least `2 ^ (N ^ c)`.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib Cslib.Circuits Cslib.Logic.PL Cslib.Communication.Lifting

/-! ### The monotone `3XOR-SAT` function (`paper.md:109`) -/

/-- Canonical bijection between `Fin (2 * N ^ 3)` and all `3XOR` constraints
`(i₁, i₂, i₃, b) : Fin N × Fin N × Fin N × Bool` over `N` variables. -/
noncomputable def threeXorEquiv (N : ℕ) :
    Fin (2 * N ^ 3) ≃ Fin N × Fin N × Fin N × Bool :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    ring)

/-- Whether an assignment `w : Fin N → Bool` satisfies the 3-XOR constraint `(i₁, i₂, i₃, b)`. -/
@[expose] def xorConstraintSat {N : ℕ} (w : Fin N → Bool)
    (q : Fin N × Fin N × Fin N × Bool) : Prop :=
  (xor (xor (w q.1) (w q.2.1)) (w q.2.2.1)) = q.2.2.2

/-- **Monotone `3XOR-SAT`** (`paper.md:109`): takes an indicator vector `u : Fin (2 * N ^ 3) → Bool`
of a set of 3-XOR constraints over `N` Boolean variables, and outputs `true` iff the selected set
of constraints is unsatisfiable. -/
noncomputable def threeXorSat (N : ℕ) (u : Fin (2 * N ^ 3) → Bool) : Bool := by
  classical
  exact decide (¬ ∃ w : Fin N → Bool, ∀ idx : Fin (2 * N ^ 3),
    u idx = true → xorConstraintSat w (threeXorEquiv N idx))

/-- Characterization of `threeXorSat N u = true`. -/
theorem threeXorSat_eq_true_iff {N : ℕ} (u : Fin (2 * N ^ 3) → Bool) :
    threeXorSat N u = true ↔
      ¬ ∃ w : Fin N → Bool, ∀ idx : Fin (2 * N ^ 3),
        u idx = true → xorConstraintSat w (threeXorEquiv N idx) := by
  classical
  simp [threeXorSat]

/-- Characterization of `threeXorSat N u = false`. -/
theorem threeXorSat_eq_false_iff {N : ℕ} (u : Fin (2 * N ^ 3) → Bool) :
    threeXorSat N u = false ↔
      ∃ w : Fin N → Bool, ∀ idx : Fin (2 * N ^ 3),
        u idx = true → xorConstraintSat w (threeXorEquiv N idx) := by
  classical
  simp [threeXorSat]

/-- `threeXorSat N` is a monotone Boolean function (`paper.md:109`). -/
theorem monotone_threeXorSat (N : ℕ) : Monotone (threeXorSat N) := by
  intro u v huv
  cases h : threeXorSat N u with
  | false => exact Bool.false_le _
  | true =>
    have hunsat := (threeXorSat_eq_true_iff u).mp h
    have hv : threeXorSat N v = true := (threeXorSat_eq_true_iff v).mpr fun ⟨w, hw⟩ =>
      hunsat ⟨w, fun idx hidx => hw idx (by
        have hle := huv idx
        rw [hidx] at hle
        cases hvx : v idx
        · rw [hvx] at hle; exact absurd (hle rfl) (by decide)
        · rfl)⟩
    rw [hv]

/-! ### Degree-3 expander multigraph via vertex splitting -/

/-- Pick a balanced subset `S₀` with `A ⊆ S₀ ⊆ A ∪ B` whenever `3 |A| ≤ 2 n` and
`n ≤ 3 (|A| + |B|)` (for `n ≥ 2` and disjoint `A, B`). -/
private theorem exists_balanced_between {n : ℕ} (hn : 2 ≤ n)
    {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hA : 3 * A.card ≤ 2 * n) (hAB : n ≤ 3 * (A.card + B.card)) :
    ∃ S : Finset (Fin n), A ⊆ S ∧ S ⊆ A ∪ B ∧ n ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * n := by
  by_cases h1 : n ≤ 3 * A.card
  · exact ⟨A, subset_rfl, subset_union_left, h1, hA⟩
  · let t : ℕ := (n + 2) / 3 - A.card
    have ht_le : t ≤ B.card := by omega
    obtain ⟨T, hTB, hTcard⟩ := exists_subset_card_eq ht_le
    refine ⟨A ∪ T, subset_union_left, union_subset_union_right hTB, ?_, ?_⟩
    · rw [card_union_of_disjoint (hdisj.mono_right hTB), hTcard]; omega
    · rw [card_union_of_disjoint (hdisj.mono_right hTB), hTcard]; omega

/-- Splitting each vertex of the degree-`≤ 120` expander multigraph into a 120-vertex path yields a
connected degree-`≤ 3` multigraph on `120 * n₀` vertices with `119 * n₀ ≤ n_E ≤ 239 * n₀` edges
and balanced cut `≥ n₀ / (120 * 18000)`. -/
theorem exists_deg3_expander_multigraph (n₀ : ℕ) (hn₀ : 2 ≤ n₀) :
    ∃ (nE : ℕ) (ends : Fin nE → Sym2 (Fin (120 * n₀))),
      119 * n₀ ≤ nE ∧ nE ≤ 239 * n₀ ∧
      (∀ v, #(Multigraph.incidence ends v) ≤ 3) ∧
      (Multigraph.toSimpleGraph ends).Connected ∧
      (n₀ : ℝ) / (120 * 18000) ≤ (Multigraph.minBalancedCut ends : ℝ) := by
  classical
  obtain ⟨m₀, hm₀, ends₀, _, hdeg₀, hconn₀, hcut₀, _, _, _, _⟩ :=
    Tseitin.exists_expander_tseitinFormula n₀ hn₀
  -- Non-diagonal original edges.
  let Eorig := {e : Fin m₀ // ¬ (ends₀ e).IsDiag}
  -- Inject each vertex's incident edges (`≤ 120`) into `Fin 120`.
  have hslot_ex (v : Fin n₀) :
      ∃ f : {e : Fin m₀ // e ∈ Multigraph.incidence ends₀ v} ↪ Fin 120, True := by
    have hcard : Fintype.card {e : Fin m₀ // e ∈ Multigraph.incidence ends₀ v} ≤
        Fintype.card (Fin 120) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hdeg₀ v
    exact ⟨Function.Embedding.nonempty_of_card_le hcard |>.some, trivial⟩
  let slot (v : Fin n₀) : {e : Fin m₀ // e ∈ Multigraph.incidence ends₀ v} ↪ Fin 120 :=
    (hslot_ex v).choose
  let V' := Fin n₀ × Fin 120
  let E' := Eorig ⊕ (Fin n₀ × Fin 119)
  let liftEnd (e : Eorig) : Fin n₀ → V' := fun u =>
    if hu : e.1 ∈ Multigraph.incidence ends₀ u then (u, slot u ⟨e.1, hu⟩) else (u, ⟨0, by decide⟩)
  let ends' : E' → Sym2 V'
    | .inl e => (ends₀ e.1).map (liftEnd e)
    | .inr (v, k) => s((v, k.castSucc), (v, k.succ))
  -- Endpoint characterization for `ends' (.inl e)`.
  have hends'_inl (e : Eorig) {a b : Fin n₀} (hab : ends₀ e.1 = s(a, b)) :
      a ≠ b ∧
      ∃ (ha : e.1 ∈ Multigraph.incidence ends₀ a) (hb : e.1 ∈ Multigraph.incidence ends₀ b),
        ends' (.inl e) = s((a, slot a ⟨e.1, ha⟩), (b, slot b ⟨e.1, hb⟩)) := by
    have hne : a ≠ b := by
      intro h; subst h; exact e.2 (hab ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have ha : e.1 ∈ Multigraph.incidence ends₀ a :=
      (Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inl rfl, hne⟩
    have hb : e.1 ∈ Multigraph.incidence ends₀ b :=
      (Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inr rfl, hne⟩
    refine ⟨hne, ha, hb, ?_⟩
    dsimp only [ends']
    rw [hab]
    change s(liftEnd e a, liftEnd e b) = _
    simp only [liftEnd, ha, hb, ↓reduceDIte]
    rfl
  -- 1. Degree bound `≤ 3` at every vertex `(v, j) : V'`.
  have hdeg' (u : V') : #(Multigraph.incidence ends' u) ≤ 3 := by
    rcases u with ⟨v, j⟩
    let S_inl := (Multigraph.incidence ends' (v, j)).filter fun e =>
      match e with | .inl _ => true | .inr _ => false
    let S_inr := (Multigraph.incidence ends' (v, j)).filter fun e =>
      match e with | .inl _ => false | .inr _ => true
    have hsplit : Multigraph.incidence ends' (v, j) = S_inl ∪ S_inr := by
      ext e; cases e <;> simp [S_inl, S_inr]
    have hdisj : Disjoint S_inl S_inr := by
      rw [Finset.disjoint_left]; intro e h1 h2; cases e <;> simp [S_inl, S_inr] at h1 h2
    have hcard_inl : S_inl.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
      cases e₁ with
      | inr _ => simp [S_inl] at he₁
      | inl e₁ =>
        cases e₂ with
        | inr _ => simp [S_inl] at he₂
        | inl e₂ =>
          have hmem₁ := (mem_filter.mp he₁).1
          have hmem₂ := (mem_filter.mp he₂).1
          obtain ⟨⟨a₁, b₁⟩, hab₁⟩ := Quot.exists_rep (ends₀ e₁.1)
          obtain ⟨⟨a₂, b₂⟩, hab₂⟩ := Quot.exists_rep (ends₀ e₂.1)
          obtain ⟨hne₁, ha₁, hb₁, h1⟩ := hends'_inl e₁ hab₁.symm
          obtain ⟨hne₂, ha₂, hb₂, h2⟩ := hends'_inl e₂ hab₂.symm
          have hm₁ := ((Multigraph.mem_incidence_of_ends_eq h1).mp hmem₁).1
          have hm₂ := ((Multigraph.mem_incidence_of_ends_eq h2).mp hmem₂).1
          have hve₁ : ∃ h : e₁.1 ∈ Multigraph.incidence ends₀ v, slot v ⟨e₁.1, h⟩ = j := by
            rcases hm₁ with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨ha₁, rfl⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hb₁, rfl⟩
          have hve₂ : ∃ h : e₂.1 ∈ Multigraph.incidence ends₀ v, slot v ⟨e₂.1, h⟩ = j := by
            rcases hm₂ with h | h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨ha₂, rfl⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hb₂, rfl⟩
          obtain ⟨hv₁, hs₁⟩ := hve₁
          obtain ⟨hv₂, hs₂⟩ := hve₂
          have heq := (slot v).injective (hs₁.trans hs₂.symm)
          have heq_val : e₁.1 = e₂.1 :=
            congrArg (fun x : {e : Fin m₀ // e ∈ Multigraph.incidence ends₀ v} => x.1) heq
          congr 1; exact Subtype.ext heq_val
    have hcard_inr : S_inr.card ≤ 2 := by
      let cand : Finset E' :=
        (if h : j.val < 119 then {.inr (v, ⟨j.val, h⟩)} else ∅) ∪
        (if h : 0 < j.val then {.inr (v, ⟨j.val - 1, by omega⟩)} else ∅)
      have hsub : S_inr ⊆ cand := by
        intro e he
        cases e with
        | inl _ => simp [S_inr] at he
        | inr p =>
          rcases p with ⟨w, k⟩
          have hmem := (mem_filter.mp he).1
          have hm := ((Multigraph.mem_incidence_of_ends_eq (rfl : ends' (.inr (w, k)) =
            _)).mp hmem).1
          rcases hm with h | h
          · obtain ⟨rfl, hj⟩ := Prod.mk.inj h
            have hjk : j.val = k.val := congrArg Fin.val hj
            have hlt : j.val < 119 := hjk ▸ k.isLt
            refine mem_union_left _ ?_
            simp only [hlt, ↓reduceDIte, mem_singleton]
            congr 2; exact Fin.ext hjk.symm
          · obtain ⟨rfl, hj⟩ := Prod.mk.inj h
            have hjk : j.val = k.val + 1 := congrArg Fin.val hj
            have hpos : 0 < j.val := by omega
            refine mem_union_right _ ?_
            simp only [hpos, ↓reduceDIte, mem_singleton]
            congr 2; exact Fin.ext (by simp; omega)
      have hc : cand.card ≤ 2 := by
        refine (card_union_le _ _).trans ?_
        have h1 : (if h : j.val < 119 then ({.inr (v, ⟨j.val, h⟩)} : Finset E') else ∅).card ≤
          1 := by
          split_ifs <;> simp
        have h2 : (if h : 0 < j.val then ({.inr (v, ⟨j.val -
          1, by omega⟩)} : Finset E') else ∅).card ≤ 1 := by
          split_ifs <;> simp
        omega
      exact (card_le_card hsub).trans hc
    rw [hsplit, card_union_of_disjoint hdisj]; omega
  -- 2. Connectedness of `toSimpleGraph ends'`.
  have hconn' : (Multigraph.toSimpleGraph ends').Connected := by
    rw [Multigraph.connected_toSimpleGraph_iff]
    refine ⟨⟨(⟨0, by omega⟩, ⟨0, by decide⟩)⟩, fun S hSne hSnu => ?_⟩
    -- Either some fiber `v` is mixed (giving a path edge in the cut), or `S` is a union of full
    -- fibers.
    by_cases hmix : ∃ v : Fin n₀, ∃ j₁ j₂ : Fin 120, (v, j₁) ∈ S ∧ (v, j₂) ∉ S
    · obtain ⟨v, j₁, j₂, h1, h2⟩ := hmix
      -- Along the path `0..119`, membership in `S` must switch at some adjacent pair `(k, k+1)`.
      have hex_step : ∃ k : Fin 119,
          ((v, k.castSucc) ∈ S ∧ (v, k.succ) ∉ S) ∨ ((v, k.castSucc) ∉ S ∧ (v, k.succ) ∈ S) := by
        by_contra hall
        push Not at hall
        have hsame : ∀ t : ℕ, (ht : t < 120) → ((v, ⟨t, ht⟩) ∈ S ↔ (v, ⟨0, by decide⟩) ∈ S) := by
          intro t
          induction t with
          | zero => intro _; exact Iff.rfl
          | succ t ih =>
            intro ht
            have hstep := hall ⟨t, by omega⟩
            have hprev := ih (by omega)
            have hiff : (v, ⟨t, by omega⟩) ∈ S ↔ (v, ⟨t + 1, ht⟩) ∈ S := by
              constructor
              · intro h; exact hstep.1 h
              · intro h; by_contra hn; exact hstep.2 hn h
            exact hiff.symm.trans hprev
        exact h2 ((hsame j₂.val j₂.isLt).mpr ((hsame j₁.val j₁.isLt).mp h1))
      obtain ⟨k, hk⟩ := hex_step
      refine ⟨.inr (v, k), (Multigraph.mem_edgeCut).mpr ?_⟩
      rcases hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨(v, k.castSucc), ha, (v, k.succ), mem_compl.mpr hb, rfl⟩
      · exact ⟨(v, k.succ), hb, (v, k.castSucc), mem_compl.mpr ha, Sym2.eq_swap⟩
    · push Not at hmix
      let S₀ : Finset (Fin n₀) := univ.filter fun v => (v, ⟨0, by decide⟩) ∈ S
      have hS₀_ne : S₀.Nonempty := by
        obtain ⟨⟨v, j⟩, hvj⟩ := hSne
        have hv0 : (v, ⟨0, by decide⟩) ∈ S := hmix v j ⟨0, by decide⟩ hvj
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv0⟩⟩
      have hS₀_nu : S₀ ≠ univ := by
        intro heq
        apply hSnu
        ext ⟨v, j⟩
        simp only [mem_univ, iff_true]
        have hv0 : (v, ⟨0, by decide⟩) ∈ S := by
          have : v ∈ S₀ := heq ▸ mem_univ v
          exact (mem_filter.mp this).2
        exact hmix v ⟨0, by decide⟩ j hv0
      have hcut0 := ((Multigraph.connected_toSimpleGraph_iff ends₀).mp hconn₀).2 S₀ hS₀_ne hS₀_nu
      obtain ⟨e, he⟩ := hcut0
      obtain ⟨a, haS, b, hbS, hab⟩ := Multigraph.mem_edgeCut.mp he
      have hne : a ≠ b := fun h => by subst h; exact (mem_compl.mp hbS) haS
      have hnd : ¬ (ends₀ e).IsDiag := fun hd => by
        rw [hab, Sym2.mk_isDiag_iff] at hd; exact hne hd
      obtain ⟨_, ha_inc, hb_inc, hend⟩ := hends'_inl ⟨e, hnd⟩ hab
      have ha0 : (a, ⟨0, by decide⟩) ∈ S := (mem_filter.mp haS).2
      have hb0 : (b, ⟨0, by decide⟩) ∉ S :=
        fun h => (mem_compl.mp hbS) (mem_filter.mpr ⟨mem_univ _, h⟩)
      have ha' : (a, slot a ⟨e, ha_inc⟩) ∈ S := hmix a ⟨0, by decide⟩ _ ha0
      have hb' : (b, slot b ⟨e, hb_inc⟩) ∉ S := fun h => hb0 (hmix b _ ⟨0, by decide⟩ h)
      exact ⟨.inl ⟨e, hnd⟩, Multigraph.mem_edgeCut.mpr
        ⟨(a, slot a ⟨e, ha_inc⟩), ha', (b, slot b ⟨e, hb_inc⟩), mem_compl.mpr hb', hend⟩⟩
  -- 3. Balanced cut bound: `minBalancedCut ends₀ ≤ 120 * minBalancedCut ends'`.
  have hcut' : Multigraph.minBalancedCut ends₀ ≤ 120 * Multigraph.minBalancedCut ends' := by
    have hV'2 : 2 ≤ Fintype.card V' := by simp [V']; omega
    obtain ⟨S', hS'1, hS'2, hS'cut⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut (ends :=
      ends') hV'2
    rw [← hS'cut]
    have hcardV' : Fintype.card V' = 120 * n₀ := by simp [V']; ring
    rw [hcardV'] at hS'1 hS'2
    let Full : Finset (Fin n₀) := univ.filter fun v => ∀ j : Fin 120, (v, j) ∈ S'
    let Empty : Finset (Fin n₀) := univ.filter fun v => ∀ j : Fin 120, (v, j) ∉ S'
    let Mixed : Finset (Fin n₀) := (Full ∪ Empty)ᶜ
    have hdisj_FM : Disjoint Full Mixed := disjoint_compl_right.mono_left subset_union_left
    -- `120 * |Full| ≤ |S'| ≤ 120 * (|Full| + |Mixed|)`.
    have hFull_le : 120 * Full.card ≤ S'.card := by
      have hsub : Full ×ˢ (univ : Finset (Fin 120)) ⊆ S' := by
        rintro ⟨v, j⟩ h; exact (mem_filter.mp (mem_product.mp h).1).2 j
      have hc := card_le_card hsub
      simpa [card_product, mul_comm] using hc
    have hS'_le : S'.card ≤ 120 * (Full.card + Mixed.card) := by
      have hsub : S' ⊆ (Full ∪ Mixed) ×ˢ (univ : Finset (Fin 120)) := by
        rintro ⟨v, j⟩ hvj
        refine mem_product.mpr ⟨?_, mem_univ _⟩
        by_cases hF : v ∈ Full
        · exact mem_union_left _ hF
        · refine mem_union_right _ (mem_compl.mpr ?_)
          intro hu
          rcases mem_union.mp hu with h | h
          · exact hF h
          · exact (mem_filter.mp h).2 j hvj
      have hc := card_le_card hsub
      rw [card_product, card_union_of_disjoint hdisj_FM, card_univ, Fintype.card_fin] at hc
      linarith
    have hFull_ub : 3 * Full.card ≤ 2 * n₀ := by omega
    have hFM_lb : n₀ ≤ 3 * (Full.card + Mixed.card) := by omega
    obtain ⟨S₀, hF_sub, hS₀_sub, hS₀_1, hS₀_2⟩ :=
      exists_balanced_between hn₀ hdisj_FM hFull_ub hFM_lb
    have hcut_S₀ : Multigraph.minBalancedCut ends₀ ≤ #(Multigraph.edgeCut ends₀ S₀) :=
      Multigraph.minBalancedCut_le_card_edgeCut ends₀ (by simpa using hS₀_1) (by simpa using hS₀_2)
    -- Split `edgeCut ends' S'` into `.inl` and `.inr` edges.
    let cutOrig : Finset Eorig := univ.filter fun e => .inl e ∈ Multigraph.edgeCut ends' S'
    let cutPath : Finset (Fin n₀ × Fin 119) :=
      univ.filter fun p => .inr p ∈ Multigraph.edgeCut ends' S'
    have hcut_sum : cutOrig.card + cutPath.card = #(Multigraph.edgeCut ends' S') := by
      have h1 : (cutOrig.map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          (cutPath.map ⟨Sum.inr, Sum.inr_injective⟩) = Multigraph.edgeCut ends' S' := by
        ext e; cases e <;> simp [cutOrig, cutPath]
      have hd : Disjoint (cutOrig.map ⟨Sum.inl, Sum.inl_injective⟩)
          (cutPath.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases mem_map.mp h1 with ⟨a, _, rfl⟩
        rcases mem_map.mp h2 with ⟨b, _, hb⟩; cases hb
      rw [← h1, card_union_of_disjoint hd, card_map, card_map]
    -- Every `v ∈ Mixed` has at least one edge `(v, k) ∈ cutPath`.
    have hMixed_le : Mixed.card ≤ cutPath.card := by
      have hex (v : Fin n₀) (hv : v ∈ Mixed) : ∃ k : Fin 119, (v, k) ∈ cutPath := by
        have hnotF : v ∉ Full := fun h => (mem_compl.mp hv) (mem_union_left _ h)
        have hnotE : v ∉ Empty := fun h => (mem_compl.mp hv) (mem_union_right _ h)
        have hex1 : ∃ j₁ : Fin 120, (v, j₁) ∈ S' := by
          by_contra h; push Not at h; exact hnotE (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hex2 : ∃ j₂ : Fin 120, (v, j₂) ∉ S' := by
          by_contra h; push Not at h; exact hnotF (mem_filter.mpr ⟨mem_univ _, h⟩)
        obtain ⟨j₁, hj₁⟩ := hex1
        obtain ⟨j₂, hj₂⟩ := hex2
        by_contra hall
        push Not at hall
        have hsame : ∀ t : ℕ, (ht : t < 120) → ((v, ⟨t, ht⟩) ∈ S' ↔ (v, ⟨0, by decide⟩) ∈ S') := by
          intro t
          induction t with
          | zero => intro _; exact Iff.rfl
          | succ t ih =>
            intro ht
            have hk_not := hall ⟨t, by omega⟩
            have hprev := ih (by omega)
            have hiff : (v, ⟨t, by omega⟩) ∈ S' ↔ (v, ⟨t + 1, ht⟩) ∈ S' := by
              constructor
              · intro h; by_contra hn
                exact hk_not (mem_filter.mpr ⟨mem_univ _, Multigraph.mem_edgeCut.mpr
                  ⟨(v, ⟨t, by omega⟩), h, (v, ⟨t + 1, ht⟩), mem_compl.mpr hn, rfl⟩⟩)
              · intro h; by_contra hn
                exact hk_not (mem_filter.mpr ⟨mem_univ _, Multigraph.mem_edgeCut.mpr
                  ⟨(v, ⟨t + 1, ht⟩), h, (v, ⟨t, by omega⟩), mem_compl.mpr hn, Sym2.eq_swap⟩⟩)
            exact hiff.symm.trans hprev
        exact hj₂ ((hsame j₂.val j₂.isLt).mpr ((hsame j₁.val j₁.isLt).mp hj₁))
      let pick : Fin n₀ → Fin n₀ × Fin 119 := fun v =>
        if hv : v ∈ Mixed then (v, (hex v hv).choose) else (v, ⟨0, by decide⟩)
      have hinj : Set.InjOn pick Mixed := fun u hu v hv huv => by
        have hu' : u ∈ Mixed := hu
        have hv' : v ∈ Mixed := hv
        simpa [pick, hu', hv'] using congrArg Prod.fst huv
      have hmaps : Mixed.image pick ⊆ cutPath := by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
        simpa [pick, hv] using (hex v hv).choose_spec
      rw [← card_image_of_injOn hinj]
      exact card_le_card hmaps
    -- Every `e ∈ edgeCut ends₀ S₀` either lies in `cutOrig` or hits some `v ∈ Mixed`.
    have hcut_S₀_le : #(Multigraph.edgeCut ends₀ S₀) ≤ cutOrig.card + 120 * Mixed.card := by
      have hsub : Multigraph.edgeCut ends₀ S₀ ⊆
          (cutOrig.image Subtype.val) ∪ (Mixed.biUnion fun v => Multigraph.incidence ends₀ v) := by
        intro e he
        obtain ⟨a, ha, b, hb, hab⟩ := Multigraph.mem_edgeCut.mp he
        have hne : a ≠ b := fun h => by subst h; exact (mem_compl.mp hb) ha
        by_cases haM : a ∈ Mixed
        · exact mem_union_right _ (mem_biUnion.mpr ⟨a, haM,
            (Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inl rfl, hne⟩⟩)
        by_cases hbM : b ∈ Mixed
        · exact mem_union_right _ (mem_biUnion.mpr ⟨b, hbM,
            (Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inr rfl, hne⟩⟩)
        have haF : a ∈ Full := (mem_union.mp (hS₀_sub ha)).resolve_right haM
        have hbE : b ∈ Empty := by
          have hb_notF : b ∉ Full := fun h => (mem_compl.mp hb) (hF_sub h)
          by_contra hb_notE
          exact hbM (mem_compl.mpr fun hu => (mem_union.mp hu).elim hb_notF hb_notE)
        have hnd : ¬ (ends₀ e).IsDiag := fun hd => by
          rw [hab, Sym2.mk_isDiag_iff] at hd; exact hne hd
        obtain ⟨_, ha_inc, hb_inc, hend⟩ := hends'_inl ⟨e, hnd⟩ hab
        refine mem_union_left _ (mem_image.mpr ⟨⟨e, hnd⟩, ?_, rfl⟩)
        refine mem_filter.mpr ⟨mem_univ _, Multigraph.mem_edgeCut.mpr ?_⟩
        exact ⟨(a, slot a ⟨e, ha_inc⟩), (mem_filter.mp haF).2 _,
          (b, slot b ⟨e, hb_inc⟩), mem_compl.mpr ((mem_filter.mp hbE).2 _), hend⟩
      have hbi : #(Mixed.biUnion fun v => Multigraph.incidence ends₀ v) ≤ 120 * Mixed.card := by
        calc #(Mixed.biUnion fun v => Multigraph.incidence ends₀ v)
            ≤ ∑ v ∈ Mixed, #(Multigraph.incidence ends₀ v) := card_biUnion_le
          _ ≤ ∑ _v ∈ Mixed, 120 := sum_le_sum fun v _ => hdeg₀ v
          _ = 120 * Mixed.card := by simp [mul_comm]
      calc #(Multigraph.edgeCut ends₀ S₀)
          ≤ #(cutOrig.image Subtype.val) +
              #(Mixed.biUnion fun v => Multigraph.incidence ends₀ v) :=
            (card_le_card hsub).trans (card_union_le _ _)
        _ ≤ cutOrig.card + 120 * Mixed.card := Nat.add_le_add card_image_le hbi
    calc Multigraph.minBalancedCut ends₀
        ≤ #(Multigraph.edgeCut ends₀ S₀) := hcut_S₀
      _ ≤ cutOrig.card + 120 * Mixed.card := hcut_S₀_le
      _ ≤ cutOrig.card + 120 * cutPath.card :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 120 hMixed_le) _
      _ ≤ 120 * (cutOrig.card + cutPath.card) := by omega
      _ = 120 * #(Multigraph.edgeCut ends' S') := by rw [hcut_sum]
  -- Reindex `V'` to `Fin (120 * n₀)` and `E'` to `Fin nE`.
  let nE : ℕ := Fintype.card E'
  let eV : V' ≃ Fin (120 * n₀) := Fintype.equivOfCardEq (by simp [V']; ring)
  let eE : Fin nE ≃ E' := (Fintype.equivFin E').symm
  let endsFinal : Fin nE → Sym2 (Fin (120 * n₀)) := fun e => (ends' (eE e)).map eV
  have hnE_lb : 119 * n₀ ≤ nE := by
    have hcard : nE = Fintype.card Eorig + n₀ * 119 := by
      simp [nE, E', Fintype.card_sum, Fintype.card_prod]
    omega
  have hnE_ub : nE ≤ 239 * n₀ := by
    have hcard : nE = Fintype.card Eorig + n₀ * 119 := by
      simp [nE, E', Fintype.card_sum, Fintype.card_prod]
    have hEorig : Fintype.card Eorig ≤ m₀ :=
      (Fintype.card_subtype_le (fun e : Fin m₀ => ¬ (ends₀ e).IsDiag)).trans_eq
        (Fintype.card_fin m₀)
    omega
  -- Transport `incidence`, `edgeCut`, `toSimpleGraph`, and `minBalancedCut` along `(eV, eE)`.
  have hinc_eq (v : Fin (120 * n₀)) :
      #(Multigraph.incidence endsFinal v) = #(Multigraph.incidence ends' (eV.symm v)) := by
    refine Finset.card_bij (fun e _ => eE e) (fun e he => ?_) (fun _ _ _ _ h => eE.injective h) ?_
    · rw [Multigraph.mem_incidence] at he ⊢
      rcases he with ⟨hv, hnd⟩
      obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends' (eE e))
      have hab' : ends' (eE e) = s(a, b) := hab.symm
      have hmap : endsFinal e = s(eV a, eV b) := by simp [endsFinal, hab']
      rw [hmap, Sym2.mem_iff] at hv
      rw [hmap, Sym2.mk_isDiag_iff] at hnd
      refine ⟨?_, ?_⟩
      · rw [hab', Sym2.mem_iff]
        rcases hv with rfl | rfl
        · left; exact eV.symm_apply_apply a
        · right; exact eV.symm_apply_apply b
      · rw [hab', Sym2.mk_isDiag_iff]
        exact fun h => hnd (congrArg eV h)
    · intro e' he'
      refine ⟨eE.symm e', ?_, eE.apply_symm_apply e'⟩
      rw [Multigraph.mem_incidence] at he' ⊢
      rcases he' with ⟨hv, hnd⟩
      obtain ⟨⟨a, b⟩, hab⟩ := Quot.exists_rep (ends' e')
      have hab' : ends' e' = s(a, b) := hab.symm
      have hmap : endsFinal (eE.symm e') = s(eV a, eV b) := by simp [endsFinal, hab']
      rw [hab', Sym2.mem_iff] at hv
      rw [hab', Sym2.mk_isDiag_iff] at hnd
      refine ⟨?_, ?_⟩
      · rw [hmap, Sym2.mem_iff]
        rcases hv with h | h
        · left; exact (eV.apply_symm_apply v).symm.trans (congrArg eV h)
        · right; exact (eV.apply_symm_apply v).symm.trans (congrArg eV h)
      · rw [hmap, Sym2.mk_isDiag_iff]
        exact fun h => hnd (eV.injective h)
  have hcut_eq (S : Finset (Fin (120 * n₀))) :
      #(Multigraph.edgeCut endsFinal S) =
        #(Multigraph.edgeCut ends' (S.map eV.symm.toEmbedding)) := by
    refine Finset.card_bij (fun e _ => eE e) (fun e he => ?_) (fun _ _ _ _ h => eE.injective h) ?_
    · obtain ⟨a, ha, b, hb, hab⟩ := Multigraph.mem_edgeCut.mp he
      obtain ⟨⟨u, w⟩, huw⟩ := Quot.exists_rep (ends' (eE e))
      have huw' : ends' (eE e) = s(u, w) := huw.symm
      have hmap : s(eV u, eV w) = s(a, b) := by simpa [endsFinal, huw'] using hab
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Multigraph.mem_edgeCut.mpr ⟨u, mem_map.mpr ⟨a, ha, by simp [← h1]⟩,
          w, mem_compl.mpr fun hm => ?_, huw'⟩
        obtain ⟨b', hb', hbb'⟩ := mem_map.mp hm
        have : b' = b := by simpa [← h2] using congrArg eV hbb'
        exact (mem_compl.mp hb) (this ▸ hb')
      · refine Multigraph.mem_edgeCut.mpr ⟨w, mem_map.mpr ⟨a, ha, by simp [← h2]⟩,
          u, mem_compl.mpr fun hm => ?_, huw'.trans Sym2.eq_swap⟩
        obtain ⟨b', hb', hbb'⟩ := mem_map.mp hm
        have : b' = b := by simpa [← h1] using congrArg eV hbb'
        exact (mem_compl.mp hb) (this ▸ hb')
    · intro e' he'
      refine ⟨eE.symm e', ?_, eE.apply_symm_apply e'⟩
      obtain ⟨u, hu, w, hw, huw⟩ := Multigraph.mem_edgeCut.mp he'
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      have hw_not : eV w ∉ S := fun h =>
        (mem_compl.mp hw) (mem_map.mpr ⟨eV w, h, by simp⟩)
      refine Multigraph.mem_edgeCut.mpr ⟨a, ha, eV w, mem_compl.mpr hw_not, ?_⟩
      simp [endsFinal, huw]
  have hconnFinal : (Multigraph.toSimpleGraph endsFinal).Connected := by
    rw [Multigraph.connected_toSimpleGraph_iff]
    refine ⟨⟨⟨0, by omega⟩⟩, fun S hSne hSnu => ?_⟩
    have hS'_ne : (S.map eV.symm.toEmbedding).Nonempty := hSne.map
    have hS'_nu : S.map eV.symm.toEmbedding ≠ univ := by
      intro heq
      apply hSnu
      ext v
      simp only [mem_univ, iff_true]
      have : eV.symm v ∈ S.map eV.symm.toEmbedding := heq ▸ mem_univ _
      obtain ⟨w, hw, hwe⟩ := mem_map.mp this
      exact eV.symm.injective hwe ▸ hw
    have hne := ((Multigraph.connected_toSimpleGraph_iff ends').mp hconn').2 _ hS'_ne hS'_nu
    exact Finset.card_pos.mp (by rw [hcut_eq]; exact hne.card_pos)
  have hmincut_eq : Multigraph.minBalancedCut ends' ≤ Multigraph.minBalancedCut endsFinal := by
    have hV2 : 2 ≤ Fintype.card (Fin (120 * n₀)) := by simp; omega
    rw [Multigraph.le_minBalancedCut_iff endsFinal hV2]
    intro S h1 h2
    rw [hcut_eq]
    refine Multigraph.minBalancedCut_le_card_edgeCut ends' ?_ ?_
    · simpa [V', mul_comm] using h1
    · simpa [V', mul_comm] using h2
  refine ⟨nE, endsFinal, hnE_lb, hnE_ub, fun v => by rw [hinc_eq]; exact hdeg' _,
    hconnFinal, ?_⟩
  have hcut_nat : (Multigraph.minBalancedCut ends₀ : ℝ) ≤
      120 * (Multigraph.minBalancedCut endsFinal : ℝ) := by
    exact_mod_cast hcut'.trans (Nat.mul_le_mul_left 120 hmincut_eq)
  linarith

/-! ### Vertex-level Tseitin search problem and reduction to `3XOR-SAT` -/

/-- Vertex-level Tseitin search problem: given an edge assignment `z : Fin nE → Bool`, find a
vertex `v : Fin nV` whose incident edge parity disagrees with `χ v`. -/
@[expose] def tseitinVertexSearch {nV nE : ℕ} (ends : Fin nE → Sym2 (Fin nV))
    (χ : Fin nV → Bool) : SearchProblem (Fin nE → Bool) (Fin nV) :=
  fun z v => parityOn (Multigraph.incidence ends v) z ≠ χ v

/-- `tseitinVertexSearch ends χ` is total whenever `parityOn univ χ = true`. -/
theorem isTotal_tseitinVertexSearch {nV nE : ℕ} (ends : Fin nE → Sym2 (Fin nV))
    {χ : Fin nV → Bool} (hχ : parityOn univ χ = true) :
    IsTotal (tseitinVertexSearch ends χ) := by
  intro z
  by_contra hall
  push Not at hall
  have hfalse := Tseitin.parityOn_univ_eq_false_of_forall fun v => not_not.mp (hall v)
  rw [hχ] at hfalse
  cases hfalse

/-- Every Explorer strategy of width `w` for `tseitinVertexSearch ends χ` (on a degree-`≤ 3`
multigraph) yields a width-`(w + 4)` conjunction-DAG solving `cnfSearch (tseitinFormula ends χ)`. -/
theorem conjWidth_cnfSearch_tseitin_le {nV nE : ℕ} {ends : Fin nE → Sym2 (Fin nV)}
    {χ : Fin nV → Bool} (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ 3)
    (hχ : parityOn univ χ = true) :
    conjWidth (cnfSearch (CNF.tseitinFormula ends χ)) ≤
      conjWidth (tseitinVertexSearch ends χ) + 4 := by
  classical
  have htot : IsTotal (tseitinVertexSearch ends χ) := isTotal_tseitinVertexSearch ends hχ
  obtain ⟨D⟩ := exists_conjDAG_of_conjWidth htot
  let w := conjWidth (tseitinVertexSearch ends χ)
  have hexp : ExplorerWins (tseitinVertexSearch ends χ) (w + 1) (PartialAssign.empty nE) :=
    explorerWins_of_conjDAG D
  have hconv : ∀ ρ : PartialAssign nE,
      ExplorerWins (tseitinVertexSearch ends χ) (w + 1) ρ →
      ExplorerWins (cnfSearch (CNF.tseitinFormula ends χ)) (w + 4) ρ := by
    intro ρ hE
    induction hE with
    | @leaf ρ hw v hv =>
      have hwJ : (ρ.fix ∪ Multigraph.incidence ends v).card ≤ w + 4 := by
        have h1 := card_union_le ρ.fix (Multigraph.incidence ends v)
        have h2 := hdeg v
        change ρ.fix.card ≤ w + 1 at hw
        omega
      refine ExplorerWins.query_set (Multigraph.incidence ends v) hwJ fun z hz => ?_
      let c := Clause.exclude (Multigraph.incidence ends v) z
      have hpar : parityOn (Multigraph.incidence ends v) z ≠ χ v := hv hz
      have hc_mem : c ∈ CNF.tseitinFormula ends χ := by
        rw [CNF.mem_tseitinFormula]
        refine ⟨v, ?_⟩
        -- Show `Clause.exclude B z ∈ CNF.parityOnEq B (χ v)` using `eval_parityOnEq_eq_true_iff`.
        have hfalse : (CNF.parityOnEq (Multigraph.incidence ends v) (χ v)).eval z = false := by
          cases hev : (CNF.parityOnEq (Multigraph.incidence ends v) (χ v)).eval z
          · rfl
          · exact absurd ((CNF.eval_parityOnEq_eq_true_iff _ _ z).mp hev) hpar
        have hex_c' : ∃ c' ∈ CNF.parityOnEq (Multigraph.incidence ends v) (χ v),
            c'.eval z = false := by
          by_contra hall'
          push Not at hall'
          have htrue : (CNF.parityOnEq (Multigraph.incidence ends v) (χ v)).eval z = true :=
            (CNF.eval_eq_true_iff z _).mpr fun c' hc' =>
              Bool.eq_true_of_not_eq_false (hall' c' hc')
          rw [htrue] at hfalse; cases hfalse
        obtain ⟨c', hc', hc'f⟩ := hex_c'
        obtain ⟨y, rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hc'
        have hy : ∀ i ∈ Multigraph.incidence ends v, z i = y i := by
          intro i hi
          by_contra hne
          have htrue := (Clause.eval_exclude_eq_true_iff (Multigraph.incidence ends v) y z).mpr
            ⟨i, hi, hne⟩
          rw [htrue] at hc'f; cases hc'f
        have hceq' : Clause.exclude (Multigraph.incidence ends v) y =
            Clause.exclude (Multigraph.incidence ends v) z := by
          simp only [Clause.exclude]
          refine List.map_congr_left fun i hi => ?_
          rw [hy i (Finset.mem_toList.mp hi)]
        change Clause.exclude (Multigraph.incidence ends v) z ∈ _
        rw [← hceq']; exact hc'
      refine ExplorerWins.leaf ?_ c ?_
      · rw [PartialAssign.width_extendBy]
        exact hwJ
      · intro z' hz'
        refine ⟨hc_mem, ?_⟩
        cases hev : c.eval z'
        · rfl
        · obtain ⟨i, hi, hne⟩ := (Clause.eval_exclude_eq_true_iff _ z z').mp hev
          have hzi : z' i = z i := hz' i (z i) (PartialAssign.extendBy_of_mem ρ hi)
          exact absurd hzi hne
    | query hw i hi hw' h0 h1 ih0 ih1 =>
      exact ExplorerWins.query (by omega) i hi (by omega) ih0 ih1
    | forget hw i hi h ih =>
      exact ExplorerWins.forget (by omega) i hi ih
  exact conjWidth_le_of_explorerWins (hconv _ hexp)

/-- In any connected multigraph on `≥ 3` vertices, distinct vertices have distinct
incidence sets. -/
private theorem incidence_injective_of_connected {nV nE : ℕ} (hnV : 3 ≤ nV)
    {ends : Fin nE → Sym2 (Fin nV)} (hconn : (Multigraph.toSimpleGraph ends).Connected) :
    Function.Injective (Multigraph.incidence ends) := by
  intro u v huv
  by_contra hne
  -- If `incidence u = incidence v`, then every edge leaving `u` goes to `v` and vice versa, so
  -- `edgeCut ends {u, v} = ∅`, contradicting connectedness since `nV ≥ 3`.
  let S : Finset (Fin nV) := {u, v}
  have hSne : S.Nonempty := ⟨u, mem_insert_self _ _⟩
  have hSnu : S ≠ univ := by
    intro heq
    have hc : S.card = nV := by simpa using congrArg Finset.card heq
    have hle : S.card ≤ 2 := card_le_two
    omega
  obtain ⟨e, he⟩ := ((Multigraph.connected_toSimpleGraph_iff ends).mp hconn).2 S hSne hSnu
  obtain ⟨a, ha, b, hb, hab⟩ := Multigraph.mem_edgeCut.mp he
  have hab_ne : a ≠ b := fun h => by subst h; exact (mem_compl.mp hb) ha
  have hb_not_u : b ≠ u := fun h => by subst h; exact (mem_compl.mp hb) (mem_insert_self _ _)
  have hb_not_v : b ≠ v := fun h => by
    subst h; exact (mem_compl.mp hb) (mem_insert_of_mem (mem_singleton_self _))
  rcases mem_insert.mp ha with hau | ha'
  · subst a
    have heu : e ∈ Multigraph.incidence ends u :=
      (Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inl rfl, hab_ne⟩
    have hev : e ∈ Multigraph.incidence ends v := huv ▸ heu
    rcases ((Multigraph.mem_incidence_of_ends_eq hab).mp hev).1 with h | h
    · exact hne h.symm
    · exact hb_not_v h.symm
  · have hav : a = v := mem_singleton.mp ha'
    subst a
    have hev : e ∈ Multigraph.incidence ends v :=
      (Multigraph.mem_incidence_of_ends_eq hab).mpr ⟨.inl rfl, hab_ne⟩
    have heu : e ∈ Multigraph.incidence ends u := huv.symm ▸ hev
    rcases ((Multigraph.mem_incidence_of_ends_eq hab).mp heu).1 with h | h
    · exact hne h
    · exact hb_not_u h.symm

/-- Evaluate an `Option` edge under a Boolean assignment (defaulting `none` to `false`). -/
private def optVal {α : Type*} (σ : α → Bool) : Option α → Bool
  | none => false
  | some e => σ e

/-- Encode a finite set `B` of cardinality `≤ 3` as a triple of `Option`s matching `parityOn B`. -/
private theorem parityOn_eq_triple_xor {α : Type*} (B : Finset α) (hB : B.card ≤ 3)
    (σ : α → Bool) :
    let L := B.toList
    xor (xor (optVal σ L[0]?) (optVal σ L[1]?)) (optVal σ L[2]?) = parityOn B σ := by
  classical
  dsimp only
  have hnd : B.toList.Nodup := Finset.nodup_toList B
  have hlen : B.toList.length ≤ 3 := by simpa using hB
  have hto : B.toList.toFinset = B := by ext x; simp
  generalize B.toList = L at hnd hlen hto ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
  · have hBe : B = ∅ := by rw [← hto]; rfl
    subst hBe; simp [optVal, parityOn_empty]
  · have hBa : B = {a} := by rw [← hto]; simp
    subst hBa; simp [optVal, parityOn_singleton]
  · have hab : a ≠ b := by simpa using hnd
    have hBab : B = insert a {b} := by rw [← hto]; ext x; simp
    subst hBab
    rw [parityOn_insert (by simp [hab]), parityOn_singleton]
    simp [optVal]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    have hab : a ≠ b := hnd.1.1
    have hac : a ≠ c := hnd.1.2
    have hbc : b ≠ c := hnd.2.1
    have hBabc : B = insert a (insert b {c}) := by rw [← hto]; ext x; simp
    subst hBabc
    rw [parityOn_insert (by simp [hab, hac]), parityOn_insert (by simp [hbc]), parityOn_singleton]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, optVal]
    cases σ a <;> cases σ b <;> cases σ c <;> rfl
  · simp at hlen; omega

/-- **Product reduction from lifted degree-3 Tseitin to monotone `3XOR-SAT`** (`paper.md:109-110`):
for any connected degree-`≤ 3` multigraph on `nV ≥ 3` vertices and `nE` edges with odd charge `χ`,
and any `N ≥ nE * m + 1` (`1 ≤ m`),
`rectDAG (composeInd m (tseitinVertexSearch ends χ)) ≤ rectDAG (mKWSearch (threeXorSat N))`. -/
theorem rectDAG_tseitin_le_threeXorSat {nV nE m N : ℕ} (hnV : 3 ≤ nV) (hm : 1 ≤ m)
    (hN : nE * m + 1 ≤ N) {ends : Fin nE → Sym2 (Fin nV)} {χ : Fin nV → Bool}
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ 3)
    (hconn : (Multigraph.toSimpleGraph ends).Connected)
    (hχ : parityOn univ χ = true) :
    rectDAG (composeInd m (tseitinVertexSearch ends χ)) ≤
      rectDAG (mKWSearch (threeXorSat N)) := by
  classical
  -- Map `Option (Fin nE × Fin m)` injectively into `Fin N`: `none ↦ 0`, `some (e, j) ↦ 1 + e*m +
  -- j`.
  let varOf : Option (Fin nE × Fin m) → Fin N
    | none => ⟨0, by omega⟩
    | some (e, j) => ⟨1 + e.val * m + j.val, by
        have h1 : e.val * m + j.val < nE * m := by
          have : (e.val + 1) * m ≤ nE * m := Nat.mul_le_mul_right m e.isLt
          nlinarith [j.isLt]
        omega⟩
  have hvarOf_inj : Function.Injective varOf := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some p =>
        have hval := congrArg Fin.val hab
        simp only [varOf] at hval; omega
    | some p =>
      cases b with
      | none =>
        have hval := congrArg Fin.val hab
        simp only [varOf] at hval; omega
      | some q =>
        have hval := congrArg Fin.val hab
        simp only [varOf] at hval
        have hmul : p.1.val * m + p.2.val = q.1.val * m + q.2.val := by omega
        have he1 : p.1.val = q.1.val := by
          have h1 := congrArg (· / m) hmul
          have hpos : 0 < m := by omega
          rw [mul_comm p.1.val m, mul_comm q.1.val m, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
            Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt] at h1
          simpa using h1
        have he2 : p.2.val = q.2.val := by rw [he1] at hmul; omega
        congr 1; exact Prod.ext (Fin.ext he1) (Fin.ext he2)
  -- Recover the edge `Option (Fin nE)` from a variable `i : Fin N`.
  let edgeOfVar (i : Fin N) : Option (Fin nE) :=
    if h : 1 ≤ i.val ∧ (i.val - 1) / m < nE then some ⟨(i.val - 1) / m, h.2⟩ else none
  have hedgeOfVar_none : edgeOfVar (varOf none) = none := by simp [edgeOfVar, varOf]
  have hedgeOfVar_some (e : Fin nE) (j : Fin m) : edgeOfVar (varOf (some (e, j))) = some e := by
    have hpos : 0 < m := by omega
    have hdiv : (1 + e.val * m + j.val - 1) / m = e.val := by
      have hsub : 1 + e.val * m + j.val - 1 = m * e.val + j.val := by
        rw [mul_comm]; omega
      rw [hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, add_zero]
    simp only [edgeOfVar, varOf, hdiv, e.isLt, and_true]
    split_ifs with h
    · rfl
    · omega
  -- Helper: lift `Option (Fin nE)` along Alice's pointer `x : Fin nE → Fin m`.
  let liftOpt (x : Fin nE → Fin m) : Option (Fin nE) → Fin N
    | none => varOf none
    | some e => varOf (some (e, x e))
  -- Constraint triple for vertex `v` under Alice's pointer `x`.
  let vConstraint (x : Fin nE → Fin m) (v : Fin nV) : Fin N × Fin N × Fin N × Bool :=
    let L := (Multigraph.incidence ends v).toList
    (liftOpt x L[0]?, liftOpt x L[1]?, liftOpt x L[2]?, χ v)
  let dummyConstraint : Fin N × Fin N × Fin N × Bool :=
    (varOf none, varOf none, varOf none, false)
  -- Alice's map `φX`: activates `dummyConstraint` and `vConstraint x v` for every vertex `v`.
  let φX_raw (x : Fin nE → Fin m) : Fin (2 * N ^ 3) → Bool := fun idx =>
    let q := threeXorEquiv N idx
    decide (q = dummyConstraint ∨ ∃ v : Fin nV, q = vConstraint x v)
  have hφX_true (x : Fin nE → Fin m) : threeXorSat N (φX_raw x) = true := by
    rw [threeXorSat_eq_true_iff]
    rintro ⟨w, hw⟩
    have hw0 : xorConstraintSat w dummyConstraint := by
      have h := hw ((threeXorEquiv N).symm dummyConstraint) (by simp [φX_raw])
      simpa using h
    have hw_zero : w (varOf none) = false := by
      simp only [xorConstraintSat, dummyConstraint] at hw0
      cases hb : w (varOf none) <;> simp_all
    let σ : Fin nE → Bool := fun e => w (varOf (some (e, x e)))
    have hpar_all : ∀ v : Fin nV, parityOn (Multigraph.incidence ends v) σ = χ v := by
      intro v
      have hv_sat : xorConstraintSat w (vConstraint x v) := by
        have h := hw ((threeXorEquiv N).symm (vConstraint x v)) (by
          simp only [φX_raw, Equiv.apply_symm_apply, decide_eq_true_eq]
          exact .inr ⟨v, rfl⟩)
        simpa using h
      have htri := parityOn_eq_triple_xor (Multigraph.incidence ends v) (hdeg v) σ
      dsimp only at htri
      have hval_eq : ∀ o : Option (Fin nE), w (liftOpt x o) = optVal σ o := by
        intro o; cases o <;> simp [liftOpt, hw_zero, σ, optVal]
      simp only [xorConstraintSat, vConstraint, hval_eq] at hv_sat
      exact htri.symm.trans hv_sat
    have hfalse := Tseitin.parityOn_univ_eq_false_of_forall hpar_all
    rw [hχ] at hfalse; cases hfalse
  let φX (x : Fin nE → Fin m) : {u : Fin (2 * N ^ 3) → Bool // threeXorSat N u = true} :=
    ⟨φX_raw x, hφX_true x⟩
  -- Bob's assignment `w_y : Fin N → Bool` and map `φY`: activates all constraints satisfied by
  -- `w_y`.
  let wBob (y : Fin nE → Fin m → Bool) (i : Fin N) : Bool :=
    if h : 1 ≤ i.val ∧ (i.val - 1) / m < nE then
      y ⟨(i.val - 1) / m, h.2⟩ ⟨(i.val - 1) % m, Nat.mod_lt _ (by omega)⟩
    else false
  have hwBob_none (y : Fin nE → Fin m → Bool) : wBob y (varOf none) = false := by
    simp [wBob, varOf]
  have hwBob_some (y : Fin nE → Fin m → Bool) (e : Fin nE) (j : Fin m) :
      wBob y (varOf (some (e, j))) = y e j := by
    have hpos : 0 < m := by omega
    have hsub : 1 + e.val * m + j.val - 1 = m * e.val + j.val := by
      rw [mul_comm]; omega
    have hdiv : (1 + e.val * m + j.val - 1) / m = e.val := by
      rw [hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (1 + e.val * m + j.val - 1) % m = j.val := by
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [wBob, varOf, hdiv, hmod, e.isLt, and_true]
    split_ifs with h
    · rfl
    · omega
  let φY_raw (y : Fin nE → Fin m → Bool) : Fin (2 * N ^ 3) → Bool := fun idx =>
    decide (xorConstraintSat (wBob y) (threeXorEquiv N idx))
  have hφY_false (y : Fin nE → Fin m → Bool) : threeXorSat N (φY_raw y) = false := by
    rw [threeXorSat_eq_false_iff]
    exact ⟨wBob y, fun idx hidx => by simpa [φY_raw] using hidx⟩
  let φY (y : Fin nE → Fin m → Bool) : {v : Fin (2 * N ^ 3) → Bool // threeXorSat N v = false} :=
    ⟨φY_raw y, hφY_false y⟩
  -- Output decoder `outMap : Fin (2 * N ^ 3) → Fin nV` independent of `(x, y)`!
  let edgesOfConstraint (q : Fin N × Fin N × Fin N × Bool) : Finset (Fin nE) :=
    ([edgeOfVar q.1, edgeOfVar q.2.1, edgeOfVar q.2.2.1].filterMap id).toFinset
  have hedges_vConstraint (x : Fin nE → Fin m) (v : Fin nV) :
      edgesOfConstraint (vConstraint x v) = Multigraph.incidence ends v := by
    have hlen : (Multigraph.incidence ends v).toList.length ≤ 3 := by simpa using hdeg v
    have hto : (Multigraph.incidence ends v).toList.toFinset = Multigraph.incidence ends v := by
      ext e; simp
    have hopt (o : Option (Fin nE)) : edgeOfVar (liftOpt x o) = o := by
      cases o with
      | none => exact hedgeOfVar_none
      | some e => exact hedgeOfVar_some e (x e)
    simp only [edgesOfConstraint, vConstraint, hopt]
    generalize (Multigraph.incidence ends v).toList = L at hlen hto ⊢
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
    · rw [← hto]; simp
    · rw [← hto]; simp
    · rw [← hto]; simp
    · rw [← hto]; simp
    · simp at hlen; omega
  let outMap (idx : Fin (2 * N ^ 3)) : Fin nV :=
    if h : ∃ v : Fin nV, Multigraph.incidence ends v = edgesOfConstraint (threeXorEquiv N idx) then
      h.choose
    else ⟨0, by omega⟩
  have houtMap_eq (x : Fin nE → Fin m) (v : Fin nV) :
      outMap ((threeXorEquiv N).symm (vConstraint x v)) = v := by
    have hex : ∃ u : Fin nV, Multigraph.incidence ends u =
        edgesOfConstraint (threeXorEquiv N ((threeXorEquiv N).symm (vConstraint x v))) :=
      ⟨v, by rw [Equiv.apply_symm_apply, hedges_vConstraint]⟩
    simp only [outMap, hex, ↓reduceDIte]
    have heq : Multigraph.incidence ends hex.choose = edgesOfConstraint (vConstraint x v) := by
      simpa using hex.choose_spec
    rw [hedges_vConstraint] at heq
    exact incidence_injective_of_connected hnV hconn heq
  -- Verify product reduction: any distinguishing coordinate `idx` decodes to a falsified vertex!
  have hred : ∀ x y idx, mKWSearch (threeXorSat N) (φX x, φY y) idx →
      composeInd m (tseitinVertexSearch ends χ) (x, y) (outMap idx) := by
    intro x y idx ⟨hX1, hY0⟩
    have hX1' : threeXorEquiv N idx = dummyConstraint ∨
        ∃ v : Fin nV, threeXorEquiv N idx = vConstraint x v := by
      simpa [φX, φX_raw] using hX1
    have hY0' : ¬ xorConstraintSat (wBob y) (threeXorEquiv N idx) := by
      simpa [φY, φY_raw] using hY0
    rcases hX1' with hdom | ⟨v, hv⟩
    · exfalso; apply hY0'; rw [hdom]; simp [xorConstraintSat, dummyConstraint, hwBob_none]
    · have hidx_eq : idx = (threeXorEquiv N).symm (vConstraint x v) := by
        rw [← hv, Equiv.symm_apply_apply]
      rw [hidx_eq, houtMap_eq]
      -- Now show `parityOn (incidence ends v) (ind x y) ≠ χ v`.
      have htri := parityOn_eq_triple_xor (Multigraph.incidence ends v) (hdeg v) (ind x y)
      dsimp only at htri
      have hval_eq : ∀ o : Option (Fin nE), wBob y (liftOpt x o) = optVal (ind x y) o := by
        intro o; cases o with
        | none => exact hwBob_none y
        | some e => simpa [liftOpt, ind_apply, optVal] using hwBob_some y e (x e)
      rw [hv] at hY0'
      simp only [xorConstraintSat, vConstraint, hval_eq] at hY0'
      intro heq
      exact hY0' (htri.trans heq)
  -- Pull back an optimal rectangle-DAG for `mKWSearch (threeXorSat N)` via `FDAG.comap`.
  have hne : Nonempty (FDAG (Rectangles
      {u : Fin (2 * N ^ 3) → Bool // threeXorSat N u = true}
      {v : Fin (2 * N ^ 3) → Bool // threeXorSat N v = false}) (mKWSearch (threeXorSat N))) := by
    have : Nonempty {u : Fin (2 * N ^ 3) → Bool // threeXorSat N u = true} :=
      ⟨φX (fun _ => ⟨0, hm⟩)⟩
    have : Nonempty {v : Fin (2 * N ^ 3) → Bool // threeXorSat N v = false} :=
      ⟨φY (fun _ _ => false)⟩
    exact exists_rectDAG_of_isTotal_nonempty (isTotal_mKWSearch (monotone_threeXorSat N))
  obtain ⟨D, hD⟩ := exists_rectDAG_eq hne
  rw [← hD]
  refine rectDAG_le_of_dag (D.comap (fun p => (φX p.1, φY p.2)) outMap ?_
    (fun p idx hi => hred p.1 p.2 idx hi))
  rintro R ⟨A, B, rfl⟩
  exact ⟨φX ⁻¹' A, φY ⁻¹' B, rfl⟩

/-! ### Corollary 3.2: Exponential monotone circuit lower bound for `3XOR-SAT` (`paper.md:110`) -/

/-- Auxiliary elementary bound: `2 * u + 1 < 2 ^ u` for all `u ≥ 3`. -/
private theorem two_mul_add_one_lt_two_pow {u : ℕ} (hu : 3 ≤ u) : 2 * u + 1 < 2 ^ u := by
  induction u with
  | zero => omega
  | succ k ih =>
    by_cases hk : 3 ≤ k
    · have h1 := ih hk
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    · have : k = 2 := by omega
      subst this; norm_num

/-- **Corollary 3.2** (`paper.md:110`): there exist `c > 0` and `N₀ : ℕ` such that for every
`N ≥ N₀`, every monotone circuit computing `threeXorSat N` (on `2 * N ^ 3` input bits) has size at
least `2 ^ (N ^ c)`. -/
theorem corollary_3_2 :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
      ∀ C : Circuit Monotone.signature (2 * N ^ 3) 1,
        C.Computes Monotone.interpretation (single (threeXorSat N)) →
        (2 : ℝ) ^ ((N : ℝ) ^ c) ≤ (C.size : ℝ) := by
  let ten640 : ℕ := (10 ^ 160) ^ 4
  let ten633 : ℕ := 10 ^ 153 * (10 ^ 160) ^ 3
  let ten630 : ℕ := 10 ^ 150 * (10 ^ 160) ^ 3
  refine ⟨1 / 62, (239 * ten640) ^ 61 + 1, by norm_num, fun N hN C hC => ?_⟩
  -- Pick the largest `n₀ : ℕ` such that `(239 * n₀) ^ 61 + 1 ≤ N`.
  let P (k : ℕ) : Prop := (239 * k) ^ 61 + 1 ≤ N
  have hP_lb : P ten640 := hN
  have hP_bdd : ∀ k, P k → k ≤ N := fun k hk => by
    have h1 : k ≤ 239 * k := Nat.le_mul_of_pos_left k (by decide)
    have h2 : 239 * k ≤ (239 * k) ^ 61 := Nat.le_self_pow (by decide) _
    omega
  have hex_max : ∃ n₀ : ℕ, P n₀ ∧ ¬ P (n₀ + 1) := by
    have hfin : (Finset.range (N + 1)).filter P |>.Nonempty :=
      ⟨ten640, mem_filter.mpr ⟨mem_range.mpr (by have := hP_bdd _ hP_lb; omega), hP_lb⟩⟩
    let n₀ := ((Finset.range (N + 1)).filter P).max' hfin
    have hn₀_mem := mem_filter.mp (max'_mem _ hfin)
    refine ⟨n₀, hn₀_mem.2, fun hnext => ?_⟩
    have hle : n₀ + 1 ≤ n₀ := le_max' _ (n₀ + 1)
      (mem_filter.mpr ⟨mem_range.mpr (by have := hP_bdd _ hnext; omega), hnext⟩)
    omega
  obtain ⟨n₀, hPn₀, hPnext⟩ := hex_max
  have hn₀_ge : ten640 ≤ n₀ := by
    by_contra hlt
    push Not at hlt
    have hle : n₀ + 1 ≤ ten640 := by omega
    have hmono : (239 * (n₀ + 1)) ^ 61 + 1 ≤ (239 * ten640) ^ 61 + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.mul_le_mul_left 239 hle) 61) 1
    exact hPnext (hmono.trans hN)
  have hn₀_10p10 : 10 ^ 10 ≤ n₀ :=
    ((Nat.pow_le_pow_right (by decide) (by decide : 10 ≤ 160)).trans
      (Nat.le_self_pow (by decide) (10 ^ 160))).trans hn₀_ge
  -- Upper bound `N ≤ (241 * n₀) ^ 61`.
  have hN_ub : N ≤ (241 * n₀) ^ 61 := by
    have hgt : N < (239 * (n₀ + 1)) ^ 61 + 1 := by simp only [P] at hPnext; omega
    have h240 : 239 * (n₀ + 1) ≤ 240 * n₀ := by omega
    have hpow : (239 * (n₀ + 1)) ^ 61 ≤ (240 * n₀) ^ 61 := Nat.pow_le_pow_left h240 61
    have hstrict : (240 * n₀) ^ 61 < (241 * n₀) ^ 61 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  -- Construct the connected degree-`≤ 3` expander multigraph on `120 * n₀` vertices.
  obtain ⟨nE, ends, hnE_lb, hnE_ub, hdeg, hconn, hcut⟩ :=
    exists_deg3_expander_multigraph n₀ (by omega)
  have hnE_1024 : 1024 ≤ nE := by omega
  let χ : Fin (120 * n₀) → Bool := fun v => decide (v = ⟨0, by omega⟩)
  have hχ : parityOn univ χ = true := by
    have h1 : (univ.filter fun v : Fin (120 * n₀) => χ v = true) = {⟨0, by omega⟩} := by
      ext v; simp [χ]
    rw [parityOn, h1]; simp
  -- Resolution width lower bound on `tseitinVertexSearch ends χ`.
  let w := conjWidth (tseitinVertexSearch ends χ)
  have hw_lb : (Multigraph.minBalancedCut ends : ℝ) ≤ (w : ℝ) + 4 := by
    have hw_cnf : conjWidth (cnfSearch (CNF.tseitinFormula ends χ)) ≤ w + 4 :=
      conjWidth_cnfSearch_tseitin_le hdeg hχ
    have hunsat : ¬ (CNF.tseitinFormula ends χ).Satisfiable :=
      CNF.not_satisfiable_tseitinFormula hχ
    obtain ⟨Dcnf⟩ := exists_conjDAG_of_conjWidth (isTotal_cnfSearch hunsat)
    have href : (CNF.tseitinFormula ends χ).RefutableInWidth
        (conjWidth (cnfSearch (CNF.tseitinFormula ends χ))) :=
      (refutableInWidth_iff_exists_conjDAG).mpr ⟨Dcnf⟩
    have hmbc := Tseitin.minBalancedCut_le_of_refutableInWidth hconn href
    exact_mod_cast hmbc.trans hw_cnf
  have hw_div : (n₀ : ℝ) / (2500000 : ℝ) ≤ (w : ℝ) := by
    have hn₀_r : (10 ^ 10 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_10p10
    linarith
  -- Apply Theorem 3.1 + `rectDAG_tseitin_le_threeXorSat` +
  -- `rectDAG_mKWSearch_le_of_monotoneCircuit`.
  let m : ℕ := nE ^ 60
  have hm1 : 1 ≤ m := Nat.one_le_pow 60 nE (by omega)
  have hN_ge_m : nE * m + 1 ≤ N := by
    have h1 : nE * m = nE ^ 61 := (pow_succ' nE 60).symm
    have h2 : nE ^ 61 ≤ (239 * n₀) ^ 61 := Nat.pow_le_pow_left hnE_ub 61
    omega
  have hth31 : (nE : ℝ) ^ ((w : ℝ) / 4) ≤
      (rectDAG (composeInd m (tseitinVertexSearch ends χ)) : ℝ) :=
    (theorem_3_1 hnE_1024 (isTotal_tseitinVertexSearch ends hχ)).1
  have hred : rectDAG (composeInd m (tseitinVertexSearch ends χ)) ≤
      rectDAG (mKWSearch (threeXorSat N)) :=
    rectDAG_tseitin_le_threeXorSat (by omega) hm1 hN_ge_m hdeg hconn hχ
  have hcirc : rectDAG (mKWSearch (threeXorSat N)) ≤ 2 * N ^ 3 + C.size :=
    rectDAG_mKWSearch_le_of_monotoneCircuit
      (by have hN0 : 0 < N := (by omega); exact Nat.mul_pos (by decide) (pow_pos hN0 3)) C hC
  have hcomb : (nE : ℝ) ^ ((w : ℝ) / 4) ≤ 2 * (N : ℝ) ^ 3 + (C.size : ℝ) := by
    have hnat : rectDAG (composeInd m (tseitinVertexSearch ends χ)) ≤ 2 * N ^ 3 + C.size :=
      hred.trans hcirc
    have hcast : (rectDAG (composeInd m (tseitinVertexSearch ends χ)) : ℝ) ≤
        2 * (N : ℝ) ^ 3 + (C.size : ℝ) := by exact_mod_cast hnat
    exact hth31.trans hcast
  -- Compare exponents using `M = n₀ / 10^7`: `nE^(w/4) ≥ 2^(2 M) ≥ 2^M + 2^M ≥ 2^(N^(1/62)) + 2
  -- N^3`.
  let M : ℕ := n₀ / 10 ^ 7
  have h10p7_pos : 0 < (10 : ℕ) ^ 7 := pow_pos (by decide) 7
  have hM_ge : ten633 ≤ M := by
    have h1 : 10 ^ 7 * ten633 ≤ n₀ := by
      have hmul : 10 ^ 7 * ten633 = ten640 := by
        dsimp only [ten633, ten640]
        rw [← mul_assoc, ← pow_add, show (7 : ℕ) + 153 = 160 by decide, ← pow_succ']
      exact hmul.le.trans hn₀_ge
    exact (Nat.le_div_iff_mul_le h10p7_pos).mpr (by rw [mul_comm]; exact h1)
  have hM_le_div : (M : ℝ) ≤ (n₀ : ℝ) / (10 ^ 7 : ℝ) := by
    have h1 : M * 10 ^ 7 ≤ n₀ := Nat.div_mul_le_self n₀ (10 ^ 7)
    have h2 : (M : ℝ) * (10 ^ 7 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast h1
    linarith
  have hM_ge_div : (n₀ : ℝ) / (10 ^ 7 : ℝ) - 1 ≤ (M : ℝ) := by
    have h1 : n₀ < (M + 1) * 10 ^ 7 := by
      have h := Nat.lt_div_mul_add (a := n₀) (b := 10 ^ 7) h10p7_pos
      change n₀ < M * 10 ^ 7 + 10 ^ 7 at h
      omega
    have h2 : (n₀ : ℝ) < ((M : ℝ) + 1) * (10 ^ 7 : ℝ) := by exact_mod_cast h1
    linarith
  -- Step A: `2 ^ (2 * M) ≤ nE ^ (w / 4)`.
  have hstepA : (2 : ℝ) ^ (2 * M) ≤ (nE : ℝ) ^ ((w : ℝ) / 4) := by
    have h2_10 : (2 : ℝ) ^ (10 : ℝ) ≤ (nE : ℝ) := by
      have : (2 : ℝ) ^ (10 : ℕ) = 1024 := by norm_num
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, this]
      exact_mod_cast hnE_1024
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) / 4 := by positivity
    have h1 : ((2 : ℝ) ^ (10 : ℝ)) ^ ((w : ℝ) / 4) ≤ (nE : ℝ) ^ ((w : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h2_10 hw_nn
    rw [← Real.rpow_mul (by norm_num)] at h1
    have hexp : (2 * M : ℝ) ≤ 10 * ((w : ℝ) / 4) := by
      have : (n₀ : ℝ) / (10 ^ 7 : ℝ) ≤ (w : ℝ) / 4 := by linarith
      linarith
    have h2 : (2 : ℝ) ^ (2 * M) ≤ (2 : ℝ) ^ (10 * ((w : ℝ) / 4)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * M), Nat.cast_mul, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact h2.trans h1
  -- Step B: `(N : ℝ) ^ (1 / 62 : ℝ) ≤ M` (so `2 ^ (N ^ (1/62)) ≤ 2 ^ M`).
  have hstepB : (2 : ℝ) ^ ((N : ℝ) ^ (1 / 62 : ℝ)) ≤ (2 : ℝ) ^ M := by
    rw [← Real.rpow_natCast (2 : ℝ) M]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hN_pow : (N : ℝ) ≤ (M : ℝ) ^ (62 : ℕ) := by
      have hM_pos_lb : (n₀ : ℝ) / (2 * 10 ^ 7 : ℝ) ≤ (M : ℝ) := by
        have : (10 ^ 10 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_10p10
        linarith
      have hconst : (241 : ℝ) ^ 61 * (2 * 10 ^ 7 : ℝ) ^ 62 ≤ (n₀ : ℝ) := by
        have hconst_nat : 241 ^ 61 * (2 * 10 ^ 7) ^ 62 ≤ ten640 := by
          have h1 : 241 * (2 * 10 ^ 7) ≤ 10 ^ 10 := by norm_num
          have h2 : 2 * 10 ^ 7 ≤ 10 ^ 10 := by norm_num
          calc 241 ^ 61 * (2 * 10 ^ 7) ^ 62
              = (241 * (2 * 10 ^ 7)) ^ 61 * (2 * 10 ^ 7) := by
                rw [mul_pow, pow_succ]; ring
            _ ≤ (10 ^ 10) ^ 61 * 10 ^ 10 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left h1 61) h2
            _ = (10 ^ 10) ^ 62 := (pow_succ _ 61).symm
            _ ≤ (10 ^ 10) ^ 64 := Nat.pow_le_pow_right (pow_pos (by decide) 10) (by decide)
            _ = ((10 ^ 10) ^ 16) ^ 4 := (pow_mul (10 ^ 10) 16 4).symm
            _ = ten640 := by dsimp only [ten640]; congr 1
        exact (by exact_mod_cast hconst_nat : (241 : ℝ) ^ 61 * (2 * 10 ^ 7 : ℝ) ^ 62 ≤
          (ten640 : ℝ)).trans (by exact_mod_cast hn₀_ge)
      have hN_r : (N : ℝ) ≤ (241 * (n₀ : ℝ)) ^ 61 := by exact_mod_cast hN_ub
      have h2_62 : ((n₀ : ℝ) / (2 * 10 ^ 7 : ℝ)) ^ 62 ≤ (M : ℝ) ^ 62 :=
        pow_le_pow_left₀ (by positivity) hM_pos_lb 62
      have h_alg : (241 * (n₀ : ℝ)) ^ 61 ≤ ((n₀ : ℝ) / (2 * 10 ^ 7 : ℝ)) ^ 62 := by
        rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
        have h62 : (n₀ : ℝ) ^ 62 = (n₀ : ℝ) * (n₀ : ℝ) ^ 61 := by rw [pow_succ']
        rw [h62]
        have hpos61 : (0 : ℝ) ≤ (n₀ : ℝ) ^ 61 := by positivity
        calc (241 : ℝ) ^ 61 * (n₀ : ℝ) ^ 61 * (2 * 10 ^ 7 : ℝ) ^ 62
            = ((241 : ℝ) ^ 61 * (2 * 10 ^ 7 : ℝ) ^ 62) * (n₀ : ℝ) ^ 61 := by ring
          _ ≤ (n₀ : ℝ) * (n₀ : ℝ) ^ 61 := mul_le_mul_of_nonneg_right hconst hpos61
      exact hN_r.trans (h_alg.trans h2_62)
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_pow (by norm_num : (0 : ℝ) ≤ 1 / 62)
    rw [← Real.rpow_natCast (M : ℝ) 62, ← Real.rpow_mul (Nat.cast_nonneg M)] at h1
    have h62 : ((62 : ℕ) : ℝ) * (1 / 62 : ℝ) = 1 := by norm_num
    rwa [h62, Real.rpow_one] at h1
  -- Step C: `2 * N ^ 3 ≤ 2 ^ M`.
  have hstepC : 2 * (N : ℝ) ^ 3 ≤ (2 : ℝ) ^ M := by
    suffices hnat : 2 * N ^ 3 ≤ 2 ^ M by exact_mod_cast hnat
    let t : ℕ := M / 184
    have ht_ge : ten630 ≤ t := by
      have h1 : 184 * ten630 ≤ M := by
        have h184 : 184 ≤ 10 ^ 3 := by decide
        have hmul : 10 ^ 3 * ten630 = ten633 := by
          dsimp only [ten630, ten633]; rw [← mul_assoc, ← pow_add]
        exact ((Nat.mul_le_mul_right _ h184).trans hmul.le).trans hM_ge
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact h1)
    have ht_ge_15 : 10 ^ 15 ≤ t := by
      have h15 : 10 ^ 15 ≤ 10 ^ 150 := Nat.pow_le_pow_right (by decide) (by decide)
      have hpos : 1 ≤ (10 ^ 160) ^ 3 := one_le_pow₀ (one_le_pow₀ (by decide))
      exact (h15.trans (Nat.le_mul_of_pos_right _ hpos)).trans ht_ge
    have h241_le_sq : 241 * n₀ ≤ t ^ 2 := by
      have hn₀_le_t : n₀ ≤ 2 * 184 * 10 ^ 7 * t := by
        have hM_le : M ≤ 184 * (t + 1) := by
          have := Nat.lt_div_mul_add (a := M) (b := 184) (by decide)
          omega
        have hn₀_le : n₀ ≤ 10 ^ 7 * (M + 1) := by
          have := Nat.lt_div_mul_add (a := n₀) (b := 10 ^ 7) h10p7_pos
          omega
        omega
      have hfac : 241 * (2 * 184 * 10 ^ 7) ≤ t := by
        have : 241 * (2 * 184 * 10 ^ 7) ≤ 10 ^ 15 := by norm_num
        omega
      calc 241 * n₀ ≤ 241 * (2 * 184 * 10 ^ 7 * t) := Nat.mul_le_mul_left 241 hn₀_le_t
        _ = (241 * (2 * 184 * 10 ^ 7)) * t := by ring
        _ ≤ t * t := Nat.mul_le_mul_right t hfac
        _ = t ^ 2 := (sq t).symm
    have hsq_le_pow : t ^ 2 ≤ 2 ^ t := by
      let u := t / 2
      have hu3 : 3 ≤ u := by omega
      have htu : t ≤ 2 * u + 1 := by omega
      have h1 : t < 2 ^ u := htu.trans_lt (two_mul_add_one_lt_two_pow hu3)
      calc t ^ 2 ≤ (2 ^ u) ^ 2 := Nat.pow_le_pow_left h1.le 2
        _ = 2 ^ (u * 2) := (pow_mul 2 u 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    have hbase : 241 * n₀ ≤ 2 ^ t := h241_le_sq.trans hsq_le_pow
    have hN3_le : 2 * N ^ 3 ≤ (241 * n₀) ^ 184 := by
      have h1 : N ^ 3 ≤ ((241 * n₀) ^ 61) ^ 3 := Nat.pow_le_pow_left hN_ub 3
      have h2 : ((241 * n₀) ^ 61) ^ 3 = (241 * n₀) ^ 183 := by rw [← pow_mul]
      have h3 : 2 ≤ 241 * n₀ := by omega
      calc 2 * N ^ 3 ≤ (241 * n₀) * (241 * n₀) ^ 183 := Nat.mul_le_mul h3 (h2 ▸ h1)
        _ = (241 * n₀) ^ 184 := (pow_succ' _ 183).symm
    calc 2 * N ^ 3 ≤ (241 * n₀) ^ 184 := hN3_le
      _ ≤ (2 ^ t) ^ 184 := Nat.pow_le_pow_left hbase 184
      _ = 2 ^ (t * 184) := (pow_mul 2 t 184).symm
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self M 184)
  -- Combine: `2 ^ (N ^ (1/62)) + 2 * N^3 ≤ 2 ^ M + 2 ^ M ≤ 2 ^ (2 * M) ≤ 2 * N^3 + C.size`.
  have h2M_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
    have : 1 ≤ M := by omega
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) this
  have h2M_sq : (2 : ℝ) ^ M + (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (2 * M) := by
    rw [mul_comm 2 M, pow_mul, sq]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]
  linarith

end Papers.toc_v016a013

