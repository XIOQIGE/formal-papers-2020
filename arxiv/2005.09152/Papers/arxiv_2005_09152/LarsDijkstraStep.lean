module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09152.LarsStepBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LARS Inductive Step and Dijkstra Correspondence (Section 5)

This module proves the threshold, attainment, upper bound, inductive step dichotomy, and
Dijkstra-prefix correspondence for the two-tree Lasso trajectory of Dong, Taghvaei, and Georgiou
(*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`, Sections 2.3 and 5) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.exists_inactive_twoTreesJoinVal_eq_twoTreesNextJoin`: attainment of
  `twoTreesNextJoin` by an inactive edge whenever the threshold is positive.
* `Papers.arxiv_2005_09152.weightedDist_le_MsNext`, `weightedDist_le_MtNext`,
  `sum_MsNext_sub_eq`, `sum_MtNext_sub_eq`: distance bounds and slack-sum identities at
  `twoTreesNextJoin`.
* `Papers.arxiv_2005_09152.MsNext_add_MtNext_le_weightedDist`: upper bound
  `MsNext + MtNext ≤ G.weightedDist w s t` via the unique shortest `s`-`t` path.
* `Papers.arxiv_2005_09152.twoTreeInv_step`: complete inductive LARS step from `TwoTreeInv`,
  branching into strict pre-connection expansion (`TwoTreeInv` on strictly larger trees) or tree
  connection (`PostConnInv` across a shortest-path bridge).
* `Papers.arxiv_2005_09152.finset_eq_dijkstraVisited_of_strictSep`: characterization of strictly
  distance-separated vertex sets as prefixes of `dijkstraVisited`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

section WalkAndFoldHelpers

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_mem_fold_max_eq {α : Type*} (S : Finset α) (b : ℝ)
    (f : α → ℝ) (hlt : b < S.fold max b f) : ∃ a ∈ S, f a = S.fold max b f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hlt
  | insert a S ha ih =>
    rw [Finset.fold_insert ha] at hlt ⊢
    rcases le_total (f a) (S.fold max b f) with h | h
    · rw [max_eq_right h] at hlt ⊢
      obtain ⟨x, hx, hfx⟩ := ih hlt
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩
    · rw [max_eq_left h]
      exact ⟨a, Finset.mem_insert_self a S, rfl⟩

private lemma walk_exists_first_exit {S : Finset V} {a b : V} (q : G.Walk a b) (ha : a ∈ S)
    (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, ∃ (hxy : G.Adj x y) (q₁ : G.Walk a x) (q₂ : G.Walk y b),
      q = q₁.append (Walk.cons hxy q₂) := by
  induction q with
  | nil => exact absurd ha hb
  | cons hac q' ih =>
    rename_i a' c b'
    by_cases hc : c ∈ S
    · obtain ⟨x, hx, y, hy, hxy, q₁, q₂, rfl⟩ := ih hc hb
      exact ⟨x, hx, y, hy, hxy, Walk.cons hac q₁, q₂, rfl⟩
    · exact ⟨a', ha, c, hc, hac, Walk.nil, q', rfl⟩

private lemma start_right_mem_support_takeUntil [DecidableEq V] {s u₁ z₁ t z₂ : V}
    {h : G.Adj u₁ z₁} (q₁ : G.Walk s u₁) (q₂ : G.Walk z₁ t)
    (hp : (q₁.append (Walk.cons h q₂)).IsPath) (hz₂ : z₂ ∈ q₂.support)
    (hmem : z₂ ∈ (q₁.append (Walk.cons h q₂)).support) :
    z₁ ∈ ((q₁.append (Walk.cons h q₂)).takeUntil z₂ hmem).support := by
  induction q₁ with
  | nil =>
    rename_i u₀
    change (Walk.cons h q₂).IsPath at hp
    change z₂ ∈ (Walk.cons h q₂).support at hmem
    change z₁ ∈ ((Walk.cons h q₂).takeUntil z₂ hmem).support
    have hcons := (Walk.cons_isPath_iff h q₂).mp hp
    have hne : u₀ ≠ z₂ := fun heq ↦ hcons.2 (heq ▸ hz₂)
    rw [Walk.takeUntil_cons hz₂ hne]
    exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
  | cons hadj q₁' ih =>
    rename_i a c u₁'
    change (Walk.cons hadj (q₁'.append (Walk.cons h q₂))).IsPath at hp
    change z₂ ∈ (Walk.cons hadj (q₁'.append (Walk.cons h q₂))).support at hmem
    change z₁ ∈ ((Walk.cons hadj (q₁'.append (Walk.cons h q₂))).takeUntil z₂ hmem).support
    have hcons := (Walk.cons_isPath_iff hadj (q₁'.append (Walk.cons h q₂))).mp hp
    have hz₂_tail : z₂ ∈ (q₁'.append (Walk.cons h q₂)).support := by
      have hsub := Walk.support_subset_support_append_right q₁' (Walk.cons h q₂)
      exact hsub (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz₂)
    have hne : a ≠ z₂ := fun heq ↦ hcons.2 (heq ▸ hz₂_tail)
    rw [Walk.takeUntil_cons hz₂_tail hne]
    exact List.mem_cons_of_mem a (ih hcons.1 hz₂_tail)

private lemma walk_support_head? {a b : V} (q : G.Walk a b) : q.support.head? = some a := by
  cases q <;> rfl

private lemma eq_of_concat_eq {s u₁ u₂ z : V} {p₁ : G.Walk s u₁} {p₂ : G.Walk s u₂}
    {h₁ : G.Adj u₁ z} {h₂ : G.Adj u₂ z} (heq : p₁.concat h₁ = p₂.concat h₂) : u₁ = u₂ := by
  have hrev := congrArg Walk.reverse heq
  rw [Walk.concat_eq_append, Walk.concat_eq_append,
    Walk.reverse_append, Walk.reverse_append] at hrev
  have hdrop := congrArg (fun w : G.Walk z s ↦ (w.support.drop 1).head?) hrev
  have hstep : ∀ {u : V} (p : G.Walk s u) (h : G.Adj u z),
      ((Walk.cons h Walk.nil).reverse.append p.reverse).support = z :: p.reverse.support := by
    intro u p h
    rfl
  rw [hstep p₁ h₁, hstep p₂ h₂, List.drop_one, List.drop_one,
    List.tail_cons, List.tail_cons] at hdrop
  rw [walk_support_head? p₁.reverse, walk_support_head? p₂.reverse] at hdrop
  exact Option.some.inj hdrop

private lemma TwoTreeInv.symm [DecidableEq V] {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    TwoTreeInv G w t s Tt Ts At As lamMax where
  hsSPT := hstate.htSPT
  htSPT := hstate.hsSPT
  hdisj := hstate.hdisj.symm
  hlam_pos := hstate.hlam_pos
  hpref_s a ha z hz := hstate.hpref_t a ha z (by simpa [Finset.union_comm] using hz)
  hpref_t b hb z hz := hstate.hpref_s b hb z (by simpa [Finset.union_comm] using hz)
  hbound_s := hstate.hbound_t
  hbound_t := hstate.hbound_s
  hfront_s u hu z hz hadj :=
    hstate.hfront_t u hu z (by simpa [Finset.union_comm] using hz) hadj
  hfront_t u hu z hz hadj :=
    hstate.hfront_s u hu z (by simpa [Finset.union_comm] using hz) hadj
  hbridge u hu v hv hadj := by
    have hb := hstate.hbridge v hv u hu hadj.symm
    rw [hw.symm v u] at hb
    linarith

private lemma twoTreesJoinVal_swap [DecidableEq V] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s t : V} {Ts Tt : Finset V} (hdisj : Disjoint Ts Tt)
    (e : G.edgeSet) :
    twoTreesJoinVal o w t s Tt Ts e = twoTreesJoinVal o w s t Ts Tt e := by
  by_cases hsame : (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
      (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)
  · have hsame' : (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨ (o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨
        (o.src e ∉ Tt ∪ Ts ∧ o.dst e ∉ Tt ∪ Ts) := by
      rcases hsame with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (by simpa [Finset.union_comm] using h))
    rw [twoTreesJoinVal_eq_zero_of_same_or_omega o w hdisj hsame,
      twoTreesJoinVal_eq_zero_of_same_or_omega o w hdisj.symm hsame']
  · have hmk : e.1 = s(o.src e, o.dst e) := (o.mk_eq e).symm
    have hmk_sw : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
    by_cases h1 : o.src e ∈ Ts ∧ o.dst e ∈ Tt
    · rw [twoTreesJoinVal_ts_tt o w hdisj hmk h1.1 h1.2,
        twoTreesJoinVal_ts_tt o w hdisj.symm hmk_sw h1.2 h1.1,
        bridgeDen_def, bridgeDen_def, hw.symm (o.dst e) (o.src e)]
      congr 1 <;> ring
    · by_cases h2 : o.dst e ∈ Ts ∧ o.src e ∈ Tt
      · rw [twoTreesJoinVal_ts_tt o w hdisj hmk_sw h2.1 h2.2,
          twoTreesJoinVal_ts_tt o w hdisj.symm hmk h2.2 h2.1,
          bridgeDen_def, bridgeDen_def, hw.symm (o.src e) (o.dst e)]
        congr 1 <;> ring
      · by_cases h3 : o.src e ∈ Ts ∧ o.dst e ∉ Ts ∪ Tt
        · have hz := not_or.mp (Finset.mem_union.not.mp h3.2)
          rw [twoTreesJoinVal_ts_omega o w hmk h3.1 hz.1 hz.2,
            twoTreesJoinVal_tt_omega o w hdisj.symm hmk h3.1 hz.2 hz.1]
        · by_cases h4 : o.dst e ∈ Ts ∧ o.src e ∉ Ts ∪ Tt
          · have hz := not_or.mp (Finset.mem_union.not.mp h4.2)
            rw [twoTreesJoinVal_ts_omega o w hmk_sw h4.1 hz.1 hz.2,
              twoTreesJoinVal_tt_omega o w hdisj.symm hmk_sw h4.1 hz.2 hz.1]
          · by_cases h5 : o.src e ∈ Tt ∧ o.dst e ∉ Ts ∪ Tt
            · have hz := not_or.mp (Finset.mem_union.not.mp h5.2)
              rw [twoTreesJoinVal_tt_omega o w hdisj hmk h5.1 hz.1 hz.2,
                twoTreesJoinVal_ts_omega o w hmk h5.1 hz.2 hz.1]
            · by_cases h6 : o.dst e ∈ Tt ∧ o.src e ∉ Ts ∪ Tt
              · have hz := not_or.mp (Finset.mem_union.not.mp h6.2)
                rw [twoTreesJoinVal_tt_omega o w hdisj hmk_sw h6.1 hz.1 hz.2,
                  twoTreesJoinVal_ts_omega o w hmk_sw h6.1 hz.2 hz.1]
              · exfalso; apply hsame
                by_cases hts : o.src e ∈ Ts
                · by_cases hhs : o.dst e ∈ Ts
                  · exact Or.inl ⟨hts, hhs⟩
                  · by_cases hht : o.dst e ∈ Tt
                    · exact absurd ⟨hts, hht⟩ h1
                    · exact absurd ⟨hts, by simp [Finset.mem_union, hhs, hht]⟩ h3
                · by_cases htt : o.src e ∈ Tt
                  · by_cases hhs : o.dst e ∈ Ts
                    · exact absurd ⟨hhs, htt⟩ h2
                    · by_cases hht : o.dst e ∈ Tt
                      · exact Or.inr (Or.inl ⟨htt, hht⟩)
                      · exact absurd ⟨htt, by simp [Finset.mem_union, hhs, hht]⟩ h5
                  · have htu : o.src e ∉ Ts ∪ Tt := by simp [Finset.mem_union, hts, htt]
                    by_cases hhs : o.dst e ∈ Ts
                    · exact absurd ⟨hhs, htu⟩ h4
                    · by_cases hht : o.dst e ∈ Tt
                      · exact absurd ⟨hht, htu⟩ h6
                      · exact Or.inr (Or.inr ⟨htu, by simp [Finset.mem_union, hhs, hht]⟩)

private lemma twoTreesNextJoin_swap [DecidableEq V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (s t : V) {Ts Tt : Finset V}
    (hdisj : Disjoint Ts Tt) (As At : Finset G.edgeSet) :
    twoTreesNextJoin o w t s Tt Ts (At ∪ As) = twoTreesNextJoin o w s t Ts Tt (As ∪ At) := by
  classical
  rw [twoTreesNextJoin_def, twoTreesNextJoin_def, Finset.union_comm At As]
  congr 1; ext e
  simp only [twoTreesJoinVal_swap o hw hdisj e]

end WalkAndFoldHelpers

section ThresholdAndAttainment

variable {V : Type*} {G : SimpleGraph V}

/-- Whenever `0 < twoTreesNextJoin`, some inactive edge `e ∉ As ∪ At` attains it. -/
theorem exists_inactive_twoTreesJoinVal_eq_twoTreesNextJoin [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    ∃ e : G.edgeSet, e ∉ As ∪ At ∧
      twoTreesJoinVal o w s t Ts Tt e = twoTreesNextJoin o w s t Ts Tt (As ∪ At) := by
  classical
  have hpos : 0 < twoTreesNextJoin o w s t Ts Tt (As ∪ At) := twoTreesNextJoin_pos hG o hstate
  rw [twoTreesNextJoin_def] at hpos ⊢
  obtain ⟨e, _, he_eq⟩ := exists_mem_fold_max_eq Finset.univ 0
    (fun e ↦ if e ∉ As ∪ At then twoTreesJoinVal o w s t Ts Tt e else 0) hpos
  by_cases he : e ∉ As ∪ At
  · refine ⟨e, he, ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he h] at he_eq
    exact he_eq
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he] at he_eq
    linarith

private lemma weightedDist_le_threshold {w : V → V → ℝ} {r : V} {S : Finset V}
    (hr : r ∈ S) {lam lamMax : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ lamMax)
    (hb : ∀ a ∈ S, lamMax * ((S.card : ℝ) * G.weightedDist w r a -
      ∑ v ∈ S, G.weightedDist w r v) ≤ 1)
    {a : V} (ha : a ∈ S) :
    G.weightedDist w r a ≤ (∑ v ∈ S, G.weightedDist w r v + lam⁻¹) / (S.card : ℝ) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨r, hr⟩)
  set diff := (S.card : ℝ) * G.weightedDist w r a - ∑ v ∈ S, G.weightedDist w r v
  have h1 : lam * diff ≤ 1 := by
    by_cases hd : 0 ≤ diff
    · exact le_trans (mul_le_mul_of_nonneg_right hlam_le hd) (hb a ha)
    · push Not at hd
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hd.le) zero_le_one
  have hdiff : diff ≤ lam⁻¹ := by
    calc diff = lam⁻¹ * (lam * diff) := by field_simp [hlam_pos.ne']
      _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)
      _ = lam⁻¹ := mul_one _
  have hmul : (S.card : ℝ) * G.weightedDist w r a ≤ ∑ v ∈ S, G.weightedDist w r v + lam⁻¹ := by
    dsimp only [diff] at hdiff; linarith
  exact (le_div_iff₀ hS_pos).mpr (by linarith)

private lemma sum_threshold_sub_eq {w : V → V → ℝ} {r : V} {S : Finset V} (hr : r ∈ S) (c : ℝ) :
    ∑ x ∈ S, ((∑ v ∈ S, G.weightedDist w r v + c) / (S.card : ℝ) - G.weightedDist w r x) =
      c := by
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨r, hr⟩).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [hS_ne]
  ring

/-- Every vertex in `Ts` has `s`-distance at most `MsNext`. -/
lemma weightedDist_le_MsNext [DecidableEq V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {a : V} (ha : a ∈ Ts) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    G.weightedDist w s a ≤ (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ) :=
  weightedDist_le_threshold hstate.hsSPT.root_mem (twoTreesNextJoin_pos hG o hstate)
    (twoTreesNextJoin_lt_lamMax o hstate).le hstate.hbound_s ha

/-- Every vertex in `Tt` has `t`-distance at most `MtNext`. -/
lemma weightedDist_le_MtNext [DecidableEq V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {b : V} (hb : b ∈ Tt) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    G.weightedDist w t b ≤ (∑ y ∈ Tt, G.weightedDist w t y + lamNext⁻¹) / (Tt.card : ℝ) :=
  weightedDist_le_threshold hstate.htSPT.root_mem (twoTreesNextJoin_pos hG o hstate)
    (twoTreesNextJoin_lt_lamMax o hstate).le hstate.hbound_t hb

/-- The sum of slacks `MsNext - d_s x` over `Ts` equals `lamNext⁻¹`. -/
lemma sum_MsNext_sub_eq [DecidableEq V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MsNext := (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ)
    ∑ x ∈ Ts, (MsNext - G.weightedDist w s x) = lamNext⁻¹ :=
  sum_threshold_sub_eq hstate.hsSPT.root_mem _

/-- The sum of slacks `MtNext - d_t y` over `Tt` equals `lamNext⁻¹`. -/
lemma sum_MtNext_sub_eq [DecidableEq V] [Fintype G.edgeSet] (o : EdgeOrientation G)
    {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MtNext := (∑ y ∈ Tt, G.weightedDist w t y + lamNext⁻¹) / (Tt.card : ℝ)
    ∑ y ∈ Tt, (MtNext - G.weightedDist w t y) = lamNext⁻¹ :=
  sum_threshold_sub_eq hstate.htSPT.root_mem _

private lemma frontier_notMem_active [DecidableEq V] {w : V → V → ℝ} {s t : V}
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {u z : V} (hz : z ∉ Ts ∪ Tt)
    {e : G.edgeSet} (he : e.1 = s(u, z)) : e ∉ As ∪ At := by
  intro hmem
  have hz_e : z ∈ e.1 := by rw [he]; exact Sym2.mem_mk_right u z
  rcases Finset.mem_union.mp hmem with hes | het
  · exact hz (Finset.mem_union_left Tt (hstate.hsSPT.endpoints_mem e hes z hz_e))
  · exact hz (Finset.mem_union_right Ts (hstate.htSPT.endpoints_mem e het z hz_e))

private lemma bridge_notMem_active [DecidableEq V] {w : V → V → ℝ} {s t : V}
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {u v : V} (hu : u ∈ Ts) (hv : v ∈ Tt)
    {e : G.edgeSet} (he : e.1 = s(u, v)) : e ∉ As ∪ At := by
  intro hmem
  rcases Finset.mem_union.mp hmem with hes | het
  · have hv_e : v ∈ e.1 := by rw [he]; exact Sym2.mem_mk_right u v
    exact Finset.disjoint_right.mp hstate.hdisj hv (hstate.hsSPT.endpoints_mem e hes v hv_e)
  · have hu_e : u ∈ e.1 := by rw [he]; exact Sym2.mem_mk_left u v
    exact Finset.disjoint_left.mp hstate.hdisj hu (hstate.htSPT.endpoints_mem e het u hu_e)

/-- Every edge leaving `Ts` into `(Ts ∪ Tt)ᶜ` has distance sum at least `MsNext`, with equality
iff its joining value equals `twoTreesNextJoin`. -/
lemma MsNext_le_add_and_eq_iff [DecidableEq V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {u z : V} (hu : u ∈ Ts) (hz : z ∉ Ts ∪ Tt) {e : G.edgeSet} (he : e.1 = s(u, z)) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MsNext := (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ)
    MsNext ≤ G.weightedDist w s u + w u z ∧
      (G.weightedDist w s u + w u z = MsNext ↔ twoTreesJoinVal o w s t Ts Tt e = lamNext) := by
  intro lamNext MsNext
  have hadj : G.Adj u z := by rw [← G.mem_edgeSet, ← he]; exact e.2
  have hlam_pos : 0 < lamNext := twoTreesNextJoin_pos hG o hstate
  have hden_pos : 0 < tsFrontDen G w s Ts u z := tsFrontDen_pos hstate hu hz hadj
  have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hstate.hsSPT.root_mem⟩)
  have hz_split := not_or.mp (Finset.mem_union.not.mp hz)
  have hval : twoTreesJoinVal o w s t Ts Tt e = 1 / tsFrontDen G w s Ts u z :=
    twoTreesJoinVal_ts_omega o w he hu hz_split.1 hz_split.2
  have hle_j : twoTreesJoinVal o w s t Ts Tt e ≤ lamNext :=
    le_twoTreesNextJoin o w s t Ts Tt (frontier_notMem_active hstate hz he)
  have hdiff_id : (G.weightedDist w s u + w u z) - MsNext =
      (tsFrontDen G w s Ts u z - lamNext⁻¹) / (Ts.card : ℝ) := by
    dsimp only [MsNext]
    rw [tsFrontDen_def]
    field_simp [hTs_pos.ne']
    ring
  have hinv_le : lamNext⁻¹ ≤ tsFrontDen G w s Ts u z := by
    rw [hval, one_div] at hle_j
    exact (inv_le_iff_one_le_mul₀ hlam_pos).mpr
      ((inv_le_iff_one_le_mul₀ hden_pos).mp hle_j |>.trans_eq (mul_comm _ _))
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ (G.weightedDist w s u + w u z) - MsNext := by
      rw [hdiff_id]; exact div_nonneg (sub_nonneg.mpr hinv_le) hTs_pos.le
    linarith
  · constructor
    · intro hEq
      have h0 : (tsFrontDen G w s Ts u z - lamNext⁻¹) / (Ts.card : ℝ) = 0 := by
        rw [← hdiff_id, hEq, sub_self]
      have hden_eq : tsFrontDen G w s Ts u z = lamNext⁻¹ := by
        have hnum := (div_eq_zero_iff.mp h0).resolve_right hTs_pos.ne'
        linarith
      rw [hval, hden_eq, one_div, inv_inv]
    · intro hEq
      rw [hval, one_div] at hEq
      have hden_eq : tsFrontDen G w s Ts u z = lamNext⁻¹ := by
        calc tsFrontDen G w s Ts u z = (tsFrontDen G w s Ts u z)⁻¹⁻¹ := (inv_inv _).symm
          _ = lamNext⁻¹ := congrArg Inv.inv hEq
      have h0 : (G.weightedDist w s u + w u z) - MsNext = 0 := by
        rw [hdiff_id, hden_eq, sub_self, zero_div]
      linarith

/-- Every edge leaving `Tt` into `(Ts ∪ Tt)ᶜ` has distance sum at least `MtNext`, with equality
iff its joining value equals `twoTreesNextJoin`. -/
lemma MtNext_le_add_and_eq_iff [DecidableEq V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {u z : V} (hu : u ∈ Tt)
    (hz : z ∉ Ts ∪ Tt) {e : G.edgeSet} (he : e.1 = s(u, z)) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MtNext := (∑ y ∈ Tt, G.weightedDist w t y + lamNext⁻¹) / (Tt.card : ℝ)
    MtNext ≤ G.weightedDist w t u + w u z ∧
      (G.weightedDist w t u + w u z = MtNext ↔ twoTreesJoinVal o w s t Ts Tt e = lamNext) := by
  have hz' : z ∉ Tt ∪ Ts := by simpa [Finset.union_comm] using hz
  have h := MsNext_le_add_and_eq_iff hG o (hstate.symm hw) hu hz' he
  simpa [twoTreesNextJoin_swap o hw s t hstate.hdisj As At,
    twoTreesJoinVal_swap o hw hstate.hdisj e] using h

/-- Every bridge edge `(u, v) ∈ Ts × Tt` satisfies `MsNext + MtNext ≤ d_s u + w u v + d_t v`,
with equality iff its joining value equals `twoTreesNextJoin`. -/
lemma MsNext_add_MtNext_le_bridge_and_eq_iff [DecidableEq V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} {s t : V} {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {u v : V} (hu : u ∈ Ts) (hv : v ∈ Tt) {e : G.edgeSet} (he : e.1 = s(u, v)) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MsNext := (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ)
    let MtNext := (∑ y ∈ Tt, G.weightedDist w t y + lamNext⁻¹) / (Tt.card : ℝ)
    MsNext + MtNext ≤ G.weightedDist w s u + w u v + G.weightedDist w t v ∧
      (G.weightedDist w s u + w u v + G.weightedDist w t v = MsNext + MtNext ↔
        twoTreesJoinVal o w s t Ts Tt e = lamNext) := by
  intro lamNext MsNext MtNext
  have hadj : G.Adj u v := by rw [← G.mem_edgeSet, ← he]; exact e.2
  have hlam_pos : 0 < lamNext := twoTreesNextJoin_pos hG o hstate
  have hden_pos : 0 < bridgeDen G w s t Ts Tt u v := bridgeDen_pos hstate hu hv hadj
  have hTs_pos : (0 : ℝ) < (Ts.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hstate.hsSPT.root_mem⟩)
  have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, hstate.htSPT.root_mem⟩)
  have hsum_pos : (0 : ℝ) < (Ts.card : ℝ) + (Tt.card : ℝ) := add_pos hTs_pos hTt_pos
  have hval : twoTreesJoinVal o w s t Ts Tt e =
      ((Ts.card : ℝ) + (Tt.card : ℝ)) / bridgeDen G w s t Ts Tt u v :=
    twoTreesJoinVal_ts_tt o w hstate.hdisj he hu hv
  have hle_j : twoTreesJoinVal o w s t Ts Tt e ≤ lamNext :=
    le_twoTreesNextJoin o w s t Ts Tt (bridge_notMem_active hstate hu hv he)
  have hdiff_id : (G.weightedDist w s u + w u v + G.weightedDist w t v) - (MsNext + MtNext) =
      (bridgeDen G w s t Ts Tt u v - ((Ts.card : ℝ) + (Tt.card : ℝ)) * lamNext⁻¹) /
        ((Ts.card : ℝ) * (Tt.card : ℝ)) := by
    dsimp only [MsNext, MtNext]
    rw [bridgeDen_def]
    field_simp [hTs_pos.ne', hTt_pos.ne']
    ring
  have hmul_le : ((Ts.card : ℝ) + (Tt.card : ℝ)) * lamNext⁻¹ ≤ bridgeDen G w s t Ts Tt u v := by
    rw [hval] at hle_j
    have h1 : (Ts.card : ℝ) + (Tt.card : ℝ) ≤ lamNext * bridgeDen G w s t Ts Tt u v :=
      (div_le_iff₀ hden_pos).mp hle_j
    calc ((Ts.card : ℝ) + (Tt.card : ℝ)) * lamNext⁻¹
        ≤ (lamNext * bridgeDen G w s t Ts Tt u v) * lamNext⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlam_pos.le)
      _ = bridgeDen G w s t Ts Tt u v := by field_simp [hlam_pos.ne']
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ (G.weightedDist w s u + w u v + G.weightedDist w t v) - (MsNext + MtNext) := by
      rw [hdiff_id]
      exact div_nonneg (sub_nonneg.mpr hmul_le) (mul_pos hTs_pos hTt_pos).le
    linarith
  · constructor
    · intro hEq
      have h0 : (bridgeDen G w s t Ts Tt u v -
          ((Ts.card : ℝ) + (Tt.card : ℝ)) * lamNext⁻¹) / ((Ts.card : ℝ) * (Tt.card : ℝ)) = 0 := by
        rw [← hdiff_id, hEq, sub_self]
      have hnum := (div_eq_zero_iff.mp h0).resolve_right (mul_pos hTs_pos hTt_pos).ne'
      have hden_eq : bridgeDen G w s t Ts Tt u v =
          ((Ts.card : ℝ) + (Tt.card : ℝ)) * lamNext⁻¹ := by linarith
      rw [hval, hden_eq]
      field_simp [hlam_pos.ne', hsum_pos.ne']
    · intro hEq
      rw [hval] at hEq
      have h1 : (Ts.card : ℝ) + (Tt.card : ℝ) = lamNext * bridgeDen G w s t Ts Tt u v :=
        (div_eq_iff hden_pos.ne').mp hEq
      have hden_eq : bridgeDen G w s t Ts Tt u v =
          ((Ts.card : ℝ) + (Tt.card : ℝ)) * lamNext⁻¹ := by
        calc bridgeDen G w s t Ts Tt u v
            = (lamNext * bridgeDen G w s t Ts Tt u v) * lamNext⁻¹ := by
              field_simp [hlam_pos.ne']
          _ = ((Ts.card : ℝ) + (Tt.card : ℝ)) * lamNext⁻¹ := by rw [← h1]
      have h0 : (G.weightedDist w s u + w u v + G.weightedDist w t v) - (MsNext + MtNext) = 0 := by
        rw [hdiff_id, hden_eq, sub_self, zero_div]
      linarith

/-- Every vertex `z' ∉ Ts ∪ Tt` has `s`-distance at least `MsNext`; if `d_s z' ≤ MsNext`, some
edge from `Ts` to `z'` achieves `MsNext`. -/
lemma MsNext_le_weightedDist_of_notMem [Finite V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {z' : V} (hz' : z' ∉ Ts ∪ Tt) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MsNext := (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ)
    MsNext ≤ G.weightedDist w s z' ∧
      (G.weightedDist w s z' ≤ MsNext →
        ∃ u ∈ Ts, G.Adj u z' ∧ G.weightedDist w s u + w u z' = MsNext) := by
  intro lamNext MsNext
  have hwn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  have hwpos : ∀ ⦃x y : V⦄, G.Adj x y → 0 < w x y := fun _ _ h ↦ hw.pos h
  obtain ⟨q, _, hqw⟩ := exists_shortestPath_finite hG hw s z'
  have hz'_s : z' ∉ Ts := fun h ↦ hz' (Finset.mem_union_left Tt h)
  obtain ⟨u, hu, y, hy_s, huy, q₁, q₂, hq_eq⟩ :=
    walk_exists_first_exit q hstate.hsSPT.root_mem hz'_s
  have hq_split : q₁.weight w + w u y + q₂.weight w = G.weightedDist w s z' := by
    rw [← hqw, hq_eq, Walk.weight_append, Walk.weight_cons]; ring
  have hq₁ : G.weightedDist w s u ≤ q₁.weight w := G.weightedDist_le_weight hwn q₁
  have hq₂ : 0 ≤ q₂.weight w := q₂.weight_nonneg hwn
  by_cases hy_t : y ∈ Tt
  · have hbridge := (MsNext_add_MtNext_le_bridge_and_eq_iff hG o hstate hu hy_t
      (rfl : (⟨s(u, y), G.mem_edgeSet.mpr huy⟩ : G.edgeSet).1 = s(u, y))).1
    have hMt := weightedDist_le_MtNext hG o hstate hy_t
    have hy_ne : y ≠ z' := fun heq ↦ hz' (Finset.mem_union_right Ts (heq ▸ hy_t))
    have hq₂_pos : 0 < q₂.weight w := Walk.weight_pos_of_ne hwpos hy_ne q₂
    have hstrict : MsNext < G.weightedDist w s z' := by dsimp only [MsNext]; linarith
    exact ⟨hstrict.le, fun hle ↦ absurd (lt_of_lt_of_le hstrict hle) (lt_irrefl _)⟩
  · have hy_not : y ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hy_s, hy_t⟩
    have hfront := (MsNext_le_add_and_eq_iff hG o hstate hu hy_not
      (rfl : (⟨s(u, y), G.mem_edgeSet.mpr huy⟩ : G.edgeSet).1 = s(u, y))).1
    have hle : MsNext ≤ G.weightedDist w s z' := by dsimp only [MsNext]; linarith
    refine ⟨hle, fun hdz_le ↦ ?_⟩
    have hq₂_zero : q₂.weight w = 0 := by dsimp only [MsNext] at hdz_le; linarith
    have hy_eq : y = z' := by
      by_contra hne
      linarith [Walk.weight_pos_of_ne hwpos hne q₂]
    subst hy_eq
    have heq : G.weightedDist w s u + w u y = MsNext := by dsimp only [MsNext] at hdz_le ⊢; linarith
    exact ⟨u, hu, huy, heq⟩

/-- Every vertex `z' ∉ Ts ∪ Tt` has `t`-distance at least `MtNext`; if `d_t z' ≤ MtNext`, some
edge from `Tt` to `z'` achieves `MtNext`. -/
lemma MtNext_le_weightedDist_of_notMem [Finite V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} {Ts Tt : Finset V} {As At : Finset G.edgeSet} {lamMax : ℝ}
    (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) {z' : V} (hz' : z' ∉ Ts ∪ Tt) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MtNext := (∑ y ∈ Tt, G.weightedDist w t y + lamNext⁻¹) / (Tt.card : ℝ)
    MtNext ≤ G.weightedDist w t z' ∧
      (G.weightedDist w t z' ≤ MtNext →
        ∃ u ∈ Tt, G.Adj u z' ∧ G.weightedDist w t u + w u z' = MtNext) := by
  have hz'' : z' ∉ Tt ∪ Ts := by simpa [Finset.union_comm] using hz'
  have h := MsNext_le_weightedDist_of_notMem hG o hw (hstate.symm hw) hz''
  simpa [twoTreesNextJoin_swap o hw s t hstate.hdisj As At] using h

/-- The sum of the next joining thresholds `MsNext + MtNext` never exceeds
`G.weightedDist w s t`. -/
theorem MsNext_add_MtNext_le_weightedDist [Finite V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MsNext := (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ)
    let MtNext := (∑ y ∈ Tt, G.weightedDist w t y + lamNext⁻¹) / (Tt.card : ℝ)
    MsNext + MtNext ≤ G.weightedDist w s t := by
  intro lamNext MsNext MtNext
  have hwn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  obtain ⟨p, hp, hpw⟩ := exists_shortestPath_finite hG hw s t
  have ht_not : t ∉ Ts := Finset.disjoint_right.mp hstate.hdisj hstate.htSPT.root_mem
  obtain ⟨u₁, hu₁, z₁, hz₁_s, hu₁z₁, q₁, q₂, hp_eq⟩ :=
    walk_exists_first_exit p hstate.hsSPT.root_mem ht_not
  have hp_split : q₁.weight w + w u₁ z₁ + q₂.weight w = G.weightedDist w s t := by
    rw [← hpw, hp_eq, Walk.weight_append, Walk.weight_cons]; ring
  have hq₁ : G.weightedDist w s u₁ ≤ q₁.weight w := G.weightedDist_le_weight hwn q₁
  by_cases hz₁_t : z₁ ∈ Tt
  · have hbridge := (MsNext_add_MtNext_le_bridge_and_eq_iff hG o hstate hu₁ hz₁_t
      (rfl : (⟨s(u₁, z₁), G.mem_edgeSet.mpr hu₁z₁⟩ : G.edgeSet).1 = s(u₁, z₁))).1
    have hq₂ : G.weightedDist w t z₁ ≤ q₂.weight w := by
      rw [G.weightedDist_symm hw.symm t z₁]
      exact G.weightedDist_le_weight hwn q₂
    dsimp only [MsNext, MtNext] at hbridge ⊢
    linarith
  · have hz₁_not : z₁ ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hz₁_s, hz₁_t⟩
    have hfront_s := (MsNext_le_add_and_eq_iff hG o hstate hu₁ hz₁_not
      (rfl : (⟨s(u₁, z₁), G.mem_edgeSet.mpr hu₁z₁⟩ : G.edgeSet).1 = s(u₁, z₁))).1
    obtain ⟨v₂, hv₂, z₂, hz₂_t, hv₂z₂, r₁, r₂, hq₂_rev⟩ :=
      walk_exists_first_exit q₂.reverse hstate.htSPT.root_mem hz₁_t
    have hz₂_q₂ : z₂ ∈ q₂.support := by
      have hmem : z₂ ∈ q₂.reverse.support := by
        rw [hq₂_rev, Walk.support_append, Walk.support_cons, List.tail_cons]
        exact List.mem_append_right _ (Walk.start_mem_support r₂)
      rwa [Walk.support_reverse, List.mem_reverse] at hmem
    have hz₂_p : z₂ ∈ p.support := by
      rw [hp_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
      exact List.mem_append_right _ hz₂_q₂
    have hz₂_not_s : z₂ ∉ Ts := by
      intro hz₂_s
      have htake := (unique_shortestPath_takeUntil_mem_tree hG hw huniq hstate.hsSPT hz₂_s hp
        hpw hz₂_p).1
      have hz₁_take : z₁ ∈ (p.takeUntil z₂ hz₂_p).support := by
        have hsub := start_right_mem_support_takeUntil q₁ q₂ (hp_eq ▸ hp) hz₂_q₂
          (hp_eq ▸ hz₂_p)
        simpa [hp_eq] using hsub
      exact hz₁_s (htake z₁ hz₁_take)
    have hz₂_not : z₂ ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hz₂_not_s, hz₂_t⟩
    have hfront_t := (MtNext_le_add_and_eq_iff hG o hw hstate hv₂ hz₂_not
      (rfl : (⟨s(v₂, z₂), G.mem_edgeSet.mpr hv₂z₂⟩ : G.edgeSet).1 = s(v₂, z₂))).1
    have hr₁ : G.weightedDist w t v₂ ≤ r₁.weight w := G.weightedDist_le_weight hwn r₁
    have hr₂ : 0 ≤ r₂.weight w := r₂.weight_nonneg hwn
    have hq₂_split : r₁.weight w + w v₂ z₂ + r₂.weight w = q₂.weight w := by
      have hr := congrArg (Walk.weight w) hq₂_rev
      rw [Walk.weight_reverse hw.symm, Walk.weight_append, Walk.weight_cons] at hr
      linarith
    dsimp only [MsNext, MtNext] at hfront_s hfront_t ⊢
    linarith

end ThresholdAndAttainment

section DijkstraCorrespondence

variable {V : Type*} {G : SimpleGraph V}

/-- Any vertex set `S` strictly closer to `r` than every vertex in `Sᶜ` equals the `S.card`-step
visited set `dijkstraVisited G w r S.card`. -/
theorem finset_eq_dijkstraVisited_of_strictSep [Fintype V] (hG : G.Connected) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (r : V) (S : Finset V)
    (hsep : ∀ a ∈ S, ∀ b ∉ S, G.weightedDist w r a < G.weightedDist w r b) :
    S = dijkstraVisited G w r S.card := by
  set D := dijkstraVisited G w r S.card
  have hcard : D.card = S.card := by
    rw [dijkstraVisited_card, min_eq_left (Finset.card_le_univ S)]
  by_cases hsub : S ⊆ D
  · exact Finset.eq_of_subset_of_card_le hsub hcard.le
  · rw [Finset.not_subset] at hsub
    obtain ⟨a, haS, haD⟩ := hsub
    have hnotD : ¬ (D ⊆ S) := fun hDS ↦
      haD (Finset.eq_of_subset_of_card_le hDS hcard.symm.le ▸ haS)
    rw [Finset.not_subset] at hnotD
    obtain ⟨b, hbD, hbS⟩ := hnotD
    have hlt := hsep a haS b hbS
    have hle := dijkstraVisited_prefix_order hG hw hbD haD
    linarith

end DijkstraCorrespondence

section TwoTreeStep

variable {V : Type*} {G : SimpleGraph V}

private def isFrontEdge [DecidableEq V] (o : EdgeOrientation G) (S T : Finset V)
    (e : G.edgeSet) : Prop :=
  (o.src e ∈ S ∧ o.dst e ∉ S ∪ T) ∨ (o.dst e ∈ S ∧ o.src e ∉ S ∪ T)

private def frontInner [DecidableEq V] (o : EdgeOrientation G) (S : Finset V)
    (e : G.edgeSet) : V :=
  if o.src e ∈ S then o.src e else o.dst e

private def frontOuter [DecidableEq V] (o : EdgeOrientation G) (S : Finset V)
    (e : G.edgeSet) : V :=
  if o.src e ∈ S then o.dst e else o.src e

private lemma frontEdge_endpoints [DecidableEq V] (o : EdgeOrientation G) {S T : Finset V}
    {e : G.edgeSet} (h : isFrontEdge o S T e) :
    frontInner o S e ∈ S ∧ frontOuter o S e ∉ S ∪ T ∧
      e.1 = s(frontInner o S e, frontOuter o S e) := by
  rcases h with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · have hfi : frontInner o S e = o.src e := by
      dsimp only [frontInner]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have hfo : frontOuter o S e = o.dst e := by
      dsimp only [frontOuter]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    rw [hfi, hfo]
    exact ⟨ht, hh, (o.mk_eq e).symm⟩
  · have ht_not : o.src e ∉ S := fun hmem ↦ ht (Finset.mem_union_left T hmem)
    have hfi : frontInner o S e = o.dst e := by
      dsimp only [frontInner]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_not]
    have hfo : frontOuter o S e = o.src e := by
      dsimp only [frontOuter]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_not]
    rw [hfi, hfo, Sym2.eq_swap]
    exact ⟨hh, ht, (o.mk_eq e).symm⟩

private lemma frontOuter_eq_of_mk [DecidableEq V] (o : EdgeOrientation G) {S T : Finset V}
    {e : G.edgeSet} {u z : V} (he : e.1 = s(u, z)) (hu : u ∈ S) (hz : z ∉ S ∪ T) :
    isFrontEdge o S T e ∧ frontInner o S e = u ∧ frontOuter o S e = z := by
  rcases (eq_endpoints_iff o e).mp he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hfe : isFrontEdge o S T e := Or.inl ⟨ht.symm ▸ hu, hh.symm ▸ hz⟩
    have hts : o.src e ∈ S := ht.symm ▸ hu
    refine ⟨hfe, ?_, ?_⟩
    · dsimp only [frontInner]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h, ht]
    · dsimp only [frontOuter]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h, hh]
  · have hfe : isFrontEdge o S T e := Or.inr ⟨hh.symm ▸ hu, ht.symm ▸ hz⟩
    have hts : o.src e ∉ S := fun h ↦ hz (Finset.mem_union_left T (ht ▸ h))
    refine ⟨hfe, ?_, ?_⟩
    · dsimp only [frontInner]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts, hh]
    · dsimp only [frontOuter]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hts, ht]

private noncomputable def frontJoinBatch [DecidableEq V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V)
    (As At : Finset G.edgeSet) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e : G.edgeSet ↦
    e ∉ As ∪ At ∧ isFrontEdge o Ts Tt e ∧
      twoTreesJoinVal o w s t Ts Tt e = twoTreesNextJoin o w s t Ts Tt (As ∪ At)

private lemma mem_frontJoinBatch_iff [DecidableEq V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V)
    (As At : Finset G.edgeSet) (e : G.edgeSet) :
    e ∈ frontJoinBatch o w s t Ts Tt As At ↔
      e ∉ As ∪ At ∧ isFrontEdge o Ts Tt e ∧
        twoTreesJoinVal o w s t Ts Tt e = twoTreesNextJoin o w s t Ts Tt (As ∪ At) := by
  classical
  unfold frontJoinBatch
  simp

private lemma extend_side_of_twoTreeInv [Finite V] [DecidableEq V] [Fintype G.edgeSet]
    (hG : G.Connected) (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {s t : V} (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V}
    {As At : Finset G.edgeSet} {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax)
    {B : Finset G.edgeSet} (hB : B ⊆ frontJoinBatch o w s t Ts Tt As At) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MsNext := (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ)
    let Vs := (frontJoinBatch o w s t Ts Tt As At).image (frontOuter o Ts)
    let Vb := B.image (frontOuter o Ts)
    let Ts' := Ts ∪ Vb
    let As' := As ∪ B
    IsShortestPathTree G w s Ts' As' ∧
    Disjoint Ts Vb ∧
    (∀ z ∈ Vb, z ∉ Ts ∪ Tt ∧ G.weightedDist w s z = MsNext) ∧
    (∀ x ∈ Ts', G.weightedDist w s x ≤ MsNext) ∧
    (∑ x ∈ Ts', (MsNext - G.weightedDist w s x) = lamNext⁻¹) ∧
    (∀ a ∈ Ts', lamNext * ((Ts'.card : ℝ) * G.weightedDist w s a -
      ∑ v ∈ Ts', G.weightedDist w s v) ≤ 1) ∧
    (∀ u ∈ Ts', ∀ z ∉ Ts ∪ Tt ∪ Vs, G.Adj u z → MsNext < G.weightedDist w s u + w u z) ∧
    (∀ z' ∉ Ts ∪ Tt ∪ Vs, MsNext < G.weightedDist w s z') := by
  intro lamNext MsNext Vs Vb Ts' As'
  have hwn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  have hlam_pos : 0 < lamNext := twoTreesNextJoin_pos hG o hstate
  have hB_props : ∀ e ∈ B, frontInner o Ts e ∈ Ts ∧ frontOuter o Ts e ∉ Ts ∪ Tt ∧
      e.1 = s(frontInner o Ts e, frontOuter o Ts e) ∧
      G.weightedDist w s (frontInner o Ts e) + w (frontInner o Ts e) (frontOuter o Ts e) =
        MsNext := by
    intro e he
    obtain ⟨_, hfe, hval⟩ := (mem_frontJoinBatch_iff o w s t Ts Tt As At e).mp (hB he)
    obtain ⟨hu, hz, hmk⟩ := frontEdge_endpoints o hfe
    have htight := (MsNext_le_add_and_eq_iff hG o hstate hu hz hmk).2.mpr hval
    exact ⟨hu, hz, hmk, htight⟩
  have hVb_prop : ∀ z ∈ Vb, z ∉ Ts ∪ Tt ∧ G.weightedDist w s z = MsNext := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨e, heB, rfl⟩ := hz
    obtain ⟨hu, hz_not, hmk, htight⟩ := hB_props e heB
    have hadj : G.Adj (frontInner o Ts e) (frontOuter o Ts e) := by
      rw [← G.mem_edgeSet, ← hmk]; exact e.2
    have htri : G.weightedDist w s (frontOuter o Ts e) ≤ MsNext := by
      calc G.weightedDist w s (frontOuter o Ts e)
          ≤ G.weightedDist w s (frontInner o Ts e) +
            G.weightedDist w (frontInner o Ts e) (frontOuter o Ts e) :=
              G.weightedDist_triangle hG hwn s _ _
        _ ≤ G.weightedDist w s (frontInner o Ts e) +
            w (frontInner o Ts e) (frontOuter o Ts e) :=
              add_le_add le_rfl (G.weightedDist_adj_le hwn hadj)
        _ = MsNext := htight
    have hge := (MsNext_le_weightedDist_of_notMem hG o hw hstate hz_not).1
    exact ⟨hz_not, le_antisymm htri hge⟩
  have hinj : Set.InjOn (frontOuter o Ts) (B : Set G.edgeSet) := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨hu₁, hz₁, hmk₁, htight₁⟩ := hB_props e₁ (Finset.mem_coe.mp he₁)
    obtain ⟨hu₂, _, hmk₂, htight₂⟩ := hB_props e₂ (Finset.mem_coe.mp he₂)
    set z := frontOuter o Ts e₁
    set u₁ := frontInner o Ts e₁
    set u₂ := frontInner o Ts e₂
    have heq' : frontOuter o Ts e₂ = z := heq.symm
    rw [heq'] at hmk₂ htight₂
    have hz_Vb : z ∈ Vb := Finset.mem_image_of_mem (frontOuter o Ts) (Finset.mem_coe.mp he₁)
    have hdz : G.weightedDist w s z = MsNext := (hVb_prop z hz_Vb).2
    have hadj₁ : G.Adj u₁ z := by rw [← G.mem_edgeSet, ← hmk₁]; exact e₁.2
    have hadj₂ : G.Adj u₂ z := by rw [← G.mem_edgeSet, ← hmk₂]; exact e₂.2
    obtain ⟨p₁, hp₁, hp₁w⟩ := exists_shortestPath_finite hG hw s u₁
    obtain ⟨p₂, hp₂, hp₂w⟩ := exists_shortestPath_finite hG hw s u₂
    have hz_not_p₁ : z ∉ p₁.support := by
      intro hmem
      have h1 : G.weightedDist w s z ≤ (p₁.takeUntil z hmem).weight w :=
        G.weightedDist_le_weight hwn _
      have h2 : 0 ≤ (p₁.dropUntil z hmem).weight w := Walk.weight_nonneg hwn _
      have hsum : (p₁.takeUntil z hmem).weight w + (p₁.dropUntil z hmem).weight w =
          p₁.weight w := by rw [← Walk.weight_append, Walk.take_spec]
      have hw1 : 0 < w u₁ z := hw.pos hadj₁
      linarith
    have hz_not_p₂ : z ∉ p₂.support := by
      intro hmem
      have h1 : G.weightedDist w s z ≤ (p₂.takeUntil z hmem).weight w :=
        G.weightedDist_le_weight hwn _
      have h2 : 0 ≤ (p₂.dropUntil z hmem).weight w := Walk.weight_nonneg hwn _
      have hsum : (p₂.takeUntil z hmem).weight w + (p₂.dropUntil z hmem).weight w =
          p₂.weight w := by rw [← Walk.weight_append, Walk.take_spec]
      have hw2 : 0 < w u₂ z := hw.pos hadj₂
      linarith
    have hq₁_path : (p₁.concat hadj₁).IsPath := hp₁.concat hz_not_p₁ hadj₁
    have hq₁_w : (p₁.concat hadj₁).weight w = G.weightedDist w s z := by
      rw [Walk.weight_concat, hp₁w, htight₁, hdz]
    have hq₂_path : (p₂.concat hadj₂).IsPath := hp₂.concat hz_not_p₂ hadj₂
    have hq₂_w : (p₂.concat hadj₂).weight w = G.weightedDist w s z := by
      rw [Walk.weight_concat, hp₂w, htight₂, hdz]
    obtain ⟨_, _, huniq_s⟩ := (hasUniqueShortestPaths_iff.mp huniq).1 z
    have hpeq : p₁.concat hadj₁ = p₂.concat hadj₂ :=
      (huniq_s _ ⟨hq₁_path, hq₁_w⟩).trans (huniq_s _ ⟨hq₂_path, hq₂_w⟩).symm
    have hu_eq : u₁ = u₂ := eq_of_concat_eq hpeq
    apply Subtype.ext
    rw [hmk₁, hmk₂, hu_eq]
  have hSPT' : IsShortestPathTree G w s Ts' As' := by
    refine isShortestPathTree_extend_batch hw hstate.hsSPT B (frontInner o Ts) (frontOuter o Ts)
      (fun e he ↦ (hB_props e he).1)
      (fun e he hmem ↦ (hB_props e he).2.1 (Finset.mem_union_left Tt hmem))
      (fun e he ↦ (hB_props e he).2.2.1) hinj ?_
    intro e he
    have hmem_Vb : frontOuter o Ts e ∈ Vb := Finset.mem_image_of_mem (frontOuter o Ts) he
    rw [(hB_props e he).2.2.2, (hVb_prop _ hmem_Vb).2]
  have hdisj_Vb : Disjoint Ts Vb := Finset.disjoint_left.mpr fun x hxTs hxVb ↦
    (hVb_prop x hxVb).1 (Finset.mem_union_left Tt hxTs)
  have hMs_ge : ∀ x ∈ Ts', G.weightedDist w s x ≤ MsNext := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxTs | hxVb
    · exact weightedDist_le_MsNext hG o hstate hxTs
    · exact (hVb_prop x hxVb).2.le
  have hsum_eq : ∑ x ∈ Ts', (MsNext - G.weightedDist w s x) = lamNext⁻¹ := by
    rw [Finset.sum_union hdisj_Vb, sum_MsNext_sub_eq o hstate]
    have hzero : ∑ x ∈ Vb, (MsNext - G.weightedDist w s x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [(hVb_prop x hx).2, sub_self]
    rw [hzero, add_zero]
  have hbound' : ∀ a ∈ Ts', lamNext * ((Ts'.card : ℝ) * G.weightedDist w s a -
      ∑ v ∈ Ts', G.weightedDist w s v) ≤ 1 := by
    intro a ha
    have ha_le : G.weightedDist w s a ≤ MsNext := hMs_ge a ha
    have hsum_id : (Ts'.card : ℝ) * MsNext - ∑ v ∈ Ts', G.weightedDist w s v = lamNext⁻¹ := by
      rw [← hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hdiff_le : (Ts'.card : ℝ) * G.weightedDist w s a - ∑ v ∈ Ts', G.weightedDist w s v ≤
        lamNext⁻¹ := by
      have hcard_nonneg : (0 : ℝ) ≤ (Ts'.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc lamNext * ((Ts'.card : ℝ) * G.weightedDist w s a - ∑ v ∈ Ts', G.weightedDist w s v)
        ≤ lamNext * lamNext⁻¹ := mul_le_mul_of_nonneg_left hdiff_le hlam_pos.le
      _ = 1 := mul_inv_cancel₀ hlam_pos.ne'
  have hout_strict : ∀ u ∈ Ts', ∀ z ∉ Ts ∪ Tt ∪ Vs, G.Adj u z →
      MsNext < G.weightedDist w s u + w u z := by
    intro u hu z hz hadj
    have hz_u : z ∉ Ts ∪ Tt := fun h ↦ hz (Finset.mem_union_left Vs h)
    have hz_Vs : z ∉ Vs := fun h ↦ hz (Finset.mem_union_right (Ts ∪ Tt) h)
    rcases Finset.mem_union.mp hu with huTs | huVb
    · let e : G.edgeSet := ⟨s(u, z), G.mem_edgeSet.mpr hadj⟩
      have he_mk : e.1 = s(u, z) := rfl
      have hpair := MsNext_le_add_and_eq_iff hG o hstate huTs hz_u he_mk
      refine lt_of_le_of_ne hpair.1 fun hEq ↦ hz_Vs ?_
      have hval := hpair.2.mp hEq.symm
      obtain ⟨hfe, _, hz_eq⟩ := frontOuter_eq_of_mk o he_mk huTs hz_u
      have he_batch : e ∈ frontJoinBatch o w s t Ts Tt As At :=
        (mem_frontJoinBatch_iff o w s t Ts Tt As At e).mpr
          ⟨frontier_notMem_active hstate hz_u he_mk, hfe, hval⟩
      exact hz_eq ▸ Finset.mem_image_of_mem (frontOuter o Ts) he_batch
    · have hu_dist : G.weightedDist w s u = MsNext := (hVb_prop u huVb).2
      have hw_pos : 0 < w u z := hw.pos hadj
      linarith
  have hstrict_sep : ∀ z' ∉ Ts ∪ Tt ∪ Vs, MsNext < G.weightedDist w s z' := by
    intro z' hz'
    have hz'_u : z' ∉ Ts ∪ Tt := fun h ↦ hz' (Finset.mem_union_left Vs h)
    have hz'_Vs : z' ∉ Vs := fun h ↦ hz' (Finset.mem_union_right (Ts ∪ Tt) h)
    have hpair := MsNext_le_weightedDist_of_notMem hG o hw hstate hz'_u
    refine lt_of_le_of_ne hpair.1 fun hEq ↦ hz'_Vs ?_
    obtain ⟨u, huTs, hadj, htight⟩ := hpair.2 hEq.symm.le
    let e : G.edgeSet := ⟨s(u, z'), G.mem_edgeSet.mpr hadj⟩
    have he_mk : e.1 = s(u, z') := rfl
    have hval := (MsNext_le_add_and_eq_iff hG o hstate huTs hz'_u he_mk).2.mp htight
    obtain ⟨hfe, _, hz_eq⟩ := frontOuter_eq_of_mk o he_mk huTs hz'_u
    have he_batch : e ∈ frontJoinBatch o w s t Ts Tt As At :=
      (mem_frontJoinBatch_iff o w s t Ts Tt As At e).mpr
        ⟨frontier_notMem_active hstate hz'_u he_mk, hfe, hval⟩
    exact hz_eq ▸ Finset.mem_image_of_mem (frontOuter o Ts) he_batch
  exact ⟨hSPT', hdisj_Vb, hVb_prop, hMs_ge, hsum_eq, hbound', hout_strict, hstrict_sep⟩

/-- Complete inductive LARS step from `TwoTreeInv`: either `MsNext + MtNext < d(s, t)` and both
trees expand strictly while preserving `TwoTreeInv` and Dijkstra prefix equality, or
`MsNext + MtNext = d(s, t)` and the expanded trees connect across an optimal bridge satisfying
`PostConnInv`. -/
theorem twoTreeInv_step [Fintype V] [DecidableEq V] [Fintype G.edgeSet] (hG : G.Connected)
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {s t : V}
    (huniq : HasUniqueShortestPaths G w s t) {Ts Tt : Finset V} {As At : Finset G.edgeSet}
    {lamMax : ℝ} (hstate : TwoTreeInv G w s t Ts Tt As At lamMax) :
    let lamNext := twoTreesNextJoin o w s t Ts Tt (As ∪ At)
    let MsNext := (∑ x ∈ Ts, G.weightedDist w s x + lamNext⁻¹) / (Ts.card : ℝ)
    let MtNext := (∑ y ∈ Tt, G.weightedDist w t y + lamNext⁻¹) / (Tt.card : ℝ)
    (MsNext + MtNext < G.weightedDist w s t ∧
      ∃ Ts' Tt' : Finset V, ∃ As' At' : Finset G.edgeSet,
        TwoTreeInv G w s t Ts' Tt' As' At' lamNext ∧
        Ts ⊆ Ts' ∧ Tt ⊆ Tt' ∧ As ⊆ As' ∧ At ⊆ At' ∧
        Ts.card + Tt.card < Ts'.card + Tt'.card ∧
        (∀ z ∈ Ts' \ Ts, G.weightedDist w s z = MsNext) ∧
        (∀ z ∈ Tt' \ Tt, G.weightedDist w t z = MtNext) ∧
        Ts' = dijkstraVisited G w s Ts'.card ∧
        Tt' = dijkstraVisited G w t Tt'.card) ∨
    (MsNext + MtNext = G.weightedDist w s t ∧
      ∃ Ts' Tt' : Finset V, ∃ As' At' : Finset G.edgeSet,
        ∃ (eStar : G.edgeSet) (uStar vStar : V),
          PostConnInv G w s t Ts' Tt' As' At' eStar uStar vStar lamNext MsNext MtNext ∧
          eStar ∉ As' ∪ At' ∧
          Ts ⊆ Ts' ∧ Tt ⊆ Tt' ∧ As ⊆ As' ∧ At ⊆ At' ∧
          (∀ z ∈ Ts' \ Ts, G.weightedDist w s z = MsNext) ∧
          (∀ z ∈ Tt' \ Tt, G.weightedDist w t z = MtNext)) := by
  classical
  intro lamNext MsNext MtNext
  have hwn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  have hlam_pos : 0 < lamNext := twoTreesNextJoin_pos hG o hstate
  have hle_dist := MsNext_add_MtNext_le_weightedDist hG o hw huniq hstate
  dsimp only at hle_dist
  set Bs := frontJoinBatch o w s t Ts Tt As At
  set Bt := frontJoinBatch o w t s Tt Ts At As
  set Vs := Bs.image (frontOuter o Ts)
  set Vt := Bt.image (frontOuter o Tt)
  have hs_ext := extend_side_of_twoTreeInv hG o hw huniq hstate (Finset.Subset.refl Bs)
  rcases hs_ext with
    ⟨hsSPT', hdisj_Vs, hVs_prop, hMs_ge', hsum_s', hbound_s', hout_s', hsep_s'⟩
  have hswap := twoTreesNextJoin_swap o hw s t hstate.hdisj As At
  rcases lt_or_eq_of_le hle_dist with hlt | heq
  · refine Or.inl ⟨hlt, Ts ∪ Vs, Tt ∪ Vt, As ∪ Bs, At ∪ Bt, ?_⟩
    have ht_ext := extend_side_of_twoTreeInv hG o hw huniq.symm (hstate.symm hw)
      (Finset.Subset.refl Bt)
    dsimp only at ht_ext
    simp only [hswap] at ht_ext
    rcases ht_ext with
      ⟨htSPT', hdisj_Vt, hVt_prop, hMt_ge', _, hbound_t', hout_t', hsep_t'⟩
    have hdisj' : Disjoint (Ts ∪ Vs) (Tt ∪ Vt) := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨hstate.hdisj, ?_⟩, Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · exact Finset.disjoint_left.mpr fun x hxTs hxVt ↦
          (hVt_prop x hxVt).1 (Finset.mem_union_right Tt hxTs)
      · exact Finset.disjoint_left.mpr fun x hxVs hxTt ↦
          (hVs_prop x hxVs).1 (Finset.mem_union_right Ts hxTt)
      · refine Finset.disjoint_left.mpr fun x hxVs hxVt ↦ ?_
        have htri : G.weightedDist w s t ≤ G.weightedDist w s x + G.weightedDist w t x := by
          rw [G.weightedDist_symm hw.symm t x]
          exact G.weightedDist_triangle hG hwn s x t
        have hds := (hVs_prop x hxVs).2
        have hdt := (hVt_prop x hxVt).2
        linarith
    have hfront_s' : ∀ u ∈ Ts ∪ Vs, ∀ z ∉ (Ts ∪ Vs) ∪ (Tt ∪ Vt), G.Adj u z →
        1 < lamNext * (((Ts ∪ Vs).card : ℝ) * (G.weightedDist w s u + w u z) -
          ∑ v ∈ Ts ∪ Vs, G.weightedDist w s v) := by
      intro u hu z hz hadj
      have hz_s : z ∉ Ts ∪ Tt ∪ Vs := by
        intro hmem; apply hz
        rcases Finset.mem_union.mp hmem with h1 | h1
        · rcases Finset.mem_union.mp h1 with h2 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
      have hlt_u := hout_s' u hu z hz_s hadj
      have hcard_pos : (0 : ℝ) < ((Ts ∪ Vs).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hsSPT'.root_mem⟩)
      have hsum_id : ((Ts ∪ Vs).card : ℝ) * MsNext - ∑ v ∈ Ts ∪ Vs, G.weightedDist w s v =
          lamNext⁻¹ := by
        rw [← hsum_s', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hgt : lamNext⁻¹ < ((Ts ∪ Vs).card : ℝ) * (G.weightedDist w s u + w u z) -
          ∑ v ∈ Ts ∪ Vs, G.weightedDist w s v := by
        have hmul : ((Ts ∪ Vs).card : ℝ) * MsNext <
            ((Ts ∪ Vs).card : ℝ) * (G.weightedDist w s u + w u z) :=
          mul_lt_mul_of_pos_left hlt_u hcard_pos
        linarith
      calc (1 : ℝ) = lamNext * lamNext⁻¹ := (mul_inv_cancel₀ hlam_pos.ne').symm
        _ < lamNext * (((Ts ∪ Vs).card : ℝ) * (G.weightedDist w s u + w u z) -
            ∑ v ∈ Ts ∪ Vs, G.weightedDist w s v) := mul_lt_mul_of_pos_left hgt hlam_pos
    have hfront_t' : ∀ u ∈ Tt ∪ Vt, ∀ z ∉ (Ts ∪ Vs) ∪ (Tt ∪ Vt), G.Adj u z →
        1 < lamNext * (((Tt ∪ Vt).card : ℝ) * (G.weightedDist w t u + w u z) -
          ∑ v ∈ Tt ∪ Vt, G.weightedDist w t v) := by
      intro u hu z hz hadj
      have hz_t : z ∉ Tt ∪ Ts ∪ Vt := by
        intro hmem; apply hz
        rcases Finset.mem_union.mp hmem with h1 | h1
        · rcases Finset.mem_union.mp h1 with h2 | h2
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h1)
      have hlt_u := hout_t' u hu z hz_t hadj
      have hcard_pos : (0 : ℝ) < ((Tt ∪ Vt).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, htSPT'.root_mem⟩)
      have hsum_id : ((Tt ∪ Vt).card : ℝ) * MtNext - ∑ v ∈ Tt ∪ Vt, G.weightedDist w t v =
          lamNext⁻¹ := by
        have hst_sum := (extend_side_of_twoTreeInv hG o hw huniq.symm (hstate.symm hw)
          (Finset.Subset.refl Bt)).2.2.2.2.1
        rw [hswap] at hst_sum
        rw [← hst_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hgt : lamNext⁻¹ < ((Tt ∪ Vt).card : ℝ) * (G.weightedDist w t u + w u z) -
          ∑ v ∈ Tt ∪ Vt, G.weightedDist w t v := by
        have hmul : ((Tt ∪ Vt).card : ℝ) * MtNext <
            ((Tt ∪ Vt).card : ℝ) * (G.weightedDist w t u + w u z) :=
          mul_lt_mul_of_pos_left hlt_u hcard_pos
        linarith
      calc (1 : ℝ) = lamNext * lamNext⁻¹ := (mul_inv_cancel₀ hlam_pos.ne').symm
        _ < lamNext * (((Tt ∪ Vt).card : ℝ) * (G.weightedDist w t u + w u z) -
            ∑ v ∈ Tt ∪ Vt, G.weightedDist w t v) := mul_lt_mul_of_pos_left hgt hlam_pos
    have hsep_all_s : ∀ a ∈ Ts ∪ Vs, ∀ z ∉ Ts ∪ Vs,
        G.weightedDist w s a < G.weightedDist w s z := by
      intro a ha z hz
      have ha_le : G.weightedDist w s a ≤ MsNext := hMs_ge' a ha
      have hz_lt : MsNext < G.weightedDist w s z := by
        by_cases hzt : z ∈ Tt ∪ Vt
        · have htri : G.weightedDist w s t ≤ G.weightedDist w s z + G.weightedDist w t z := by
            rw [G.weightedDist_symm hw.symm t z]
            exact G.weightedDist_triangle hG hwn s z t
          have hdz := hMt_ge' z hzt
          linarith
        · have hz_out : z ∉ Ts ∪ Tt ∪ Vs := by
            intro hmem; apply hz
            rcases Finset.mem_union.mp hmem with h1 | h1
            · rcases Finset.mem_union.mp h1 with h2 | h2
              · exact Finset.mem_union_left Vs h2
              · exact absurd (Finset.mem_union_left Vt h2) hzt
            · exact Finset.mem_union_right Ts h1
          exact hsep_s' z hz_out
      exact lt_of_le_of_lt ha_le hz_lt
    have hsep_all_t : ∀ b ∈ Tt ∪ Vt, ∀ z ∉ Tt ∪ Vt,
        G.weightedDist w t b < G.weightedDist w t z := by
      intro b hb z hz
      have hb_le : G.weightedDist w t b ≤ MtNext := hMt_ge' b hb
      have hz_lt : MtNext < G.weightedDist w t z := by
        by_cases hzs : z ∈ Ts ∪ Vs
        · have htri : G.weightedDist w s t ≤ G.weightedDist w s z + G.weightedDist w t z := by
            rw [G.weightedDist_symm hw.symm t z]
            exact G.weightedDist_triangle hG hwn s z t
          have hdz := hMs_ge' z hzs
          linarith
        · have hz_out : z ∉ Tt ∪ Ts ∪ Vt := by
            intro hmem; apply hz
            rcases Finset.mem_union.mp hmem with h1 | h1
            · rcases Finset.mem_union.mp h1 with h2 | h2
              · exact Finset.mem_union_left Vt h2
              · exact absurd (Finset.mem_union_left Vs h2) hzs
            · exact Finset.mem_union_right Tt h1
          exact hsep_t' z hz_out
      exact lt_of_le_of_lt hb_le hz_lt
    have hpref_s' : ∀ a ∈ Ts ∪ Vs, ∀ z ∉ (Ts ∪ Vs) ∪ (Tt ∪ Vt),
        G.weightedDist w s a ≤ G.weightedDist w s z := fun a ha z hz ↦
      (hsep_all_s a ha z (fun h ↦ hz (Finset.mem_union_left _ h))).le
    have hpref_t' : ∀ b ∈ Tt ∪ Vt, ∀ z ∉ (Ts ∪ Vs) ∪ (Tt ∪ Vt),
        G.weightedDist w t b ≤ G.weightedDist w t z := fun b hb z hz ↦
      (hsep_all_t b hb z (fun h ↦ hz (Finset.mem_union_right _ h))).le
    have hbridge' : ∀ u ∈ Ts ∪ Vs, ∀ v ∈ Tt ∪ Vt, G.Adj u v →
        ((Ts ∪ Vs).card : ℝ) + ((Tt ∪ Vt).card : ℝ) <
          lamNext * (bridgeDen G w s t (Ts ∪ Vs) (Tt ∪ Vt) u v) := by
      intro u _ v _ hadj
      have htri : G.weightedDist w s t ≤
          G.weightedDist w s u + w u v + G.weightedDist w t v := by
        have h1 := G.weightedDist_triangle hG hwn s u t
        have h2 := G.weightedDist_triangle hG hwn u v t
        have h3 := G.weightedDist_adj_le hwn hadj
        rw [G.weightedDist_symm hw.symm v t] at h2
        linarith
      have hdiff_id : bridgeDen G w s t (Ts ∪ Vs) (Tt ∪ Vt) u v =
          ((Ts ∪ Vs).card : ℝ) * ((Tt ∪ Vt).card : ℝ) *
            ((G.weightedDist w s u + w u v + G.weightedDist w t v) - (MsNext + MtNext)) +
          (((Ts ∪ Vs).card : ℝ) + ((Tt ∪ Vt).card : ℝ)) * lamNext⁻¹ := by
        have hsum_t_sub : ∑ y ∈ Tt ∪ Vt, (MtNext - G.weightedDist w t y) = lamNext⁻¹ := by
          have hst_sum := (extend_side_of_twoTreeInv hG o hw huniq.symm (hstate.symm hw)
            (Finset.Subset.refl Bt)).2.2.2.2.1
          rwa [hswap] at hst_sum
        have hs_eq : ∑ x ∈ Ts ∪ Vs, G.weightedDist w s x =
            ((Ts ∪ Vs).card : ℝ) * MsNext - lamNext⁻¹ := by
          rw [← hsum_s', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        have ht_eq : ∑ y ∈ Tt ∪ Vt, G.weightedDist w t y =
            ((Tt ∪ Vt).card : ℝ) * MtNext - lamNext⁻¹ := by
          rw [← hsum_t_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [bridgeDen_def, hs_eq, ht_eq]
        ring
      have hcs_pos : (0 : ℝ) < ((Ts ∪ Vs).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hsSPT'.root_mem⟩)
      have hct_pos : (0 : ℝ) < ((Tt ∪ Vt).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨t, htSPT'.root_mem⟩)
      have hgap : 0 < ((Ts ∪ Vs).card : ℝ) * ((Tt ∪ Vt).card : ℝ) *
          ((G.weightedDist w s u + w u v + G.weightedDist w t v) - (MsNext + MtNext)) :=
        mul_pos (mul_pos hcs_pos hct_pos) (by linarith)
      have hcancel : lamNext * ((((Ts ∪ Vs).card : ℝ) + ((Tt ∪ Vt).card : ℝ)) * lamNext⁻¹) =
          ((Ts ∪ Vs).card : ℝ) + ((Tt ∪ Vt).card : ℝ) := by field_simp [hlam_pos.ne']
      rw [hdiff_id, mul_add, hcancel]
      linarith [mul_pos hlam_pos hgap]
    have hinv' : TwoTreeInv G w s t (Ts ∪ Vs) (Tt ∪ Vt) (As ∪ Bs) (At ∪ Bt) lamNext :=
      ⟨hsSPT', htSPT', hdisj', hlam_pos, hpref_s', hpref_t', hbound_s', hbound_t',
        hfront_s', hfront_t', fun u hu v hv hadj ↦ by
          rw [← bridgeDen_def]; exact hbridge' u hu v hv hadj⟩
    have hcard_lt : Ts.card + Tt.card < (Ts ∪ Vs).card + (Tt ∪ Vt).card := by
      obtain ⟨e, he_not, he_val⟩ := exists_inactive_twoTreesJoinVal_eq_twoTreesNextJoin hG o hstate
      have hne0 : twoTreesJoinVal o w s t Ts Tt e ≠ 0 := by
        dsimp only [lamNext] at hlam_pos; linarith
      have hnot_same : ¬ ((o.src e ∈ Ts ∧ o.dst e ∈ Ts) ∨ (o.src e ∈ Tt ∧ o.dst e ∈ Tt) ∨
          (o.src e ∉ Ts ∪ Tt ∧ o.dst e ∉ Ts ∪ Tt)) := fun h ↦
        hne0 (twoTreesJoinVal_eq_zero_of_same_or_omega o w hstate.hdisj h)
      have hle_s : Ts.card ≤ (Ts ∪ Vs).card := Finset.card_le_card Finset.subset_union_left
      have hle_t : Tt.card ≤ (Tt ∪ Vt).card := Finset.card_le_card Finset.subset_union_left
      have hVs_or_Vt : Vs.Nonempty ∨ Vt.Nonempty := by
        have hnb : ¬ ((o.src e ∈ Ts ∧ o.dst e ∈ Tt) ∨ (o.dst e ∈ Ts ∧ o.src e ∈ Tt)) := by
          rintro (⟨ht_s, hh_t⟩ | ⟨hh_s, ht_t⟩)
          · have hbd := (MsNext_add_MtNext_le_bridge_and_eq_iff hG o hstate ht_s hh_t
              (o.mk_eq e).symm).2.mpr he_val
            have htri : G.weightedDist w s t ≤
                G.weightedDist w s (o.src e) + w (o.src e) (o.dst e) +
                  G.weightedDist w t (o.dst e) := by
              have h1 := G.weightedDist_triangle hG hwn s (o.src e) t
              have h2 := G.weightedDist_triangle hG hwn (o.src e) (o.dst e) t
              have h3 := G.weightedDist_adj_le hwn (o.adj_src_dst e)
              rw [G.weightedDist_symm hw.symm (o.dst e) t] at h2
              linarith
            linarith
          · have hmk : e.1 = s(o.dst e, o.src e) := by rw [Sym2.eq_swap, o.mk_eq]
            have hbd := (MsNext_add_MtNext_le_bridge_and_eq_iff hG o hstate hh_s ht_t hmk).2.mpr
              he_val
            have htri : G.weightedDist w s t ≤
                G.weightedDist w s (o.dst e) + w (o.dst e) (o.src e) +
                  G.weightedDist w t (o.src e) := by
              have h1 := G.weightedDist_triangle hG hwn s (o.dst e) t
              have h2 := G.weightedDist_triangle hG hwn (o.dst e) (o.src e) t
              have h3 := G.weightedDist_adj_le hwn (o.adj_src_dst e).symm
              rw [G.weightedDist_symm hw.symm (o.src e) t] at h2
              linarith
            linarith
        by_cases hts : o.src e ∈ Ts
        · have hhs : o.dst e ∉ Ts := fun h ↦ hnot_same (Or.inl ⟨hts, h⟩)
          have hht : o.dst e ∉ Tt := fun h ↦ hnb (Or.inl ⟨hts, h⟩)
          have he_Bs : e ∈ Bs := (mem_frontJoinBatch_iff o w s t Ts Tt As At e).mpr
            ⟨he_not, Or.inl ⟨hts, by simp [Finset.mem_union, hhs, hht]⟩, he_val⟩
          exact Or.inl ⟨_, Finset.mem_image_of_mem (frontOuter o Ts) he_Bs⟩
        · by_cases htt : o.src e ∈ Tt
          · have hhs : o.dst e ∉ Ts := fun h ↦ hnb (Or.inr ⟨h, htt⟩)
            have hht : o.dst e ∉ Tt := fun h ↦ hnot_same (Or.inr (Or.inl ⟨htt, h⟩))
            have he_Bt : e ∈ Bt := (mem_frontJoinBatch_iff o w t s Tt Ts At As e).mpr
              ⟨by rwa [Finset.union_comm],
                Or.inl ⟨htt, by simp [Finset.mem_union, hht, hhs]⟩,
                by rw [twoTreesJoinVal_swap o hw hstate.hdisj e, hswap]; exact he_val⟩
            exact Or.inr ⟨_, Finset.mem_image_of_mem (frontOuter o Tt) he_Bt⟩
          · have htu : o.src e ∉ Ts ∪ Tt := by simp [Finset.mem_union, hts, htt]
            by_cases hhs : o.dst e ∈ Ts
            · have he_Bs : e ∈ Bs := (mem_frontJoinBatch_iff o w s t Ts Tt As At e).mpr
                ⟨he_not, Or.inr ⟨hhs, htu⟩, he_val⟩
              exact Or.inl ⟨_, Finset.mem_image_of_mem (frontOuter o Ts) he_Bs⟩
            · have hht : o.dst e ∈ Tt := by
                by_contra hno
                exact hnot_same (Or.inr (Or.inr ⟨htu, by simp [Finset.mem_union, hhs, hno]⟩))
              have htu' : o.src e ∉ Tt ∪ Ts := by simp [Finset.mem_union, hts, htt]
              have he_Bt : e ∈ Bt := (mem_frontJoinBatch_iff o w t s Tt Ts At As e).mpr
                ⟨by rwa [Finset.union_comm], Or.inr ⟨hht, htu'⟩,
                  by rw [twoTreesJoinVal_swap o hw hstate.hdisj e, hswap]; exact he_val⟩
              exact Or.inr ⟨_, Finset.mem_image_of_mem (frontOuter o Tt) he_Bt⟩
      rcases hVs_or_Vt with ⟨z, hz⟩ | ⟨z, hz⟩
      · have hlt_s : Ts.card < (Ts ∪ Vs).card := by
          rw [Finset.card_union_of_disjoint hdisj_Vs]
          exact lt_add_of_pos_right _ (Finset.card_pos.mpr ⟨z, hz⟩)
        omega
      · have hlt_t : Tt.card < (Tt ∪ Vt).card := by
          rw [Finset.card_union_of_disjoint hdisj_Vt]
          exact lt_add_of_pos_right _ (Finset.card_pos.mpr ⟨z, hz⟩)
        omega
    refine ⟨hinv', Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left,
      Finset.subset_union_left, hcard_lt, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      exact (hVs_prop z ((Finset.mem_union.mp hz.1).resolve_left hz.2)).2
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      exact (hVt_prop z ((Finset.mem_union.mp hz.1).resolve_left hz.2)).2
    · exact finset_eq_dijkstraVisited_of_strictSep hG hw s (Ts ∪ Vs) hsep_all_s
    · exact finset_eq_dijkstraVisited_of_strictSep hG hw t (Tt ∪ Vt) hsep_all_t
  · set Bt' := Bt.filter fun e ↦ frontOuter o Tt e ∉ Vs
    set Vt' := Bt'.image (frontOuter o Tt)
    have hBt' : Bt' ⊆ Bt := Finset.filter_subset _ Bt
    have ht_ext := extend_side_of_twoTreeInv hG o hw huniq.symm (hstate.symm hw) hBt'
    dsimp only at ht_ext
    simp only [hswap] at ht_ext
    rcases ht_ext with
      ⟨htSPT', hdisj_Vt', hVt'_prop, hMt_ge', hsum_t', _, hout_t', _⟩
    have hdisj_VsVt' : Disjoint Vs Vt' := by
      refine Finset.disjoint_left.mpr fun x hxVs hxVt' ↦ ?_
      rw [Finset.mem_image] at hxVt'
      obtain ⟨e, heBt', rfl⟩ := hxVt'
      exact (Finset.mem_filter.mp heBt').2 hxVs
    have hdisj' : Disjoint (Ts ∪ Vs) (Tt ∪ Vt') := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨hstate.hdisj, ?_⟩, Finset.disjoint_union_right.mpr ⟨?_, hdisj_VsVt'⟩⟩
      · exact Finset.disjoint_left.mpr fun x hxTs hxVt' ↦
          (hVt'_prop x hxVt').1 (Finset.mem_union_right Tt hxTs)
      · exact Finset.disjoint_left.mpr fun x hxVs hxTt ↦
          (hVs_prop x hxVs).1 (Finset.mem_union_right Ts hxTt)
    have hout_s_post : ∀ x ∈ Ts ∪ Vs, ∀ z ∉ (Ts ∪ Vs) ∪ (Tt ∪ Vt'), G.Adj x z →
        MsNext < G.weightedDist w s x + w x z := by
      intro x hx z hz hadj
      refine hout_s' x hx z ?_ hadj
      intro hmem; apply hz
      rcases Finset.mem_union.mp hmem with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    have hout_t_post : ∀ y ∈ Tt ∪ Vt', ∀ z ∉ (Ts ∪ Vs) ∪ (Tt ∪ Vt'), G.Adj y z →
        MtNext < G.weightedDist w t y + w y z := by
      intro y hy z hz hadj
      refine hout_t' y hy z ?_ hadj
      intro hmem; apply hz
      rcases Finset.mem_union.mp hmem with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2)
      · rw [Finset.mem_image] at h1
        obtain ⟨e, heBt, rfl⟩ := h1
        by_cases hvs : frontOuter o Tt e ∈ Vs
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvs)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem (frontOuter o Tt) (Finset.mem_filter.mpr ⟨heBt, hvs⟩)))
    obtain ⟨p, hp, hpw⟩ := exists_shortestPath_finite hG hw s t
    have ht_not : t ∉ Ts := Finset.disjoint_right.mp hstate.hdisj hstate.htSPT.root_mem
    obtain ⟨u₁, hu₁, z₁, hz₁_s, hu₁z₁, q₁, q₂, hp_eq⟩ :=
      walk_exists_first_exit p hstate.hsSPT.root_mem ht_not
    have hp_split : q₁.weight w + w u₁ z₁ + q₂.weight w = G.weightedDist w s t := by
      rw [← hpw, hp_eq, Walk.weight_append, Walk.weight_cons]; ring
    have hq₁ : G.weightedDist w s u₁ ≤ q₁.weight w := G.weightedDist_le_weight hwn q₁
    have hbridge_ex : ∃ (eStar : G.edgeSet) (uStar vStar : V),
        uStar ∈ Ts ∪ Vs ∧ vStar ∈ Tt ∪ Vt' ∧ eStar.1 = s(uStar, vStar) ∧
        G.weightedDist w s uStar + w uStar vStar + G.weightedDist w t vStar =
          G.weightedDist w s t := by
      by_cases hz₁_t : z₁ ∈ Tt
      · have hbd := (MsNext_add_MtNext_le_bridge_and_eq_iff hG o hstate hu₁ hz₁_t
          (rfl : (⟨s(u₁, z₁), G.mem_edgeSet.mpr hu₁z₁⟩ : G.edgeSet).1 = s(u₁, z₁))).1
        have hq₂ : G.weightedDist w t z₁ ≤ q₂.weight w := by
          rw [G.weightedDist_symm hw.symm t z₁]
          exact G.weightedDist_le_weight hwn q₂
        have hopt : G.weightedDist w s u₁ + w u₁ z₁ + G.weightedDist w t z₁ =
            G.weightedDist w s t := by linarith
        exact ⟨⟨s(u₁, z₁), G.mem_edgeSet.mpr hu₁z₁⟩, u₁, z₁,
          Finset.mem_union_left Vs hu₁, Finset.mem_union_left Vt' hz₁_t, rfl, hopt⟩
      · have hz₁_not : z₁ ∉ Ts ∪ Tt := by rw [Finset.mem_union]; exact not_or.mpr ⟨hz₁_s, hz₁_t⟩
        have hfront_s := MsNext_le_add_and_eq_iff hG o hstate hu₁ hz₁_not
          (rfl : (⟨s(u₁, z₁), G.mem_edgeSet.mpr hu₁z₁⟩ : G.edgeSet).1 = s(u₁, z₁))
        obtain ⟨v₂, hv₂, z₂, hz₂_t, hv₂z₂, r₁, r₂, hq₂_rev⟩ :=
          walk_exists_first_exit q₂.reverse hstate.htSPT.root_mem hz₁_t
        have hz₂_q₂ : z₂ ∈ q₂.support := by
          have hmem : z₂ ∈ q₂.reverse.support := by
            rw [hq₂_rev, Walk.support_append, Walk.support_cons, List.tail_cons]
            exact List.mem_append_right _ (Walk.start_mem_support r₂)
          rwa [Walk.support_reverse, List.mem_reverse] at hmem
        have hz₂_p : z₂ ∈ p.support := by
          rw [hp_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
          exact List.mem_append_right _ hz₂_q₂
        have hz₂_not_s : z₂ ∉ Ts := by
          intro hz₂_s
          have htake := (unique_shortestPath_takeUntil_mem_tree hG hw huniq hstate.hsSPT hz₂_s hp
            hpw hz₂_p).1
          have hz₁_take : z₁ ∈ (p.takeUntil z₂ hz₂_p).support := by
            have hsub := start_right_mem_support_takeUntil q₁ q₂ (hp_eq ▸ hp) hz₂_q₂
              (hp_eq ▸ hz₂_p)
            simpa [hp_eq] using hsub
          exact hz₁_s (htake z₁ hz₁_take)
        have hz₂_not : z₂ ∉ Ts ∪ Tt := by
          rw [Finset.mem_union]; exact not_or.mpr ⟨hz₂_not_s, hz₂_t⟩
        have hfront_t := (MtNext_le_add_and_eq_iff hG o hw hstate hv₂ hz₂_not
          (rfl : (⟨s(v₂, z₂), G.mem_edgeSet.mpr hv₂z₂⟩ : G.edgeSet).1 = s(v₂, z₂))).1
        have hr₁ : G.weightedDist w t v₂ ≤ r₁.weight w := G.weightedDist_le_weight hwn r₁
        have hr₂ : 0 ≤ r₂.weight w := r₂.weight_nonneg hwn
        have hq₂_split : r₁.weight w + w v₂ z₂ + r₂.weight w = q₂.weight w := by
          have hr := congrArg (Walk.weight w) hq₂_rev
          rw [Walk.weight_reverse hw.symm, Walk.weight_append, Walk.weight_cons] at hr
          linarith
        have hr₂_zero : r₂.weight w = 0 := by
          have := hfront_s.1
          linarith
        have hz_eq : z₂ = z₁ := by
          by_contra hne
          linarith [Walk.weight_pos_of_ne (fun _ _ h ↦ hw.pos h) hne r₂]
        have heq_s : G.weightedDist w s u₁ + w u₁ z₁ = MsNext := by
          have := hfront_s.1
          dsimp only [MsNext, MtNext] at ⊢
          linarith
        have heq_t : G.weightedDist w t v₂ + w v₂ z₂ = MtNext := by
          have := hfront_s.1
          dsimp only [MsNext, MtNext] at ⊢
          linarith
        let e₁ : G.edgeSet := ⟨s(u₁, z₁), G.mem_edgeSet.mpr hu₁z₁⟩
        have hval_e₁ : twoTreesJoinVal o w s t Ts Tt e₁ = lamNext :=
          hfront_s.2.mp heq_s
        obtain ⟨hfe₁, _, hz₁_out⟩ := frontOuter_eq_of_mk o (rfl : e₁.1 = s(u₁, z₁)) hu₁ hz₁_not
        have he₁_Bs : e₁ ∈ Bs := (mem_frontJoinBatch_iff o w s t Ts Tt As At e₁).mpr
          ⟨frontier_notMem_active hstate hz₁_not (rfl : e₁.1 = s(u₁, z₁)), hfe₁, hval_e₁⟩
        have hz₁_Vs : z₁ ∈ Vs := hz₁_out ▸ Finset.mem_image_of_mem (frontOuter o Ts) he₁_Bs
        have hdz₁ : G.weightedDist w s z₁ = MsNext := (hVs_prop z₁ hz₁_Vs).2
        have hadj_star : G.Adj z₁ v₂ := hz_eq ▸ hv₂z₂.symm
        have hw_star : w z₁ v₂ = w v₂ z₂ := by rw [← hz_eq, hw.symm z₂ v₂]
        have hopt : G.weightedDist w s z₁ + w z₁ v₂ + G.weightedDist w t v₂ =
            G.weightedDist w s t := by
          dsimp only [MsNext, MtNext] at heq_t hdz₁ ⊢; linarith
        exact ⟨⟨s(z₁, v₂), G.mem_edgeSet.mpr hadj_star⟩, z₁, v₂,
          Finset.mem_union_right Ts hz₁_Vs, Finset.mem_union_left Vt' hv₂, rfl, hopt⟩
    obtain ⟨eStar, uStar, vStar, huStar, hvStar, heStar, hopt⟩ := hbridge_ex
    have heStar_not : eStar ∉ (As ∪ Bs) ∪ (At ∪ Bt') := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hes | het
      · have hv_e : vStar ∈ eStar.1 := by rw [heStar]; exact Sym2.mem_mk_right uStar vStar
        exact Finset.disjoint_right.mp hdisj' hvStar (hsSPT'.endpoints_mem eStar hes vStar hv_e)
      · have hu_e : uStar ∈ eStar.1 := by rw [heStar]; exact Sym2.mem_mk_left uStar vStar
        exact Finset.disjoint_left.mp hdisj' huStar (htSPT'.endpoints_mem eStar het uStar hu_e)
    have hpost : PostConnInv G w s t (Ts ∪ Vs) (Tt ∪ Vt') (As ∪ Bs) (At ∪ Bt') eStar uStar vStar
        lamNext MsNext MtNext :=
      ⟨hsSPT', htSPT', hdisj', huStar, hvStar, heStar, hlam_pos, hMs_ge', hMt_ge', hsum_s',
        hsum_t', heq, hopt, hout_s_post, hout_t_post⟩
    refine Or.inr ⟨heq, Ts ∪ Vs, Tt ∪ Vt', As ∪ Bs, At ∪ Bt', eStar, uStar, vStar, hpost,
      heStar_not, Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left,
      Finset.subset_union_left, ?_, ?_⟩
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      exact (hVs_prop z ((Finset.mem_union.mp hz.1).resolve_left hz.2)).2
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      exact (hVt'_prop z ((Finset.mem_union.mp hz.1).resolve_left hz.2)).2

end TwoTreeStep

end Papers.arxiv_2005_09152
