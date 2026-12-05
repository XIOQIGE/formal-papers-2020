module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Reducing the time
   complexity of testing for local threshold testability", arXiv:2011.06262,
   https://arxiv.org/abs/2011.06262. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06262.BeauquierPinWalks

/-!
# The Beauquier–Pin Characterization Theorem (Theorem 1)

Unconditional Lean 4 proof (under standard Lean axioms only) of **Theorem 1** of A. N. Trahtman,
*Reducing the time complexity of testing for local threshold testability* (`arXiv:2011.06262`,
citing Beauquier and Pin 1989 [BP]):

> A regular language `L` is locally threshold testable if and only if its syntactic semigroup `S`
> is aperiodic and satisfies `e a f u e b f = e b f u e a f` for all idempotents `e, f ∈ S` and
> all `a, u, b ∈ S`.

Builds on `BeauquierPinForward.lean` (forward direction), `DeBruijnEuler.lean` (Eulerian walks,
signed residual cycles, heavy-edge cut connectivity), and `BeauquierPinWalks.lean` (Ramsey
idempotent extraction, walk swap invariance, equal-count invariance, and cycle pumping) to complete
the gap-threshold circulation reduction, alphabet pullback, and DFA corollaries.

## Main results

* `evalWord_eq_of_thresholdEquiv_finite` (converse on finite alphabets)
* `theorem1_beauquier_pin_of_regular` (Theorem 1 for any alphabet `α` and regular `L`)
* `theorem1_beauquier_pin` (Theorem 1 for finite alphabet `α`)
* `isLocallyThresholdTestableDA_iff_syntactic`
* `isLocallyThresholdTestableDA_iff_transition_of_minimal`
* `isLocallyThresholdTestableDA_of_transition`
-/

public section

namespace Papers.arxiv_2011_06262

open Cslib Cslib.Automata Cslib.Automata.DA

/-! ### Gap-threshold circulation reduction -/

section Converse

private def gapThreshold (E n : ℕ) : ℕ → ℕ
  | 0 => E + n + 2
  | j + 1 => (E + 1) * gapThreshold E n j + 2

private theorem gapThreshold_mono (E n : ℕ) :
    ∀ j, gapThreshold E n j ≤ gapThreshold E n (j + 1) := by
  intro j
  simp only [gapThreshold]
  have h1 : gapThreshold E n j ≤ (E + 1) * gapThreshold E n j :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos E)
  omega

private theorem gapThreshold_le_of_le (E n : ℕ) {i j : ℕ} (h : i ≤ j) :
    gapThreshold E n i ≤ gapThreshold E n j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (gapThreshold_mono E n _)

private theorem vertices_nodup_right_of_append {α : Type*} {M : ℕ} {u v w : DBVertex α M}
    (p₁ : DBWalk α M u v) (p₂ : DBWalk α M v w) (h : (p₁.append p₂).vertices.Nodup) :
    p₂.vertices.Nodup := by
  induction p₁ with
  | nil _ => exact h
  | cons _ _ _ _ ih => exact ih p₂ (List.nodup_cons.mp h).2

/-- **Core Converse Theorem (finite alphabet `α`)**:
If `S` is finite, aperiodic, and satisfies the Beauquier–Pin identity (1), then there exist
`k ≥ 1` and `l ≥ 1` such that `ThresholdEquiv k l u v → evalWord φ u = evalWord φ v` for all
`u, v ∈ α⁺`. -/
theorem evalWord_eq_of_thresholdEquiv_finite {α S : Type*} [Finite α] [Semigroup S] [Finite S]
    (φ : FreeSemigroup α →ₙ* S) (hap : IsAperiodicSemigroup S) (hbp : SatisfiesBPIdentity S) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧
      ∀ u v : List α, u ≠ [] → v ≠ [] → ThresholdEquiv k l u v →
        evalWord φ u = evalWord φ v := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype S := Fintype.ofFinite S
  set m := ramseyTriangleBound (Fintype.card S) - 1
  have hm : 0 < m := by
    have := two_le_ramseyTriangleBound (Fintype.card S); omega
  set M := 3 * m
  set Ecard := Fintype.card (DBEdge α M)
  set t := gapThreshold Ecard (Fintype.card S) (Ecard + 1)
  have ht_pos : 0 < t := by
    have h0 : Ecard + Fintype.card S + 2 ≤ t :=
      gapThreshold_le_of_le Ecard (Fintype.card S) (Nat.zero_le _)
    omega
  have hidem : ∀ w : List α, w.length = m →
      ∃ r s : ℕ, r < s ∧ s ≤ m ∧
        ∃ e : S, IsIdempotentElem e ∧ evalWord φ ((w.drop r).take (s - r)) = (e : WithOne S) :=
    fun w hw => by
      obtain ⟨r, s, h1, h2, e, he, heval⟩ := exists_idempotent_factor φ w (by omega)
      exact ⟨r, s, h1, by omega, e, he, heval⟩
  refine ⟨M + 1, t, Nat.succ_pos M, ht_pos, fun u v hu hv heq => ?_⟩
  have hmin : ∀ f : List α, f.length = M + 1 →
      min (factorOccurrences f u) t = min (factorOccurrences f v) t :=
    factorsAtLeast_eq_iff_min_eq.mp heq.2.2
  by_cases hu_lt : u.length < M + 1
  · have hu_le : u.length ≤ M := by omega
    have hv_lt : v.length < M + 1 := by
      by_contra hv_ge
      push Not at hv_ge
      let f := v.take (M + 1)
      have hf : f.length = M + 1 := by simp [f]; omega
      have hf_v : 0 < factorOccurrences f v := by
        rw [factorOccurrences_eq_ncard]
        have h0 : 0 ∈ factorOccSet f v := by
          rw [mem_factorOccSet_iff]
          simp [f, hf, hv_ge]
        exact (Set.ncard_pos (factorOccSet_finite f v)).mpr ⟨0, h0⟩
      have hf_u : factorOccurrences f u = 0 := factorOccurrences_eq_zero_of_lt (by omega)
      have hm_eq := hmin f hf
      rw [hf_u, Nat.zero_min] at hm_eq
      omega
    have hpref : u = v := by
      have hp := heq.1
      simp only [prefixWord_eq_take, Nat.add_sub_cancel] at hp
      rw [List.take_of_length_le hu_le, List.take_of_length_le (by omega)] at hp
      exact hp
    rw [hpref]
  · have hu_ge : M ≤ u.length := by omega
    have hv_ge : M ≤ v.length := by
      by_contra hv_lt
      push Not at hv_lt
      let f := u.take (M + 1)
      have hf : f.length = M + 1 := by simp [f]; omega
      have hf_u : 0 < factorOccurrences f u := by
        rw [factorOccurrences_eq_ncard]
        have h0 : 0 ∈ factorOccSet f u := by
          rw [mem_factorOccSet_iff]
          simp [f, hf]; omega
        exact (Set.ncard_pos (factorOccSet_finite f u)).mpr ⟨0, h0⟩
      have hf_v : factorOccurrences f v = 0 := factorOccurrences_eq_zero_of_lt (by omega)
      have hm_eq := hmin f hf
      rw [hf_v, Nat.zero_min] at hm_eq
      omega
    let x : DBVertex α M := ⟨u.take M, by simp [hu_ge]⟩
    let y : DBVertex α M := ⟨u.drop (u.length - M), by simp; omega⟩
    obtain ⟨pu, hpu_word⟩ := DBWalk.exists_dbWalk_of_word M u hu_ge
    obtain ⟨pv, hpv_word⟩ := DBWalk.exists_dbWalk_of_word M v hv_ge
    have hstart_eq : x = ⟨v.take M, by simp [hv_ge]⟩ := by
      apply DBVertex.ext
      simpa [x, prefixWord_eq_take] using heq.1
    have hend_eq : y = ⟨v.drop (v.length - M), by simp; omega⟩ := by
      apply DBVertex.ext
      simpa [y, suffixWord_eq_drop] using heq.2.1
    have hcast_walk : ∀ {x' y' : DBVertex α M} (hx : x' = x) (hy : y' = y)
        (q : DBWalk α M x' y'),
        ∃ q' : DBWalk α M x y, q'.word = q.word ∧ ∀ e, q'.edgeCount e = q.edgeCount e := by
      rintro _ _ rfl rfl q; exact ⟨q, rfl, fun _ => rfl⟩
    obtain ⟨pu', hpu'_word, hpu'_cnt⟩ := hcast_walk rfl rfl pu
    obtain ⟨q, hq_word, hq_cnt⟩ := hcast_walk hstart_eq.symm hend_eq.symm pv
    rw [← hpu_word, ← hpu'_word, ← hpv_word, ← hq_word]
    have hmin_walk : ∀ e : DBEdge α M, min (pu'.edgeCount e) t = min (q.edgeCount e) t := by
      intro e
      rw [hpu'_cnt e, pu.edgeCount_eq_factorOccurrences e, hpu_word, hq_cnt e,
        pv.edgeCount_eq_factorOccurrences e, hpv_word]
      exact hmin e.val e.len
    suffices hdist : ∀ (Dsum : ℕ) (p : DBWalk α M x y),
        (∀ e, min (p.edgeCount e) t = min (q.edgeCount e) t) →
        (∑ e : DBEdge α M, Int.natAbs ((q.edgeCount e : ℤ) - (p.edgeCount e : ℤ))) = Dsum →
        evalWord φ p.word = evalWord φ q.word from
      hdist _ pu' hmin_walk rfl
    intro Dsum
    induction Dsum using Nat.strongRecOn with
    | ind Dsum ih =>
      intro p hmin_p hDsum
      by_cases h0 : Dsum = 0
      · apply evalWord_eq_of_edgeCount_eq hm φ hbp hidem p q
        intro e
        have hzero : Int.natAbs ((q.edgeCount e : ℤ) - (p.edgeCount e : ℤ)) = 0 :=
          Finset.sum_eq_zero_iff.mp (hDsum.trans h0) e (Finset.mem_univ e)
        omega
      · let d : DBEdge α M → ℤ := fun e => (q.edgeCount e : ℤ) - (p.edgeCount e : ℤ)
        have hd_circ : IsIntCirculation d := by
          intro w
          have hp_bal := isBalanced_edgeCount p w
          have hq_bal := isBalanced_edgeCount q w
          simp only [d, Finset.sum_sub_distrib]
          have h1 : (∑ e ∈ Finset.univ.filter (fun e => dbSrc e = w), (q.edgeCount e : ℤ)) =
              (outDeg (fun e => q.edgeCount e) w : ℤ) := by simp [outDeg_eq_sum]
          have h2 : (∑ e ∈ Finset.univ.filter (fun e => dbSrc e = w), (p.edgeCount e : ℤ)) =
              (outDeg (fun e => p.edgeCount e) w : ℤ) := by simp [outDeg_eq_sum]
          have h3 : (∑ e ∈ Finset.univ.filter (fun e => dbTgt e = w), (q.edgeCount e : ℤ)) =
              (inDeg (fun e => q.edgeCount e) w : ℤ) := by simp [inDeg_eq_sum]
          have h4 : (∑ e ∈ Finset.univ.filter (fun e => dbTgt e = w), (p.edgeCount e : ℤ)) =
              (inDeg (fun e => p.edgeCount e) w : ℤ) := by simp [inDeg_eq_sum]
          rw [h1, h2, h3, h4]
          omega
        have hd_ne : ∃ e, d e ≠ 0 := by
          by_contra hall
          push Not at hall
          have : ∑ e : DBEdge α M, Int.natAbs (d e) = 0 :=
            Finset.sum_eq_zero fun e _ => by simp [hall e]
          exact h0 (hDsum.symm.trans this)
        obtain ⟨Cpos, Cneg, hdisj, hnonemp, hpos_d, hneg_d, hchi_circ⟩ :=
          exists_signed_cycle_of_int_circulation d hd_circ hd_ne
        have hheavy : ∀ e, d e ≠ 0 → t ≤ p.edgeCount e := fun e hne => by
          have hm_e := hmin_p e
          simp only [d] at hne
          omega
        have hex_gap : ∃ j ≤ Ecard,
            ∀ e : DBEdge α M, p.edgeCount e < gapThreshold Ecard (Fintype.card S) j ∨
              gapThreshold Ecard (Fintype.card S) (j + 1) ≤ p.edgeCount e := by
          by_contra hall
          push Not at hall
          let pick : Fin (Ecard + 1) → DBEdge α M := fun j => (hall j.1 (by omega)).choose
          have hpick : ∀ j : Fin (Ecard + 1),
              gapThreshold Ecard (Fintype.card S) j.1 ≤ p.edgeCount (pick j) ∧
              p.edgeCount (pick j) < gapThreshold Ecard (Fintype.card S) (j.1 + 1) :=
            fun j => (hall j.1 (by omega)).choose_spec
          have hlt_card : Fintype.card (DBEdge α M) < Fintype.card (Fin (Ecard + 1)) := by
            simp [Ecard]
          obtain ⟨j₁, j₂, hne_j, heq_e⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hlt_card
          have hne_val : j₁.1 ≠ j₂.1 := fun h => hne_j (Fin.ext h)
          have h1 := hpick j₁
          have h2 := hpick j₂
          rw [heq_e] at h1
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hmono :=
              gapThreshold_le_of_le Ecard (Fintype.card S) (show j₁.1 + 1 ≤ j₂.1 by omega)
            omega
          · have hmono :=
              gapThreshold_le_of_le Ecard (Fintype.card S) (show j₂.1 + 1 ≤ j₁.1 by omega)
            omega
        obtain ⟨j_gap, hj_gap, hgap⟩ := hex_gap
        set L := gapThreshold Ecard (Fintype.card S) j_gap
        set U := gapThreshold Ecard (Fintype.card S) (j_gap + 1)
        have hU_le_t : U ≤ t := gapThreshold_le_of_le Ecard (Fintype.card S) (by omega)
        have hU_ge_base : Ecard + Fintype.card S + 2 ≤ U :=
          gapThreshold_le_of_le Ecard (Fintype.card S) (Nat.zero_le _)
        have hU_cut : Ecard * L + 2 ≤ U := by
          simp only [U, L, gapThreshold]
          have : Ecard * gapThreshold Ecard (Fintype.card S) j_gap ≤
              (Ecard + 1) * gapThreshold Ecard (Fintype.card S) j_gap :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
          omega
        have hex_ret : ∀ β : DBEdge α M, β ∈ Cneg →
            ∃ R : DBWalk α M (dbTgt β) (dbSrc β),
              R.vertices.Nodup ∧ ∀ e, 0 < R.edgeCount e → U ≤ p.edgeCount e := by
          intro β hβ
          have hbig : U ≤ p.edgeCount β :=
            le_trans hU_le_t (hheavy β (ne_of_lt (hneg_d β hβ)))
          exact exists_simple_return_of_big_edge p hgap hU_cut hbig
        let Rwalk : ∀ β : Cneg, DBWalk α M (dbTgt β.1) (dbSrc β.1) :=
          fun β => (hex_ret β.1 β.2).choose
        have hR_nd : ∀ β : Cneg, (Rwalk β).vertices.Nodup :=
          fun β => (hex_ret β.1 β.2).choose_spec.1
        have hR_big : ∀ β : Cneg, ∀ e, 0 < (Rwalk β).edgeCount e → U ≤ p.edgeCount e :=
          fun β => (hex_ret β.1 β.2).choose_spec.2
        let Kwalk : ∀ β : Cneg, DBWalk α M (dbSrc β.1) (dbSrc β.1) :=
          fun β => DBWalk.cons β.1 rfl rfl (Rwalk β)
        have hK_len : ∀ β : Cneg, 0 < (Kwalk β).length := fun _ => Nat.succ_pos _
        have hK_le1 : ∀ β : Cneg, ∀ e, (Kwalk β).edgeCount e ≤ 1 := fun β e => by
          simp only [Kwalk, DBWalk.edgeCount_cons]
          split_ifs with heq
          · subst heq
            have h0 : (Rwalk β).edgeCount β.1 = 0 := by
              by_contra hpos
              obtain ⟨r₁, r₂, hr_eq⟩ := (Rwalk β).split_at_edge (Nat.pos_of_ne_zero hpos)
              have hnd2 : (r₁.append (DBWalk.cons β.1 rfl rfl r₂)).vertices.Nodup :=
                hr_eq ▸ hR_nd β
              have hcons_nd : (DBWalk.cons β.1 rfl rfl r₂).vertices.Nodup :=
                vertices_nodup_right_of_append r₁ (DBWalk.cons β.1 rfl rfl r₂) hnd2
              simp only [DBWalk.vertices_cons, List.nodup_cons] at hcons_nd
              exact hcons_nd.1 r₂.end_mem_vertices
            omega
          · simp only [Nat.zero_add]
            exact (Rwalk β).edgeCount_le_one_of_nodup_vertices (hR_nd β) e
        have hK_big : ∀ β : Cneg, ∀ e, 0 < (Kwalk β).edgeCount e → U ≤ p.edgeCount e := by
          intro β e he
          simp only [Kwalk, DBWalk.edgeCount_cons] at he
          split_ifs at he with heq
          · subst heq
            exact le_trans hU_le_t (hheavy β.1 (ne_of_lt (hneg_d β.1 β.2)))
          · simp only [Nat.zero_add] at he
            exact hR_big β e he
        let f : DBEdge α M → ℕ := fun e =>
          (if e ∈ Cpos then 1 else 0) + ∑ β : Cneg, (Rwalk β).edgeCount e
        have hf_big : ∀ e, 0 < f e → U ≤ p.edgeCount e := by
          intro e he
          simp only [f] at he
          by_cases hcp : e ∈ Cpos
          · exact le_trans hU_le_t (hheavy e (ne_of_gt (hpos_d e hcp)))
          · simp only [hcp, ↓reduceIte, Nat.zero_add] at he
            have hexβ : ∃ β : Cneg, 0 < (Rwalk β).edgeCount e := by
              by_contra hall
              push Not at hall
              have : ∑ β : Cneg, (Rwalk β).edgeCount e = 0 :=
                Finset.sum_eq_zero fun β _ => Nat.eq_zero_of_le_zero (hall β)
              omega
            obtain ⟨β, hβ⟩ := hexβ
            exact hR_big β e hβ
        have hf_eq_K : ∀ e : DBEdge α M,
            (f e : ℤ) = ((if e ∈ Cpos then (1 : ℤ) else 0) - (if e ∈ Cneg then (1 : ℤ) else 0)) +
              ∑ β : Cneg, ((Kwalk β).edgeCount e : ℤ) := by
          intro e
          have hK_split : ∀ β : Cneg,
              ((Kwalk β).edgeCount e : ℤ) =
                (if β.1 = e then (1 : ℤ) else 0) + ((Rwalk β).edgeCount e : ℤ) := by
            intro β
            simp only [Kwalk, DBWalk.edgeCount_cons, Nat.cast_add]
            split_ifs <;> simp
          simp_rw [hK_split, Finset.sum_add_distrib]
          have hsum_ind : ∑ β : Cneg, (if β.1 = e then (1 : ℤ) else 0) =
              if e ∈ Cneg then 1 else 0 := by
            by_cases hmem : e ∈ Cneg
            · simp only [hmem, ↓reduceIte]
              rw [Finset.sum_eq_single ⟨e, hmem⟩]
              · simp
              · intro b _ hne
                have : b.1 ≠ e := fun h => hne (Subtype.ext h)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hmem, ↓reduceIte]
              refine Finset.sum_eq_zero fun b _ => ?_
              have : b.1 ≠ e := fun h => hmem (h ▸ b.2)
              simp [this]
          rw [hsum_ind]
          simp only [f, Nat.cast_add, Nat.cast_sum]
          split_ifs <;> ring
        have hf_circ : IsNatCirculation f := by
          intro w
          have hK_circ : ∀ β : Cneg,
              ∑ e ∈ Finset.univ.filter (fun e => dbSrc e = w), ((Kwalk β).edgeCount e : ℤ) =
              ∑ e ∈ Finset.univ.filter (fun e => dbTgt e = w), ((Kwalk β).edgeCount e : ℤ) := by
            intro β
            have := isNatCirculation_of_closed_walk (Kwalk β) w
            simp only [outDeg_eq_sum, inDeg_eq_sum] at this
            exact_mod_cast this
          have hZ : (outDeg f w : ℤ) = (inDeg f w : ℤ) := by
            have h1 : (outDeg f w : ℤ) =
                ∑ e ∈ Finset.univ.filter (fun e => dbSrc e = w), (f e : ℤ) := by
              simp [outDeg_eq_sum]
            have h2 : (inDeg f w : ℤ) =
                ∑ e ∈ Finset.univ.filter (fun e => dbTgt e = w), (f e : ℤ) := by
              simp [inDeg_eq_sum]
            rw [h1, h2]
            simp_rw [hf_eq_K, Finset.sum_add_distrib]
            rw [hchi_circ w, Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter _)]
            congr 1
            exact Finset.sum_congr rfl fun β _ => hK_circ β
          exact_mod_cast hZ
        obtain ⟨Dlist, hDlist_ok, hDlist_sum⟩ := exists_cycle_decomp_of_nat_circulation f hf_circ
        have hpump_up_list : ∀ (cs : List (Σ v : DBVertex α M, DBWalk α M v v))
            (pcur : DBWalk α M x y),
            (∀ c ∈ cs, 0 < c.2.length ∧ (∀ e, c.2.edgeCount e ≤ 1) ∧
              (∀ e, 0 < c.2.edgeCount e → U ≤ pcur.edgeCount e)) →
            ∃ pnext : DBWalk α M x y,
              evalWord φ pnext.word = evalWord φ pcur.word ∧
              ∀ e, pnext.edgeCount e = pcur.edgeCount e +
                (cs.map fun c => c.2.edgeCount e).sum := by
          intro cs
          induction cs with
          | nil =>
            intro pcur _
            exact ⟨pcur, rfl, fun _ => by simp⟩
          | cons c rest ih_cs =>
            intro pcur hok
            have hc := hok c (List.mem_cons_self ..)
            have hc_ge : ∀ e, 0 < c.2.edgeCount e → Fintype.card S + 1 ≤ pcur.edgeCount e :=
              fun e he => by have := hc.2.2 e he; omega
            obtain ⟨p1, hp1_eval, hp1_cnt⟩ :=
              evalWord_pump_cycle_up hm φ hap hbp hidem pcur c.2 hc.1 hc.2.1 hc_ge
            have hrest_ok : ∀ c' ∈ rest, 0 < c'.2.length ∧ (∀ e, c'.2.edgeCount e ≤ 1) ∧
                (∀ e, 0 < c'.2.edgeCount e → U ≤ p1.edgeCount e) := by
              intro c' hc'
              have h' := hok c' (List.mem_cons_of_mem c hc')
              refine ⟨h'.1, h'.2.1, fun e he => ?_⟩
              rw [hp1_cnt e]; have := h'.2.2 e he; omega
            obtain ⟨p2, hp2_eval, hp2_cnt⟩ := ih_cs p1 hrest_ok
            refine ⟨p2, hp2_eval.trans hp1_eval, fun e => ?_⟩
            rw [hp2_cnt e, hp1_cnt e, List.map_cons, List.sum_cons]; omega
        obtain ⟨p_mid, hp_mid_eval, hp_mid_cnt⟩ := hpump_up_list Dlist p (fun c hc => by
          have h := hDlist_ok c hc
          exact ⟨h.1, h.2.1, fun e he => hf_big e (h.2.2 e he)⟩)
        have hp_mid_f : ∀ e, p_mid.edgeCount e = p.edgeCount e + f e := fun e => by
          rw [hp_mid_cnt e, ← hDlist_sum e]
        let Klist : List (Σ v : DBVertex α M, DBWalk α M v v) :=
          (Finset.univ : Finset Cneg).toList.map fun β => ⟨dbSrc β.1, Kwalk β⟩
        have hKlist_len : Klist.length ≤ Ecard := by
          simp only [Klist, List.length_map, Finset.length_toList, Finset.card_univ,
            Fintype.card_coe]
          exact Finset.card_le_univ Cneg
        have hpump_down_list : ∀ (ks : List (Σ v : DBVertex α M, DBWalk α M v v))
            (pcur : DBWalk α M x y),
            (∀ k ∈ ks, 0 < k.2.length ∧ (∀ e, k.2.edgeCount e ≤ 1) ∧
              (∀ e, 0 < k.2.edgeCount e →
                ks.length + Fintype.card S + 2 ≤ pcur.edgeCount e)) →
            ∃ pnext : DBWalk α M x y,
              evalWord φ pnext.word = evalWord φ pcur.word ∧
              ∀ e, pnext.edgeCount e + (ks.map fun k => k.2.edgeCount e).sum =
                pcur.edgeCount e := by
          intro ks
          induction ks with
          | nil =>
            intro pcur _
            exact ⟨pcur, rfl, fun _ => by simp⟩
          | cons k rest ih_ks =>
            intro pcur hok
            have hk := hok k (List.mem_cons_self ..)
            have hk_ge : ∀ e, 0 < k.2.edgeCount e → Fintype.card S + 2 ≤ pcur.edgeCount e :=
              fun e he => by have := hk.2.2 e he; simp at this; omega
            obtain ⟨p1, hp1_eval, hp1_cnt⟩ :=
              evalWord_pump_cycle_down hm φ hap hbp hidem pcur k.2 hk.1 hk.2.1 hk_ge
            have hrest_ok : ∀ k' ∈ rest, 0 < k'.2.length ∧ (∀ e, k'.2.edgeCount e ≤ 1) ∧
                (∀ e, 0 < k'.2.edgeCount e →
                  rest.length + Fintype.card S + 2 ≤ p1.edgeCount e) := by
              intro k' hk'
              have h' := hok k' (List.mem_cons_of_mem k hk')
              refine ⟨h'.1, h'.2.1, fun e he => ?_⟩
              have hbig := h'.2.2 e he
              have hdec := hp1_cnt e
              have hk1 := hk.2.1 e
              simp only [List.length_cons] at hbig
              omega
            obtain ⟨p2, hp2_eval, hp2_cnt⟩ := ih_ks p1 hrest_ok
            refine ⟨p2, hp2_eval.trans hp1_eval, fun e => ?_⟩
            have h1 := hp1_cnt e
            have h2 := hp2_cnt e
            simp only [List.map_cons, List.sum_cons]
            omega
        obtain ⟨p_new, hp_new_eval, hp_new_cnt⟩ := hpump_down_list Klist p_mid (fun k hk => by
          simp only [Klist, List.mem_map, Finset.mem_toList] at hk
          obtain ⟨β, _, rfl⟩ := hk
          refine ⟨hK_len β, hK_le1 β, fun e he => ?_⟩
          rw [hp_mid_f e]
          have hbig := hK_big β e he
          omega)
        have hKlist_sum : ∀ e,
            (Klist.map fun k => k.2.edgeCount e).sum = ∑ β : Cneg, (Kwalk β).edgeCount e := by
          intro e
          simp only [Klist, List.map_map, Function.comp_def]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        have hp_new_diff : ∀ e : DBEdge α M,
            (p_new.edgeCount e : ℤ) = (p.edgeCount e : ℤ) +
              ((if e ∈ Cpos then (1 : ℤ) else 0) - (if e ∈ Cneg then (1 : ℤ) else 0)) := by
          intro e
          have h1 : (p_new.edgeCount e : ℤ) + (∑ β : Cneg, ((Kwalk β).edgeCount e : ℤ)) =
              (p.edgeCount e : ℤ) + (f e : ℤ) := by
            have := hp_new_cnt e
            rw [hKlist_sum e, hp_mid_f e] at this
            exact_mod_cast this
          rw [hf_eq_K e] at h1
          linarith
        have hmin_new : ∀ e, min (p_new.edgeCount e) t = min (q.edgeCount e) t := by
          intro e
          have hd_e := hp_new_diff e
          have hm_e := hmin_p e
          by_cases hcp : e ∈ Cpos
          · have hnotn : e ∉ Cneg := Finset.disjoint_left.mp hdisj hcp
            have hgt : 0 < d e := hpos_d e hcp
            have htp : t ≤ p.edgeCount e := hheavy e (ne_of_gt hgt)
            simp only [hcp, hnotn, ↓reduceIte, sub_zero] at hd_e
            omega
          · by_cases hcn : e ∈ Cneg
            · have hlt : d e < 0 := hneg_d e hcn
              have htp : t ≤ p.edgeCount e := hheavy e (ne_of_lt hlt)
              have htq : t ≤ q.edgeCount e := by omega
              simp only [hcp, hcn, ↓reduceIte, zero_sub] at hd_e
              simp only [d] at hlt
              omega
            · simp only [hcp, hcn, ↓reduceIte, sub_self, add_zero] at hd_e
              have heq_cnt : p_new.edgeCount e = p.edgeCount e := by omega
              rw [heq_cnt, hm_e]
        have hDsum_lt :
            (∑ e : DBEdge α M, Int.natAbs ((q.edgeCount e : ℤ) - (p_new.edgeCount e : ℤ))) <
              Dsum := by
          rw [← hDsum]
          refine Finset.sum_lt_sum (fun e _ => ?_) ?_
          · have hd_e := hp_new_diff e
            by_cases hcp : e ∈ Cpos
            · have hnotn : e ∉ Cneg := Finset.disjoint_left.mp hdisj hcp
              have hgt : 0 < d e := hpos_d e hcp
              simp only [hcp, hnotn, ↓reduceIte, sub_zero] at hd_e
              simp only [d] at hgt
              omega
            · by_cases hcn : e ∈ Cneg
              · have hlt : d e < 0 := hneg_d e hcn
                simp only [hcp, hcn, ↓reduceIte, zero_sub] at hd_e
                simp only [d] at hlt
                omega
              · simp only [hcp, hcn, ↓reduceIte, sub_self, add_zero] at hd_e
                omega
          · rcases hnonemp with ⟨e₀, he₀⟩ | ⟨e₀, he₀⟩
            · refine ⟨e₀, Finset.mem_univ e₀, ?_⟩
              have hnotn : e₀ ∉ Cneg := Finset.disjoint_left.mp hdisj he₀
              have hd_e := hp_new_diff e₀
              have hgt : 0 < d e₀ := hpos_d e₀ he₀
              simp only [he₀, hnotn, ↓reduceIte, sub_zero] at hd_e
              simp only [d] at hgt
              omega
            · refine ⟨e₀, Finset.mem_univ e₀, ?_⟩
              have hnotp : e₀ ∉ Cpos := Finset.disjoint_right.mp hdisj he₀
              have hd_e := hp_new_diff e₀
              have hlt : d e₀ < 0 := hneg_d e₀ he₀
              simp only [hnotp, he₀, ↓reduceIte, zero_sub] at hd_e
              simp only [d] at hlt
              omega
        have hih := ih _ hDsum_lt p_new hmin_new rfl
        exact (hp_new_eval.trans hp_mid_eval).symm.trans hih

end Converse

/-! ### Alphabet pullback and Theorem 1 (Beauquier–Pin 1989) -/

section Theorem1

private theorem min_sum_eq_min_sum_min {ι : Type*} (s : Finset ι) (a : ι → ℕ) (l : ℕ) :
    min (∑ i ∈ s, a i) l = min (∑ i ∈ s, min (a i) l) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    omega

/-- Pulling back `ThresholdEquiv` along any letter map `f : α → β` preserves `ThresholdEquiv`. -/
theorem thresholdEquiv_map {α β : Type*} (f : α → β) {k l : ℕ}
    {u v : List α} (h : ThresholdEquiv k l u v) :
    ThresholdEquiv k l (u.map f) (v.map f) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp only [prefixWord_eq_take, ← List.map_take]
    exact congrArg (List.map f) h.1
  · simp only [suffixWord_eq_drop, List.length_map, ← List.map_drop]
    exact congrArg (List.map f) h.2.1
  · rw [factorsAtLeast_eq_iff_min_eq]
    intro g hg
    have hmin_uv := factorsAtLeast_eq_iff_min_eq.mp h.2.2
    let subU : Finset (List α) :=
      ((Finset.range (u.length + 1)).filter fun i => i + k ≤ u.length).image
        fun i => (u.drop i).take k
    let subV : Finset (List α) :=
      ((Finset.range (v.length + 1)).filter fun i => i + k ≤ v.length).image
        fun i => (v.drop i).take k
    let Fset : Finset (List α) := (subU ∪ subV).filter fun w => w.map f = g
    have hsum_occ : ∀ (w : List α), (∀ p, p.length = k → p.map f = g → 0 < factorOccurrences p w →
        p ∈ Fset) →
        factorOccurrences g (w.map f) = ∑ p ∈ Fset, factorOccurrences p w := by
      intro w hw_mem
      rw [factorOccurrences_eq_ncard]
      have hset_eq : factorOccSet g (w.map f) =
          ⋃ p ∈ (Fset : Set (List α)), factorOccSet p w := by
        ext i
        simp only [mem_factorOccSet_iff, hg, Set.mem_iUnion, List.length_map,
          ← List.map_drop, ← List.map_take]
        constructor
        · rintro ⟨hi, hmap⟩
          let p := (w.drop i).take k
          have hp_len : p.length = k := by simp [p]; omega
          have hp_occ : i ∈ factorOccSet p w := by
            rw [mem_factorOccSet_iff]
            simp [p, hp_len, hi]
          have hp_pos : 0 < factorOccurrences p w := by
            rw [factorOccurrences_eq_ncard]
            exact (Set.ncard_pos (factorOccSet_finite p w)).mpr ⟨i, hp_occ⟩
          have hp_mem : p ∈ Fset := hw_mem p hp_len hmap hp_pos
          exact ⟨p, hp_mem, mem_factorOccSet_iff.mp hp_occ⟩
        · rintro ⟨p, hp_mem, hi, htake⟩
          have hp_f : p.map f = g := (Finset.mem_filter.mp hp_mem).2
          have hp_len : p.length = k := by rw [← hg, ← hp_f, List.length_map]
          rw [hp_len] at hi htake
          exact ⟨hi, by rw [htake, hp_f]⟩
      rw [hset_eq]
      have hdisj : Set.PairwiseDisjoint (Fset : Set (List α)) (fun p => factorOccSet p w) := by
        intro p₁ hp₁ p₂ hp₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro i h1 h2
        have hp₁_len : p₁.length = k := by
          rw [← hg, ← (Finset.mem_filter.mp hp₁).2, List.length_map]
        have hp₂_len : p₂.length = k := by
          rw [← hg, ← (Finset.mem_filter.mp hp₂).2, List.length_map]
        have he1 : (w.drop i).take k = p₁ := hp₁_len ▸ (mem_factorOccSet_iff.mp h1).2
        have he2 : (w.drop i).take k = p₂ := hp₂_len ▸ (mem_factorOccSet_iff.mp h2).2
        exact hne (he1.symm.trans he2)
      have hncard_biUnion : ∀ (S : Finset (List α)),
          Set.PairwiseDisjoint (S : Set (List α)) (fun p => factorOccSet p w) →
          (⋃ p ∈ (S : Set (List α)), factorOccSet p w).ncard =
            ∑ p ∈ S, factorOccurrences p w := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ihS =>
          intro hpd
          rw [Finset.coe_insert] at hpd ⊢
          rw [Set.biUnion_insert, Finset.sum_insert ha]
          have hdisj_a :
              Disjoint (factorOccSet a w) (⋃ p ∈ (S : Set (List α)), factorOccSet p w) := by
            rw [Set.disjoint_iUnion₂_right]
            intro p hp
            exact hpd (Set.mem_insert a _) (Set.mem_insert_of_mem a hp) (fun heq => ha (heq ▸ hp))
          have hfin_S : (⋃ p ∈ (S : Set (List α)), factorOccSet p w).Finite :=
            S.finite_toSet.biUnion fun p _ => factorOccSet_finite p w
          rw [Set.ncard_union_eq hdisj_a (factorOccSet_finite a w) hfin_S,
            ihS (hpd.subset (Set.subset_insert a _)), factorOccurrences_eq_ncard]
      exact hncard_biUnion Fset hdisj
    have hu_mem : ∀ p, p.length = k → p.map f = g → 0 < factorOccurrences p u → p ∈ Fset := by
      intro p hlen hmap hpos
      rw [factorOccurrences_eq_ncard] at hpos
      obtain ⟨i, hi⟩ := (Set.ncard_pos (factorOccSet_finite p u)).mp hpos
      rw [mem_factorOccSet_iff, hlen] at hi
      simp only [Fset, Finset.mem_filter, Finset.mem_union, subU, Finset.mem_image,
        Finset.mem_range]
      refine ⟨Or.inl ⟨i, ⟨by omega, hi.1⟩, hi.2⟩, hmap⟩
    have hv_mem : ∀ p, p.length = k → p.map f = g → 0 < factorOccurrences p v → p ∈ Fset := by
      intro p hlen hmap hpos
      rw [factorOccurrences_eq_ncard] at hpos
      obtain ⟨i, hi⟩ := (Set.ncard_pos (factorOccSet_finite p v)).mp hpos
      rw [mem_factorOccSet_iff, hlen] at hi
      simp only [Fset, Finset.mem_filter, Finset.mem_union, subV, Finset.mem_image,
        Finset.mem_range]
      refine ⟨Or.inr ⟨i, ⟨by omega, hi.1⟩, hi.2⟩, hmap⟩
    rw [hsum_occ u hu_mem, hsum_occ v hv_mem,
      min_sum_eq_min_sum_min Fset (fun p => factorOccurrences p u),
      min_sum_eq_min_sum_min Fset (fun p => factorOccurrences p v)]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_len : p.length = k := by
      rw [← hg, ← (Finset.mem_filter.mp hp).2, List.length_map]
    exact hmin_uv p hp_len

/-- **Theorem 1 (Beauquier–Pin 1989, `main.tex:130-140`)** for any regular language over an
arbitrary alphabet `α`: `L` is locally threshold testable if and only if its syntactic semigroup
`SyntacticSemigroup L` is aperiodic and satisfies `e a f u e b f = e b f u e a f` for all
idempotents `e, f` and elements `a, u, b`. -/
theorem theorem1_beauquier_pin_of_regular {α : Type*} {L : Language α} (hreg : L.IsRegular) :
    IsLocallyThresholdTestable L ↔
      IsAperiodicSemigroup (SyntacticSemigroup L) ∧
      SatisfiesBPIdentity (SyntacticSemigroup L) := by
  constructor
  · intro hL
    exact ⟨isAperiodic_syntacticSemigroup_of_ltt hL,
      satisfiesBPIdentity_syntacticSemigroup_of_ltt hL⟩
  · rintro ⟨hap, hbp⟩
    classical
    have : Finite (SyntacticSemigroup L) := finite_syntacticSemigroup_of_isRegular hreg
    let evalS : FreeSemigroup (SyntacticSemigroup L) →ₙ* SyntacticSemigroup L :=
      FreeSemigroup.lift id
    obtain ⟨k, l, hk, _, hfin⟩ := evalWord_eq_of_thresholdEquiv_finite evalS hap hbp
    refine ⟨l, k, hk, fun u v hu hv heq => ?_⟩
    let φ₁ : α → SyntacticSemigroup L := fun a => homSyntacticSemigroup L (FreeSemigroup.of a)
    have hmap_eval : ∀ w : List α,
        evalWord evalS (w.map φ₁) = evalWord (homSyntacticSemigroup L) w := by
      intro w
      induction w with
      | nil => rfl
      | cons a t ih =>
        change evalWord evalS ([φ₁ a] ++ t.map φ₁) = evalWord (homSyntacticSemigroup L) ([a] ++ t)
        rw [evalWord_append, evalWord_append, evalWord_singleton, evalWord_singleton, ih]
        simp [evalS, φ₁]
    have hmap_eq := hfin (u.map φ₁) (v.map φ₁) (by simp [hu]) (by simp [hv])
      (thresholdEquiv_map φ₁ heq)
    rw [hmap_eval u, hmap_eval v, evalWord_ne_nil _ hu, evalWord_ne_nil _ hv] at hmap_eq
    have hsyn : homSyntacticSemigroup L (listToFreeSemigroup u hu) =
        homSyntacticSemigroup L (listToFreeSemigroup v hv) := WithOne.coe_injective hmap_eq
    have hiff := mem_language_iff_of_homSyntacticSemigroup_eq hsyn
    simpa [freeSemigroupToList_listToFreeSemigroup] using hiff

/-- **Theorem 1 (Beauquier–Pin 1989, `main.tex:130-140`)** over a finite alphabet `α`:
`L` is locally threshold testable if and only if `L` is regular and its syntactic semigroup is
aperiodic and satisfies `e a f u e b f = e b f u e a f`. -/
theorem theorem1_beauquier_pin {α : Type*} [Finite α] (L : Language α) :
    IsLocallyThresholdTestable L ↔
      L.IsRegular ∧
      IsAperiodicSemigroup (SyntacticSemigroup L) ∧
      SatisfiesBPIdentity (SyntacticSemigroup L) := by
  constructor
  · intro hL
    have hreg : L.IsRegular := isRegular_of_ltt hL
    exact ⟨hreg, (theorem1_beauquier_pin_of_regular hreg).mp hL⟩
  · rintro ⟨hreg, hap, hbp⟩
    exact (theorem1_beauquier_pin_of_regular hreg).mpr ⟨hap, hbp⟩

/-- A finite DFA is locally threshold testable if and only if the syntactic semigroup of its
accepted language is aperiodic and satisfies the Beauquier–Pin identity. -/
theorem isLocallyThresholdTestableDA_iff_syntactic {σ α : Type*} [Finite σ] (A : DA.FinAcc σ α) :
    IsLocallyThresholdTestableDA A ↔
      IsAperiodicSemigroup (SyntacticSemigroup (Acceptor.language A)) ∧
      SatisfiesBPIdentity (SyntacticSemigroup (Acceptor.language A)) := by
  have hreg : (Acceptor.language A).IsRegular := by
    classical
    let _ : Fintype σ := Fintype.ofFinite σ
    exact Language.isRegular_iff.mpr ⟨σ, inferInstance, toMathlibDFA A, rfl⟩
  exact theorem1_beauquier_pin_of_regular hreg

/-- For a finite minimal DFA, local threshold testability is equivalent to its transition
semigroup being aperiodic and satisfying the Beauquier–Pin identity. -/
theorem isLocallyThresholdTestableDA_iff_transition_of_minimal {σ α : Type*} [Finite σ]
    (A : DA.FinAcc σ α) (hmin : IsMinimal A) :
    IsLocallyThresholdTestableDA A ↔
      IsAperiodicSemigroup (TransitionSemigroup A) ∧
      SatisfiesBPIdentity (TransitionSemigroup A) := by
  rw [isLocallyThresholdTestableDA_iff_syntactic A]
  let e := transitionSemigroupEquivSyntactic A hmin
  constructor
  · rintro ⟨hap, hbp⟩
    have : Finite (SyntacticSemigroup (Acceptor.language A)) := Finite.of_equiv _ e.toEquiv
    exact ⟨isAperiodicSemigroup_of_surjective e.symm.toMulHom e.symm.surjective hap,
      satisfiesBPIdentity_of_surjective e.symm.toMulHom e.symm.surjective hbp⟩
  · rintro ⟨hap, hbp⟩
    exact ⟨isAperiodicSemigroup_of_surjective e.toMulHom e.surjective hap,
      satisfiesBPIdentity_of_surjective e.toMulHom e.surjective hbp⟩

/-- For any finite DFA (not necessarily minimal), if its transition semigroup is aperiodic and
satisfies the Beauquier–Pin identity, then the DFA is locally threshold testable. -/
theorem isLocallyThresholdTestableDA_of_transition {σ α : Type*} [Finite σ]
    (A : DA.FinAcc σ α)
    (hap : IsAperiodicSemigroup (TransitionSemigroup A))
    (hbp : SatisfiesBPIdentity (TransitionSemigroup A)) :
    IsLocallyThresholdTestableDA A := by
  rw [isLocallyThresholdTestableDA_iff_syntactic A]
  exact ⟨isAperiodicSemigroup_of_surjective (transitionToSyntactic A)
      (transitionToSyntactic_surjective A) hap,
    satisfiesBPIdentity_of_surjective (transitionToSyntactic A)
      (transitionToSyntactic_surjective A) hbp⟩

end Theorem1

end Papers.arxiv_2011_06262
