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

public import Papers.arxiv_2008_07898.DistanceToDisjointPathsCheck

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Completeness of the Distance-to-Disjoint-Paths Verification Kernel (Section 3.4)

This module proves completeness (`dpCheckTuple_complete`) and exact soundness-and-completeness
(`dpCheckTuple_correct`) of the padded CSC verification kernel `dpCheckTuple` for Subsection 3.4
of Kučera–Suchý (`arXiv:2008.07898`, `main.tex:952–1005`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity

private lemma list_forall₂_of_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ (l₁ : List α) (l₂ : List β) (h : l₁.length = l₂.length),
      (∀ i (hi : i < l₁.length), R l₁[i] (l₂[i]'(h ▸ hi))) → List.Forall₂ R l₁ l₂
  | [], [], _, _ => List.Forall₂.nil
  | _ :: as, _ :: bs, h, hall =>
    List.Forall₂.cons (hall 0 (Nat.zero_lt_succ _))
      (list_forall₂_of_getElem as bs (Nat.succ.inj h)
        (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)))

private lemma list_getLastD_eq_getLast {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.getLastD d = l.getLast h := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (List.cons_ne_nil y ys)

/-- Bitmask constructed from a Boolean indicator on `List.range M` is `< 2 ^ M` and recovers exact
bits. -/
private lemma sum_two_pow_spec (M : ℕ) (B : ℕ → Bool) :
    let m := (List.range M).foldl (fun acc b => if B b then acc + 2 ^ b else acc) 0
    m < 2 ^ M ∧ ∀ b < M, m.testBit b = B b := by
  induction M with
  | zero => exact ⟨by simp, fun b hb => by omega⟩
  | succ M ih =>
    obtain ⟨hlt, hbit⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range M).foldl (fun acc b => if B b then acc + 2 ^ b else acc) 0
    have hpow : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [pow_succ, mul_two]
    constructor
    · split_ifs <;> omega
    · intro b hb
      have htb : ∀ x < 2 ^ M, (x + 2 ^ M).testBit b = if b = M then true else x.testBit b :=
        fun x hx => by
        by_cases hbM : b = M
        · subst hbM
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, ↓reduceIte]
          have hdiv : (x + 2 ^ b) / 2 ^ b = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hx]
          rw [hdiv]; decide
        · have hlt' : b < M := by omega
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hbM, ↓reduceIte]
          have hdiv : (x + 2 ^ M) / 2 ^ b = x / 2 ^ b + 2 ^ (M - b) := by
            rw [show 2 ^ M =
              2 ^ (M - b) * 2 ^ b from by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt')],
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
          rw [hdiv, Nat.and_comm 1 (x / 2 ^ b + 2 ^ (M - b)), Nat.and_comm 1 (x / 2 ^ b),
            Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mod,
            show 2 ^ (M - b) % 2 = 0 from Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega)),
            add_zero, Nat.mod_mod]
      split_ifs with hBM
      · rw [htb prev hlt]
        split_ifs with hbM
        · subst hbM; exact hBM.symm
        · exact hbit b (by omega)
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt' | rfl
        · exact hbit b hlt'
        · rw [Nat.testBit_lt_two_pow hlt]; exact (Bool.eq_false_iff.mpr hBM).symm

/-- Construct the bitmask encoding `deltaOfPath` on `cHatL` and prove its exact value and
estimated-distance agreement. -/
private lemma dpComplete_mask {G : Cslib.Complexity.Graph} (hGconn : G.induced.Connected)
    {C : List ℕ} (hC_nd : C.Nodup) (hC_V : ∀ v ∈ C, v ∈ G.vertices)
    {kE : ℕ} {s₀ t₀ : {v // v ∈ G.vertices}} {p : G.induced.Walk s₀ t₀}
    (hecc : HasEccentricityLe G.induced {x | x ∈ p.support} kE) :
    let s := s₀.1; let t := t₀.1
    let cHatL := C ++ (if decide (s ∈ C) then [] else [s]) ++
      (if decide (t ∈ C) || decide (t = s) then [] else [t])
    ∃ mask < 2 ^ ((C.length + 2) * kE),
      (∀ z ∈ cHatL, z ∈ G.vertices) ∧
      (∀ z, z ∈ cHatL ↔ z ∈ C ∨ z = s ∨ z = t) ∧
      cHatL.Nodup ∧
      cHatL.length ≤ C.length + 2 ∧
      ({z : {w // w ∈ G.vertices} | z.1 ∈ cHatL} = cHat {z | z.1 ∈ C} s₀ t₀) ∧
      (∀ z (hz : z ∈ cHatL),
        (dpDeltaVal cHatL mask kE s t z : ℕ∞) =
          deltaOfPath G.induced p ⟨z, (by
            simp only [cHatL, List.mem_append] at hz
            rcases hz with (hC | hS) | hT
            · exact hC_V z hC
            · split_ifs at hS
              · simp at hS
              · simp only [List.mem_singleton] at hS; exact hS ▸ s₀.2
            · split_ifs at hT
              · simp at hT
              · simp only [List.mem_singleton] at hT; exact hT ▸ t₀.2)⟩) ∧
      (∀ v : {w // w ∈ G.vertices},
        (dpEstDist G cHatL mask kE s t v.1 : ℕ∞) =
          estDist G.induced (deltaOfPath G.induced p) v (cHat {z | z.1 ∈ C} s₀ t₀)) := by
  classical
  dsimp only
  set s := s₀.1; set t := t₀.1
  have hsV : s ∈ G.vertices := s₀.2
  have htV : t ∈ G.vertices := t₀.2
  set cHatL := C ++ (if decide (s ∈ C) then [] else [s]) ++
    (if decide (t ∈ C) || decide (t = s) then [] else [t])
  have hcHat_V : ∀ z ∈ cHatL, z ∈ G.vertices := fun z hz => by
    simp only [cHatL, List.mem_append] at hz
    rcases hz with (hC | hS) | hT
    · exact hC_V z hC
    · split_ifs at hS
      · simp at hS
      · simp only [List.mem_singleton] at hS; exact hS ▸ hsV
    · split_ifs at hT
      · simp at hT
      · simp only [List.mem_singleton] at hT; exact hT ▸ htV
  have hcHat_iff : ∀ z, z ∈ cHatL ↔ z ∈ C ∨ z = s ∨ z = t := fun z => by
    simp only [cHatL, List.mem_append]; constructor
    · rintro ((hC | hS) | hT)
      · exact Or.inl hC
      · split_ifs at hS
        · simp at hS
        · simp only [List.mem_singleton] at hS; exact Or.inr (Or.inl hS)
      · split_ifs at hT
        · simp at hT
        · simp only [List.mem_singleton] at hT; exact Or.inr (Or.inr hT)
    · rintro (hC | hzs | hzt)
      · exact Or.inl (Or.inl hC)
      · by_cases hzC : z ∈ C
        · exact Or.inl (Or.inl hzC)
        · exact Or.inl (Or.inr (by rw [← hzs]; simp [hzC]))
      · by_cases hzC : z ∈ C
        · exact Or.inl (Or.inl hzC)
        · by_cases hzs : z = s
          · exact Or.inl (Or.inr (by rw [← hzs]; simp [hzC]))
          · exact Or.inr (by rw [← hzt]; simp [hzC, hzs])
  have hcHat_nd : cHatL.Nodup := by
    have h1 : (C ++ if decide (s ∈ C) then [] else [s]).Nodup := by
      split_ifs with hsC
      · simpa using hC_nd
      · rw [List.nodup_append]
        refine ⟨hC_nd, List.nodup_singleton s, fun z hzC w hws heq => ?_⟩
        rw [heq, List.mem_singleton.mp hws] at hzC
        exact hsC (decide_eq_true hzC)
    dsimp only [cHatL]
    by_cases hts : (decide (t ∈ C) || decide (t = s)) = true
    · rw [ite_eq_left hts]; simpa using h1
    · rw [ite_eq_right hts, List.nodup_append]
      refine ⟨h1, List.nodup_singleton t, fun z hz1 w hwt heq => ?_⟩
      rw [heq, List.mem_singleton.mp hwt] at hz1
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hts
      rcases List.mem_append.mp hz1 with hzC | hzs
      · exact hts.1 hzC
      · split_ifs at hzs
        · simp at hzs
        · exact hts.2 (List.mem_singleton.mp hzs)
  have hcHat_len : cHatL.length ≤ C.length + 2 := by
    simp only [cHatL, List.length_append]
    have h1 : (if decide (s ∈ C) then ([] : List ℕ) else [s]).length ≤ 1 := by split_ifs <;> simp
    have h2 : (if decide (t ∈ C) || decide (t = s) then ([] : List ℕ) else [t]).length ≤ 1 := by
      split_ifs <;> simp
    omega
  have hcHat_set : {z : {w // w ∈ G.vertices} | z.1 ∈ cHatL} = cHat {z | z.1 ∈ C} s₀ t₀ := by
    ext z; simp only [mem_cHat_iff, hcHat_iff, Subtype.ext_iff]; rfl
  let B (b : ℕ) : Bool :=
    if hk : kE = 0 then false
    else
      let idx := b / kE; let j := b % kE
      if hidx : idx < cHatL.length then
        decide ((j : ℕ∞) < deltaOfPath G.induced p ⟨cHatL[idx],
          hcHat_V _ (List.getElem_mem hidx)⟩)
      else false
  let mask := (List.range (cHatL.length * kE)).foldl
    (fun acc b => if B b then acc + 2 ^ b else acc) 0
  obtain ⟨hmask_lt0, hmask_bit⟩ := sum_two_pow_spec (cHatL.length * kE) B
  have hmask_lt : mask < 2 ^ ((C.length + 2) * kE) :=
    hmask_lt0.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right kE hcHat_len))
  have hdelta_eq : ∀ z (hz : z ∈ cHatL),
      (dpDeltaVal cHatL mask kE s t z : ℕ∞) = deltaOfPath G.induced p ⟨z, hcHat_V z hz⟩ := by
    intro z hz
    have hle_k : deltaOfPath G.induced p ⟨z, hcHat_V z hz⟩ ≤ (kE : ℕ∞) := by
      obtain ⟨w, hwp, hdw⟩ := hasEccentricityLe_iff.mp hecc ⟨z, hcHat_V z hz⟩
      rw [deltaOfPath_eq_edistSet, edistSet_eq_iInf]
      exact (biInf_le (fun y => G.induced.edist ⟨z, hcHat_V z hz⟩ y) hwp).trans hdw
    rw [dpDeltaVal_eq]
    by_cases hzst : z = s ∨ z = t
    · simp only [Bool.or_eq_true, decide_eq_true_eq, hzst, ↓reduceIte, Nat.cast_zero]
      have hzP : (⟨z, hcHat_V z hz⟩ : {w // w ∈ G.vertices}) ∈ p.support := by
        rcases hzst with rfl | rfl
        · exact Walk.start_mem_support p
        · exact Walk.end_mem_support p
      exact (deltaOfPath_eq_zero_of_mem hzP).symm
    · push Not at hzst
      simp only [decide_eq_false hzst.1, decide_eq_false hzst.2, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      have hidx_find : ((cHatL.zipIdx.find? fun q => decide (q.1 = z)).map Prod.snd).getD 0 =
          cHatL.idxOf z := by
        have hgen : ∀ (l : List ℕ) (k : ℕ), l.Nodup → z ∈ l →
            (((l.zipIdx k).find? fun q => decide (q.1 = z)).map Prod.snd).getD 0 =
              k + l.idxOf z := by
          intro l; induction l with
          | nil => intro _ _ h; simp at h
          | cons a as ih =>
            intro k hnd hmem
            simp only [List.zipIdx_cons, List.find?_cons]
            by_cases haz : a = z
            · subst haz; simp
            · simp only [decide_eq_false haz, List.idxOf_cons_ne _ haz]
              have := ih (k + 1) (List.nodup_cons.mp hnd).2
                ((List.mem_cons.mp hmem).resolve_left (Ne.symm haz))
              omega
        simpa using hgen cHatL 0 hcHat_nd hz
      rw [hidx_find]
      set idx := cHatL.idxOf z
      have hidx_lt : idx < cHatL.length := List.idxOf_lt_length_of_mem hz
      have hget : cHatL[idx] = z := List.getElem_idxOf hidx_lt
      obtain ⟨w₀, hw₀_fin, hw₀_min⟩ := p.support.toFinset.exists_min_image
        (fun y => G.induced.edist ⟨z, hcHat_V z hz⟩ y) ⟨s₀, by simp⟩
      have hw₀P : w₀ ∈ p.support := List.mem_toFinset.mp hw₀_fin
      have hdel_eq : deltaOfPath G.induced p ⟨z, hcHat_V z hz⟩ =
          (G.induced.dist ⟨z, hcHat_V z hz⟩ w₀ : ℕ∞) := by
        rw [SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
          deltaOfPath_eq_edistSet, edistSet_eq_iInf]
        exact le_antisymm (biInf_le (fun y => G.induced.edist ⟨z, hcHat_V z hz⟩ y) hw₀P)
          (le_iInf fun y => le_iInf fun hy => hw₀_min y (List.mem_toFinset.mpr hy))
      rw [hdel_eq] at hle_k ⊢
      have hd_le_kE : G.induced.dist ⟨z, hcHat_V z hz⟩ w₀ ≤ kE := Nat.cast_le.mp hle_k
      have hfilt : ((List.range kE).filter fun j => mask.testBit (idx * kE + j)).length =
          G.induced.dist ⟨z, hcHat_V z hz⟩ w₀ := by
        by_cases hk0 : kE = 0
        · rw [hk0] at hd_le_kE ⊢; simp; omega
        · have hkpos : 0 < kE := Nat.pos_of_ne_zero hk0
          have hpred : ∀ j ∈ List.range kE,
              mask.testBit (idx * kE + j) =
                decide (j < G.induced.dist ⟨z, hcHat_V z hz⟩ w₀) := by
            intro j hj
            have hjlt : j < kE := List.mem_range.mp hj
            have hblt : idx * kE + j < cHatL.length * kE := by
              calc idx * kE + j < idx * kE + kE := by omega
                _ = (idx + 1) * kE := by ring
                _ ≤ cHatL.length * kE := Nat.mul_le_mul_right kE (by omega)
            rw [hmask_bit _ hblt]
            simp only [B, hk0, ↓reduceDIte]
            have hdiv : (idx * kE + j) / kE = idx := by
              rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hjlt, add_zero]
            have hmod : (idx * kE + j) % kE = j := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
            simp only [hdiv, hmod, hidx_lt, ↓reduceDIte, hget, hdel_eq, Nat.cast_lt]
          have hfeq : (List.range kE).filter (fun j => mask.testBit (idx * kE + j)) =
              List.range (G.induced.dist ⟨z, hcHat_V z hz⟩ w₀) := by
            rw [List.filter_congr hpred]
            have hgen : ∀ n m, m ≤ n →
                (List.range n).filter (fun j => decide (j < m)) = List.range m := by
              intro n; induction n with
              | zero => intro m hm; rw [Nat.le_zero.mp hm]; rfl
              | succ n ih =>
                intro m hm; rw [List.range_succ, List.filter_append]
                rcases lt_or_eq_of_le hm with hlt | rfl
                · rw [ih m (by omega)]; simp [show ¬(n < m) by omega]
                · rw [List.range_succ, List.filter_congr (fun j hj =>
                    decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hj))),
                    List.filter_true]
                  simp
            exact hgen kE _ hd_le_kE
          rw [hfeq, List.length_range]
      rw [hfilt]
  have hest_eq : ∀ v : {w // w ∈ G.vertices},
      (dpEstDist G cHatL mask kE s t v.1 : ℕ∞) =
        estDist G.induced (deltaOfPath G.induced p) v (cHat {z | z.1 ∈ C} s₀ t₀) := by
    intro v
    have hs_cHat : s ∈ cHatL := (hcHat_iff s).mpr (Or.inr (Or.inl rfl))
    obtain ⟨hle, z₀, hz₀, heq₀⟩ :=
      dpEstDist_spec (mask := mask) (kE := kE) (t := t) hGconn hs_cHat v.2 hsV
    refine le_antisymm ?_ ?_
    · rw [estDist_eq_iInf]
      refine le_iInf fun z => le_iInf fun hz => ?_
      have hzL : z.1 ∈ cHatL := by rw [← hcHat_set] at hz; exact hz
      calc (dpEstDist G cHatL mask kE s t v.1 : ℕ∞)
          ≤ ((distNat G v.1 z.1 + dpDeltaVal cHatL mask kE s t z.1 : ℕ) : ℕ∞) :=
            Nat.cast_le.mpr (hle z.1 hzL)
        _ = G.induced.edist v z + deltaOfPath G.induced p z := by
            rw [Nat.cast_add, hdelta_eq z.1 hzL, distNat_eq_dist v.2 z.2 (hGconn _ _),
              SimpleGraph.Reachable.coe_dist_eq_edist (hGconn v z)]
    · rw [heq₀, Nat.cast_add, hdelta_eq z₀ hz₀,
        distNat_eq_dist v.2 (hcHat_V z₀ hz₀) (hGconn _ _),
        SimpleGraph.Reachable.coe_dist_eq_edist (hGconn v ⟨z₀, hcHat_V z₀ hz₀⟩),
        estDist_eq_iInf]
      exact biInf_le (fun z => G.induced.edist v z + deltaOfPath G.induced p z)
        (by rw [← hcHat_set]; exact hz₀)
  exact ⟨mask, hmask_lt, hcHat_V, hcHat_iff, hcHat_nd, hcHat_len, hcHat_set, hdelta_eq, hest_eq⟩

/-- Core structural properties of the ordered letter sequence `π` along shortest path `p`. -/
private lemma dpComplete_pi {G : Cslib.Complexity.Graph} (hGconn : G.induced.Connected)
    {C cHatL : List ℕ} {mask kE : ℕ} {s₀ t₀ : {v // v ∈ G.vertices}} {p : G.induced.Walk s₀ t₀}
    (hp_sp : IsShortestPath G.induced p)
    (hcHat_V : ∀ z ∈ cHatL, z ∈ G.vertices)
    (hcHat_iff : ∀ z, z ∈ cHatL ↔ z ∈ C ∨ z = s₀.1 ∨ z = t₀.1)
    (hcHat_nd : cHatL.Nodup)
    (hdelta_eq : ∀ z (hz : z ∈ cHatL),
      (dpDeltaVal cHatL mask kE s₀.1 t₀.1 z : ℕ∞) =
        deltaOfPath G.induced p ⟨z, hcHat_V z hz⟩) :
    let vs := G.distinctVertices
    let s := s₀.1; let t := t₀.1
    let L := cHatL.filter fun z => decide (dpDeltaVal cHatL mask kE s t z = 0)
    let π := (List.range vs.length).flatMap fun d => L.filter fun z => decide (distNat G s z = d)
    let pairs := π.zip π.tail
    let sumD := (pairs.map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0
    let π_p := (p.support.filter fun z => decide (z.1 ∈ cHatL)).map Subtype.val
    (∀ z, z ∈ L ↔ ∃ hz : z ∈ G.vertices, z ∈ cHatL ∧
      (⟨z, hz⟩ : {w // w ∈ G.vertices}) ∈ p.support) ∧
    π.Nodup ∧
    π.Pairwise (fun x y => distNat G s x < distNat G s y) ∧
    π = π_p ∧
    (decide (π.length = L.length) && decide (π.headD 0 = s) &&
      decide (π.getLastD 0 = t) && decide (sumD = distNat G s t) &&
      pairs.all fun pq => decide (1 ≤ distNat G pq.1 pq.2)) = true := by
  classical
  dsimp only
  set vs := G.distinctVertices
  set s := s₀.1; set t := t₀.1
  have hsV : s ∈ G.vertices := s₀.2
  have htV : t ∈ G.vertices := t₀.2
  have hs0 : (⟨s, hsV⟩ : {z // z ∈ G.vertices}) = s₀ := rfl
  have ht0 : (⟨t, htV⟩ : {z // z ∈ G.vertices}) = t₀ := rfl
  set L := cHatL.filter fun z => decide (dpDeltaVal cHatL mask kE s t z = 0)
  set π := (List.range vs.length).flatMap fun d => L.filter fun z => decide (distNat G s z = d)
  set pairs := π.zip π.tail
  set sumD := (pairs.map fun pq => distNat G pq.1 pq.2).foldl (· + ·) 0
  set π_p := (p.support.filter fun z => decide (z.1 ∈ cHatL)).map Subtype.val
  have hL_iff : ∀ z, z ∈ L ↔ ∃ hz : z ∈ G.vertices, z ∈ cHatL ∧
      (⟨z, hz⟩ : {w // w ∈ G.vertices}) ∈ p.support := fun z => by
    constructor
    · intro hzL
      obtain ⟨hzc, hdz⟩ := List.mem_filter.mp hzL
      have hd0 : deltaOfPath G.induced p ⟨z, hcHat_V z hzc⟩ = 0 := by
        rw [← hdelta_eq z hzc, decide_eq_true_eq.mp hdz, Nat.cast_zero]
      refine ⟨hcHat_V z hzc, hzc, ?_⟩
      obtain ⟨w, hw_fin, hw_min⟩ := p.support.toFinset.exists_min_image
        (fun y => G.induced.edist ⟨z, hcHat_V z hzc⟩ y) ⟨s₀, by simp⟩
      have hwP := List.mem_toFinset.mp hw_fin
      have hzw0 : G.induced.edist ⟨z, hcHat_V z hzc⟩ w = 0 := le_antisymm (by
        rw [← hd0, deltaOfPath_eq_edistSet, edistSet_eq_iInf]
        exact le_iInf fun y => le_iInf fun hy => hw_min y (List.mem_toFinset.mpr hy)) zero_le
      have hzeq : (⟨z, hcHat_V z hzc⟩ : {w // w ∈ G.vertices}) = w :=
        SimpleGraph.edist_eq_zero_iff.mp hzw0
      exact hzeq ▸ hwP
    · rintro ⟨hzV, hzc, hzP⟩
      refine List.mem_filter.mpr ⟨hzc, decide_eq_true ?_⟩
      have hd0 : deltaOfPath G.induced p ⟨z, hzV⟩ = 0 := deltaOfPath_eq_zero_of_mem hzP
      have := hdelta_eq z hzc; rw [hd0] at this; exact Nat.cast_eq_zero.mp this
  have hπ_nd : π.Nodup := by
    have hdisj : List.Pairwise (fun d₁ d₂ =>
        ∀ z ∈ L.filter (fun z => decide (distNat G s z = d₁)),
          z ∉ L.filter (fun z => decide (distNat G s z = d₂))) (List.range vs.length) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij z hz1 hz2
      have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hz1).2
      have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hz2).2
      simp only [List.getElem_range] at h1 h2; omega
    rw [List.nodup_flatMap]
    refine ⟨fun d _ => (hcHat_nd.filter _).filter _, ?_⟩
    exact hdisj.imp fun {d₁ d₂} h z hz1 hz2 => h z hz1 hz2
  have hπ_p_nd : π_p.Nodup := (hp_sp.isPath.support_nodup.filter _).map Subtype.val_injective
  have hπ_mem_iff : ∀ z, z ∈ π ↔ z ∈ π_p := fun z => by
    simp only [π, π_p, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨d, _, ⟨hzL, _⟩⟩
      obtain ⟨hzV, hzc, hzP⟩ := (hL_iff z).mp hzL
      exact ⟨⟨z, hzV⟩, ⟨hzP, hzc⟩, rfl⟩
    · rintro ⟨w, ⟨hwP, hwc⟩, rfl⟩
      have hwL : w.1 ∈ L := (hL_iff w.1).mpr ⟨w.2, hwc, hwP⟩
      have hd_lt : distNat G s w.1 < vs.length := by
        rw [distNat_eq_dist hsV w.2 (hGconn _ _), hs0,
          show (⟨w.1, w.2⟩ : {z // z ∈ G.vertices}) = w from rfl]
        obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hGconn s₀ w)
        have hnd := (isShortestPath_iff.mpr hq).isPath.support_nodup
        have hc := Finset.card_le_card (show
          (q.support.map Subtype.val).toFinset ⊆ vs.toFinset from fun y hy => by
          obtain ⟨y', _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
          exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr y'.2))
        rw [List.toFinset_card_of_nodup (hnd.map Subtype.val_injective),
          List.toFinset_card_of_nodup G.nodup_distinctVertices, List.length_map,
          Walk.length_support, hq] at hc
        change G.induced.dist s₀ w + 1 ≤ vs.length at hc
        omega
      exact ⟨distNat G s w.1, List.mem_range.mpr hd_lt, hwL, rfl⟩
  have hπ_pw : π.Pairwise (fun x y => distNat G s x < distNat G s y) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun d _ => ?_, ?_⟩
    · have hsub : (L.filter fun z => decide (distNat G s z = d)).length ≤ 1 := by
        by_contra hgt; push Not at hgt
        set fl := L.filter fun z => decide (distNat G s z = d)
        have hfl_nd : fl.Nodup := (hcHat_nd.filter _).filter _
        have hne : fl[0]'(by omega) ≠ fl[1]'(by omega) := fun heq => by
          have := (List.Nodup.getElem_inj_iff hfl_nd).mp heq; omega
        obtain ⟨h0L, h0d⟩ := List.mem_filter.mp (List.getElem_mem (by omega : 0 < fl.length))
        obtain ⟨h1L, h1d⟩ := List.mem_filter.mp (List.getElem_mem (by omega : 1 < fl.length))
        obtain ⟨hv0, _, hp0⟩ := (hL_iff _).mp h0L
        obtain ⟨hv1, _, hp1⟩ := (hL_iff _).mp h1L
        have hd0 := decide_eq_true_eq.mp h0d
        have hd1 := decide_eq_true_eq.mp h1d
        rw [distNat_eq_dist hsV hv0 (hGconn _ _), hs0] at hd0
        rw [distNat_eq_dist hsV hv1 (hGconn _ _), hs0] at hd1
        exact hne (congrArg Subtype.val (eq_of_mem_support_shortest_of_dist_eq hp_sp hp0 hp1
          (hd0.trans hd1.symm)))
      cases hfl : L.filter (fun z => decide (distNat G s z = d)) with
      | nil => exact List.Pairwise.nil
      | cons a as => cases as with
        | nil => simp
        | cons _ _ => simp [hfl] at hsub
    · exact List.pairwise_lt_range.imp fun {d₁ d₂} hlt x hx y hy => by
        rw [decide_eq_true_eq.mp (List.mem_filter.mp hx).2,
          decide_eq_true_eq.mp (List.mem_filter.mp hy).2]
        exact hlt
  have hπ_p_pw : π_p.Pairwise (fun x y => distNat G s x < distNat G s y) := by
    rw [List.pairwise_map]
    exact ((hp_sp.support_pairwise_dist_lt G.induced).filter _).imp fun {x y} hlt => by
      rwa [distNat_eq_dist hsV x.2 (hGconn _ _), distNat_eq_dist hsV y.2 (hGconn _ _), hs0]
  have hπ_eq : π = π_p :=
    ((List.perm_ext_iff_of_nodup hπ_nd hπ_p_nd).mpr hπ_mem_iff).eq_of_pairwise
      (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hπ_pw hπ_p_pw
  have hmem_π_p : ∀ j (hj : j < π.length), π[j] ∈ π_p := fun j hj => by
    rw [← hπ_eq]; exact List.getElem_mem hj
  have hπ_sub_p : (p.support.filter fun z => decide (z.1 ∈ cHatL)).Sublist p.support :=
    List.filter_sublist
  have hlen : π.length = L.length :=
    ((List.perm_ext_iff_of_nodup hπ_nd (show L.Nodup from hcHat_nd.filter _)).mpr
      fun z => by
        rw [hπ_mem_iff]; simp only [π_p, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨w, ⟨hwP, hwc⟩, hwz⟩ => hwz ▸ (hL_iff w.1).mpr ⟨w.2, hwc, hwP⟩,
          fun hzL => let ⟨hv, hc, hp⟩ := (hL_iff z).mp hzL; ⟨⟨z, hv⟩, ⟨hp, hc⟩, rfl⟩⟩).length_eq
  have hhead : π.headD 0 = s := by
    rw [hπ_eq]; dsimp only [π_p]
    rw [walk_support_eq_cons p, List.filter_cons,
      ite_eq_left (decide_eq_true ((hcHat_iff s).mpr (Or.inr (Or.inl rfl)))),
      List.map_cons]
    rfl
  have hlast : π.getLastD 0 = t := by
    rw [hπ_eq]
    have hne_f : (p.support.filter fun z => decide (z.1 ∈ cHatL)) ≠ [] := fun he => by
      have hm : t₀ ∈ p.support.filter (fun z => decide (z.1 ∈ cHatL)) :=
        List.mem_filter.mpr ⟨Walk.end_mem_support p,
          decide_eq_true ((hcHat_iff t).mpr (Or.inr (Or.inr rfl)))⟩
      simp [he] at hm
    have hrev : (p.support.filter fun z => decide (z.1 ∈ cHatL)).reverse =
        t₀ :: (p.reverse.support.tail.filter fun z => decide (z.1 ∈ cHatL)) := by
      rw [List.filter_reverse.symm, ← Walk.support_reverse, walk_support_eq_cons p.reverse,
        List.filter_cons, ite_eq_left (decide_eq_true ((hcHat_iff t).mpr (Or.inr (Or.inr rfl)))),
        List.tail_cons]
    have hgl : (p.support.filter fun z => decide (z.1 ∈ cHatL)).getLast hne_f = t₀ := by
      have h1 := List.head_reverse (l := p.support.filter fun z => decide (z.1 ∈ cHatL))
        (by simpa using hne_f)
      rw [← h1]; simp only [hrev, List.head_cons]
    have hne_m : π_p ≠ [] := fun h => hne_f (List.map_eq_nil_iff.mp h)
    rw [list_getLastD_eq_getLast hne_m 0]; dsimp only [π_p]; rw [List.getLast_map, hgl]
  have hpairs_pos : ∀ pq ∈ pairs, 1 ≤ distNat G pq.1 pq.2 := fun pq hpq => by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hpq
    simp only [pairs, List.length_zip, List.length_tail] at hi
    have hget' : pairs[i] = (π[i]'(by omega), π[i + 1]'(by omega)) := by
      simp [pairs, List.getElem_zip, List.getElem_tail]
    rw [← hget, hget']
    have hlt := (List.pairwise_iff_getElem.mp hπ_pw) i (i + 1) (by omega) (by omega) (by omega)
    obtain ⟨wa, _, hwa_e⟩ := List.mem_map.mp (hmem_π_p i (by omega))
    obtain ⟨wb, _, hwb_e⟩ := List.mem_map.mp (hmem_π_p (i + 1) (by omega))
    rw [← hwa_e, ← hwb_e] at hlt ⊢
    rw [distNat_eq_dist wa.2 wb.2 (hGconn _ _)]
    exact dist_pos_of_reachable_ne (hGconn wa wb)
      (fun h => by rw [congrArg Subtype.val h] at hlt; exact lt_irrefl _ hlt)
  have hsum : sumD = distNat G s t := by
    have hpair_eq : ∀ pq ∈ pairs, distNat G s pq.1 + distNat G pq.1 pq.2 = distNat G s pq.2 := by
      intro pq hpq
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hpq
      simp only [pairs, List.length_zip, List.length_tail] at hi
      have hget' : pairs[i] = (π[i]'(by omega), π[i + 1]'(by omega)) := by
        simp [pairs, List.getElem_zip, List.getElem_tail]
      rw [← hget, hget']
      have hsub2 : [π[i]'(by omega), π[i + 1]'(by omega)].Sublist π_p := by
        rw [← hπ_eq]
        have h1 : (π[i]'(by omega) :: π[i + 1]'(by omega) :: π.drop (i + 2)).Sublist π := by
          rw [← List.drop_eq_getElem_cons (by omega), ← List.drop_eq_getElem_cons (by omega)]
          exact List.drop_sublist i π
        exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).trans h1
      obtain ⟨wa, _, hwa_e⟩ := List.mem_map.mp (hmem_π_p i (by omega))
      obtain ⟨wb, _, hwb_e⟩ := List.mem_map.mp (hmem_π_p (i + 1) (by omega))
      have hsub2' : [wa.1, wb.1].Sublist π_p := by rw [hwa_e, hwb_e]; exact hsub2
      have hsub_p : [wa, wb].Sublist p.support := by
        have hsub_f : [wa, wb].Sublist (p.support.filter fun z => decide (z.1 ∈ cHatL)) := by
          obtain ⟨l', hl'sub, hl'map⟩ := List.sublist_map_iff.mp hsub2'
          cases l' with
          | nil => simp at hl'map
          | cons x xs => cases xs with
            | nil => simp at hl'map
            | cons y ys => cases ys with
              | cons _ _ => simp at hl'map
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl'map
                rw [← Subtype.ext hl'map.1, ← Subtype.ext hl'map.2] at hl'sub; exact hl'sub
        exact hsub_f.trans hπ_sub_p
      rw [← hwa_e, ← hwb_e, distNat_eq_dist hsV wa.2 (hGconn _ _),
        distNat_eq_dist wa.2 wb.2 (hGconn _ _), distNat_eq_dist hsV wb.2 (hGconn _ _), hs0]
      exact hp_sp.dist_add_dist_of_sublist_pair hsub_p
    have htele : ∀ (l : List ℕ) (hl : l ≠ []),
        (∀ pq ∈ l.zip l.tail, distNat G s pq.1 + distNat G pq.1 pq.2 = distNat G s pq.2) →
        distNat G s (l.head hl) + ((l.zip l.tail).map fun pq => distNat G pq.1 pq.2).sum =
          distNat G s (l.getLast hl) := by
      intro l; induction l with
      | nil => intro h0; exact (h0 rfl).elim
      | cons a xs ih =>
        intro _ h
        cases xs with
        | nil => simp
        | cons b ys =>
          have h1 := h (a, b) (by simp)
          dsimp only at h1
          have h2 := ih (List.cons_ne_nil b ys) (fun pq hpq =>
            h pq (by
              simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
              exact Or.inr hpq))
          simp only [List.head_cons, List.tail_cons, List.zip_cons_cons, List.map_cons,
            List.sum_cons, List.getLast_cons (List.cons_ne_nil b ys)] at h2 ⊢
          omega
    have hne_π : π ≠ [] := by
      rw [hπ_eq]; dsimp only [π_p]
      intro h; have he := List.map_eq_nil_iff.mp h
      have hm : s₀ ∈ p.support.filter (fun z => decide (z.1 ∈ cHatL)) :=
        List.mem_filter.mpr ⟨Walk.start_mem_support p,
          decide_eq_true ((hcHat_iff s).mpr (Or.inr (Or.inl rfl)))⟩
      simp [he] at hm
    have h0s : distNat G s (π.head hne_π) = 0 := by
      have hh : π.head hne_π = s := by
        revert hhead hne_π; cases π with
        | nil => intro _ h; exact (h rfl).elim
        | cons _ _ => intro h _; exact h
      rw [hh, distNat_eq_dist hsV hsV (hGconn _ _)]; simp
    have hlt' : π.getLast hne_π = t := by
      rw [← hlast]; exact (list_getLastD_eq_getLast hne_π 0).symm
    have ht0 := htele π hne_π hpair_eq
    rw [h0s, zero_add, hlt'] at ht0
    simpa [sumD, pairs, foldl_add_eq_sum] using ht0
  refine ⟨hL_iff, hπ_nd, hπ_pw, hπ_eq, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨hlen, hhead⟩, hlast⟩, hsum⟩, hpairs_pos⟩

/-- Every consecutive pair `(a, b)` in `π.zip π.tail` yields a true shortest-path segment of `p`
belonging to `dpCandSegs G cHatL a b` (with `seg` first for clean `.choose` projection). -/
private lemma dpComplete_true_segs {G : Cslib.Complexity.Graph} (hGconn : G.induced.Connected)
    {C cHatL : List ℕ} {s₀ t₀ : {v // v ∈ G.vertices}} {p : G.induced.Walk s₀ t₀}
    (hC_mod : IsModulator IsDisjointPaths G.induced {z | z.1 ∈ C})
    (hp_sp : IsShortestPath G.induced p)
    (hcHat_iff : ∀ z, z ∈ cHatL ↔ z ∈ C ∨ z = s₀.1 ∨ z = t₀.1)
    {π : List ℕ}
    (hπ_pw : π.Pairwise (fun x y => distNat G s₀.1 x < distNat G s₀.1 y))
    (hπ_eq : π = (p.support.filter fun z => decide (z.1 ∈ cHatL)).map Subtype.val) :
    let pairs := π.zip π.tail
    ∀ (i : ℕ) (hi : i < pairs.length),
      let a := (pairs[i]).1; let b := (pairs[i]).2
      ∃ (seg : List ℕ) (ha : a ∈ G.vertices) (hb : b ∈ G.vertices)
        (q : G.induced.Walk ⟨a, ha⟩ ⟨b, hb⟩),
        IsShortestPath G.induced q ∧
        (∀ w ∈ q.support, w ∈ p.support) ∧
        (∀ w ∈ q.support, w.1 ≠ a → w.1 ≠ b → w.1 ∉ cHatL) ∧
        seg ∈ dpCandSegs G cHatL a b ∧
        q.support.map Subtype.val = a :: seg ++ [b] ∧
        (∀ w, w ∈ seg ↔ ∃ hw, (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ q.support ∧ w ≠ a ∧ w ≠ b) ∧
        (∀ w ∈ p.support, G.induced.dist s₀ ⟨a, ha⟩ < G.induced.dist s₀ w →
          G.induced.dist s₀ w < G.induced.dist s₀ ⟨b, hb⟩ → w ∈ q.support) := by
  classical
  dsimp only
  set s := s₀.1
  have hsV : s ∈ G.vertices := s₀.2
  have hs0 : (⟨s, hsV⟩ : {z // z ∈ G.vertices}) = s₀ := rfl
  set pairs := π.zip π.tail
  set π_p := (p.support.filter fun z => decide (z.1 ∈ cHatL)).map Subtype.val
  set rem := G.distinctVertices.filter fun v => decide (v ∉ cHatL)
  have hmem_π_p : ∀ j (hj : j < π.length), π[j] ∈ π_p := fun j hj => by
    rw [← hπ_eq]; exact List.getElem_mem hj
  have hrem_Acyc : (G.induced.induce {x : {w // w ∈ G.vertices} | x.1 ∈ rem}).IsAcyclic := by
    refine (isDisjointPaths_iff_finite.mp (isModulator_iff.mp hC_mod)).1.comap
      ⟨fun x => ⟨x.1,
        fun hC => (decide_eq_true_eq.mp (List.mem_filter.mp x.2).2)
          ((hcHat_iff _).mpr (Or.inl hC))⟩,
        fun h => h⟩
      (fun x y h => by
        change (⟨x.1, _⟩ : {z : {w // w ∈ G.vertices} // z ∉ {z | z.1 ∈ C}}) = ⟨y.1, _⟩ at h
        exact Subtype.ext (Subtype.mk.inj h))
  intro i hi
  simp only [pairs, List.length_zip, List.length_tail] at hi
  have hget : pairs[i] = (π[i]'(by omega), π[i + 1]'(by omega)) := by
    simp [pairs, List.getElem_zip, List.getElem_tail]
  rw [hget]
  set a := π[i]'(by omega); set b := π[i + 1]'(by omega)
  obtain ⟨wa, hwa_f, hwa_e⟩ := List.mem_map.mp (hmem_π_p i (by omega))
  obtain ⟨wb, hwb_f, hwb_e⟩ := List.mem_map.mp (hmem_π_p (i + 1) (by omega))
  change wa.1 = a at hwa_e; change wb.1 = b at hwb_e
  have hwaP : wa ∈ p.support := (List.mem_filter.mp hwa_f).1
  have hwbP : wb ∈ p.support := (List.mem_filter.mp hwb_f).1
  have hd_ab : G.induced.dist s₀ wa < G.induced.dist s₀ wb := by
    have hlt := (List.pairwise_iff_getElem.mp hπ_pw) i (i + 1) (by omega) (by omega) (by omega)
    change distNat G s a < distNat G s b at hlt
    rwa [← hwa_e, ← hwb_e, distNat_eq_dist hsV wa.2 (hGconn _ _),
      distNat_eq_dist hsV wb.2 (hGconn _ _), hs0] at hlt
  have hwb_drop : wb ∈ (p.dropUntil wa hwaP).support := by
    by_contra hnb
    have hsp := congrArg Walk.support (Walk.take_spec p hwaP)
    rw [Walk.support_append] at hsp
    have hbt : wb ∈ (p.takeUntil wa hwaP).support := by
      rw [← hsp, List.mem_append] at hwbP
      exact hwbP.resolve_right (fun h => hnb (List.mem_of_mem_tail h))
    have := Walk.length_takeUntil_le_length (p.takeUntil wa hwaP) hbt
    rw [isShortestPath_iff.mp ((hp_sp.takeUntil hwaP).takeUntil hbt),
      isShortestPath_iff.mp (hp_sp.takeUntil hwaP)] at this; omega
  let q0 : G.induced.Walk wa wb := (p.dropUntil wa hwaP).takeUntil wb hwb_drop
  have hq0_sp : IsShortestPath G.induced q0 := (hp_sp.dropUntil hwaP).takeUntil hwb_drop
  have hq0_sub : ∀ w ∈ q0.support, w ∈ p.support := fun w hw =>
    Walk.support_dropUntil_subset_support p hwaP
      (Walk.support_takeUntil_subset_support _ hwb_drop hw)
  have hq0_int : ∀ w ∈ q0.support, w ≠ wa → w ≠ wb → w.1 ∉ cHatL := fun w hw hna hnb hwC => by
    have hw_π : w.1 ∈ π := by
      rw [hπ_eq]; exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hq0_sub w hw,
        decide_eq_true hwC⟩, rfl⟩
    have hsub_wa : [wa, w].Sublist p.support := by
      have hqw : [wa, w].Sublist q0.support := by
        rw [walk_support_eq_cons q0]
        exact List.Sublist.cons_cons wa (List.singleton_sublist.mpr (by
          rw [walk_support_eq_cons q0] at hw; exact (List.mem_cons.mp hw).resolve_left hna))
      have hqd : q0.support.Sublist (p.dropUntil wa hwaP).support := by
        rw [← congrArg Walk.support (Walk.take_spec (p.dropUntil wa hwaP) hwb_drop),
          Walk.support_append]
        exact List.sublist_append_left _ _
      have hdp : (p.dropUntil wa hwaP).support.Sublist p.support := by
        rw [← congrArg Walk.support (Walk.take_spec p hwaP), Walk.support_append]
        conv_lhs => rw [walk_support_eq_cons]
        exact (List.singleton_sublist.mpr (Walk.end_mem_support _)).append (List.Sublist.refl _)
      exact hqw.trans (hqd.trans hdp)
    have hsub_wb : [w, wb].Sublist p.support := by
      have hqw : [w, wb].Sublist q0.support := by
        have hsp3 := congrArg Walk.support (Walk.take_spec q0 hw)
        have h1 : [w].Sublist (q0.takeUntil w hw).support :=
          List.singleton_sublist.mpr (Walk.end_mem_support _)
        have h2 : [wb].Sublist (q0.dropUntil w hw).support.tail :=
          List.singleton_sublist.mpr (by
            have hm := Walk.end_mem_support (q0.dropUntil w hw)
            rw [walk_support_eq_cons] at hm; exact (List.mem_cons.mp hm).resolve_left hnb.symm)
        rw [← hsp3, Walk.support_append]; simpa using h1.append h2
      have hqd : q0.support.Sublist (p.dropUntil wa hwaP).support := by
        rw [← congrArg Walk.support (Walk.take_spec (p.dropUntil wa hwaP) hwb_drop),
          Walk.support_append]
        exact List.sublist_append_left _ _
      have hdp : (p.dropUntil wa hwaP).support.Sublist p.support := by
        rw [← congrArg Walk.support (Walk.take_spec p hwaP), Walk.support_append]
        conv_lhs => rw [walk_support_eq_cons]
        exact (List.singleton_sublist.mpr (Walk.end_mem_support _)).append (List.Sublist.refl _)
      exact hqw.trans (hqd.trans hdp)
    have h1 := hp_sp.dist_add_dist_of_sublist_pair hsub_wa
    have h2 := hp_sp.dist_add_dist_of_sublist_pair hsub_wb
    have hp1 := dist_pos_of_reachable_ne (hGconn wa w) hna.symm
    have hp2 := dist_pos_of_reachable_ne (hGconn w wb) hnb
    have hidx := List.idxOf_lt_length_of_mem hw_π
    have hgw : π[π.idxOf w.1] = w.1 := List.getElem_idxOf hidx
    have hlt1 : i < π.idxOf w.1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hna (Subtype.ext (by rw [← hgw]; simp only [heq]; exact hwa_e.symm))
      · have := (List.pairwise_iff_getElem.mp hπ_pw) (π.idxOf w.1) i hidx (by omega) hlt
        change distNat G s (π[π.idxOf w.1]) < distNat G s a at this
        rw [hgw, ← hwa_e, distNat_eq_dist hsV w.2 (hGconn _ _),
          distNat_eq_dist hsV wa.2 (hGconn _ _), hs0] at this
        change G.induced.dist s₀ w < G.induced.dist s₀ wa at this; omega
    have hlt2 : π.idxOf w.1 < i + 1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hnb (Subtype.ext (by rw [← hgw]; simp only [← heq]; exact hwb_e.symm))
      · have := (List.pairwise_iff_getElem.mp hπ_pw) (i + 1) (π.idxOf w.1) (by omega) hidx hlt
        change distNat G s b < distNat G s (π[π.idxOf w.1]) at this
        rw [hgw, ← hwb_e, distNat_eq_dist hsV wb.2 (hGconn _ _),
          distNat_eq_dist hsV w.2 (hGconn _ _), hs0] at this
        change G.induced.dist s₀ wb < G.induced.dist s₀ w at this; omega
    omega
  have haV : a ∈ G.vertices := hwa_e ▸ wa.2
  have hbV : b ∈ G.vertices := hwb_e ▸ wb.2
  let q : G.induced.Walk ⟨a, haV⟩ ⟨b, hbV⟩ := q0.copy (Subtype.ext hwa_e) (Subtype.ext hwb_e)
  have hq_sp : IsShortestPath G.induced q := by
    rw [isShortestPath_iff, Walk.length_copy, isShortestPath_iff.mp hq0_sp]
    exact congrArg₂ G.induced.dist (Subtype.ext hwa_e) (Subtype.ext hwb_e)
  have hq_supp_eq : q.support = q0.support := Walk.support_copy _ _ _
  have hab_ne : a ≠ b := fun h => by
    have heq : wa = wb := Subtype.ext (hwa_e.trans (h.trans hwb_e.symm))
    rw [heq] at hd_ab; exact lt_irrefl _ hd_ab
  obtain ⟨seg, hseg_in, hseg_supp, hseg_mem⟩ := mem_dpCandSegs_of_walk_pub hGconn hrem_Acyc
    haV hbV hab_ne hq_sp
    (fun w hw h1 h2 => hq0_int w (hq_supp_eq ▸ hw)
      (fun h => h1 (congrArg Subtype.val h |>.trans hwa_e))
      (fun h => h2 (congrArg Subtype.val h |>.trans hwb_e)))
  refine ⟨seg, haV, hbV, q, hq_sp, fun w hw => hq0_sub w (hq_supp_eq ▸ hw),
    fun w hw h1 h2 => hq0_int w (hq_supp_eq ▸ hw)
      (fun h => h1 (congrArg Subtype.val h |>.trans hwa_e))
      (fun h => h2 (congrArg Subtype.val h |>.trans hwb_e)),
    hseg_in, hseg_supp, hseg_mem, fun w hwP hlt1 hlt2 => ?_⟩
  rw [hq_supp_eq]
  have hw_drop : w ∈ (p.dropUntil wa hwaP).support := by
    by_contra hnw
    have hsp := congrArg Walk.support (Walk.take_spec p hwaP)
    rw [Walk.support_append] at hsp
    have hwt : w ∈ (p.takeUntil wa hwaP).support := by
      rw [← hsp, List.mem_append] at hwP
      exact hwP.resolve_right (fun h => hnw (List.mem_of_mem_tail h))
    have := Walk.length_takeUntil_le_length (p.takeUntil wa hwaP) hwt
    rw [isShortestPath_iff.mp ((hp_sp.takeUntil hwaP).takeUntil hwt),
      isShortestPath_iff.mp (hp_sp.takeUntil hwaP)] at this
    have : G.induced.dist s₀ wa = G.induced.dist s₀ ⟨a, haV⟩ := by
      congr 1; exact Subtype.ext hwa_e
    dsimp only at hlt1; omega
  by_contra hnw_seg
  have hsp := congrArg Walk.support (Walk.take_spec (p.dropUntil wa hwaP) hwb_drop)
  rw [Walk.support_append] at hsp
  have hw_after : w ∈ ((p.dropUntil wa hwaP).dropUntil wb hwb_drop).support := by
    rw [← hsp, List.mem_append] at hw_drop
    exact List.mem_of_mem_tail (hw_drop.resolve_left hnw_seg)
  have hlen_p : (p.takeUntil wa hwaP).length + q0.length +
      ((p.dropUntil wa hwaP).dropUntil wb hwb_drop).length = p.length := by
    have h1 := congrArg Walk.length (Walk.take_spec p hwaP)
    have h2 := congrArg Walk.length (Walk.take_spec (p.dropUntil wa hwaP) hwb_drop)
    simp only [Walk.length_append] at h1 h2; dsimp only [q0]; omega
  have hb_le : G.induced.dist s₀ wb ≤ (p.takeUntil wa hwaP).length + q0.length := by
    have h := G.induced.dist_le ((p.takeUntil wa hwaP).append q0)
    rwa [Walk.length_append] at h
  have hrest : G.induced.dist w t₀ ≤ ((p.dropUntil wa hwaP).dropUntil wb hwb_drop).length :=
    (G.induced.dist_le
      (((p.dropUntil wa hwaP).dropUntil wb hwb_drop).dropUntil w hw_after)).trans
      (Walk.length_dropUntil_le_length _ _)
  have htri := SimpleGraph.Reachable.dist_triangle_left (p.takeUntil w hwP).reachable t₀
  rw [isShortestPath_iff.mp hp_sp] at hlen_p
  have hwb_eq : G.induced.dist s₀ wb = G.induced.dist s₀ ⟨b, hbV⟩ := by
    congr 1; exact Subtype.ext hwb_e
  dsimp only at hlt2; omega

/-- Every vertex `w ∈ p.support` avoiding `cHatL` lies strictly between some consecutive pair in
`π.zip π.tail`. -/
private lemma dpComplete_cover_P {G : Cslib.Complexity.Graph} (hGconn : G.induced.Connected)
    {C cHatL : List ℕ} {s₀ t₀ : {v // v ∈ G.vertices}} {p : G.induced.Walk s₀ t₀}
    (hp_sp : IsShortestPath G.induced p)
    (hcHat_iff : ∀ z, z ∈ cHatL ↔ z ∈ C ∨ z = s₀.1 ∨ z = t₀.1)
    {π : List ℕ}
    (hπ_eq : π = (p.support.filter fun z => decide (z.1 ∈ cHatL)).map Subtype.val)
    (htrue_V : ∀ (i : ℕ) (hi : i < (π.zip π.tail).length),
      ((π.zip π.tail)[i]).1 ∈ G.vertices ∧ ((π.zip π.tail)[i]).2 ∈ G.vertices) :
    ∀ w ∈ p.support, w.1 ∉ cHatL →
      ∃ (i : ℕ) (hi : i < (π.zip π.tail).length),
        G.induced.dist s₀ ⟨((π.zip π.tail)[i]).1, (htrue_V i hi).1⟩ < G.induced.dist s₀ w ∧
        G.induced.dist s₀ w < G.induced.dist s₀ ⟨((π.zip π.tail)[i]).2, (htrue_V i hi).2⟩ := by
  classical
  set s := s₀.1; set t := t₀.1
  have hsV : s ∈ G.vertices := s₀.2
  have htV : t ∈ G.vertices := t₀.2
  have hs0 : (⟨s, hsV⟩ : {z // z ∈ G.vertices}) = s₀ := rfl
  have ht0 : (⟨t, htV⟩ : {z // z ∈ G.vertices}) = t₀ := rfl
  set pairs := π.zip π.tail
  set π_p := (p.support.filter fun z => decide (z.1 ∈ cHatL)).map Subtype.val
  have hmem_π_p : ∀ j (hj : j < π.length), π[j] ∈ π_p := fun j hj => by
    rw [← hπ_eq]; exact List.getElem_mem hj
  intro w hwP hw_notC
  have hs_π : s ∈ π := by
    rw [hπ_eq]; exact List.mem_map.mpr ⟨s₀, List.mem_filter.mpr
      ⟨Walk.start_mem_support p, decide_eq_true ((hcHat_iff s).mpr (Or.inr (Or.inl rfl)))⟩, rfl⟩
  have hπ_pos : 0 < π.length := List.length_pos_of_mem hs_π
  have h0s : π[0] = s := by
    have hhead : π.headD 0 = s := by
      rw [hπ_eq]; dsimp only [π_p]
      rw [walk_support_eq_cons p, List.filter_cons,
        ite_eq_left (decide_eq_true ((hcHat_iff s).mpr (Or.inr (Or.inl rfl)))),
        List.map_cons]
      rfl
    revert hhead hπ_pos; cases π with
    | nil => intro h _; simp at h
    | cons _ _ => intro _ h; exact h
  have hlast_t : π[π.length - 1]'(by omega) = t := by
    have hne_f : (p.support.filter fun z => decide (z.1 ∈ cHatL)) ≠ [] := fun he => by
      have hm : t₀ ∈ p.support.filter (fun z => decide (z.1 ∈ cHatL)) :=
        List.mem_filter.mpr ⟨Walk.end_mem_support p,
          decide_eq_true ((hcHat_iff t).mpr (Or.inr (Or.inr rfl)))⟩
      simp [he] at hm
    have hne_m : π_p ≠ [] := fun h => hne_f (List.map_eq_nil_iff.mp h)
    have hne_π : π ≠ [] := hπ_eq ▸ hne_m
    have hrev : (p.support.filter fun z => decide (z.1 ∈ cHatL)).reverse =
        t₀ :: (p.reverse.support.tail.filter fun z => decide (z.1 ∈ cHatL)) := by
      rw [List.filter_reverse.symm, ← Walk.support_reverse, walk_support_eq_cons p.reverse,
        List.filter_cons, ite_eq_left (decide_eq_true ((hcHat_iff t).mpr (Or.inr (Or.inr rfl)))),
        List.tail_cons]
    have hgl_f : (p.support.filter fun z => decide (z.1 ∈ cHatL)).getLast hne_f = t₀ := by
      have h1 := List.head_reverse (l := p.support.filter fun z => decide (z.1 ∈ cHatL))
        (by simpa using hne_f)
      rw [← h1]; simp only [hrev, List.head_cons]
    have hgl : π.getLast hne_π = t := by
      rw [← list_getLastD_eq_getLast hne_π 0, hπ_eq, list_getLastD_eq_getLast hne_m 0]
      dsimp only [π_p]; rw [List.getLast_map, hgl_f]
    rw [← List.getLast_eq_getElem hne_π, hgl]
  have hdist_π : ∀ (j : ℕ) (hj : j < π.length),
      ∃ z : {u // u ∈ G.vertices}, z.1 = π[j] ∧ z ∈ p.support := fun j hj => by
    obtain ⟨z, hz_f, hz_e⟩ := List.mem_map.mp (hmem_π_p j hj)
    exact ⟨z, hz_e, (List.mem_filter.mp hz_f).1⟩
  let S_lt := Finset.univ.filter fun j : Fin π.length => distNat G s (π[j.1]) < distNat G s w.1
  have hS_ne : S_lt.Nonempty := ⟨⟨0, hπ_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    dsimp only
    rw [h0s, distNat_eq_dist hsV hsV (hGconn _ _), distNat_eq_dist hsV w.2 (hGconn _ _),
      SimpleGraph.dist_self, hs0]
    exact dist_pos_of_reachable_ne (hGconn s₀ w)
      (fun h => hw_notC ((hcHat_iff w.1).mpr (Or.inr (Or.inl (congrArg Subtype.val h.symm)))))⟩⟩
  obtain ⟨j, hj_mem, hj_max⟩ := S_lt.exists_max_image (fun x : Fin π.length => x.1) hS_ne
  have hlt_j := (Finset.mem_filter.mp hj_mem).2
  have hj_lt : j.1 < π.length - 1 := by
    by_contra hge
    have hjeq : j.1 = π.length - 1 := by omega
    have hdw_le : G.induced.dist s₀ w ≤ G.induced.dist s₀ t₀ := by
      have := Walk.length_takeUntil_le_length p hwP
      rw [isShortestPath_iff.mp (hp_sp.takeUntil hwP), isShortestPath_iff.mp hp_sp] at this
      exact this
    have hjt : π[j.1] = t := by simp only [hjeq, hlast_t]
    rw [hjt, distNat_eq_dist hsV htV (hGconn _ _),
      distNat_eq_dist hsV w.2 (hGconn _ _), hs0, ht0,
      show (⟨w.1, w.2⟩ : {z // z ∈ G.vertices}) = w from rfl] at hlt_j
    omega
  have hi_pairs : j.1 < pairs.length := by simp [pairs]; omega
  have hget : pairs[j.1] = (π[j.1], π[j.1 + 1]'(by omega)) := by
    simp [pairs, List.getElem_zip, List.getElem_tail]
  have hgt_next : distNat G s w.1 < distNat G s (π[j.1 + 1]'(by omega)) := by
    obtain ⟨z, hz_e, hzP⟩ := hdist_π (j.1 + 1) (by omega)
    have hne_w : z ≠ w := fun h => hw_notC (by
      obtain ⟨z', hz'f, hz'e⟩ := List.mem_map.mp (hmem_π_p (j.1 + 1) (by omega))
      have : z' = w := by rw [← h]; exact Subtype.ext (hz'e.trans hz_e.symm)
      exact this ▸ decide_eq_true_eq.mp (List.mem_filter.mp hz'f).2)
    have hnot_lt : ¬(distNat G s (π[j.1 + 1]'(by omega)) < distNat G s w.1) := fun hlt => by
      have hle := hj_max ⟨j.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      dsimp only at hle; omega
    have hne_d : distNat G s (π[j.1 + 1]'(by omega)) ≠ distNat G s w.1 := fun h => by
      rw [← hz_e, distNat_eq_dist hsV z.2 (hGconn _ _),
        distNat_eq_dist hsV w.2 (hGconn _ _), hs0] at h
      exact hne_w (eq_of_mem_support_shortest_of_dist_eq hp_sp hzP hwP h)
    omega
  refine ⟨j.1, hi_pairs, ?_, ?_⟩
  · have ha_eq : (pairs[j.1]).1 = π[j.1] := by rw [hget]
    rw [← hs0, ← distNat_eq_dist hsV _ (hGconn _ _), ← distNat_eq_dist hsV w.2 (hGconn _ _), ha_eq]
    exact hlt_j
  · have hb_eq : (pairs[j.1]).2 = π[j.1 + 1]'(by omega) := by rw [hget]
    rw [← hs0, ← distNat_eq_dist hsV w.2 (hGconn _ _), ← distNat_eq_dist hsV _ (hGconn _ _), hb_eq]
    exact hgt_next

/-- Every true segment `seg_i` survives `dpFilteredSegs` and is uniquely forced whenever any
surviving candidate segment contains two `kE + 1` vertices. -/
private lemma dpComplete_seg_in_filt {G : Cslib.Complexity.Graph} (hGconn : G.induced.Connected)
    {C cHatL : List ℕ} {mask kE : ℕ} {s₀ t₀ : {v // v ∈ G.vertices}} {p : G.induced.Walk s₀ t₀}
    (hC_mod : IsModulator IsDisjointPaths G.induced {z | z.1 ∈ C})
    (hp_sp : IsShortestPath G.induced p)
    (hecc : HasEccentricityLe G.induced {x | x ∈ p.support} kE)
    (hcHat_set : {z : {w // w ∈ G.vertices} | z.1 ∈ cHatL} = cHat {z | z.1 ∈ C} s₀ t₀)
    (hest_eq : ∀ v : {w // w ∈ G.vertices},
      (dpEstDist G cHatL mask kE s₀.1 t₀.1 v.1 : ℕ∞) =
        estDist G.induced (deltaOfPath G.induced p) v (cHat {z | z.1 ∈ C} s₀ t₀))
    {π : List ℕ}
    (hπ_pw : π.Pairwise (fun x y => distNat G s₀.1 x < distNat G s₀.1 y))
    (hπ_cHat : ∀ z ∈ π, z ∈ cHatL)
    {i : ℕ} (hi : i < (π.zip π.tail).length)
    {seg_i : List ℕ} {ha : ((π.zip π.tail)[i]).1 ∈ G.vertices}
    {hb : ((π.zip π.tail)[i]).2 ∈ G.vertices}
    {q_i : G.induced.Walk ⟨((π.zip π.tail)[i]).1, ha⟩ ⟨((π.zip π.tail)[i]).2, hb⟩}
    (hqi_sp : IsShortestPath G.induced q_i)
    (hqi_sub : ∀ w ∈ q_i.support, w ∈ p.support)
    (hqi_int : ∀ w ∈ q_i.support,
      w.1 ≠ ((π.zip π.tail)[i]).1 → w.1 ≠ ((π.zip π.tail)[i]).2 → w.1 ∉ cHatL)
    (hseg_in : seg_i ∈ dpCandSegs G cHatL ((π.zip π.tail)[i]).1 ((π.zip π.tail)[i]).2)
    (hseg_supp : q_i.support.map Subtype.val =
      ((π.zip π.tail)[i]).1 :: seg_i ++ [((π.zip π.tail)[i]).2])
    (hseg_mem : ∀ w, w ∈ seg_i ↔
      ∃ hw, (⟨w, hw⟩ : {v // v ∈ G.vertices}) ∈ q_i.support ∧
        w ≠ ((π.zip π.tail)[i]).1 ∧ w ≠ ((π.zip π.tail)[i]).2)
    (hqi_between : ∀ w ∈ p.support,
      G.induced.dist s₀ ⟨((π.zip π.tail)[i]).1, ha⟩ < G.induced.dist s₀ w →
      G.induced.dist s₀ w < G.induced.dist s₀ ⟨((π.zip π.tail)[i]).2, hb⟩ → w ∈ q_i.support) :
    let a := ((π.zip π.tail)[i]).1; let b := ((π.zip π.tail)[i]).2
    seg_i ∈ dpFilteredSegs G cHatL mask kE s₀.1 t₀.1 a b ∧
    (∀ s' ∈ (dpCandSegs G cHatL a b).filter (fun s' =>
        ((dpCandSegs G cHatL a b).flatten.filter fun u =>
            decide (dpEstDist G cHatL mask kE s₀.1 t₀.1 u = kE + 1)).all
          (fun u => s'.any fun w => decide (distNat G u w ≤ kE))),
      2 ≤ (s'.filter fun u =>
        decide (dpEstDist G cHatL mask kE s₀.1 t₀.1 u = kE + 1)).length →
      s' = seg_i) := by
  classical
  dsimp only
  set s := s₀.1; set t := t₀.1
  have hsV : s ∈ G.vertices := s₀.2
  have hs0 : (⟨s, hsV⟩ : {z // z ∈ G.vertices}) = s₀ := rfl
  set pairs := π.zip π.tail
  set a := (pairs[i]).1; set b := (pairs[i]).2
  have hga : a = π[i]'(by simp [pairs] at hi; omega) := by simp [a, pairs, List.getElem_zip]
  have hgb : b = π[i + 1]'(by simp [pairs] at hi; omega) := by
    simp [b, pairs, List.getElem_zip, List.getElem_tail]
  have haP : (⟨a, ha⟩ : {w // w ∈ G.vertices}) ∈ p.support :=
    hqi_sub _ (Walk.start_mem_support q_i)
  have hbP : (⟨b, hb⟩ : {w // w ∈ G.vertices}) ∈ p.support :=
    hqi_sub _ (Walk.end_mem_support q_i)
  have haC : (⟨a, ha⟩ : {w // w ∈ G.vertices}) ∈ cHat {z | z.1 ∈ C} s₀ t₀ := by
    rw [← hcHat_set]; exact hπ_cHat a (hga ▸ List.getElem_mem _)
  have hbC : (⟨b, hb⟩ : {w // w ∈ G.vertices}) ∈ cHat {z | z.1 ∈ C} s₀ t₀ := by
    rw [← hcHat_set]; exact hπ_cHat b (hgb ▸ List.getElem_mem _)
  have hlt_ab : distNat G s a < distNat G s b := by
    simp only [pairs, List.length_zip, List.length_tail] at hi
    have hlt := (List.pairwise_iff_getElem.mp hπ_pw) i (i + 1) (by omega) (by omega) (by omega)
    rwa [← hga, ← hgb] at hlt
  have hd_ab : G.induced.dist s₀ ⟨a, ha⟩ ≤ G.induced.dist s₀ ⟨b, hb⟩ := by
    rw [distNat_eq_dist hsV ha (hGconn _ _), distNat_eq_dist hsV hb (hGconn _ _), hs0] at hlt_ab
    omega
  have hd1_ab : 1 ≤ distNat G a b := by
    rw [distNat_eq_dist ha hb (hGconn _ _)]
    exact dist_pos_of_reachable_ne (hGconn _ _) fun h => by
      have hab_eq : a = b := congrArg Subtype.val h
      rw [hab_eq] at hlt_ab; exact lt_irrefl _ hlt_ab
  have hqi_int' : ∀ w ∈ q_i.support, w ≠ ⟨a, ha⟩ → w ≠ ⟨b, hb⟩ →
      w ∉ cHat {z | z.1 ∈ C} s₀ t₀ := fun w hw h1 h2 => by
    rw [← hcHat_set]; exact hqi_int w hw (fun h => h1 (Subtype.ext h))
      (fun h => h2 (Subtype.ext h))
  have hseg_surv : seg_i ∈ (dpCandSegs G cHatL a b).filter (fun s' =>
      ((dpCandSegs G cHatL a b).flatten.filter fun u =>
          decide (dpEstDist G cHatL mask kE s t u = kE + 1)).all
        (fun u => s'.any fun w => decide (distNat G u w ≤ kE))) := by
    refine List.mem_filter.mpr ⟨hseg_in, List.all_eq_true.mpr fun u hu => ?_⟩
    obtain ⟨hu_fl, hu_est⟩ := List.mem_filter.mp hu
    obtain ⟨s₀', hs₀'_in, hu_s₀'⟩ := List.mem_flatten.mp hu_fl
    obtain ⟨q', hq'_sp, _, _, hq'_mem⟩ := walk_of_mem_dpCandSegs hGconn ha hb hd1_ab hs₀'_in
    obtain ⟨huV, hu_q', _, _⟩ := (hq'_mem u).mp hu_s₀'
    obtain ⟨u', hu'_fin, hu'_min⟩ := p.support.toFinset.exists_min_image
      (fun y => G.induced.edist ⟨u, huV⟩ y) ⟨s₀, by simp⟩
    have hu'P := List.mem_toFinset.mp hu'_fin
    have hmin_u : G.induced.edist ⟨u, huV⟩ u' =
        edistSet G.induced ⟨u, huV⟩ {y | y ∈ p.support} := by
      rw [edistSet_eq_iInf]
      exact le_antisymm (le_iInf fun y => le_iInf fun hy => hu'_min y (List.mem_toFinset.mpr hy))
        (biInf_le (fun y => G.induced.edist ⟨u, huV⟩ y) hu'P)
    have hest_u : estDist G.induced (deltaOfPath G.induced p) ⟨u, huV⟩
        (cHat {z | z.1 ∈ C} s₀ t₀) = (kE + 1 : ℕ∞) := by
      rw [← hest_eq ⟨u, huV⟩, decide_eq_true_eq.mp hu_est]; norm_cast
    have ⟨hgt1, hlt2⟩ := disjoint_paths_est_plus_one_sat_same_segment hp_sp hecc
      haP hbP haC hbC hd_ab hq'_sp hu_q' hu'P hmin_u hest_u
    have hu'_q : u' ∈ q_i.support := hqi_between u' hu'P hgt1 hlt2
    have hu'_ne_a : u'.1 ≠ a := fun h => by
      have hu'a : u' = ⟨a, ha⟩ := Subtype.ext h; rw [hu'a] at hgt1; exact lt_irrefl _ hgt1
    have hu'_ne_b : u'.1 ≠ b := fun h => by
      have hu'b : u' = ⟨b, hb⟩ := Subtype.ext h; rw [hu'b] at hlt2; exact lt_irrefl _ hlt2
    have hu'_seg : u'.1 ∈ seg_i := (hseg_mem u'.1).mpr ⟨u'.2, hu'_q, hu'_ne_a, hu'_ne_b⟩
    have hdu_kE : distNat G u u'.1 ≤ kE := by
      obtain ⟨y, hyP, hdy⟩ := hasEccentricityLe_iff.mp hecc ⟨u, huV⟩
      have hle : G.induced.edist ⟨u, huV⟩ u' ≤ (kE : ℕ∞) :=
        hmin_u.trans_le (by
          rw [edistSet_eq_iInf]
          exact (biInf_le (fun z => G.induced.edist ⟨u, huV⟩ z) hyP).trans hdy)
      rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
        ← distNat_eq_dist huV u'.2 (hGconn _ _)] at hle
      exact Nat.cast_le.mp hle
    exact List.any_eq_true.mpr ⟨u'.1, hu'_seg, decide_eq_true hdu_kE⟩
  have hnec_eq : ∀ s' ∈ (dpCandSegs G cHatL a b).filter (fun s' =>
      ((dpCandSegs G cHatL a b).flatten.filter fun u =>
          decide (dpEstDist G cHatL mask kE s t u = kE + 1)).all
        (fun u => s'.any fun w => decide (distNat G u w ≤ kE))),
      2 ≤ (s'.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length →
      s' = seg_i := by
    intro s' hs'_surv hlen2
    obtain ⟨q', hq'_sp, hq'_supp, hq'_int, hq'_mem⟩ :=
      walk_of_mem_dpCandSegs hGconn ha hb hd1_ab (List.mem_filter.mp hs'_surv).1
    have hnd_s' : s'.Nodup := by
      have h1 : (q'.support.map Subtype.val).Nodup :=
        hq'_sp.isPath.support_nodup.map Subtype.val_injective
      rw [hq'_supp, List.cons_append, List.nodup_cons] at h1
      exact (List.nodup_append.mp h1.2).1
    set fl := s'.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)
    have hfl_nd : fl.Nodup := hnd_s'.filter _
    have hne_01 : fl[0]'(by omega) ≠ fl[1]'(by omega) := fun heq => by
      have := (List.Nodup.getElem_inj_iff hfl_nd).mp heq; omega
    obtain ⟨h0s', h0e⟩ := List.mem_filter.mp (List.getElem_mem (by omega : 0 < fl.length))
    obtain ⟨h1s', h1e⟩ := List.mem_filter.mp (List.getElem_mem (by omega : 1 < fl.length))
    obtain ⟨hv0, hq0, _, _⟩ := (hq'_mem _).mp h0s'
    obtain ⟨hv1, hq1, _, _⟩ := (hq'_mem _).mp h1s'
    have hest0 : estDist G.induced (deltaOfPath G.induced p) ⟨_, hv0⟩
        (cHat {z | z.1 ∈ C} s₀ t₀) = (kE + 1 : ℕ∞) := by
      rw [← hest_eq ⟨_, hv0⟩, decide_eq_true_eq.mp h0e]; norm_cast
    have hest1 : estDist G.induced (deltaOfPath G.induced p) ⟨_, hv1⟩
        (cHat {z | z.1 ∈ C} s₀ t₀) = (kE + 1 : ℕ∞) := by
      rw [← hest_eq ⟨_, hv1⟩, decide_eq_true_eq.mp h1e]; norm_cast
    have hq'_int' : ∀ w ∈ q'.support, w ≠ ⟨a, ha⟩ → w ≠ ⟨b, hb⟩ →
        w ∉ cHat {z | z.1 ∈ C} s₀ t₀ := fun w hw h1 h2 => by
      rw [← hcHat_set]; exact hq'_int w hw (fun h => h1 (Subtype.ext h))
        (fun h => h2 (Subtype.ext h))
    have hq_eq := disjoint_paths_two_est_plus_one_eq_true_segment hC_mod hp_sp hecc
      haP hbP haC hbC hd_ab hqi_sp hqi_sub hqi_int' hq'_sp hq'_int'
      (fun h => hne_01 (congrArg Subtype.val h)) hq0 hq1 hest0 hest1
    have hlist : a :: s' ++ [b] = a :: seg_i ++ [b] := by rw [← hq'_supp, ← hseg_supp, hq_eq]
    exact List.append_cancel_right (List.cons.inj hlist).2
  refine ⟨?_, hnec_eq⟩
  rw [dpFilteredSegs_eq]; dsimp only
  set cands := dpCandSegs G cHatL a b
  set K := cands.flatten.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)
  set surv := cands.filter fun s' => K.all fun u => s'.any fun w => decide (distNat G u w ≤ kE)
  set nec := surv.filter fun s' =>
    decide (2 ≤ (s'.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length)
  cases hnec : nec with
  | nil => exact hseg_surv
  | cons s0 rest =>
    have hs0_eq : s0 = seg_i := by
      have hm := List.mem_filter.mp (hnec ▸ List.mem_cons_self)
      exact hnec_eq s0 hm.1 (decide_eq_true_eq.mp hm.2)
    have hall : (s0 :: rest).all (fun s' => decide (s' = s0)) = true :=
      List.all_eq_true.mpr fun s' hs' => by
        have hm := List.mem_filter.mp (hnec ▸ hs')
        exact decide_eq_true ((hnec_eq s' hm.1 (decide_eq_true_eq.mp hm.2)).trans hs0_eq.symm)
    dsimp only; rw [hall]; simp [hs0_eq]

/-- Final assembly of the inner `(s, t)` check of `dpCheckTuple_complete`: given `piOk = true` and
all structural properties of `cHatL`, `mask`, `π`, prove `bigOk`, `|U| ≤ 2(|π|-1)`,
`|R| ≤ 2|C|+2`, and `cscBoolOfPad ⟨R, cscGroups⟩ pad = true`. -/
private lemma dpComplete_body {G : Cslib.Complexity.Graph} (hGconn : G.induced.Connected)
    {C cHatL : List ℕ} {mask kE pad : ℕ}
    {s₀ t₀ : {v // v ∈ G.vertices}} {p : G.induced.Walk s₀ t₀}
    (hC_mod : IsModulator IsDisjointPaths G.induced {z | z.1 ∈ C})
    (hpad : 2 ^ (2 * C.length + 2) ≤ pad)
    (hp_sp : IsShortestPath G.induced p)
    (hecc : HasEccentricityLe G.induced {x | x ∈ p.support} kE)
    (hcHat_V : ∀ z ∈ cHatL, z ∈ G.vertices)
    (hcHat_iff : ∀ z, z ∈ cHatL ↔ z ∈ C ∨ z = s₀.1 ∨ z = t₀.1)
    (hcHat_nd : cHatL.Nodup)
    (hcHat_len : cHatL.length ≤ C.length + 2)
    (hcHat_set : {z : {w // w ∈ G.vertices} | z.1 ∈ cHatL} = cHat {z | z.1 ∈ C} s₀ t₀)
    (hdelta_eq : ∀ z (hz : z ∈ cHatL),
      (dpDeltaVal cHatL mask kE s₀.1 t₀.1 z : ℕ∞) =
        deltaOfPath G.induced p ⟨z, hcHat_V z hz⟩)
    (hest_eq : ∀ v : {w // w ∈ G.vertices},
      (dpEstDist G cHatL mask kE s₀.1 t₀.1 v.1 : ℕ∞) =
        estDist G.induced (deltaOfPath G.induced p) v (cHat {z | z.1 ∈ C} s₀ t₀)) :
    let vs := G.distinctVertices
    let s := s₀.1; let t := t₀.1
    let L := cHatL.filter fun z => decide (dpDeltaVal cHatL mask kE s t z = 0)
    let π := (List.range vs.length).flatMap fun d => L.filter fun z => decide (distNat G s z = d)
    let pairs := π.zip π.tail
    let rawGroups := pairs.map fun pq => dpCandSegs G cHatL pq.1 pq.2
    let filtGroups := pairs.map fun pq => dpFilteredSegs G cHatL mask kE s t pq.1 pq.2
    let bigOk := vs.all fun v =>
      !decide (kE + 1 < dpEstDist G cHatL mask kE s t v) ||
      filtGroups.any fun grp => decide (grp.length = 1) && grp.any fun seg => decide (v ∈ seg)
    let U := vs.filter fun v =>
      decide (v ∉ cHatL) && decide (dpEstDist G cHatL mask kE s t v = kE + 1) &&
      !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg))
    let R_cHat := cHatL.filter fun z =>
      decide (z ∉ L) && L.all fun l => decide (dpDeltaVal cHatL mask kE s t z < distNat G z l)
    let R := R_cHat ++ U
    let cscGroups := filtGroups.map fun grp =>
      grp.map fun seg =>
        (R_cHat.filter fun z => seg.any fun w =>
          decide (distNat G z w ≤ dpDeltaVal cHatL mask kE s t z)) ++
        (U.filter fun v => seg.any fun w => decide (distNat G v w ≤ kE))
    bigOk = true ∧ U.length ≤ 2 * (π.length - 1) ∧ R.length ≤ 2 * C.length + 2 ∧
      cscBoolOfPad ⟨R, cscGroups⟩ pad = true := by
  classical
  dsimp only
  set vs := G.distinctVertices
  set s := s₀.1; set t := t₀.1
  have hsV : s ∈ G.vertices := s₀.2
  set L := cHatL.filter fun z => decide (dpDeltaVal cHatL mask kE s t z = 0)
  set π := (List.range vs.length).flatMap fun d => L.filter fun z => decide (distNat G s z = d)
  set pairs := π.zip π.tail
  set rawGroups := pairs.map fun pq => dpCandSegs G cHatL pq.1 pq.2
  set filtGroups := pairs.map fun pq => dpFilteredSegs G cHatL mask kE s t pq.1 pq.2
  obtain ⟨hL_iff, _, hπ_pw, hπ_eq, hpiOk⟩ :=
    dpComplete_pi hGconn hp_sp hcHat_V hcHat_iff hcHat_nd hdelta_eq
  have hπ_cHat : ∀ z ∈ π, z ∈ cHatL := fun z hz => by
    obtain ⟨_, _, hzL⟩ := List.mem_flatMap.mp hz
    exact (List.mem_filter.mp (List.mem_filter.mp hzL).1).1
  have hpa_cHat : ∀ (i : ℕ) (hi : i < pairs.length), (pairs[i]).1 ∈ cHatL := fun i hi => by
    have hlt : i < π.length := by simp only [pairs, List.length_zip, List.length_tail] at hi; omega
    have hga : (pairs[i]).1 = π[i] := by simp [pairs, List.getElem_zip]
    exact hπ_cHat _ (hga ▸ List.getElem_mem hlt)
  have hpb_cHat : ∀ (i : ℕ) (hi : i < pairs.length), (pairs[i]).2 ∈ cHatL := fun i hi => by
    have hlt : i + 1 < π.length := by
      simp only [pairs, List.length_zip, List.length_tail] at hi; omega
    have hgb : (pairs[i]).2 = π[i + 1] := by simp [pairs, List.getElem_zip, List.getElem_tail]
    exact hπ_cHat _ (hgb ▸ List.getElem_mem hlt)
  have htrue_seg :=
    dpComplete_true_segs hGconn hC_mod hp_sp hcHat_iff hπ_pw hπ_eq
  have hcover_P := dpComplete_cover_P hGconn hp_sp hcHat_iff hπ_eq
    (fun i hi => ⟨(htrue_seg i hi).choose_spec.choose,
      (htrue_seg i hi).choose_spec.choose_spec.choose⟩)
  have hseg_in_filt : ∀ (i : ℕ) (hi : i < pairs.length),
      let a := (pairs[i]).1; let b := (pairs[i]).2
      let seg_i := (htrue_seg i hi).choose
      seg_i ∈ dpFilteredSegs G cHatL mask kE s t a b ∧
      (∀ s' ∈ (dpCandSegs G cHatL a b).filter (fun s' =>
          ((dpCandSegs G cHatL a b).flatten.filter fun u =>
              decide (dpEstDist G cHatL mask kE s t u = kE + 1)).all
            (fun u => s'.any fun w => decide (distNat G u w ≤ kE))),
        2 ≤ (s'.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length →
        s' = seg_i) := fun i hi => by
    let seg_i := (htrue_seg i hi).choose
    obtain ⟨ha, hb, q_i, hqi_sp, hqi_sub, hqi_int, hseg_in, hseg_supp, hseg_mem, hqi_between⟩ :=
      (htrue_seg i hi).choose_spec
    exact dpComplete_seg_in_filt hGconn hC_mod hp_sp hecc hcHat_set hest_eq hπ_pw hπ_cHat hi
      hqi_sp hqi_sub hqi_int hseg_in hseg_supp hseg_mem hqi_between
  have hbigOk : vs.all (fun v => !decide (kE + 1 < dpEstDist G cHatL mask kE s t v) ||
      filtGroups.any fun grp => decide (grp.length = 1) &&
        grp.any fun seg => decide (v ∈ seg)) = true := by
    refine List.all_eq_true.mpr fun v hv => ?_
    by_cases hgt : kE + 1 < dpEstDist G cHatL mask kE s t v
    · simp only [decide_eq_true hgt, Bool.not_true, Bool.false_or, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      have hvV := Graph.mem_distinctVertices.mp hv
      have hest_gt : (kE + 1 : ℕ∞) < estDist G.induced (deltaOfPath G.induced p) ⟨v, hvV⟩
          (cHat {z | z.1 ∈ C} s₀ t₀) := by
        rw [← hest_eq ⟨v, hvV⟩]; exact_mod_cast hgt
      obtain ⟨u, hu_fin, hu_min⟩ := p.support.toFinset.exists_min_image
        (fun y => G.induced.edist ⟨v, hvV⟩ y) ⟨s₀, by simp⟩
      have huP := List.mem_toFinset.mp hu_fin
      have hmin : G.induced.edist ⟨v, hvV⟩ u =
          edistSet G.induced ⟨v, hvV⟩ {y | y ∈ p.support} := by
        rw [edistSet_eq_iInf]
        exact le_antisymm (le_iInf fun y => le_iInf fun hy => hu_min y (List.mem_toFinset.mpr hy))
          (biInf_le (fun y => G.induced.edist ⟨v, hvV⟩ y) huP)
      have hvP : (⟨v, hvV⟩ : {w // w ∈ G.vertices}) ∈ p.support := by
        rcases disjoint_paths_distance_to_mesp hC_mod hp_sp hecc huP hmin
          (le_of_lt hest_gt) with h | ⟨_, _, heq⟩
        · exact h ▸ huP
        · rw [heq] at hest_gt; exact (lt_irrefl _ hest_gt).elim
      have hv_notC : v ∉ cHatL := fun hvC => by
        have h1 : dpEstDist G cHatL mask kE s t v ≤
            distNat G v v + dpDeltaVal cHatL mask kE s t v :=
          (dpEstDist_spec (mask := mask) (kE := kE) (t := t) hGconn
            ((hcHat_iff s).mpr (Or.inr (Or.inl rfl))) hvV hsV).1 v hvC
        have h2 : distNat G v v = 0 := by rw [distNat_eq_dist hvV hvV (hGconn _ _)]; simp
        have h3 := dpDeltaVal_le_kE cHatL mask kE s t v
        omega
      obtain ⟨i, hi, hlt1, hlt2⟩ := hcover_P ⟨v, hvV⟩ hvP hv_notC
      let seg_i := (htrue_seg i hi).choose
      obtain ⟨ha, hb, q_i, hqi_sp, hqi_sub, _, _, hseg_supp, hseg_mem, hqi_between⟩ :=
        (htrue_seg i hi).choose_spec
      have hv_qi : (⟨v, hvV⟩ : {w // w ∈ G.vertices}) ∈ q_i.support :=
        hqi_between ⟨v, hvV⟩ hvP hlt1 hlt2
      have hv_ne_a : v ≠ (pairs[i]).1 := fun h => hv_notC (h ▸ hpa_cHat i hi)
      have hv_ne_b : v ≠ (pairs[i]).2 := fun h => hv_notC (h ▸ hpb_cHat i hi)
      have hv_segi : v ∈ seg_i := (hseg_mem v).mpr ⟨hvV, hv_qi, hv_ne_a, hv_ne_b⟩
      have haC : (⟨(pairs[i]).1, ha⟩ : {w // w ∈ G.vertices}) ∈ cHat {z | z.1 ∈ C} s₀ t₀ := by
        rw [← hcHat_set]; exact hpa_cHat i hi
      have hbC : (⟨(pairs[i]).2, hb⟩ : {w // w ∈ G.vertices}) ∈ cHat {z | z.1 ∈ C} s₀ t₀ := by
        rw [← hcHat_set]; exact hpb_cHat i hi
      have hda0 : deltaOfPath G.induced p ⟨(pairs[i]).1, ha⟩ = 0 :=
        deltaOfPath_eq_zero_of_mem (hqi_sub _ (Walk.start_mem_support q_i))
      have hdb0 : deltaOfPath G.induced p ⟨(pairs[i]).2, hb⟩ = 0 :=
        deltaOfPath_eq_zero_of_mem (hqi_sub _ (Walk.end_mem_support q_i))
      obtain ⟨w₁, w₂, hw12, hw1q, hw1a, hw1b, hw1e, hw2q, hw2a, hw2b, hw2e⟩ :=
        disjoint_paths_est_big_implies_two_plus_one haC hbC hda0 hdb0
          hqi_sp.isPath hv_qi hest_gt
      have hw1_seg : w₁.1 ∈ seg_i := (hseg_mem w₁.1).mpr
        ⟨w₁.2, hw1q, fun h => hw1a (Subtype.ext h), fun h => hw1b (Subtype.ext h)⟩
      have hw2_seg : w₂.1 ∈ seg_i := (hseg_mem w₂.1).mpr
        ⟨w₂.2, hw2q, fun h => hw2a (Subtype.ext h), fun h => hw2b (Subtype.ext h)⟩
      have hw1_f : w₁.1 ∈ seg_i.filter
          (fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)) :=
        List.mem_filter.mpr ⟨hw1_seg, decide_eq_true (by
          have := hest_eq w₁; rw [hw1e] at this; exact_mod_cast this)⟩
      have hw2_f : w₂.1 ∈ seg_i.filter
          (fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)) :=
        List.mem_filter.mpr ⟨hw2_seg, decide_eq_true (by
          have := hest_eq w₂; rw [hw2e] at this; exact_mod_cast this)⟩
      have hlen2 : 2 ≤ (seg_i.filter fun u =>
          decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length := by
        have hnd_s : seg_i.Nodup := by
          have h1 : (q_i.support.map Subtype.val).Nodup :=
            hqi_sp.isPath.support_nodup.map Subtype.val_injective
          rw [hseg_supp, List.cons_append, List.nodup_cons] at h1
          exact (List.nodup_append.mp h1.2).1
        have hsub : ({w₁.1, w₂.1} : Finset ℕ) ⊆
            (seg_i.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).toFinset :=
          fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            exact List.mem_toFinset.mpr (hz.elim (· ▸ hw1_f) (· ▸ hw2_f))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (fun h => hw12 (Subtype.ext h)),
          List.toFinset_card_of_nodup (hnd_s.filter _)] at hc
        exact hc
      obtain ⟨hsegi_filt, hnec_eq⟩ := hseg_in_filt i hi
      have hfilt_eq : dpFilteredSegs G cHatL mask kE s t (pairs[i]).1 (pairs[i]).2 = [seg_i] := by
        rw [dpFilteredSegs_eq]; dsimp only
        set cands := dpCandSegs G cHatL (pairs[i]).1 (pairs[i]).2
        set K := cands.flatten.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)
        set surv := cands.filter fun s' =>
          K.all fun u => s'.any fun w => decide (distNat G u w ≤ kE)
        set nec := surv.filter fun s' =>
          decide (2 ≤ (s'.filter fun u => decide (dpEstDist G cHatL mask kE s t u = kE + 1)).length)
        have hsegi_surv : seg_i ∈ surv :=
          List.mem_filter.mpr ⟨(dpFilteredSegs_subset hsegi_filt).1,
            List.all_eq_true.mpr fun u hu => by
              obtain ⟨w, hw, hdw⟩ := (dpFilteredSegs_subset hsegi_filt).2 u hu
              exact List.any_eq_true.mpr ⟨w, hw, decide_eq_true hdw⟩⟩
        have hsegi_nec : seg_i ∈ nec := List.mem_filter.mpr ⟨hsegi_surv, decide_eq_true hlen2⟩
        cases hnec : nec with
        | nil => rw [hnec] at hsegi_nec; simp at hsegi_nec
        | cons s0 rest =>
          have hs0_eq : s0 = seg_i := by
            have hm := List.mem_filter.mp (hnec ▸ List.mem_cons_self)
            exact hnec_eq s0 hm.1 (decide_eq_true_eq.mp hm.2)
          have hall : (s0 :: rest).all (fun s' => decide (s' = s0)) = true :=
            List.all_eq_true.mpr fun s' hs' => by
              have hm := List.mem_filter.mp (hnec ▸ hs')
              exact decide_eq_true ((hnec_eq s' hm.1 (decide_eq_true_eq.mp hm.2)).trans hs0_eq.symm)
          dsimp only; rw [hall]; simp [hs0_eq]
      refine ⟨[seg_i], ?_, rfl, seg_i, List.mem_singleton_self _, hv_segi⟩
      rw [← hfilt_eq]; exact List.mem_map.mpr ⟨pairs[i], List.getElem_mem hi, rfl⟩
    · simp [hgt]
  set U := vs.filter fun v =>
    decide (v ∉ cHatL) && decide (dpEstDist G cHatL mask kE s t v = kE + 1) &&
    !(rawGroups.any fun grp => grp.any fun seg => decide (v ∈ seg))
  have hU_notP : ∀ v ∈ U, ∃ hv : v ∈ G.vertices, (⟨v, hv⟩ : {w // w ∈ G.vertices}) ∉ p.support := by
    intro v hv
    have hvV := Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
    refine ⟨hvV, fun hvP => ?_⟩
    have hcond := (List.mem_filter.mp hv).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    obtain ⟨⟨hv_notC, _⟩, hnot_raw⟩ := hcond
    obtain ⟨i, hi, hlt1, hlt2⟩ := hcover_P ⟨v, hvV⟩ hvP hv_notC
    let seg_i := (htrue_seg i hi).choose
    obtain ⟨_, _, q_i, _, _, _, hseg_in, _, hseg_mem, hqi_between⟩ := (htrue_seg i hi).choose_spec
    have hv_qi := hqi_between ⟨v, hvV⟩ hvP hlt1 hlt2
    have hv_ne_a : v ≠ (pairs[i]).1 := fun h => hv_notC (h ▸ hpa_cHat i hi)
    have hv_ne_b : v ≠ (pairs[i]).2 := fun h => hv_notC (h ▸ hpb_cHat i hi)
    have hv_seg : v ∈ seg_i := (hseg_mem v).mpr ⟨hvV, hv_qi, hv_ne_a, hv_ne_b⟩
    have htrue_raw : rawGroups.any (fun grp => grp.any fun seg => decide (v ∈ seg)) = true :=
      List.any_eq_true.mpr ⟨dpCandSegs G cHatL (pairs[i]).1 (pairs[i]).2,
        List.mem_map.mpr ⟨pairs[i], List.getElem_mem hi, rfl⟩,
        List.any_eq_true.mpr ⟨seg_i, hseg_in, decide_eq_true hv_seg⟩⟩
    rw [htrue_raw] at hnot_raw; exact Bool.false_ne_true hnot_raw.symm
  have hU_len : U.length ≤ 2 * (π.length - 1) := by
    let U_big := Finset.univ.filter fun v : {w // w ∈ G.vertices} =>
      v ∉ p.support ∧
        (kE : ℕ∞) < estDist G.induced (deltaOfPath G.induced p) v (cHat {z | z.1 ∈ C} s₀ t₀)
    have hU_card : U.length ≤ U_big.card := by
      have hsub : U.toFinset ⊆ U_big.image Subtype.val := fun v hv => by
        have hvU := List.mem_toFinset.mp hv
        obtain ⟨hvV, hv_notP⟩ := hU_notP v hvU
        have hcond := (List.mem_filter.mp hvU).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine Finset.mem_image.mpr ⟨⟨v, hvV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hv_notP, ?_⟩, rfl⟩
        rw [← hest_eq ⟨v, hvV⟩, hcond.1.2]; exact_mod_cast Nat.lt_succ_self kE
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
      rwa [List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)] at hc
    have hbig_le := disjoint_paths_u_size_le hC_mod hp_sp hecc
      (π := p.support.filter fun z => decide (z.1 ∈ cHatL)) List.filter_sublist
      (fun z => by rw [← hcHat_set]; simp)
    have hle_u : U.length ≤ 2 * ((p.support.filter fun z => decide (z.1 ∈ cHatL)).length - 1) :=
      hU_card.trans (by convert hbig_le)
    have hπ_eq' : π = (p.support.filter fun z => decide (z.1 ∈ cHatL)).map Subtype.val := hπ_eq
    have hlen_eq : (p.support.filter fun z => decide (z.1 ∈ cHatL)).length = π.length := by
      rw [hπ_eq']; exact (List.length_map _).symm
    rw [hlen_eq] at hle_u; exact hle_u
  set R_cHat := cHatL.filter fun z =>
    decide (z ∉ L) && L.all fun l => decide (dpDeltaVal cHatL mask kE s t z < distNat G z l)
  set R := R_cHat ++ U
  have hR_len : R.length ≤ 2 * C.length + 2 := by
    have hR_cHat_le : R_cHat.length ≤ cHatL.length - L.length := by
      have hsub : R_cHat.toFinset ⊆ cHatL.toFinset \ L.toFinset := fun z hz => by
        have h := List.mem_filter.mp (List.mem_toFinset.mp hz)
        exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h.1,
          fun hL => (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h.2).1)
            (List.mem_toFinset.mp hL)⟩
      have hc := Finset.card_le_card hsub
      have hLsub : L.toFinset ⊆ cHatL.toFinset := fun z hz =>
        List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLsub,
        List.toFinset_card_of_nodup (hcHat_nd.filter _),
        List.toFinset_card_of_nodup hcHat_nd, List.toFinset_card_of_nodup (hcHat_nd.filter _)] at hc
      exact hc
    have hπ_eq_L : π.length = L.length := by
      have h := hpiOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.1
    have hL_le : L.length ≤ cHatL.length := List.length_filter_le _ _
    have hL_pos : 1 ≤ L.length := List.length_pos_of_mem (List.mem_filter.mpr
      ⟨(hcHat_iff s).mpr (Or.inr (Or.inl rfl)), by rw [dpDeltaVal_eq]; simp⟩)
    have := disjoint_paths_req_card_le C.length cHatL.length L.length U.length
      hcHat_len hL_le hL_pos (hπ_eq_L ▸ hU_len)
    simp only [R, List.length_append]; omega
  let satOf (seg : List ℕ) : List ℕ :=
    (R_cHat.filter fun z => seg.any fun w => decide (distNat G z w ≤
      dpDeltaVal cHatL mask kE s t z)) ++
    (U.filter fun v => seg.any fun w => decide (distNat G v w ≤ kE))
  set cscGroups := filtGroups.map fun grp => grp.map satOf
  have hpad_ok : 2 ^ (⟨R, cscGroups⟩ : CSCInstance).numReqs ≤ pad := by
    have hnr : (⟨R, cscGroups⟩ : CSCInstance).numReqs ≤ R.length := by
      rw [CSCInstance.numReqs_eq_length,
        ← List.toFinset_card_of_nodup (CSCInstance.nodup_distinctReqs _)]
      exact (Finset.card_le_card fun z hz =>
        List.mem_toFinset.mpr (CSCInstance.mem_distinctReqs.mp
          (List.mem_toFinset.mp hz))).trans (List.toFinset_card_le R)
    exact (Nat.pow_le_pow_right (by decide) (hnr.trans hR_len)).trans hpad
  have hfor_any : ∀ (F : List ℕ → List ℕ),
      List.Forall₂ (· ∈ ·)
        ((List.finRange pairs.length).map fun i : Fin pairs.length =>
          F (htrue_seg i.1 i.2).choose)
        (filtGroups.map fun grp => grp.map F) := fun F => by
    refine list_forall₂_of_getElem _ _ (by simp [filtGroups]) fun i h1 => ?_
    have hi_p : i < pairs.length := by
      simpa only [List.length_map, List.length_finRange] using h1
    simp only [filtGroups, List.getElem_map]
    refine List.mem_map.mpr ⟨(htrue_seg i hi_p).choose, (hseg_in_filt i hi_p).1, ?_⟩
    have hfr : (List.finRange pairs.length)[i]'(by rw [List.length_finRange]; exact hi_p) =
        ⟨i, hi_p⟩ := by simp
    exact congrArg (fun j : Fin pairs.length => F (htrue_seg j.1 j.2).choose) hfr.symm
  have hcsc : cscBoolOfPad ⟨R, cscGroups⟩ pad = true := by
    rw [cscBoolOfPad_eq_true_iff ⟨R, cscGroups⟩ hpad_ok, mem_ConstrainedSetCover_iff]
    let chosen := (List.finRange pairs.length).map fun i : Fin pairs.length =>
      satOf (htrue_seg i.1 i.2).choose
    refine ⟨chosen, hfor_any satOf, fun r hr => ?_⟩
    · rcases List.mem_append.mp hr with hr1 | hr2
      · obtain ⟨hr_cHat, hcond⟩ := List.mem_filter.mp hr1
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        obtain ⟨_, hlt_L⟩ := hcond
        have hrV := hcHat_V r hr_cHat
        obtain ⟨w, hw_fin, hw_min⟩ := p.support.toFinset.exists_min_image
          (fun y => G.induced.edist ⟨r, hrV⟩ y) ⟨s₀, by simp⟩
        have hwP := List.mem_toFinset.mp hw_fin
        have hdw : G.induced.edist ⟨r, hrV⟩ w = deltaOfPath G.induced p ⟨r, hrV⟩ := by
          rw [deltaOfPath_eq_edistSet, edistSet_eq_iInf]
          exact le_antisymm (le_iInf fun y => le_iInf fun hy => hw_min y (List.mem_toFinset.mpr hy))
            (biInf_le (fun y => G.induced.edist ⟨r, hrV⟩ y) hwP)
        have hw_notC : w.1 ∉ cHatL := fun hwC => by
          have hwL : w.1 ∈ L := (hL_iff w.1).mpr ⟨w.2, hwC, hwP⟩
          have hlt := hlt_L w.1 hwL
          have h1 := hdelta_eq r hr_cHat
          rw [← hdw, ← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
            ← distNat_eq_dist hrV w.2 (hGconn _ _)] at h1
          have : dpDeltaVal cHatL mask kE s t r = distNat G r w.1 := Nat.cast_inj.mp h1
          omega
        obtain ⟨i, hi, hlt1, hlt2⟩ := hcover_P w hwP hw_notC
        let seg_i := (htrue_seg i hi).choose
        obtain ⟨_, _, q_i, _, _, _, _, _, hseg_mem, hqi_between⟩ := (htrue_seg i hi).choose_spec
        have hw_seg : w.1 ∈ seg_i := (hseg_mem w.1).mpr ⟨w.2, hqi_between w hwP hlt1 hlt2,
          fun h => hw_notC (h ▸ hpa_cHat i hi), fun h => hw_notC (h ▸ hpb_cHat i hi)⟩
        have hle_rw : distNat G r w.1 ≤ dpDeltaVal cHatL mask kE s t r := by
          have h1 := hdelta_eq r hr_cHat
          rw [← hdw, ← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
            ← distNat_eq_dist hrV w.2 (hGconn _ _)] at h1
          exact le_of_eq (Nat.cast_inj.mp h1).symm
        refine ⟨satOf seg_i, List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩,
          List.mem_append_left _ (List.mem_filter.mpr ⟨hr1, List.any_eq_true.mpr ⟨w.1, hw_seg,
            decide_eq_true hle_rw⟩⟩)⟩
      · have hrV := Graph.mem_distinctVertices.mp (List.mem_filter.mp hr2).1
        have hcond := (List.mem_filter.mp hr2).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨w, hw_fin, hw_min⟩ := p.support.toFinset.exists_min_image
          (fun y => G.induced.edist ⟨r, hrV⟩ y) ⟨s₀, by simp⟩
        have hwP := List.mem_toFinset.mp hw_fin
        have hdw_kE : distNat G r w.1 ≤ kE := by
          obtain ⟨y, hyP, hdy⟩ := hasEccentricityLe_iff.mp hecc ⟨r, hrV⟩
          have hle : G.induced.edist ⟨r, hrV⟩ w ≤ (kE : ℕ∞) :=
            (hw_min y (List.mem_toFinset.mpr hyP)).trans hdy
          rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hGconn _ _),
            ← distNat_eq_dist hrV w.2 (hGconn _ _)] at hle
          exact Nat.cast_le.mp hle
        have hw_notC : w.1 ∉ cHatL := fun hwC => by
          have h1 : dpEstDist G cHatL mask kE s t r ≤
              distNat G r w.1 + dpDeltaVal cHatL mask kE s t w.1 :=
            (dpEstDist_spec (mask := mask) (kE := kE) (t := t) hGconn
              ((hcHat_iff s).mpr (Or.inr (Or.inl rfl))) hrV hsV).1 w.1 hwC
          have hdw0 : dpDeltaVal cHatL mask kE s t w.1 = 0 :=
            decide_eq_true_eq.mp (List.mem_filter.mp ((hL_iff w.1).mpr ⟨w.2, hwC, hwP⟩)).2
          rw [hcond.1.2, hdw0, add_zero] at h1; omega
        obtain ⟨i, hi, hlt1, hlt2⟩ := hcover_P w hwP hw_notC
        let seg_i := (htrue_seg i hi).choose
        obtain ⟨_, _, q_i, _, _, _, _, _, hseg_mem, hqi_between⟩ := (htrue_seg i hi).choose_spec
        have hw_seg : w.1 ∈ seg_i := (hseg_mem w.1).mpr ⟨w.2, hqi_between w hwP hlt1 hlt2,
          fun h => hw_notC (h ▸ hpa_cHat i hi), fun h => hw_notC (h ▸ hpb_cHat i hi)⟩
        refine ⟨satOf seg_i, List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩,
          List.mem_append_right _ (List.mem_filter.mpr ⟨hr2, List.any_eq_true.mpr ⟨w.1, hw_seg,
            decide_eq_true hdw_kE⟩⟩)⟩
  exact ⟨hbigOk, hU_len, hR_len, hcsc⟩

/-- **Completeness of `dpCheckTuple`**: if `x ∈ MESP` and `C` is a nodup disjoint-paths modulator
of `x.graph` and `2 ^ (2 * C.length + 2) ≤ pad`, then there exists
`mask < 2 ^ ((C.length + 2) * kEff x)` with `dpCheckTuple (x, C) mask pad = true`. -/
theorem dpCheckTuple_complete {x : MESPInstance} {C : List ℕ} {pad : ℕ}
    (hC_nd : C.Nodup) (hC_V : ∀ v ∈ C, v ∈ x.graph.vertices)
    (hC_mod : IsModulator IsDisjointPaths x.graph.induced {z | z.1 ∈ C})
    (hpad : 2 ^ (2 * C.length + 2) ≤ pad) (hMESP : x ∈ MESP) :
    ∃ mask < 2 ^ ((C.length + 2) * kEff x), dpCheckTuple (x, C) mask pad = true := by
  classical
  obtain ⟨hGconn, hxMESP⟩ := mem_MESP_iff.mp hMESP
  obtain ⟨s₀, t₀, p, hp_sp, hecc⟩ := hasMESP_iff.mp hxMESP
  have hconn : connectedBool x.graph = true := (connectedBool_eq_true_iff x.graph).mpr hGconn
  by_cases hn1 : x.graph.distinctVertices.length ≤ 1
  · refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [dpCheckTuple_eq]; dsimp only
    simp [hconn, hn1]
  · by_cases hnk : x.graph.distinctVertices.length ≤ x.target
    · refine ⟨0, Nat.two_pow_pos _, ?_⟩
      rw [dpCheckTuple_eq]; dsimp only
      simp [hconn, hn1, hnk]
    · have hkE : kEff x = x.target := by rw [kEff_eq_min_val]; omega
      obtain ⟨mask, hmask_lt, hcHat_V, hcHat_iff, hcHat_nd, hcHat_len, hcHat_set,
        hdelta_eq, hest_eq⟩ := dpComplete_mask hGconn hC_nd hC_V (hkE ▸ hecc)
      obtain ⟨_, _, _, _, hpiOk⟩ :=
        dpComplete_pi hGconn hp_sp hcHat_V hcHat_iff hcHat_nd hdelta_eq
      obtain ⟨hbigOk, hU_len, hR_len, hcsc⟩ := dpComplete_body hGconn hC_mod hpad hp_sp
        (hkE ▸ hecc) hcHat_V hcHat_iff hcHat_nd hcHat_len hcHat_set hdelta_eq hest_eq
      refine ⟨mask, hmask_lt, ?_⟩
      rw [dpCheckTuple_eq]; dsimp only
      simp only [hconn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false hn1, decide_eq_false hnk]
      refine List.any_eq_true.mpr ⟨s₀.1, Graph.mem_distinctVertices.mpr s₀.2, ?_⟩
      refine List.any_eq_true.mpr ⟨t₀.1, Graph.mem_distinctVertices.mpr t₀.2, ?_⟩
      rw [hpiOk]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      exact ⟨⟨⟨hbigOk, decide_eq_true hU_len⟩, decide_eq_true hR_len⟩, hcsc⟩

/-- Combined soundness and completeness of `dpCheckTuple` for any nodup disjoint-paths modulator
`C` and table size `pad ≥ 2 ^ (2 * C.length + 2)`. -/
theorem dpCheckTuple_correct {x : MESPInstance} {C : List ℕ} {pad : ℕ}
    (hC_nd : C.Nodup) (hC_V : ∀ v ∈ C, v ∈ x.graph.vertices)
    (hC_mod : IsModulator IsDisjointPaths x.graph.induced {z | z.1 ∈ C})
    (hpad : 2 ^ (2 * C.length + 2) ≤ pad) :
    (∃ mask < 2 ^ ((C.length + 2) * kEff x), dpCheckTuple (x, C) mask pad = true) ↔ x ∈ MESP :=
  ⟨fun ⟨_, _, h⟩ => dpCheckTuple_sound hC_V hpad h, dpCheckTuple_complete hC_nd hC_V hC_mod hpad⟩

end Papers.arxiv_2008_07898
