module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard 't Hooft, "Fast Vacuum Fluctuations
   and the Emergence of Quantum Mechanics", arXiv:2010.02019 (v2),
   https://arxiv.org/abs/2010.02019, DOI: https://doi.org/10.1007/s10701-021-00464-7. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2010_02019.HermitianSpan

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases

/-!
# Disjoint-Trigger Realization, Universal Hermitian Approximation, and Concrete Witnesses

Formalization of the disjoint-trigger realization, universal Hermitian approximation, and concrete
commuting and non-commuting witnesses from Section 5 of Gerard 't Hooft, "Fast Vacuum
Fluctuations and the Emergence of Quantum Mechanics" (arXiv:2010.02019v2).

## Main contents

1. **Coprime periods and disjoint-slot switch construction**: existence of arbitrarily large
   pairwise coprime periods $L_i$, and explicit encoding of integer Pauli counts into disjoint
   trigger pairs satisfying `TriggersDisjointOnOverlap`.
2. **Universal Hermitian approximation**: approximation of bounded Hermitian matrices ($H_{rc} <
   \pi / (8 (N-1)^2)$) by `effectiveSlowHam terms`, and universal rescaled approximation of any
   $N \times N$ Hermitian matrix ($N \ge 2$) with `TriggersDisjointOnOverlap`.
3. **Concrete non-vacuity and trigger-order dependence**: concrete $N = 2$, $L = (2, 3)$ commuting
   Floquet witness and non-commuting trigger-order counterexample preserving `effectiveSlowHam`
   while changing `(discreteStepOp terms)^6`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2010_02019

open Matrix Complex
open scoped Kronecker Matrix Papers.arxiv_2010_02019

/-! ### Section 1: Coprime Periods and Disjoint-Slot Realization -/

/-- For any $N$ and any lower bound $M$, there exist $N$ pairwise coprime periods $L_i > M$. -/
theorem exists_pairwise_coprime_gt (N M : ℕ) :
    ∃ L : Fin N → ℕ, (∀ i : Fin N, M < L i) ∧
      Pairwise (fun i j => Nat.Coprime (L i) (L j)) := by
  induction N with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨L, hLM, hcop⟩ := ih
    let B : ℕ := M + Finset.univ.sup L + 1
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes B
    refine ⟨Fin.snoc L p, fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [Fin.snoc_last]; omega
      · simpa only [Fin.snoc_castSucc] using hLM k
    · have hlt : ∀ k : Fin n, L k < p := fun k => by
        have hk : L k ≤ Finset.univ.sup L := Finset.le_sup (Finset.mem_univ k)
        omega
      have hpos : ∀ k : Fin n, 0 < L k := fun k => Nat.zero_lt_of_lt (hLM k)
      have hcp : ∀ k : Fin n, Nat.Coprime p (L k) := fun k =>
        hp.coprime_iff_not_dvd.mpr fun hd =>
          Nat.not_le_of_gt (hlt k) (Nat.le_of_dvd (hpos k) hd)
      revert j hij
      refine Fin.lastCases (fun j hij => ?_) (fun i' j hij => ?_) i
      · revert hij
        refine Fin.lastCases (fun h => (h rfl).elim) (fun k _ => ?_) j
        simpa [Fin.snoc_last, Fin.snoc_castSucc] using hcp k
      · revert hij
        refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
        · simpa [Fin.snoc_last, Fin.snoc_castSucc] using (hcp i').symm
        · have hij'' : i' ≠ j' := fun h => hij' (by simp [h])
          simpa [Fin.snoc_castSucc] using hcop hij''

private def pairSlot {N : ℕ} (k m : Fin N) : ℕ :=
  if m.val < k.val then m.val else m.val - 1

private lemma pairSlot_lt {N : ℕ} {k m : Fin N} (hkm : m ≠ k) : pairSlot k m < N - 1 := by
  rw [pairSlot]
  split_ifs with h
  · omega
  · have hm : k.val < m.val :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp h) (fun heq => hkm (Fin.ext heq).symm)
    omega

private lemma pairSlot_inj {N : ℕ} {k m₁ m₂ : Fin N} (h1 : m₁ ≠ k) (h2 : m₂ ≠ k)
    (heq : pairSlot k m₁ = pairSlot k m₂) : m₁ = m₂ := by
  rw [pairSlot, pairSlot] at heq
  by_cases h1' : m₁.val < k.val <;> by_cases h2' : m₂.val < k.val <;>
    simp only [h1', h2', ↓reduceIte] at heq
  · exact Fin.ext heq
  · have : k.val < m₂.val :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp h2') (fun h => h2 (Fin.ext h).symm)
    omega
  · have : k.val < m₁.val :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp h1') (fun h => h1 (Fin.ext h).symm)
    omega
  · have hm1 : k.val < m₁.val :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp h1') (fun h => h1 (Fin.ext h).symm)
    have hm2 : k.val < m₂.val :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp h2') (fun h => h2 (Fin.ext h).symm)
    exact Fin.ext (by omega)

private def pauliOffset (R : Fin 4 → ℤ) (a : Fin 4) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b => b < a), (R b).natAbs

private lemma pauliOffset_mono {R : Fin 4 → ℤ} {a₁ a₂ : Fin 4} (ha : a₁ < a₂)
    (m : Fin (R a₁).natAbs) : pauliOffset R a₁ + m.val < pauliOffset R a₂ := by
  have hsub : insert a₁ (Finset.univ.filter (fun b => b < a₁)) ⊆
      Finset.univ.filter (fun b => b < a₂) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases hb with rfl | hb'
    · exact ha
    · exact hb'.trans ha
  have hnotin : a₁ ∉ Finset.univ.filter (fun b => b < a₁) := by simp
  have hsum : (R a₁).natAbs + pauliOffset R a₁ ≤ pauliOffset R a₂ := by
    rw [pauliOffset, pauliOffset]
    have hins : (R a₁).natAbs + ∑ b ∈ Finset.univ.filter (fun b => b < a₁), (R b).natAbs =
        ∑ b ∈ insert a₁ (Finset.univ.filter (fun b => b < a₁)), (R b).natAbs :=
      (Finset.sum_insert (f := fun b => (R b).natAbs) hnotin).symm
    exact hins.trans_le (Finset.sum_le_sum_of_subset hsub)
  omega

private def mkDisjointTerm {N : ℕ} (L q : Fin N → ℕ) (i j : Fin N) (hij : i < j)
    (a : Fin 4) (sgn : Bool) (idx : ℕ) : SwitchTerm L where
  i := i
  j := j
  hij := hij
  pauliIdx := a
  sign := sgn
  trigI := ((pairSlot i j * q i + idx / q j : ℕ) : ZMod (L i))
  trigJ := ((pairSlot j i * q j + idx % q j : ℕ) : ZMod (L j))

private def pairDisjointTerms {N : ℕ} (L q : Fin N → ℕ) (R : Fin N → Fin N → Fin 4 → ℤ)
    (i j : Fin N) (hij : i < j) : List (SwitchTerm L) :=
  (List.finRange 4).flatMap fun a =>
    (List.finRange (R i j a).natAbs).map fun m =>
      mkDisjointTerm L q i j hij a (decide (0 ≤ R i j a)) (pauliOffset (R i j) a + m.val)

private def allDisjointTerms {N : ℕ} (L q : Fin N → ℕ) (R : Fin N → Fin N → Fin 4 → ℤ) :
    List (SwitchTerm L) :=
  (List.finRange N).flatMap fun i =>
    (List.finRange N).flatMap fun j =>
      if hij : i < j then pairDisjointTerms L q R i j hij else []

private lemma mem_pairDisjointTerms {N : ℕ} {L q : Fin N → ℕ} {R : Fin N → Fin N → Fin 4 → ℤ}
    {i j : Fin N} {hij : i < j} {t : SwitchTerm L}
    (ht : t ∈ pairDisjointTerms L q R i j hij) :
    ∃ (a : Fin 4) (m : Fin (R i j a).natAbs),
      t = mkDisjointTerm L q i j hij a (decide (0 ≤ R i j a))
        (pauliOffset (R i j) a + m.val) := by
  simp only [pairDisjointTerms, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map] at ht
  rcases ht with ⟨a, m, rfl⟩
  exact ⟨a, m, rfl⟩

private lemma mem_allDisjointTerms {N : ℕ} {L q : Fin N → ℕ} {R : Fin N → Fin N → Fin 4 → ℤ}
    {t : SwitchTerm L} (ht : t ∈ allDisjointTerms L q R) :
    ∃ (i j : Fin N) (hij : i < j) (a : Fin 4) (m : Fin (R i j a).natAbs),
      t = mkDisjointTerm L q i j hij a (decide (0 ≤ R i j a))
        (pauliOffset (R i j) a + m.val) := by
  simp only [allDisjointTerms, List.mem_flatMap, List.mem_finRange, true_and] at ht
  rcases ht with ⟨i, j, hj⟩
  split_ifs at hj with hij
  · obtain ⟨a, m, h⟩ := mem_pairDisjointTerms hj
    exact ⟨i, j, hij, a, m, h⟩
  · simp at hj

private lemma idx_lt_cap {R : Fin 4 → ℤ} {cap : ℕ} (hcap : ∑ b : Fin 4, (R b).natAbs ≤ cap)
    (a : Fin 4) (m : Fin (R a).natAbs) : pauliOffset R a + m.val < cap := by
  have hsplit : (R a).natAbs + pauliOffset R a ≤ ∑ b : Fin 4, (R b).natAbs := by
    have hnotin : a ∉ Finset.univ.filter (fun b => b < a) := by simp
    rw [pauliOffset]
    have hins : (R a).natAbs + ∑ b ∈ Finset.univ.filter (fun b => b < a), (R b).natAbs =
        ∑ b ∈ insert a (Finset.univ.filter (fun b => b < a)), (R b).natAbs :=
      (Finset.sum_insert (f := fun b => (R b).natAbs) hnotin).symm
    exact hins.trans_le (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  omega

private lemma disjointTerms_triggersDisjoint {N : ℕ} (_hN : 2 ≤ N) (L q : Fin N → ℕ)
    (hq : ∀ i, (N - 1) * q i ≤ L i) (R : Fin N → Fin N → Fin 4 → ℤ)
    (hcap : ∀ i j : Fin N, i < j → ∑ a : Fin 4, (R i j a).natAbs ≤ q i * q j) :
    TriggersDisjointOnOverlap (allDisjointTerms L q R) := by
  have hltI : ∀ {i j : Fin N} (hij : i < j) (idx : ℕ), idx < q i * q j →
      pairSlot i j * q i + idx / q j < L i := fun {i j} hij idx hidx => by
    have hqi : 0 < q i := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
    have hqj : 0 < q j := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
    have hs : pairSlot i j < N - 1 := pairSlot_lt hij.ne.symm
    have hd : idx / q j < q i := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hmul : (pairSlot i j + 1) * q i ≤ (N - 1) * q i := Nat.mul_le_mul_right _ hs
    have hlt' : pairSlot i j * q i + idx / q j < (N - 1) * q i := by
      calc pairSlot i j * q i + idx / q j
          < pairSlot i j * q i + q i := Nat.add_lt_add_left hd _
        _ = (pairSlot i j + 1) * q i := by ring
        _ ≤ (N - 1) * q i := hmul
    exact hlt'.trans_le (hq i)
  have hltJ : ∀ {i j : Fin N} (hij : i < j) (idx : ℕ), idx < q i * q j →
      pairSlot j i * q j + idx % q j < L j := fun {i j} hij idx hidx => by
    have hqj : 0 < q j := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
    have hs : pairSlot j i < N - 1 := pairSlot_lt hij.ne
    have hm : idx % q j < q j := Nat.mod_lt _ hqj
    have hmul : (pairSlot j i + 1) * q j ≤ (N - 1) * q j := Nat.mul_le_mul_right _ hs
    have hlt' : pairSlot j i * q j + idx % q j < (N - 1) * q j := by
      calc pairSlot j i * q j + idx % q j
          < pairSlot j i * q j + q j := Nat.add_lt_add_left hm _
        _ = (pairSlot j i + 1) * q j := by ring
        _ ≤ (N - 1) * q j := hmul
    exact hlt'.trans_le (hq j)
  have hpair_nodup : ∀ i j (hij : i < j), (pairDisjointTerms L q R i j hij).Nodup := by
    intro i j hij
    rw [pairDisjointTerms, List.nodup_flatMap]
    refine ⟨fun a _ => List.Nodup.map (fun m₁ m₂ hm => ?_) (List.nodup_finRange _), ?_⟩
    · have hv1 := congr_arg (fun t : SwitchTerm L => t.trigI.val) hm
      have hv2 := congr_arg (fun t : SwitchTerm L => t.trigJ.val) hm
      dsimp only [mkDisjointTerm] at hv1 hv2
      have hlt1 := idx_lt_cap (hcap i j hij) a m₁
      have hlt2 := idx_lt_cap (hcap i j hij) a m₂
      rw [ZMod.val_natCast_of_lt (hltI hij _ hlt1),
        ZMod.val_natCast_of_lt (hltI hij _ hlt2)] at hv1
      rw [ZMod.val_natCast_of_lt (hltJ hij _ hlt1),
        ZMod.val_natCast_of_lt (hltJ hij _ hlt2)] at hv2
      have hd : (pauliOffset (R i j) a + m₁.val) / q j =
          (pauliOffset (R i j) a + m₂.val) / q j := by omega
      have hmod : (pauliOffset (R i j) a + m₁.val) % q j =
          (pauliOffset (R i j) a + m₂.val) % q j := by omega
      have hidx : pauliOffset (R i j) a + m₁.val = pauliOffset (R i j) a + m₂.val := by
        rw [← Nat.div_add_mod (pauliOffset (R i j) a + m₁.val) (q j),
          ← Nat.div_add_mod (pauliOffset (R i j) a + m₂.val) (q j), hd, hmod]
      exact Fin.ext (by omega)
    · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 4)).imp fun {a₁ a₂} ha => ?_
      intro t ht₁ ht₂
      rw [List.mem_map] at ht₁ ht₂
      rcases ht₁ with ⟨m₁, _, rfl⟩
      rcases ht₂ with ⟨m₂, _, hm⟩
      exact ha (congr_arg SwitchTerm.pauliIdx hm).symm
  have hall_nodup : (allDisjointTerms L q R).Nodup := by
    rw [allDisjointTerms, List.nodup_flatMap]
    refine ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩, ?_⟩
    · split_ifs with hij
      · exact hpair_nodup i j hij
      · exact List.nodup_nil
    · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange N)).imp fun {j₁ j₂} hj => ?_
      intro t ht₁ ht₂
      dsimp only at ht₁ ht₂
      split_ifs at ht₁ with hij₁ <;> split_ifs at ht₂ with hij₂
      · obtain ⟨a₁, m₁, rfl⟩ := mem_pairDisjointTerms ht₁
        obtain ⟨a₂, m₂, hm⟩ := mem_pairDisjointTerms ht₂
        exact hj (congr_arg SwitchTerm.j hm)
      · simp at ht₂
      · simp at ht₁
      · simp at ht₁
    · refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange N)).imp fun {i₁ i₂} hi => ?_
      intro t ht₁ ht₂
      rw [List.mem_flatMap] at ht₁ ht₂
      rcases ht₁ with ⟨j₁, _, hj₁⟩
      rcases ht₂ with ⟨j₂, _, hj₂⟩
      split_ifs at hj₁ with hij₁ <;> split_ifs at hj₂ with hij₂
      · obtain ⟨a₁, m₁, rfl⟩ := mem_pairDisjointTerms hj₁
        obtain ⟨a₂, m₂, hm⟩ := mem_pairDisjointTerms hj₂
        exact hi (congr_arg SwitchTerm.i hm)
      · simp at hj₂
      · simp at hj₁
      · simp at hj₁
  rw [TriggersDisjointOnOverlap_def]
  refine ⟨hall_nodup, fun t₁ ht₁ t₂ ht₂ hne hsh x ⟨hf₁, hf₂⟩ => ?_⟩
  rw [SwitchTerm.fires_def] at hf₁ hf₂
  obtain ⟨i₁, j₁, hij₁, a₁, m₁, rfl⟩ := mem_allDisjointTerms ht₁
  obtain ⟨i₂, j₂, hij₂, a₂, m₂, rfl⟩ := mem_allDisjointTerms ht₂
  let idx₁ := pauliOffset (R i₁ j₁) a₁ + m₁.val
  let idx₂ := pauliOffset (R i₂ j₂) a₂ + m₂.val
  have hlt1 := idx_lt_cap (hcap i₁ j₁ hij₁) a₁ m₁
  have hlt2 := idx_lt_cap (hcap i₂ j₂ hij₂) a₂ m₂
  have hx_eq : ∀ {k m₁' m₂' : Fin N} {a₁' a₂' : ℕ},
      m₁' ≠ k → m₂' ≠ k → m₁' ≠ m₂' →
      a₁' < q k → a₂' < q k →
      ((pairSlot k m₁' * q k + a₁' : ℕ) : ZMod (L k)) =
        ((pairSlot k m₂' * q k + a₂' : ℕ) : ZMod (L k)) → False := by
    intro k m₁' m₂' a₁' a₂' hm1 hm2 hm12 ha1 ha2 hz
    have hlt_a1 : pairSlot k m₁' * q k + a₁' < L k := by
      have hs := pairSlot_lt hm1
      have hmul : (pairSlot k m₁' + 1) * q k ≤ (N - 1) * q k := Nat.mul_le_mul_right _ hs
      have hlt_calc : pairSlot k m₁' * q k + a₁' < (N - 1) * q k := by
        calc pairSlot k m₁' * q k + a₁'
            < pairSlot k m₁' * q k + q k := Nat.add_lt_add_left ha1 _
          _ = (pairSlot k m₁' + 1) * q k := by ring
          _ ≤ (N - 1) * q k := hmul
      exact hlt_calc.trans_le (hq k)
    have hlt_a2 : pairSlot k m₂' * q k + a₂' < L k := by
      have hs := pairSlot_lt hm2
      have hmul : (pairSlot k m₂' + 1) * q k ≤ (N - 1) * q k := Nat.mul_le_mul_right _ hs
      have hlt_calc : pairSlot k m₂' * q k + a₂' < (N - 1) * q k := by
        calc pairSlot k m₂' * q k + a₂'
            < pairSlot k m₂' * q k + q k := Nat.add_lt_add_left ha2 _
          _ = (pairSlot k m₂' + 1) * q k := by ring
          _ ≤ (N - 1) * q k := hmul
      exact hlt_calc.trans_le (hq k)
    have hv := congr_arg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hlt_a1, ZMod.val_natCast_of_lt hlt_a2] at hv
    have hq_pos : 0 < q k := Nat.zero_lt_of_lt ha1
    have hdiv1 : (pairSlot k m₁' * q k + a₁') / q k = pairSlot k m₁' := by
      rw [mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt ha1, add_zero]
    have hdiv2 : (pairSlot k m₂' * q k + a₂') / q k = pairSlot k m₂' := by
      rw [mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt ha2, add_zero]
    have hps : pairSlot k m₁' = pairSlot k m₂' := by rw [← hdiv1, hv, hdiv2]
    exact hm12 (pairSlot_inj hm1 hm2 hps)
  have hqi1 : 0 < q i₁ := Nat.pos_of_ne_zero fun h => by simp [h] at hlt1
  have hqj1 : 0 < q j₁ := Nat.pos_of_ne_zero fun h => by simp [h] at hlt1
  have hqi2 : 0 < q i₂ := Nat.pos_of_ne_zero fun h => by simp [h] at hlt2
  have hqj2 : 0 < q j₂ := Nat.pos_of_ne_zero fun h => by simp [h] at hlt2
  rw [SwitchTerm.sharesIndex_def] at hsh
  rcases hsh with hi_eq | hij_eq | hji_eq | hj_eq
  · dsimp only [mkDisjointTerm] at hi_eq hf₁ hf₂
    subst hi_eq
    by_cases hj12 : j₁ = j₂
    · subst hj12
      have h1 := hf₁.1.symm.trans hf₂.1
      have h2 := hf₁.2.symm.trans hf₂.2
      have hv1 := congr_arg ZMod.val h1
      have hv2 := congr_arg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (hltI hij₁ _ hlt1),
        ZMod.val_natCast_of_lt (hltI hij₁ _ hlt2)] at hv1
      rw [ZMod.val_natCast_of_lt (hltJ hij₁ _ hlt1),
        ZMod.val_natCast_of_lt (hltJ hij₁ _ hlt2)] at hv2
      have hidx : idx₁ = idx₂ := by
        have hdv : idx₁ / q j₁ = idx₂ / q j₁ := Nat.add_left_cancel hv1
        have hmd : idx₁ % q j₁ = idx₂ % q j₁ := Nat.add_left_cancel hv2
        rw [← Nat.div_add_mod idx₁ (q j₁), ← Nat.div_add_mod idx₂ (q j₁), hdv, hmd]
      have ha : a₁ = a₂ := by
        rcases lt_trichotomy a₁ a₂ with h | rfl | h
        · have hpm := pauliOffset_mono h m₁
          dsimp only [idx₁, idx₂] at hidx; omega
        · rfl
        · have hpm := pauliOffset_mono h m₂
          dsimp only [idx₁, idx₂] at hidx; omega
      subst ha
      have hm : m₁ = m₂ := Fin.ext (by dsimp [idx₁, idx₂] at hidx; omega)
      subst hm; exact hne rfl
    · exact hx_eq hij₁.ne.symm hij₂.ne.symm hj12
        (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
        (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (hf₁.1.symm.trans hf₂.1)
  · dsimp only [mkDisjointTerm] at hij_eq hf₁ hf₂
    subst hij_eq
    have hne_pair : j₁ ≠ i₂ := (hij₂.trans hij₁).ne'
    exact hx_eq hij₁.ne.symm hij₂.ne hne_pair
      (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (Nat.mod_lt _ hqj2) (hf₁.1.symm.trans hf₂.2)
  · dsimp only [mkDisjointTerm] at hji_eq hf₁ hf₂
    subst hji_eq
    have hne_pair : i₁ ≠ j₂ := (hij₁.trans hij₂).ne
    exact hx_eq hij₁.ne hij₂.ne.symm hne_pair (Nat.mod_lt _ hqj1)
      (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (hf₁.2.symm.trans hf₂.1)
  · dsimp only [mkDisjointTerm] at hj_eq hf₁ hf₂
    subst hj_eq
    by_cases hi12 : i₁ = i₂
    · subst hi12
      have h1 := hf₁.1.symm.trans hf₂.1
      have h2 := hf₁.2.symm.trans hf₂.2
      have hv1 := congr_arg ZMod.val h1
      have hv2 := congr_arg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (hltI hij₁ _ hlt1),
        ZMod.val_natCast_of_lt (hltI hij₁ _ hlt2)] at hv1
      rw [ZMod.val_natCast_of_lt (hltJ hij₁ _ hlt1),
        ZMod.val_natCast_of_lt (hltJ hij₁ _ hlt2)] at hv2
      have hidx : idx₁ = idx₂ := by
        have hdv : idx₁ / q j₁ = idx₂ / q j₁ := Nat.add_left_cancel hv1
        have hmd : idx₁ % q j₁ = idx₂ % q j₁ := Nat.add_left_cancel hv2
        rw [← Nat.div_add_mod idx₁ (q j₁), ← Nat.div_add_mod idx₂ (q j₁), hdv, hmd]
      have ha : a₁ = a₂ := by
        rcases lt_trichotomy a₁ a₂ with h | rfl | h
        · have hpm := pauliOffset_mono h m₁
          dsimp only [idx₁, idx₂] at hidx; omega
        · rfl
        · have hpm := pauliOffset_mono h m₂
          dsimp only [idx₁, idx₂] at hidx; omega
      subst ha
      have hm : m₁ = m₂ := Fin.ext (by dsimp [idx₁, idx₂] at hidx; omega)
      subst hm; exact hne rfl
    · exact hx_eq hij₁.ne hij₂.ne hi12 (Nat.mod_lt _ hqj1) (Nat.mod_lt _ hqj1)
        (hf₁.2.symm.trans hf₂.2)

private lemma effectiveSlowHam_flatMap_sum {N : ℕ} {L : Fin N → ℕ} {α : Type*}
    (l : List α) (f : α → List (SwitchTerm L)) :
    effectiveSlowHam (l.flatMap f) = (l.map fun x => effectiveSlowHam (f x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have happ : ∀ a b : List (SwitchTerm L),
        effectiveSlowHam (a ++ b) = effectiveSlowHam a + effectiveSlowHam b := fun a b => by
      simp [effectiveSlowHam_def, List.map_append, List.sum_append]
    rw [List.flatMap_cons, happ, ih, List.map_cons, List.sum_cons]

private lemma effectiveSlowHam_allDisjointTerms {N : ℕ} (L q : Fin N → ℕ)
    (R : Fin N → Fin N → Fin 4 → ℤ) :
    effectiveSlowHam (allDisjointTerms L q R) = ∑ i : Fin N, ∑ j : Fin N,
      if hij : i < j then
        ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) /
          (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) • pauliEmbed a i j hij.ne
      else 0 := by
  have hfin : ∀ (m : ℕ) (g : Fin m → SwitchTerm L),
      effectiveSlowHam ((List.finRange m).map g) = ∑ k : Fin m, effectiveSlowHam [g k] :=
    fun m g => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.finRange_succ, List.map_cons, List.map_map, effectiveSlowHam_cons,
          Fin.sum_univ_succ, ih (g ∘ Fin.succ),
          show effectiveSlowTerm (g 0) = effectiveSlowHam [g 0] by
            simp [effectiveSlowHam_cons, effectiveSlowHam_nil]]
        rfl
  have hpair : ∀ i j (hij : i < j), effectiveSlowHam (pairDisjointTerms L q R i j hij) =
      ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) /
        (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) • pauliEmbed a i j hij.ne := fun i j hij => by
    rw [pairDisjointTerms, effectiveSlowHam_flatMap_sum, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hfin]
    have hconst : ∀ m : Fin (R i j a).natAbs, effectiveSlowHam
        [mkDisjointTerm L q i j hij a (decide (0 ≤ R i j a))
          (pauliOffset (R i j) a + m.val)] =
        ((Real.pi * (if 0 ≤ R i j a then (1 : ℝ) else -1) /
          (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) • pauliEmbed a i j hij.ne := fun m => by
      simp only [effectiveSlowHam_cons, effectiveSlowHam_nil, add_zero, effectiveSlowTerm_def,
        SwitchTerm.signReal_def, SwitchTerm.slowOp_def, mkDisjointTerm, decide_eq_true_eq]
      congr 1; split_ifs <;> push_cast <;> ring
    simp_rw [hconst, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    by_cases hnonneg : 0 ≤ R i j a
    · have hnat : ((R i j a).natAbs : ℝ) = (R i j a : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnonneg]
      simp only [hnonneg, ↓reduceIte]
      rw [← Complex.ofReal_natCast, hnat]
      push_cast; ring
    · have hlt : R i j a < 0 := Int.lt_of_not_ge hnonneg
      have hnat : ((R i j a).natAbs : ℝ) = -(R i j a : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg]
      simp only [hnonneg, ↓reduceIte]
      rw [← Complex.ofReal_natCast, hnat]
      push_cast; ring
  rw [allDisjointTerms, effectiveSlowHam_flatMap_sum, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [effectiveSlowHam_flatMap_sum, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact hpair i j hij
  · exact effectiveSlowHam_nil

/-! ### Section 2: Universal Hermitian Approximation with Disjoint Triggers -/

/-- Disjoint-trigger realization of bounded Hermitian matrices (Sections 4–5): for $N \ge 2$ and
any Hermitian matrix $H$ with all entry norms strictly below $\pi / (8 (N-1)^2)$, there exist
pairwise coprime periods $L_i$ and a switch list satisfying `TriggersDisjointOnOverlap` whose
`effectiveSlowHam` approximates $H$ uniformly within $\varepsilon$. -/
theorem approx_bounded_isHermitian_disjoint {N : ℕ} (hN : 2 ≤ N)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (hbound : ∀ r c : Fin N, ‖H r c‖ < Real.pi / (8 * ((N - 1 : ℕ) : ℝ) ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Fin N → ℕ) (_ : ∀ i, NeZero (L i))
      (terms : List (SwitchTerm L)),
      Pairwise (fun i j => Nat.Coprime (L i) (L j)) ∧
      TriggersDisjointOnOverlap terms ∧
      ∀ r c : Fin N, ‖effectiveSlowHam terms r c - H r c‖ < ε := by
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N - 1)
  have hcoeff_lt : ∀ i j : Fin N,
      ∑ a : Fin 4, |pauliEmbedCoeff H a i j| <
        Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) := fun i j => by
    calc ∑ a : Fin 4, |pauliEmbedCoeff H a i j|
        < 4 * (Real.pi / (8 * ((N - 1 : ℕ) : ℝ) ^ 2)) :=
          pauliEmbedCoeff_sum_abs_lt H hbound i j
      _ = Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) := by ring
  let i0 : Fin N := ⟨0, by omega⟩
  let maxDelta : ℝ :=
    Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) -
      Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
        (fun p : Fin N × Fin N => ∑ a : Fin 4, |pauliEmbedCoeff H a p.1 p.2|)
  have hmax_pos : 0 < maxDelta := by
    simp only [maxDelta, sub_pos]
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' ⟨(i0, i0), Finset.mem_univ _⟩
      (fun p : Fin N × Fin N => ∑ a : Fin 4, |pauliEmbedCoeff H a p.1 p.2|)
    rw [hp]; exact hcoeff_lt p.1 p.2
  have hcoeff_gap : ∀ i j : Fin N,
      ∑ a : Fin 4, |pauliEmbedCoeff H a i j| ≤
        Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) - maxDelta := fun i j => by
    have hle : ∑ a : Fin 4, |pauliEmbedCoeff H a i j| ≤
        Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
          (fun p : Fin N × Fin N => ∑ a : Fin 4, |pauliEmbedCoeff H a p.1 p.2|) :=
      Finset.le_sup' (fun p : Fin N × Fin N => ∑ a : Fin 4, |pauliEmbedCoeff H a p.1 p.2|)
        (Finset.mem_univ (i, j))
    dsimp only [maxDelta]
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (N : ℝ) < M ∧ 0 < M ∧
      (4 : ℝ) * (N : ℝ) * (N : ℝ) * (Real.pi / 2) / ((M : ℝ) ^ 2) < ε ∧
      4 * Real.pi / ((M : ℝ) ^ 2) < maxDelta / 2 ∧
      (2 * ((N - 1 : ℕ) : ℝ) / (M : ℝ) + ((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2)) *
        Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) < maxDelta / 2 := by
    let C₁ : ℝ := 4 * (N : ℝ) * (N : ℝ) * (Real.pi / 2) / ε
    let C₂ : ℝ := 4 * Real.pi / (maxDelta / 2)
    let C₃ : ℝ :=
      4 * ((N - 1 : ℕ) : ℝ) * Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (maxDelta / 2))
    let C₄ : ℝ :=
      2 * ((N - 1 : ℕ) : ℝ) ^ 2 * Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (maxDelta / 2))
    obtain ⟨M, hM⟩ := exists_nat_gt (max (N : ℝ) (max C₁ (max C₂ (max C₃ C₄))))
    have hMN : (N : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
    have hMC1 : C₁ < M := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM
    have hMC2 : C₂ < M :=
      lt_of_le_of_lt
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM
    have hMC3 : C₃ < M :=
      lt_of_le_of_lt (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hM
    have hMC4 : C₄ < M :=
      lt_of_le_of_lt (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hM
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hM1 : (1 : ℝ) < M := by linarith
    have hM0 : (0 : ℝ) < M := by linarith
    have hMleM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    refine ⟨M, hMN, by exact_mod_cast hM0, ?_, ?_, ?_⟩
    · rw [div_lt_iff₀ (sq_pos_of_pos hM0)]
      have : 4 * (N : ℝ) * (N : ℝ) * (Real.pi / 2) < ε * M := by
        have h := (div_lt_iff₀ hε).mp hMC1; linarith
      nlinarith
    · rw [div_lt_iff₀ (sq_pos_of_pos hM0)]
      have : 4 * Real.pi < (maxDelta / 2) * M := by
        have h := (div_lt_iff₀ (half_pos hmax_pos)).mp hMC2; linarith
      nlinarith
    · have hA : 2 * ((N - 1 : ℕ) : ℝ) / (M : ℝ) * Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) <
          maxDelta / 4 := by
        have hden : 0 < 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (maxDelta / 2) := by positivity
        have h := (div_lt_iff₀ hden).mp hMC3
        rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
        linarith
      have hB : ((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2) * Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) <
          maxDelta / 4 := by
        have hden : 0 < 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (maxDelta / 2) := by positivity
        have h := (div_lt_iff₀ hden).mp hMC4
        rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
        have h1 : ((N - 1 : ℕ) : ℝ) ^ 2 * Real.pi <
            (M : ℝ) * (((N - 1 : ℕ) : ℝ) ^ 2 * (maxDelta / 2)) := by linarith
        have hpos_d : 0 < ((N - 1 : ℕ) : ℝ) ^ 2 * (maxDelta / 2) := by positivity
        nlinarith [hMleM2, hpos_d]
      have hsplit : (2 * ((N - 1 : ℕ) : ℝ) / (M : ℝ) + ((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2)) *
          Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) =
          2 * ((N - 1 : ℕ) : ℝ) / (M : ℝ) * Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) +
          ((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2) * Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) := by
        ring
      linarith
  obtain ⟨L, hLM, hcop⟩ := exists_pairwise_coprime_gt N M
  have hNe : ∀ i, NeZero (L i) := fun i => ⟨Nat.ne_of_gt (lt_trans hM.2.1 (hLM i))⟩
  let q : Fin N → ℕ := fun i => L i / (N - 1)
  have hq_le : ∀ i, (N - 1) * q i ≤ L i := fun i => Nat.mul_div_le (L i) (N - 1)
  have hq_gt : ∀ i, L i < (N - 1) * q i + (N - 1) := fun i => by
    have hN1 : 0 < N - 1 := by omega
    have hrem : L i = (N - 1) * q i + L i % (N - 1) := (Nat.div_add_mod (L i) (N - 1)).symm
    have hmod : L i % (N - 1) < N - 1 := Nat.mod_lt _ hN1
    omega
  let R : Fin N → Fin N → Fin 4 → ℤ := fun i j a =>
    Int.floor (pauliEmbedCoeff H a i j * (2 * ((L i * L j : ℕ) : ℝ) / Real.pi))
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM.2.1
  have hcap : ∀ i j : Fin N, i < j → ∑ a : Fin 4, (R i j a).natAbs ≤ q i * q j := by
    intro i j _hij
    have hLi : (M : ℝ) < L i := Nat.cast_lt.mpr (hLM i)
    have hLj : (M : ℝ) < L j := Nat.cast_lt.mpr (hLM j)
    have hLi_nat : 0 < L i := Nat.zero_lt_of_lt (hLM i)
    have hLj_nat : 0 < L j := Nat.zero_lt_of_lt (hLM j)
    have hprod_nat : 0 < L i * L j := Nat.mul_pos hLi_nat hLj_nat
    have hLi_pos : (0 : ℝ) < L i := Nat.cast_pos.mpr hLi_nat
    have hLj_pos : (0 : ℝ) < L j := Nat.cast_pos.mpr hLj_nat
    have hscale_pos : (0 : ℝ) < 2 * ((L i * L j : ℕ) : ℝ) / Real.pi := by positivity
    have hR_le : ∀ a : Fin 4, ((R i j a).natAbs : ℝ) ≤
        |pauliEmbedCoeff H a i j| * (2 * ((L i * L j : ℕ) : ℝ) / Real.pi) + 1 := fun a => by
      let x := pauliEmbedCoeff H a i j * (2 * ((L i * L j : ℕ) : ℝ) / Real.pi)
      have hfl : (R i j a : ℝ) ≤ x := Int.floor_le x
      have hlt : x - 1 < (R i j a : ℝ) := Int.sub_one_lt_floor x
      have habs : |(R i j a : ℝ)| ≤ |x| + 1 := by
        rw [abs_le]; constructor <;> linarith [le_abs_self x, neg_le_abs x]
      have hnat : ((R i j a).natAbs : ℝ) = |(R i j a : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hnat]; refine habs.trans_eq ?_
      rw [abs_mul, abs_of_pos hscale_pos]
    have hsumR : (∑ a : Fin 4, ((R i j a).natAbs : ℝ)) ≤
        (∑ a : Fin 4, |pauliEmbedCoeff H a i j|) *
          (2 * ((L i * L j : ℕ) : ℝ) / Real.pi) + 4 := by
      calc (∑ a : Fin 4, ((R i j a).natAbs : ℝ))
          ≤ ∑ a : Fin 4,
              (|pauliEmbedCoeff H a i j| * (2 * ((L i * L j : ℕ) : ℝ) / Real.pi) + 1) :=
            Finset.sum_le_sum fun a _ => hR_le a
        _ = (∑ a : Fin 4, |pauliEmbedCoeff H a i j|) *
              (2 * ((L i * L j : ℕ) : ℝ) / Real.pi) + 4 := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_fin]
            norm_num
    have h_l_real : (L i : ℝ) * (L j : ℝ) = ((L i * L j : ℕ) : ℝ) := by push_cast; ring
    have h4_bound : (4 : ℝ) * Real.pi / (2 * ((L i * L j : ℕ) : ℝ)) < maxDelta / 2 := by
      have hM2 : (M : ℝ) ^ 2 < ((L i * L j : ℕ) : ℝ) := by rw [← h_l_real]; nlinarith
      calc (4 : ℝ) * Real.pi / (2 * ((L i * L j : ℕ) : ℝ))
          ≤ 4 * Real.pi / ((M : ℝ) ^ 2) := by
            gcongr; nlinarith [sq_pos_of_pos hM_pos]
        _ < maxDelta / 2 := hM.2.2.2.1
    have hq_bound : (Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) - maxDelta / 2) *
        (2 * ((L i * L j : ℕ) : ℝ) / Real.pi) ≤ (q i : ℝ) * (q j : ℝ) := by
      have hqi_r : (L i : ℝ) - ((N - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * (q i : ℝ) := by
        have hlt_n := hq_gt i
        have hcast : (L i : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * (q i : ℝ) + ((N - 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_n.le
        linarith
      have hqj_r : (L j : ℝ) - ((N - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * (q j : ℝ) := by
        have hlt_n := hq_gt j
        have hcast : (L j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * (q j : ℝ) + ((N - 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_n.le
        linarith
      have h1_ratio : 1 - ((N - 1 : ℕ) : ℝ) / (M : ℝ) ≤
          ((N - 1 : ℕ) : ℝ) * (q i : ℝ) / (L i : ℝ) := by
        rw [le_div_iff₀ hLi_pos, sub_mul, one_mul, div_mul_eq_mul_div]
        have hdiv : ((N - 1 : ℕ) : ℝ) * (L i : ℝ) / (M : ℝ) ≥ ((N - 1 : ℕ) : ℝ) := by
          rw [ge_iff_le, le_div_iff₀ hM_pos]
          exact mul_le_mul_of_nonneg_left hLi.le (by positivity)
        linarith
      have h2_ratio : 1 - ((N - 1 : ℕ) : ℝ) / (M : ℝ) ≤
          ((N - 1 : ℕ) : ℝ) * (q j : ℝ) / (L j : ℝ) := by
        rw [le_div_iff₀ hLj_pos, sub_mul, one_mul, div_mul_eq_mul_div]
        have hdiv : ((N - 1 : ℕ) : ℝ) * (L j : ℝ) / (M : ℝ) ≥ ((N - 1 : ℕ) : ℝ) := by
          rw [ge_iff_le, le_div_iff₀ hM_pos]
          exact mul_le_mul_of_nonneg_left hLj.le (by positivity)
        linarith
      have hprod_nonneg : 0 ≤ 1 - ((N - 1 : ℕ) : ℝ) / (M : ℝ) := by
        have h1M : ((N - 1 : ℕ) : ℝ) < (M : ℝ) :=
          lt_of_le_of_lt (by exact_mod_cast Nat.sub_le N 1) hM.1
        rw [sub_nonneg, div_le_one hM_pos]
        exact h1M.le
      have hprod : (1 - ((N - 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 ≤
          ((N - 1 : ℕ) : ℝ) ^ 2 * ((q i : ℝ) * (q j : ℝ)) / ((L i * L j : ℕ) : ℝ) := by
        have hm := mul_le_mul h1_ratio h2_ratio hprod_nonneg (by positivity)
        rw [← sq] at hm
        refine hm.trans_eq ?_
        rw [← h_l_real]; ring
      have hexp : 1 - (2 * ((N - 1 : ℕ) : ℝ) / (M : ℝ) +
          ((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2)) ≤
          (1 - ((N - 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
        have heq : (1 - ((N - 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 -
            (1 - (2 * ((N - 1 : ℕ) : ℝ) / (M : ℝ) +
              ((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2))) =
            2 * (((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2)) := by ring
        linarith [show (0 : ℝ) ≤ 2 * (((N - 1 : ℕ) : ℝ) ^ 2 / ((M : ℝ) ^ 2)) by positivity]
      have hmain : Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) - maxDelta / 2 ≤
          ((N - 1 : ℕ) : ℝ) ^ 2 * ((q i : ℝ) * (q j : ℝ)) / ((L i * L j : ℕ) : ℝ) *
            (Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2)) := by
        have hstep1 := hexp.trans hprod
        have hstep2 := mul_le_mul_of_nonneg_right hstep1
          (by positivity : 0 ≤ Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2))
        rw [sub_mul, one_mul, ← mul_div_assoc] at hstep2
        linarith [hM.2.2.2.2]
      have hmul2 := mul_le_mul_of_nonneg_right hmain hscale_pos.le
      refine hmul2.trans_eq ?_
      field_simp [hN1_pos.ne', Real.pi_ne_zero]
    have htot : (∑ a : Fin 4, |pauliEmbedCoeff H a i j|) *
        (2 * ((L i * L j : ℕ) : ℝ) / Real.pi) + 4 ≤ (q i : ℝ) * (q j : ℝ) := by
      have h1 : (∑ a : Fin 4, |pauliEmbedCoeff H a i j|) +
          4 * Real.pi / (2 * ((L i * L j : ℕ) : ℝ)) ≤
          Real.pi / (2 * ((N - 1 : ℕ) : ℝ) ^ 2) - maxDelta / 2 := by
        linarith [hcoeff_gap i j, h4_bound]
      have h2 := mul_le_mul_of_nonneg_right h1 hscale_pos.le
      have h3 : (4 * Real.pi / (2 * ((L i * L j : ℕ) : ℝ))) *
          (2 * ((L i * L j : ℕ) : ℝ) / Real.pi) = 4 := by
        field_simp [hLi_pos.ne', hLj_pos.ne', Real.pi_ne_zero]
      rw [add_mul, h3] at h2
      exact h2.trans hq_bound
    exact_mod_cast hsumR.trans htot
  refine ⟨L, hNe, allDisjointTerms L q R, hcop,
    disjointTerms_triggersDisjoint hN L q hq_le R hcap, fun r c => ?_⟩
  rw [effectiveSlowHam_allDisjointTerms, isHermitian_eq_sum_pauliEmbed hN hH]
  have hdiff : (∑ i : Fin N, ∑ j : Fin N,
      if hij : i < j then
        ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) : ℝ) : ℂ) •
          pauliEmbed a i j hij.ne
      else 0) -
      (∑ i : Fin N, ∑ j : Fin N,
        if hij : i < j then
          ∑ a : Fin 4, (pauliEmbedCoeff H a i j : ℂ) • pauliEmbed a i j hij.ne
        else 0) =
      ∑ i : Fin N, ∑ j : Fin N,
        if hij : i < j then
          ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
            pauliEmbedCoeff H a i j : ℝ) : ℂ) • pauliEmbed a i j hij.ne
        else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sub_smul, Complex.ofReal_sub]
    · simp
  rw [← Matrix.sub_apply, hdiff, Matrix.sum_apply]
  simp only [Matrix.sum_apply]
  have hterm_norm : ∀ i j : Fin N, ‖(if hij : i < j then
      ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
        pauliEmbedCoeff H a i j : ℝ) : ℂ) • pauliEmbed a i j hij.ne else 0) r c‖ ≤
      4 * (Real.pi / 2) / ((M : ℝ) ^ 2) := fun i j => by
    split_ifs with hij
    · rw [Matrix.sum_apply]
      refine (norm_sum_le Finset.univ _).trans ?_
      have hcomp : ∀ a : Fin 4, ‖(((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
          pauliEmbedCoeff H a i j : ℝ) : ℂ) • pauliEmbed a i j hij.ne) r c‖ ≤
          (Real.pi / 2) / ((M : ℝ) ^ 2) := fun a => by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hLi : (M : ℝ) < L i := Nat.cast_lt.mpr (hLM i)
        have hLj : (M : ℝ) < L j := Nat.cast_lt.mpr (hLM j)
        have hLi_nat : 0 < L i := Nat.zero_lt_of_lt (hLM i)
        have hLj_nat : 0 < L j := Nat.zero_lt_of_lt (hLM j)
        have hprod_nat : 0 < L i * L j := Nat.mul_pos hLi_nat hLj_nat
        have hLi_pos : (0 : ℝ) < L i := Nat.cast_pos.mpr hLi_nat
        have hLj_pos : (0 : ℝ) < L j := Nat.cast_pos.mpr hLj_nat
        have hscale_pos : (0 : ℝ) < 2 * ((L i * L j : ℕ) : ℝ) / Real.pi := by positivity
        let x := pauliEmbedCoeff H a i j * (2 * ((L i * L j : ℕ) : ℝ) / Real.pi)
        have hx_err : |(R i j a : ℝ) - x| ≤ 1 := by
          have hfl : (R i j a : ℝ) ≤ x := Int.floor_le x
          have hlt : x - 1 < (R i j a : ℝ) := Int.sub_one_lt_floor x
          rw [abs_le]; constructor <;> linarith
        have hdiv_err : |Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
            pauliEmbedCoeff H a i j| ≤ (Real.pi / 2) / ((M : ℝ) ^ 2) := by
          have heq : Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
              pauliEmbedCoeff H a i j =
              ((R i j a : ℝ) - x) * (Real.pi / (2 * ((L i * L j : ℕ) : ℝ))) := by
            dsimp [x]; field_simp [hLi_pos.ne', hLj_pos.ne', Real.pi_ne_zero]
          rw [heq, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (2 * ((L i * L j : ℕ) : ℝ)))]
          have h1 : |(R i j a : ℝ) - x| * (Real.pi / (2 * ((L i * L j : ℕ) : ℝ))) ≤
              1 * (Real.pi / (2 * ((L i * L j : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hx_err (by positivity)
          have hM2 : (M : ℝ) ^ 2 ≤ ((L i * L j : ℕ) : ℝ) := by
            have : (L i : ℝ) * (L j : ℝ) = ((L i * L j : ℕ) : ℝ) := by push_cast; ring
            rw [← this]; nlinarith
          have h2 : Real.pi / (2 * ((L i * L j : ℕ) : ℝ)) ≤ (Real.pi / 2) / ((M : ℝ) ^ 2) := by
            rw [div_div]
            exact div_le_div_of_nonneg_left Real.pi_pos.le
              (mul_pos two_pos (sq_pos_of_pos hM_pos))
              (mul_le_mul_of_nonneg_left hM2 zero_le_two)
          linarith
        have hpnorm := pauliEmbed_norm_le_one a i j hij.ne r c
        calc |Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) - pauliEmbedCoeff H a i j| *
              ‖pauliEmbed a i j hij.ne r c‖
            ≤ |Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) - pauliEmbedCoeff H a i j| *
                1 := mul_le_mul_of_nonneg_left hpnorm (abs_nonneg _)
          _ ≤ (Real.pi / 2) / ((M : ℝ) ^ 2) := by linarith
      calc ∑ a : Fin 4, ‖(((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
              pauliEmbedCoeff H a i j : ℝ) : ℂ) • pauliEmbed a i j hij.ne) r c‖
          ≤ ∑ _a : Fin 4, (Real.pi / 2) / ((M : ℝ) ^ 2) := Finset.sum_le_sum fun a _ => hcomp a
        _ = 4 * (Real.pi / 2) / ((M : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_fin]; ring
    · simp only [Matrix.zero_apply, norm_zero]; positivity
  calc ‖∑ i : Fin N, ∑ j : Fin N, (if hij : i < j then
        ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
          pauliEmbedCoeff H a i j : ℝ) : ℂ) • pauliEmbed a i j hij.ne else 0) r c‖
      ≤ ∑ i : Fin N, ‖∑ j : Fin N, (if hij : i < j then
        ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
          pauliEmbedCoeff H a i j : ℝ) : ℂ) • pauliEmbed a i j hij.ne else 0) r c‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖(if hij : i < j then
        ∑ a : Fin 4, ((Real.pi * (R i j a : ℝ) / (2 * ((L i * L j : ℕ) : ℝ)) -
          pauliEmbedCoeff H a i j : ℝ) : ℂ) • pauliEmbed a i j hij.ne else 0) r c‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, 4 * (Real.pi / 2) / ((M : ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_norm i j
    _ = 4 * (N : ℝ) * (N : ℝ) * (Real.pi / 2) / ((M : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ < ε := hM.2.2.1

/-- Universal Hermitian approximation with disjoint triggers and pairwise coprime periods
(Section 5): for any $N \ge 2$, any Hermitian matrix $H$, and any $\varepsilon > 0$, there exists
a positive time/energy rescaling $s > 0$, pairwise coprime periods $L_i$, and a switch list with
`TriggersDisjointOnOverlap` such that `s • effectiveSlowHam terms` approximates $H$ within
$\varepsilon$. -/
theorem approx_isHermitian_rescaled_disjoint {N : ℕ} (hN : 2 ≤ N)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ) (_ : 0 < s) (L : Fin N → ℕ) (_ : ∀ i, NeZero (L i))
      (terms : List (SwitchTerm L)),
      Pairwise (fun i j => Nat.Coprime (L i) (L j)) ∧
      TriggersDisjointOnOverlap terms ∧
      ∀ r c : Fin N, ‖(s • effectiveSlowHam terms) r c - H r c‖ < ε := by
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  let i0 : Fin N := ⟨0, by omega⟩
  let B : ℝ := 1 + Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
    (fun p : Fin N × Fin N => ‖H p.1 p.2‖)
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ Finset.univ.sup' ⟨(i0, i0), Finset.mem_univ _⟩
        (fun p : Fin N × Fin N => ‖H p.1 p.2‖) :=
      (norm_nonneg (H i0 i0)).trans
        (Finset.le_sup' (fun p : Fin N × Fin N => ‖H p.1 p.2‖) (Finset.mem_univ (i0, i0)))
    linarith
  have hB_gt : ∀ r c : Fin N, ‖H r c‖ < B := fun r c => by
    have hle := Finset.le_sup' (fun p : Fin N × Fin N => ‖H p.1 p.2‖) (Finset.mem_univ (r, c))
    linarith
  let cscale : ℝ := Real.pi / (8 * ((N - 1 : ℕ) : ℝ) ^ 2 * B)
  have hc_pos : 0 < cscale := by positivity
  let H' : Matrix (Fin N) (Fin N) ℂ := (cscale : ℂ) • H
  have hH' : H'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
  have hbound' : ∀ r c : Fin N, ‖H' r c‖ < Real.pi / (8 * ((N - 1 : ℕ) : ℝ) ^ 2) := fun r c => by
    dsimp only [H']
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc_pos]
    calc cscale * ‖H r c‖ < cscale * B := mul_lt_mul_of_pos_left (hB_gt r c) hc_pos
      _ = Real.pi / (8 * ((N - 1 : ℕ) : ℝ) ^ 2) := by
          dsimp [cscale]; field_simp [hN1_pos.ne', hB_pos.ne']
  obtain ⟨L, hNe, terms, hcop, hdisj, happrox⟩ :=
    approx_bounded_isHermitian_disjoint hN hH' hbound' (mul_pos hc_pos hε)
  refine ⟨cscale⁻¹, inv_pos.mpr hc_pos, L, hNe, terms, hcop, hdisj, fun r c => ?_⟩
  have heq : (cscale⁻¹ • effectiveSlowHam terms) r c - H r c =
      ((cscale⁻¹ : ℝ) : ℂ) * (effectiveSlowHam terms r c - H' r c) := by
    simp only [H', Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne',
      Complex.ofReal_one, one_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos)]
  calc cscale⁻¹ * ‖effectiveSlowHam terms r c - H' r c‖
      < cscale⁻¹ * (cscale * ε) := mul_lt_mul_of_pos_left (happrox r c) (inv_pos.mpr hc_pos)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]

/-! ### Section 3: Concrete Non-Vacuity and Non-Commuting Trigger-Order Dependence -/

/-- Concrete coprime fast periods `L = ![2, 3]` for $N = 2$. -/
@[expose] def witnessL : Fin 2 → ℕ := ![2, 3]

local instance instNeZeroWitnessL (i : Fin 2) : NeZero (witnessL i) := by
  fin_cases i <;> exact ⟨by decide⟩

/-- Definitional expansion of `witnessL`. -/
theorem witnessL_def : witnessL = ![2, 3] := by rfl

/-- Concrete commuting switch terms on `witnessL`: $\sigma_3(0,1)$ with $+1$ at $(0,0)$ and
$I(0,1)$ with $-1$ at $(1,1)$. -/
def witnessCommTerms : List (SwitchTerm witnessL) :=
  [⟨0, 1, by decide, 3, true, 0, 0⟩, ⟨0, 1, by decide, 0, false, 1, 1⟩]

/-- Definitional expansion of `witnessCommTerms`. -/
theorem witnessCommTerms_def :
    witnessCommTerms =
      [⟨0, 1, by decide, 3, true, 0, 0⟩, ⟨0, 1, by decide, 0, false, 1, 1⟩] := by rfl

/-- Concrete non-vacuity check: `witnessL` is pairwise coprime, `witnessCommTerms` satisfies
`TriggersDisjointOnOverlap` and `AllTermsCommute`, has nonzero `effectiveSlowHam`, and
instantiates the exact commuting Floquet period theorem `discreteStepOp_pow_fastPeriod_of_commute`.
-/
theorem witness_commuting_floquet_nonvacuous :
    (∀ i, NeZero (witnessL i)) ∧
    Pairwise (fun i j => Nat.Coprime (witnessL i) (witnessL j)) ∧
    TriggersDisjointOnOverlap witnessCommTerms ∧
    AllTermsCommute witnessCommTerms ∧
    effectiveSlowHam witnessCommTerms ≠ 0 ∧
    (discreteStepOp witnessCommTerms) ^ fastPeriod witnessL =
      (1 : Matrix (FastState witnessL) (FastState witnessL) ℂ) ⊗ₖ
        NormedSpace.exp
          (-(Complex.I * (fastPeriod witnessL : ℂ)) • effectiveSlowHam witnessCommTerms) := by
  have hNe : ∀ i, NeZero (witnessL i) := fun i => by
    rw [witnessL_def]
    fin_cases i <;> exact ⟨by decide⟩
  have hcop : Pairwise (fun i j => Nat.Coprime (witnessL i) (witnessL j)) := by
    intro i j hij
    rw [witnessL_def]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hdisj : TriggersDisjointOnOverlap witnessCommTerms := by
    rw [TriggersDisjointOnOverlap_def]
    refine ⟨?_, fun t₁ ht₁ t₂ ht₂ hne _ x ⟨hf₁, hf₂⟩ => ?_⟩
    · rw [witnessCommTerms_def]
      decide
    · rw [SwitchTerm.fires_def] at hf₁ hf₂
      simp only [witnessCommTerms_def, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      · exact hne rfl
      · have h0 : (0 : ZMod (witnessL 0)) = 1 := hf₁.1.symm.trans hf₂.1
        rw [witnessL_def, Matrix.cons_val_zero] at h0
        exact absurd h0 (by decide)
      · have h0 : (1 : ZMod (witnessL 0)) = 0 := hf₁.1.symm.trans hf₂.1
        rw [witnessL_def, Matrix.cons_val_zero] at h0
        exact absurd h0 (by decide)
      · exact hne rfl
  have hcomm : AllTermsCommute witnessCommTerms := by
    rw [AllTermsCommute_def]
    intro t₁ ht₁ t₂ ht₂
    simp only [witnessCommTerms_def, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
    · exact Commute.refl _
    · rw [Commute, SemiconjBy]; ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, SwitchTerm.slowOp_def, pauliEmbed_def,
          pauli4_zero, pauli4_three, pauliMat_two]
    · rw [Commute, SemiconjBy]; ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, SwitchTerm.slowOp_def, pauliEmbed_def,
          pauli4_zero, pauli4_three, pauliMat_two]
    · exact Commute.refl _
  have hnz : effectiveSlowHam witnessCommTerms ≠ 0 := by
    intro h0
    have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h0
    simp only [witnessCommTerms_def, witnessL_def, effectiveSlowHam_cons, effectiveSlowHam_nil,
      add_zero, Matrix.add_apply, effectiveSlowTerm_apply, SwitchTerm.signReal_def,
      SwitchTerm.slowOp_def, pauliEmbed_apply_jj, pauli4_zero, pauli4_three, pauliMat_two,
      Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.zero_apply] at h11
    have hre := congr_arg Complex.re h11
    simp at hre
    linarith [Real.pi_pos]
  exact ⟨hNe, hcop, hdisj, hcomm, hnz,
    discreteStepOp_pow_fastPeriod_of_commute witnessCommTerms hcop hcomm⟩

/-- First witness list for non-commuting trigger-order dependence: $\sigma_1(0,1)$ at $(0,0)$,
$\sigma_3(0,1)$ at $(1,1)$. -/
def orderListA : List (SwitchTerm witnessL) :=
  [⟨0, 1, by decide, 1, true, 0, 0⟩, ⟨0, 1, by decide, 3, true, 1, 1⟩]

/-- Definitional expansion of `orderListA`. -/
theorem orderListA_def :
    orderListA = [⟨0, 1, by decide, 1, true, 0, 0⟩, ⟨0, 1, by decide, 3, true, 1, 1⟩] := by rfl

/-- Second witness list for non-commuting trigger-order dependence: $\sigma_3(0,1)$ at $(0,0)$,
$\sigma_1(0,1)$ at $(1,1)$. -/
def orderListB : List (SwitchTerm witnessL) :=
  [⟨0, 1, by decide, 3, true, 0, 0⟩, ⟨0, 1, by decide, 1, true, 1, 1⟩]

/-- Definitional expansion of `orderListB`. -/
theorem orderListB_def :
    orderListB = [⟨0, 1, by decide, 3, true, 0, 0⟩, ⟨0, 1, by decide, 1, true, 1, 1⟩] := by rfl

/-- Concrete non-commuting trigger-order witness (Section 5): swapping the trigger
locations of $\sigma_1(0,1)$ and $\sigma_3(0,1)$ preserves `effectiveSlowHam` identically while
changing the exact discrete period-6 unitary operator `(discreteStepOp terms)^6`. -/
theorem witness_noncommuting_order_dependence :
    TriggersDisjointOnOverlap orderListA ∧
    TriggersDisjointOnOverlap orderListB ∧
    effectiveSlowHam orderListA = effectiveSlowHam orderListB ∧
    (discreteStepOp orderListA) ^ 6 ≠ (discreteStepOp orderListB) ^ 6 := by
  have hdisjA : TriggersDisjointOnOverlap orderListA := by
    rw [TriggersDisjointOnOverlap_def]
    refine ⟨?_, fun t₁ ht₁ t₂ ht₂ hne _ x ⟨hf₁, hf₂⟩ => ?_⟩
    · rw [orderListA_def]; decide
    · rw [SwitchTerm.fires_def] at hf₁ hf₂
      simp only [orderListA_def, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      · exact hne rfl
      · have h0 : (0 : ZMod (witnessL 0)) = 1 := hf₁.1.symm.trans hf₂.1
        rw [witnessL_def, Matrix.cons_val_zero] at h0
        exact absurd h0 (by decide)
      · have h0 : (1 : ZMod (witnessL 0)) = 0 := hf₁.1.symm.trans hf₂.1
        rw [witnessL_def, Matrix.cons_val_zero] at h0
        exact absurd h0 (by decide)
      · exact hne rfl
  have hdisjB : TriggersDisjointOnOverlap orderListB := by
    rw [TriggersDisjointOnOverlap_def]
    refine ⟨?_, fun t₁ ht₁ t₂ ht₂ hne _ x ⟨hf₁, hf₂⟩ => ?_⟩
    · rw [orderListB_def]; decide
    · rw [SwitchTerm.fires_def] at hf₁ hf₂
      simp only [orderListB_def, List.mem_cons, List.not_mem_nil, or_false] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      · exact hne rfl
      · have h0 : (0 : ZMod (witnessL 0)) = 1 := hf₁.1.symm.trans hf₂.1
        rw [witnessL_def, Matrix.cons_val_zero] at h0
        exact absurd h0 (by decide)
      · have h0 : (1 : ZMod (witnessL 0)) = 0 := hf₁.1.symm.trans hf₂.1
        rw [witnessL_def, Matrix.cons_val_zero] at h0
        exact absurd h0 (by decide)
      · exact hne rfl
  have heff : effectiveSlowHam orderListA = effectiveSlowHam orderListB := by
    rw [orderListA_def, orderListB_def, effectiveSlowHam_cons, effectiveSlowHam_cons,
      effectiveSlowHam_cons, effectiveSlowHam_cons, effectiveSlowHam_nil, add_zero, add_zero]
    simp only [effectiveSlowTerm_def, SwitchTerm.signReal_def, SwitchTerm.slowOp_def]
    rw [add_comm]
  have hneq : (discreteStepOp orderListA) ^ 6 ≠ (discreteStepOp orderListB) ^ 6 := by
    intro heq
    have hpowA := discreteStepOp_pow orderListA 6
    have hpowB := discreteStepOp_pow orderListB 6
    rw [hpowA, hpowB] at heq
    have hx0 : ∀ m : ℕ, (fastStep witnessL ^ m) (0 : FastState witnessL) =
        fun i => (m : ZMod (witnessL i)) := fun m => by
      ext i; rw [fastStep_pow_apply, Pi.zero_apply, zero_add]
    have hnot0 : ∀ m ∈ ([5, 4, 3, 2] : List ℕ),
        ¬ ((m : ZMod (witnessL 0)) = 0 ∧ (m : ZMod (witnessL 1)) = 0) := by
      rw [witnessL_def]; decide
    have hnot1 : ∀ m ∈ ([5, 4, 3, 2] : List ℕ),
        ¬ ((m : ZMod (witnessL 0)) = 1 ∧ (m : ZMod (witnessL 1)) = 1) := by
      rw [witnessL_def]; decide
    have hA_prod : ((List.range 6).reverse.map (fun m =>
        NormedSpace.exp (-Complex.I • slowHamAt orderListA
          ((fastStep witnessL ^ m) (0 : FastState witnessL))))).prod =
        -(pauli4 3 * pauli4 1) := by
      rw [show (List.range 6).reverse = [5, 4, 3, 2, 1, 0] by decide]
      have hnoop : ∀ m ∈ ([5, 4, 3, 2] : List ℕ),
          slowHamAt orderListA ((fastStep witnessL ^ m) (0 : FastState witnessL)) = 0 := by
        intro m hm
        have hx := hx0 m
        have hn0 := hnot0 m hm
        have hn1 := hnot1 m hm
        simp only [orderListA_def, slowHamAt_cons, slowHamAt_nil, SwitchTerm.fires_def, hx,
          hn0, hn1, ↓reduceIte, add_zero]
      have hf1 : slowHamAt orderListA ((fastStep witnessL ^ 1) (0 : FastState witnessL)) =
          ((Real.pi / 2 : ℝ) : ℂ) • pauli4 3 := by
        simp only [orderListA_def, slowHamAt_cons, slowHamAt_nil, add_zero, SwitchTerm.fires_def,
          hx0, Nat.cast_one, SwitchTerm.signReal_def, SwitchTerm.slowOp_def]
        have h0 : ¬ ((1 : ZMod (witnessL 0)) = 0 ∧ (1 : ZMod (witnessL 1)) = 0) := by
          rw [witnessL_def]; decide
        have h1 : (1 : ZMod (witnessL 0)) = 1 ∧ (1 : ZMod (witnessL 1)) = 1 := by
          rw [witnessL_def]; decide
        simp only [h0, h1, ↓reduceIte, zero_add]
        ext r c
        fin_cases r <;> fin_cases c <;> simp [pauliEmbed_def, pauli4_three, pauliMat_two]
      have hf0 : slowHamAt orderListA ((fastStep witnessL ^ 0) (0 : FastState witnessL)) =
          ((Real.pi / 2 : ℝ) : ℂ) • pauli4 1 := by
        simp only [orderListA_def, slowHamAt_cons, slowHamAt_nil, add_zero, SwitchTerm.fires_def,
          hx0, Nat.cast_zero, SwitchTerm.signReal_def, SwitchTerm.slowOp_def]
        have h0 : (0 : ZMod (witnessL 0)) = 0 ∧ (0 : ZMod (witnessL 1)) = 0 := by
          rw [witnessL_def]; decide
        have h1 : ¬ ((0 : ZMod (witnessL 0)) = 1 ∧ (0 : ZMod (witnessL 1)) = 1) := by
          rw [witnessL_def]; decide
        simp only [h0, h1, ↓reduceIte, add_zero]
        ext r c
        fin_cases r <;> fin_cases c <;> simp [pauliEmbed_def, pauli4_one, pauliMat_zero]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hnoop 5 (by decide), hnoop 4 (by decide), hnoop 3 (by decide), hnoop 2 (by decide),
        hf1, hf0, smul_zero, NormedSpace.exp_zero, one_mul]
      rw [show -Complex.I • (((Real.pi / 2 : ℝ) : ℂ) • pauli4 3) =
          -(Complex.I * (Real.pi / 2)) • pauli4 3 by simp [neg_smul],
        show -Complex.I • (((Real.pi / 2 : ℝ) : ℂ) • pauli4 1) =
          -(Complex.I * (Real.pi / 2)) • pauli4 1 by simp [neg_smul],
        exp_neg_I_pi_div_two_mul_involution (pauli4_sq 3),
        exp_neg_I_pi_div_two_mul_involution (pauli4_sq 1)]
      rw [neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul]
    have hB_prod : ((List.range 6).reverse.map (fun m =>
        NormedSpace.exp (-Complex.I • slowHamAt orderListB
          ((fastStep witnessL ^ m) (0 : FastState witnessL))))).prod =
        -(pauli4 1 * pauli4 3) := by
      rw [show (List.range 6).reverse = [5, 4, 3, 2, 1, 0] by decide]
      have hnoop : ∀ m ∈ ([5, 4, 3, 2] : List ℕ),
          slowHamAt orderListB ((fastStep witnessL ^ m) (0 : FastState witnessL)) = 0 := by
        intro m hm
        have hx := hx0 m
        have hn0 := hnot0 m hm
        have hn1 := hnot1 m hm
        simp only [orderListB_def, slowHamAt_cons, slowHamAt_nil, SwitchTerm.fires_def, hx,
          hn0, hn1, ↓reduceIte, add_zero]
      have hf1 : slowHamAt orderListB ((fastStep witnessL ^ 1) (0 : FastState witnessL)) =
          ((Real.pi / 2 : ℝ) : ℂ) • pauli4 1 := by
        simp only [orderListB_def, slowHamAt_cons, slowHamAt_nil, add_zero, SwitchTerm.fires_def,
          hx0, Nat.cast_one, SwitchTerm.signReal_def, SwitchTerm.slowOp_def]
        have h0 : ¬ ((1 : ZMod (witnessL 0)) = 0 ∧ (1 : ZMod (witnessL 1)) = 0) := by
          rw [witnessL_def]; decide
        have h1 : (1 : ZMod (witnessL 0)) = 1 ∧ (1 : ZMod (witnessL 1)) = 1 := by
          rw [witnessL_def]; decide
        simp only [h0, h1, ↓reduceIte, zero_add]
        ext r c
        fin_cases r <;> fin_cases c <;> simp [pauliEmbed_def, pauli4_one, pauliMat_zero]
      have hf0 : slowHamAt orderListB ((fastStep witnessL ^ 0) (0 : FastState witnessL)) =
          ((Real.pi / 2 : ℝ) : ℂ) • pauli4 3 := by
        simp only [orderListB_def, slowHamAt_cons, slowHamAt_nil, add_zero, SwitchTerm.fires_def,
          hx0, Nat.cast_zero, SwitchTerm.signReal_def, SwitchTerm.slowOp_def]
        have h0 : (0 : ZMod (witnessL 0)) = 0 ∧ (0 : ZMod (witnessL 1)) = 0 := by
          rw [witnessL_def]; decide
        have h1 : ¬ ((0 : ZMod (witnessL 0)) = 1 ∧ (0 : ZMod (witnessL 1)) = 1) := by
          rw [witnessL_def]; decide
        simp only [h0, h1, ↓reduceIte, add_zero]
        ext r c
        fin_cases r <;> fin_cases c <;> simp [pauliEmbed_def, pauli4_three, pauliMat_two]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hnoop 5 (by decide), hnoop 4 (by decide), hnoop 3 (by decide), hnoop 2 (by decide),
        hf1, hf0, smul_zero, NormedSpace.exp_zero, one_mul]
      rw [show -Complex.I • (((Real.pi / 2 : ℝ) : ℂ) • pauli4 1) =
          -(Complex.I * (Real.pi / 2)) • pauli4 1 by simp [neg_smul],
        show -Complex.I • (((Real.pi / 2 : ℝ) : ℂ) • pauli4 3) =
          -(Complex.I * (Real.pi / 2)) • pauli4 3 by simp [neg_smul],
        exp_neg_I_pi_div_two_mul_involution (pauli4_sq 1),
        exp_neg_I_pi_div_two_mul_involution (pauli4_sq 3)]
      rw [neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul]
    have hperm6 : (fastStep witnessL)⁻¹ ^ 6 = 1 := by
      rw [inv_pow, inv_eq_one]
      exact Equiv.Perm.ext fun x => by
        simpa [witnessL_def, fastPeriod_def, Fin.prod_univ_two] using
          fastStep_pow_fastPeriod witnessL x
    have hshift6 : fastShiftOp witnessL ^ 6 = 1 := by
      rw [fastShiftOp_pow, hperm6, Matrix.permMatrix_one]
    rw [hshift6, Matrix.one_kronecker_one, one_mul, one_mul] at heq
    have hent := congr_arg (fun M : Matrix (FastState witnessL × Fin 2)
      (FastState witnessL × Fin 2) ℂ => M (0, 0) (0, 1)) heq
    simp only [condSlowOp_apply, ↓reduceIte, hA_prod, hB_prod, Matrix.neg_apply,
      Matrix.mul_apply, Fin.sum_univ_two, pauli4_one, pauli4_three, pauliMat_zero,
      pauliMat_two] at hent
    norm_num at hent
  exact ⟨hdisjA, hdisjB, heff, hneq⟩

end Papers.arxiv_2010_02019
