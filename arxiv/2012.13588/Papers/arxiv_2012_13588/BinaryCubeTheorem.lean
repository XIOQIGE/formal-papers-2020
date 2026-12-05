module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Liu, "The combinatorial equivalence of a
   computability theoretic question", arXiv:2012.13588, https://arxiv.org/abs/2012.13588.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13588.BinaryCubeProof
import Mathlib.Tactic.FinCases

/-!
# Binary Cube Reduction & Main Binary Theorem (`combth3`, `combth2`)

This module completes Section 4.1 of the paper using
`Papers.arxiv_2012_13588.BinaryCubeProof`. It formalizes the WLOG-reduction Lemmas 4.11 and
4.14 (`comblem4`, `comblem8`), the 4-halving symmetry reduction Lemma 4.8 (`comblemred`),
Theorem 4.7 (`combth3`: `fourColoring_criterion`), and Theorem 4.6 (`combth2`:
`not_ensh_two_start`), establishing `¬ Ensh 2 2 X` for every sequence `X : ℕ → ℕ` with `X 0 = 2`,
all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13588.fourColoring_case2_reduce`: Lemma 4.11 (`comblem4`).
* `Papers.arxiv_2012_13588.fourColoring_case3_reduce`: Lemma 4.14 (`comblem8`).
* `Papers.arxiv_2012_13588.fourColoring_reduction_cases`: Lemma 4.8 (`comblemred`).
* `Papers.arxiv_2012_13588.fourColoring_criterion`: Theorem 4.7 (`combth3`).
* `Papers.arxiv_2012_13588.not_ensh_two_start`: Theorem 4.6 (`combth2`).

## Source correspondence

* Section 4.1, Lemma 4.8:
  `fourColoring_reduction_cases`.
* Section 4.1.2, Lemma 4.11:
  `fourColoring_case2_reduce`.
* Section 4.1.3, Lemma 4.14:
  `fourColoring_case3_reduce`.
* Section 4.1, Theorem 4.7: `fourColoring_criterion`.
* Section 4.1, Theorem 4.6: `not_ensh_two_start`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

/-! ### Helper transformations & WLOG-split diagonal reduction -/

/-- Index-shifting lemma for `WlogSplit`: dropping section `0` shifts `J m` indices (`≥ 3`) to
`≥ 2` in `seq.drop 1` while preserving `SubseqIndices` and `subseqAt`. -/
private theorem subseqAt_drop_one_map {seq J : List ℕ} (hs0 : 0 < seq.length)
    (hJ : SubseqIndices seq J) (hge1 : ∀ i ∈ J, 1 ≤ i) :
    SubseqIndices (seq.drop 1) (J.map (· - 1)) ∧
    subseqAt (seq.drop 1) (J.map (· - 1)) = subseqAt seq J := by
  have hsub : SubseqIndices (seq.drop 1) (J.map (· - 1)) := by
    refine subseqIndices_intro ?_ ?_
    · refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
      simp only [List.length_map] at hp hq
      simp only [List.getElem_map]
      have hlt := List.pairwise_iff_getElem.mp hJ.pairwise p q hp hq hpq
      have h1 := hge1 J[p] (List.getElem_mem hp)
      have h2 := hge1 J[q] (List.getElem_mem hq)
      omega
    · intro i hi
      simp only [List.mem_map] at hi
      obtain ⟨j, hjJ, rfl⟩ := hi
      have hjlt := hJ.lt_length hjJ
      have hj1 := hge1 j hjJ
      simp only [List.length_drop]; omega
  refine ⟨hsub, List.ext_getElem (by simp only [subseqAt_length, List.length_map])
      fun k hk1 hk2 => ?_⟩
  have hk1' : k < (subseqAt (seq.drop 1) (J.map (· - 1))).length := hk1
  have hk2' : k < (subseqAt seq J).length := hk2
  rw [subseqAt_getElem (seq.drop 1) (J.map (· - 1)) hsub hk1',
    subseqAt_getElem seq J hJ hk2']
  have hkJ : k < J.length := by rw [← subseqAt_length seq J]; exact hk2'
  have hge := hge1 J[k] (List.getElem_mem hkJ)
  have hlt := hJ.lt_length (List.getElem_mem hkJ)
  simp only [List.getElem_map, List.getElem_drop]
  congr 1; omega

/-- Helper checking membership in `bitUnionFinset` via direct induction without slow `simp`. -/
private theorem bitUnionFinset_eq_zero_of_forall {N ι : ℕ} (S : Finset (Fin ι))
    (a : Fin ι → (Fin N → Fin 2)) (t : Fin N) (h : ∀ m ∈ S, a m t ≠ 1) :
    bitUnionFinset S a t = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bitUnionFinset_empty]
  | @insert m S hmS ih =>
    rw [bitUnionFinset_insert, bitUnion_apply]
    have hm0 : a m t = 0 := by
      have := (a m t).isLt; have := h m (Finset.mem_insert_self _ _); ext; omega
    have ih0 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    rw [hm0, ih0]; rfl

private theorem exists_mem_of_bitUnionFinset_eq_one {N ι : ℕ} (S : Finset (Fin ι))
    (a : Fin ι → (Fin N → Fin 2)) (t : Fin N) (ht : bitUnionFinset S a t = 1) :
    ∃ m ∈ S, a m t = 1 := by
  by_contra hno
  push Not at hno
  have h0 := bitUnionFinset_eq_zero_of_forall S a t hno
  rw [h0] at ht; cases ht

/-- Core diagonal-exclusion step on a tail-ready sequence `seq` (`1 < seq.length`) with
`seq[0] + seq[1]` mutually disjoint subsequences `J m` at positions `≥ 2`. -/
private theorem tail_diagonal_zero_step {seq : List ℕ} {P : List ℕ → Prop}
    (hs1 : 1 < seq.length)
    (J : Fin (seq[0]'(by omega) + seq[1]'hs1) → List ℕ)
    (hJ : ∀ m, SubseqIndices seq (J m))
    (hge2 : ∀ m i, i ∈ J m → 2 ≤ i)
    (hdisjJ : ∀ m₁ m₂, m₁ ≠ m₂ → ∀ i, i ∈ J m₁ → i ∉ J m₂)
    (hP : ∀ m, P (subseqAt seq (J m)))
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f)
    (hsingle : ∀ a : Fin (sectionTotal seq) → Fin 2,
      f bp01 a = 0 → f bp10 a = 0 → f bp11 a = 1)
    (hclosed : ∀ (m_val a : Fin (sectionTotal seq) → Fin 2),
      BitDisjoint a m_val → f bp01 m_val = 0 → f bp10 m_val = 0 →
      f bp11 a = 1 → f bp11 (bitUnion a m_val) = 1) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      P sub ∧ IsFourColoringObstruction sub g ∧
      (∀ a : Fin (sectionTotal sub) → Fin 2, ∃ A : Fin (sectionTotal seq) → Fin 2,
        ∀ b : BitPair, g b a = f b A) ∧
      (∀ a : Fin (sectionTotal sub) → Fin 2, ¬ (g bp01 a = 0 ∧ g bp10 a = 0)) := by
  classical
  by_contra! hno
  have hs0 : 0 < seq.length := by omega
  have hf_def := (isFourColoringObstruction_def _ _).mp hf
  have hn0 : 0 < seq[0] := pos_of_not_isSectionallyHomogeneous (hf_def.1 bp11) hs0
  have hn1 : 0 < seq[1] := pos_of_not_isSectionallyHomogeneous (hf_def.1 bp11) hs1
  have hoff1 : sectionOffset seq 1 = seq[0] := by
    rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add]
  have hoff2 : sectionOffset seq 2 = seq[0] + seq[1] := by
    rw [sectionOffset_succ_of_lt seq hs1, hoff1]
  have ha_choice : ∀ m : Fin (seq[0]'(by omega) + seq[1]'hs1),
      ∃ a : Fin (sectionTotal seq) → Fin 2,
        a ⟨m.val, by
          have := sectionOffset_le_sectionTotal seq 2
          rw [hoff2] at this; omega⟩ = 1 ∧
        (∀ t : Fin (sectionTotal seq), a t = 1 →
          t.val = m.val ∨ ∃ s ∈ J m, t.val ∈ sectionInterval seq s) ∧
        f bp01 a = 0 ∧ f bp10 a = 0 := by
    intro m
    have hmtot : m.val < sectionTotal seq := by
      have := sectionOffset_le_sectionTotal seq 2
      rw [hoff2] at this; omega
    let base : Fin (sectionTotal seq) → Fin 2 := fun t => if t.val = m.val then 1 else 0
    let sub := subseqAt seq (J m)
    let g : BitPair → CubeColoring 2 2 (sectionTotal sub) :=
      fun b u => f b (embedSubseqVec seq (J m) (hJ m) base u)
    have hg_obs : IsFourColoringObstruction sub g :=
      isFourColoringObstruction_embedSubseq (hJ m) base hf
    have hnot := hno sub g (hP m) hg_obs fun u =>
      ⟨embedSubseqVec seq (J m) (hJ m) base u, fun _ => rfl⟩
    by_cases hexu : ∃ u, g bp01 u = 0 ∧ g bp10 u = 0
    · obtain ⟨u, hu01, hu10⟩ := hexu
      refine ⟨embedSubseqVec seq (J m) (hJ m) base u, ?_, ?_, hu01, hu10⟩
      · have hnot_mem : ∀ j : Fin (sectionTotal sub),
            embedSubseqCoord seq (J m) (hJ m) j ≠ ⟨m.val, hmtot⟩ := by
          intro j heq
          obtain ⟨k, hk, hj⟩ := mem_range_sectionTotal_iff_exists.mp j.isLt
          have hmem := (embedSubseqCoord_mem_sectionInterval seq (J m) (hJ m) hk hj).2
          have hkJ : k < (J m).length := by rw [← subseqAt_length seq (J m)]; exact hk
          have hge2_k : 2 ≤ (J m)[k]'hkJ := hge2 m _ (List.getElem_mem hkJ)
          have h1 := (mem_sectionInterval.mp hmem).1
          have hle := sectionOffset_le_of_le seq hge2_k
          rw [hoff2] at hle
          have hval := congrArg Fin.val heq
          have hm_lt := m.isLt
          dsimp only at hval
          omega
        rw [embedSubseqVec_apply_not_mem (hJ m) base u hnot_mem]
        simp [base]
      · intro t ht
        by_cases hex : ∃ j, embedSubseqCoord seq (J m) (hJ m) j = t
        · obtain ⟨j, rfl⟩ := hex
          obtain ⟨k, hk, hj⟩ := mem_range_sectionTotal_iff_exists.mp j.isLt
          have hmem := (embedSubseqCoord_mem_sectionInterval seq (J m) (hJ m) hk hj).2
          have hkJ : k < (J m).length := by rw [← subseqAt_length seq (J m)]; exact hk
          exact Or.inr ⟨(J m)[k]'hkJ, List.getElem_mem hkJ, hmem⟩
        · have hnot_mem : ∀ j, embedSubseqCoord seq (J m) (hJ m) j ≠ t := fun j h => hex ⟨j, h⟩
          rw [embedSubseqVec_apply_not_mem (hJ m) base u hnot_mem] at ht
          dsimp only [base] at ht
          split_ifs at ht with hteq
          · exact Or.inl hteq
          · cases ht
    · exact False.elim (hexu (let ⟨u, hu⟩ := hnot; ⟨u, hu⟩))
  let a : Fin (seq[0]'(by omega) + seq[1]'hs1) → (Fin (sectionTotal seq) → Fin 2) :=
    fun m => Classical.choose (ha_choice m)
  have ha_spec : ∀ m : Fin (seq[0]'(by omega) + seq[1]'hs1),
      a m ⟨m.val, by
        have := sectionOffset_le_sectionTotal seq 2
        rw [hoff2] at this; omega⟩ = 1 ∧
      (∀ t : Fin (sectionTotal seq), a m t = 1 →
        t.val = m.val ∨ ∃ s ∈ J m, t.val ∈ sectionInterval seq s) ∧
      f bp01 (a m) = 0 ∧ f bp10 (a m) = 0 :=
    fun m => Classical.choose_spec (ha_choice m)
  have ha_min : ∀ m : Fin (seq[0]'(by omega) + seq[1]'hs1),
      ∀ t : Fin (sectionTotal seq), t.val < seq[0] + seq[1] → (a m t = 1 ↔ t.val = m.val) := by
    intro m t ht
    constructor
    · intro h1
      rcases (ha_spec m).2.1 t h1 with htm | ⟨s, hsJ, hmem⟩
      · exact htm
      · have hge2_s := hge2 m s hsJ
        have h1' := (mem_sectionInterval.mp hmem).1
        have hle := sectionOffset_le_of_le seq hge2_s
        rw [hoff2] at hle
        omega
    · intro htm
      have hfin_eq : t = ⟨m.val, by
          have := sectionOffset_le_sectionTotal seq 2
          rw [hoff2] at this; omega⟩ := Fin.ext htm
      rw [hfin_eq]; exact (ha_spec m).1
  have ha_disj : ∀ m₁ m₂, m₁ ≠ m₂ → BitDisjoint (a m₁) (a m₂) := by
    intro m₁ m₂ hne
    rw [bitDisjoint_def]
    intro t ⟨h1, h2⟩
    rcases (ha_spec m₁).2.1 t h1 with ht1 | ⟨s₁, hs1J, hmem1⟩ <;>
      rcases (ha_spec m₂).2.1 t h2 with ht2 | ⟨s₂, hs2J, hmem2⟩
    · exact hne (Fin.ext (ht1.symm.trans ht2))
    · have hge2_2 := hge2 m₂ s₂ hs2J
      have h1' := (mem_sectionInterval.mp hmem2).1
      have hle := sectionOffset_le_of_le seq hge2_2
      rw [hoff2] at hle
      have := m₁.isLt; omega
    · have hge2_1 := hge2 m₁ s₁ hs1J
      have h1' := (mem_sectionInterval.mp hmem1).1
      have hle := sectionOffset_le_of_le seq hge2_1
      rw [hoff2] at hle
      have := m₂.isLt; omega
    · have hsne : s₁ ≠ s₂ := fun heq => hdisjJ m₁ m₂ hne s₁ hs1J (heq ▸ hs2J)
      exact (Finset.disjoint_left.mp (sectionInterval_disjoint hsne) hmem1 hmem2).elim
  have h11_union : ∀ I : Finset (Fin (seq[0]'(by omega) + seq[1]'hs1)),
      I.Nonempty → f bp11 (bitUnionFinset I a) = 1 := by
    intro I hI
    induction I using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hI).elim
    | @insert m S hmS ih =>
      by_cases hS : S.Nonempty
      · have hd : BitDisjoint (bitUnionFinset S a) (a m) := by
          rw [bitDisjoint_def]
          intro t ⟨hS1, hm1⟩
          obtain ⟨m', hm'S, hm'1⟩ := exists_mem_of_bitUnionFinset_eq_one S a t hS1
          have hne : m' ≠ m := fun h => hmS (h ▸ hm'S)
          exact (bitDisjoint_def _ _).mp (ha_disj m' m hne) t ⟨hm'1, hm1⟩
        have hunion : bitUnionFinset (insert m S) a = bitUnion (bitUnionFinset S a) (a m) := by
          rw [bitUnionFinset_insert]; funext t; rw [bitUnion_apply, bitUnion_apply, max_comm]
        rw [hunion]
        exact hclosed (a m) (bitUnionFinset S a) hd (ha_spec m).2.2.1 (ha_spec m).2.2.2 (ih hS)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, bitUnionFinset_insert, bitUnionFinset_empty]
        have heq : bitUnion (a m) (fun _ => 0) = a m := by
          funext t; rw [bitUnion_apply]; ext; have := (a m t).isLt; simp
        rw [heq]
        exact hsingle (a m) (ha_spec m).2.2.1 (ha_spec m).2.2.2
  exact hf_def.1 bp11
    (isSectionallyHomogeneous_of_disjoint_union_family hs1 hn0 hn1 a ha_min ha_disj 1 h11_union)

/-- WLOG diagonal-exclusion reduction using `WlogSplit P seq`, consuming section `0` for
`g bp00 (0...0) = col` and passing `IsFourColoringObstruction sub g` into `hclosed`. -/
private theorem wlogSplit_diagonal_zero_with_wlog {seq : List ℕ} {P : List ℕ → Prop}
    (hsplit : WlogSplit P seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) (col : Fin 2)
    (hsingle : ∀ {sub : List ℕ} {g : BitPair → CubeColoring 2 2 (sectionTotal sub)},
      (∀ a, ∃ A, ∀ b, g b a = f b A) →
      ∀ a, g bp01 a = 0 → g bp10 a = 0 → g bp11 a = 1)
    (hclosed : ∀ {sub : List ℕ} {g : BitPair → CubeColoring 2 2 (sectionTotal sub)},
      IsFourColoringObstruction sub g →
      g bp00 (fun _ => 0) = col →
      (∀ a, ∃ A, ∀ b, g b a = f b A) →
      ∀ (m_val a : Fin (sectionTotal sub) → Fin 2),
        BitDisjoint a m_val → g bp01 m_val = 0 → g bp10 m_val = 0 →
        g bp11 a = 1 → g bp11 (bitUnion a m_val) = 1) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      P sub ∧ IsFourColoringObstruction sub g ∧
      (∀ a : Fin (sectionTotal sub) → Fin 2, ∃ A : Fin (sectionTotal seq) → Fin 2,
        ∀ b : BitPair, g b a = f b A) ∧
      (∀ a : Fin (sectionTotal sub) → Fin 2, ¬ (g bp01 a = 0 ∧ g bp10 a = 0)) := by
  obtain ⟨hs2, J, hJ, hge3, hdisjJ, hP⟩ := (wlogSplit_def P seq).mp hsplit
  have hs0 : 0 < seq.length := by omega
  obtain ⟨base, _, hf', h00, hlift⟩ :=
    exists_tail_obstruction_with_zero_color hs0 hf bp00 col
  let Jdrop := (List.range seq.length).drop 1
  let hJdrop := subseqIndices_range_drop seq 1
  let seq' := subseqAt seq Jdrop
  have hseq'_eq : seq' = seq.drop 1 := subseqAt_range_drop seq 1
  have hs1' : 1 < seq'.length := by rw [hseq'_eq]; simp; omega
  have hs0_eq : seq'[0]'(by omega) = seq[1]'(by omega) := by
    have h0 : (seq.drop 1)[0]'(by simp; omega) = seq[1]'(by omega) := List.getElem_drop
    simp [hseq'_eq]
  have hs1_eq : seq'[1]'hs1' = seq[2]'hs2 := by
    have h1 : (seq.drop 1)[1]'(by simp; omega) = seq[2]'hs2 := List.getElem_drop
    simp [hseq'_eq]
  let J' : Fin (seq'[0]'(by omega) + seq'[1]'hs1') → List ℕ :=
    fun m => (J ⟨m.val, by omega⟩).map (· - 1)
  have hJ'_sub : ∀ m, SubseqIndices seq' (J' m) ∧
      subseqAt seq' (J' m) = subseqAt seq (J ⟨m.val, by omega⟩) := fun m => by
    have h1 : ∀ i ∈ J ⟨m.val, by omega⟩, 1 ≤ i := fun i hi => by
      have := hge3 ⟨m.val, by omega⟩ i hi; omega
    have hres := subseqAt_drop_one_map hs0 (hJ ⟨m.val, by omega⟩) h1
    simpa [hseq'_eq, J'] using hres
  have hge2' : ∀ m i, i ∈ J' m → 2 ≤ i := fun m i hi => by
    simp only [J', List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have := hge3 ⟨m.val, by omega⟩ j hj
    omega
  have hdisj' : ∀ m₁ m₂, m₁ ≠ m₂ → ∀ i, i ∈ J' m₁ → i ∉ J' m₂ := fun m₁ m₂ hne i hi1 hi2 => by
    simp only [J', List.mem_map] at hi1 hi2
    obtain ⟨j₁, hj1, rfl⟩ := hi1
    obtain ⟨j₂, hj2, heq⟩ := hi2
    have h3_1 := hge3 ⟨m₁.val, by omega⟩ j₁ hj1
    have h3_2 := hge3 ⟨m₂.val, by omega⟩ j₂ hj2
    have hjeq : j₁ = j₂ := by omega
    have hne' : (⟨m₁.val, by omega⟩ : Fin (seq[1]'(by omega) + seq[2]'hs2)) ≠
        ⟨m₂.val, by omega⟩ := fun h => hne (Fin.ext (Fin.mk.inj h))
    exact hdisjJ _ _ hne' j₁ hj1 (hjeq ▸ hj2)
  have hP' : ∀ m, P (subseqAt seq' (J' m)) := fun m => by
    rw [(hJ'_sub m).2]; exact hP ⟨m.val, by omega⟩
  obtain ⟨sub, g, hsubP, hgobs, hglift, hgzero⟩ :=
    tail_diagonal_zero_step hs1' J' (fun m => (hJ'_sub m).1) hge2' hdisj' hP' hf'
      (hsingle hlift) (hclosed hf' h00 hlift)
  refine ⟨sub, g, hsubP, hgobs, fun a => ?_, hgzero⟩
  obtain ⟨u, hu⟩ := hglift a
  obtain ⟨A, hA⟩ := hlift u
  exact ⟨A, fun b => (hu b).trans (hA b)⟩

/-- Flip colors `0 ↔ 1` on a four-coloring. -/
private def flipFourColoring {N : ℕ} (f : BitPair → CubeColoring 2 2 N) :
    BitPair → CubeColoring 2 2 N :=
  fun b a => 1 - f b a

private theorem isFourColoringObstruction_flip {seq : List ℕ}
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    IsFourColoringObstruction seq (flipFourColoring f) := by
  have hfdef := (isFourColoringObstruction_def seq f).mp hf
  refine (isFourColoringObstruction_def seq (flipFourColoring f)).mpr ⟨fun b hhom => ?_, ?_⟩
  · apply hfdef.1 b
    obtain ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hconst⟩ :=
      (isSectionallyHomogeneousCanon_def _ _ _).mp
        ((isSectionallyHomogeneous_iff_canon (by omega) _ _).mp hhom)
    refine (isSectionallyHomogeneous_iff_canon (by omega) _ _).mpr
      ((isSectionallyHomogeneousCanon_def _ _ _).mpr
        ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, fun u₁ u₂ => ?_⟩)
    have h1 := hconst u₁ u₂
    dsimp only [flipFourColoring] at h1
    have hv1 := (f b (evalFinToCube (by omega) v u₁)).isLt
    have hv2 := (f b (evalFinToCube (by omega) v u₂)).isLt
    have heqv := congrArg Fin.val h1
    simp only [Fin.sub_def] at heqv
    ext; omega
  · intro hhomo
    apply hfdef.2
    obtain ⟨v, hv, hconst⟩ := (hasHomoTwoVarWord_def (flipFourColoring f)).mp hhomo
    refine (hasHomoTwoVarWord_def f).mpr ⟨v, hv, fun b₁ b₂ => ?_⟩
    have h12 := hconst b₁ b₂
    dsimp only [flipFourColoring] at h12
    have hv1 := (f b₁ (evalZeroTwoWord v b₁)).isLt
    have hv2 := (f b₂ (evalZeroTwoWord v b₂)).isLt
    have heqv := congrArg Fin.val h12
    simp only [Fin.sub_def] at heqv
    ext; omega

/-- Swap off-diagonal coordinates `bp01 ↔ bp10` in a four-coloring. -/
private def swapDiagFourColoring {N : ℕ} (f : BitPair → CubeColoring 2 2 N) :
    BitPair → CubeColoring 2 2 N :=
  fun b a => f (fun i => b ⟨1 - i.val, by omega⟩) a

private theorem isFourColoringObstruction_swapDiag {seq : List ℕ}
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    IsFourColoringObstruction seq (swapDiagFourColoring f) := by
  have hfdef := (isFourColoringObstruction_def seq f).mp hf
  refine (isFourColoringObstruction_def seq (swapDiagFourColoring f)).mpr ⟨fun b hhom => ?_, ?_⟩
  · exact hfdef.1 (fun i => b ⟨1 - i.val, by omega⟩) hhom
  · intro hhomo
    apply hfdef.2
    obtain ⟨v, hv, hconst⟩ := (hasHomoTwoVarWord_def (swapDiagFourColoring f)).mp hhomo
    have hv_spec := (isZeroTwoVarWord_def (sectionTotal seq) v).mp hv
    let v' : FinVarWord 2 := v.map fun s => match s with
      | Sum.inl c => Sum.inl c
      | Sum.inr m => Sum.inr (1 - m)
    have hv' : IsZeroTwoVarWord (sectionTotal seq) v' :=
      (isZeroTwoVarWord_def (sectionTotal seq) v').mpr ⟨by simp [v', hv_spec.1],
        fun t ht m hvt => by
          simp only [v', List.getElem_map] at hvt
          have ht' : t < v.length := by simpa [v'] using ht
          cases hv_t : v[t]'ht' with
          | inl c => rw [hv_t] at hvt; cases hvt
          | inr m0 =>
            rw [hv_t] at hvt
            have hm0 := hv_spec.2 t ht' m0 hv_t
            have := Sum.inr.inj hvt; omega⟩
    have heval_swap : ∀ b : BitPair,
        evalZeroTwoWord (N := sectionTotal seq) v b =
          evalZeroTwoWord (N := sectionTotal seq) v' (fun i => b ⟨1 - i.val, by omega⟩) := by
      intro b; funext t
      rw [evalZeroTwoWord_def, evalZeroTwoWord_def]
      simp only [v', List.getElem?_map]
      cases hvt : v[t.val]? with
      | none => simp
      | some s =>
        cases s with
        | inl c => simp
        | inr m =>
          by_cases hm0 : m = 0
          · subst hm0; rfl
          · have hm1 : m = 1 := by
              have hlt : t.val < v.length := (List.getElem?_eq_some_iff.mp hvt).1
              have h2 := hv_spec.2 t.val hlt m (List.getElem?_eq_some_iff.mp hvt).2
              omega
            subst hm1; rfl
    refine (hasHomoTwoVarWord_def f).mpr ⟨v', hv', fun b₁ b₂ => ?_⟩
    let s₁ : BitPair := fun i => b₁ ⟨1 - i.val, by omega⟩
    let s₂ : BitPair := fun i => b₂ ⟨1 - i.val, by omega⟩
    have hinv : ∀ b : BitPair,
        (fun i : Fin 2 => (fun j : Fin 2 => b ⟨1 - j.val, by omega⟩) ⟨1 - i.val, by omega⟩) =
          b := by
      intro b; funext i; fin_cases i <;> rfl
    have h1 : f b₁ (evalZeroTwoWord v' b₁) = swapDiagFourColoring f s₁ (evalZeroTwoWord v s₁) := by
      dsimp only [swapDiagFourColoring]; rw [heval_swap s₁, hinv b₁]
    have h2 : f b₂ (evalZeroTwoWord v' b₂) = swapDiagFourColoring f s₂ (evalZeroTwoWord v s₂) := by
      dsimp only [swapDiagFourColoring]; rw [heval_swap s₂, hinv b₂]
    rw [h1, h2]
    exact hconst s₁ s₂

/-- Complement both the parameter `b ↦ 1 - b` and the cube domain `a ↦ bitComplement a`. -/
private def compFourColoring {N : ℕ} (f : BitPair → CubeColoring 2 2 N) :
    BitPair → CubeColoring 2 2 N :=
  fun b a => f (fun i => 1 - b i) (bitComplement a)

private theorem isFourColoringObstruction_comp {seq : List ℕ}
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    IsFourColoringObstruction seq (compFourColoring f) := by
  have hfdef := (isFourColoringObstruction_def seq f).mp hf
  refine (isFourColoringObstruction_def seq (compFourColoring f)).mpr ⟨fun b hhom => ?_, ?_⟩
  · apply hfdef.1 (fun i => 1 - b i)
    obtain ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hconst⟩ :=
      (isSectionallyHomogeneousCanon_def _ _ _).mp
        ((isSectionallyHomogeneous_iff_canon (by omega) _ _).mp hhom)
    let v' : FinVarWord 2 := v.map fun x => match x with
      | Sum.inl c => Sum.inl (1 - c)
      | Sum.inr m => Sum.inr m
    have hv'len : v'.length = sectionTotal seq := by simp [v', hvlen]
    have hv'occ : ∀ m, varOccursFin v' m ↔ varOccursFin v m := fun m => by
      simp only [varOccursFin_iff_mem, v', List.mem_map]
      constructor
      · rintro ⟨x, hx, hxm⟩
        cases x with
        | inl c => cases hxm
        | inr m0 => cases hxm; exact hx
      · intro hx; exact ⟨Sum.inr m, hx, rfl⟩
    have hv'range : occurringVarsFin v' = Finset.range seq[s] := by
      ext m; rw [mem_occurringVarsFin, hv'occ, ← mem_occurringVarsFin, hvrange]
    have hv'first : ∀ m, varOccursFin v m → firstOccFin v' m = firstOccFin v m := fun m hm => by
      have hm' := (hv'occ m).mpr hm
      apply le_antisymm
      · refine firstOccFin_le_of_mem_varPosFin (varPosFin_intro
          (by rw [hv'len, ← hvlen]; exact varPosFin_lt_length (firstOccFin_mem_varPosFin hm)) ?_)
        have hpos := varPosFin_getElem (firstOccFin_mem_varPosFin hm)
        dsimp only [v']; rw [List.getElem_map, hpos]
      · refine firstOccFin_le_of_mem_varPosFin (varPosFin_intro
          (by rw [hvlen, ← hv'len]; exact varPosFin_lt_length (firstOccFin_mem_varPosFin hm')) ?_)
        have hget := varPosFin_getElem (firstOccFin_mem_varPosFin hm')
        simp only [v', List.getElem_map] at hget
        cases hvx : v[firstOccFin v' m]'(by
            rw [hvlen, ← hv'len]; exact varPosFin_lt_length (firstOccFin_mem_varPosFin hm')) with
        | inl c => rw [hvx] at hget; cases hget
        | inr m0 => rw [hvx] at hget; cases hget; rfl
    have hv'ord : IsVarOrderedFin v' := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
      rw [hv'first m₁ ((hv'occ m₁).mp h₁), hv'first m₂ ((hv'occ m₂).mp h₂)]
      exact (isVarOrderedFin_def v |>.mp hvord) m₁ m₂ ((hv'occ m₁).mp h₁) ((hv'occ m₂).mp h₂) hlt
    have hv'firstSet : firstOccSetFin v' = sectionInterval seq s := by
      ext t; simp only [mem_firstOccSetFin, hv'occ]
      rw [← hfirst, mem_firstOccSetFin]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, (hv'first m hm).symm⟩
      · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, hv'first m hm⟩
    have hN : IsNVarWord 2 seq[s] v :=
      isNVarWord_intro (by rw [hvrange, Finset.card_range]) hvord
    have hN' : IsNVarWord 2 seq[s] v' :=
      isNVarWord_intro (by rw [hv'range, Finset.card_range]) hv'ord
    have heval_comp : ∀ u : Fin seq[s] → Fin 2,
        bitComplement (evalFinToCube (by omega) v u) =
          evalFinToCube (by omega) v' (fun i => 1 - u i) := fun u => by
      funext t
      rw [bitComplement_apply]
      have htlen : t.val < v.length := by rw [hvlen]; exact t.isLt
      have htlen' : t.val < v'.length := by rw [hv'len]; exact t.isLt
      cases hvt : v[t.val]'htlen with
      | inl c =>
        have hvt' : v'[t.val]'htlen' = Sum.inl (1 - c) := by simp [v', hvt]
        rw [evalFinToCube_of_inl (by omega) hvlen hN u t hvt,
          evalFinToCube_of_inl (by omega) hv'len hN' (fun i => 1 - u i) t hvt']
      | inr m =>
        have hm_occ : varOccursFin v m := varOccursFin_iff_mem.mpr (hvt ▸ List.getElem_mem htlen)
        have hmr : m < seq[s] := by
          have := mem_occurringVarsFin.mpr hm_occ
          rw [hvrange, Finset.mem_range] at this; exact this
        have hvt' : v'[t.val]'htlen' = Sum.inr m := by simp [v', hvt]
        rw [evalFinToCube_of_inr_range (by omega) hvlen hN hvrange u t hvt,
          evalFinToCube_of_inr_range (by omega) hv'len hN' hv'range (fun i => 1 - u i) t hvt']
    refine (isSectionallyHomogeneous_iff_canon (by omega) _ _).mpr
      ((isSectionallyHomogeneousCanon_def _ _ _).mpr
        ⟨s, hs, v', hv'len, hv'range, hv'ord, hv'firstSet, fun u₁ u₂ => ?_⟩)
    have hev1 : evalFinToCube (by omega) v' u₁ =
        bitComplement (evalFinToCube (N := sectionTotal seq) (by omega) v (fun i => 1 - u₁ i)) := by
      have hcomp_inv : (fun i => 1 - (1 - u₁ i)) = u₁ := by
        funext i; ext; have := (u₁ i).isLt; simp [Fin.sub_def]; omega
      rw [heval_comp (fun i => 1 - u₁ i), hcomp_inv]
    have hev2 : evalFinToCube (by omega) v' u₂ =
        bitComplement (evalFinToCube (N := sectionTotal seq) (by omega) v (fun i => 1 - u₂ i)) := by
      have hcomp_inv : (fun i => 1 - (1 - u₂ i)) = u₂ := by
        funext i; ext; have := (u₂ i).isLt; simp [Fin.sub_def]; omega
      rw [heval_comp (fun i => 1 - u₂ i), hcomp_inv]
    rw [hev1, hev2]
    exact hconst (fun i => 1 - u₁ i) (fun i => 1 - u₂ i)
  · intro hhomo
    apply hfdef.2
    obtain ⟨v, hv, hconst⟩ := (hasHomoTwoVarWord_def (compFourColoring f)).mp hhomo
    have hv_spec := (isZeroTwoVarWord_def (sectionTotal seq) v).mp hv
    let v' : FinVarWord 2 := v.map fun x => match x with
      | Sum.inl c => Sum.inl (1 - c)
      | Sum.inr m => Sum.inr m
    have hv' : IsZeroTwoVarWord (sectionTotal seq) v' :=
      (isZeroTwoVarWord_def (sectionTotal seq) v').mpr ⟨by simp [v', hv_spec.1],
        fun t ht m hvt => by
          simp only [v', List.getElem_map] at hvt
          have ht' : t < v.length := by simpa [v'] using ht
          cases hv_t : v[t]'ht' with
          | inl c => rw [hv_t] at hvt; cases hvt
          | inr m0 =>
            rw [hv_t] at hvt
            have hm0 := hv_spec.2 t ht' m0 hv_t
            have := Sum.inr.inj hvt; exact this ▸ hm0⟩
    have heval_comp : ∀ b : BitPair,
        bitComplement (evalZeroTwoWord (N := sectionTotal seq) v b) =
          evalZeroTwoWord (N := sectionTotal seq) v' (fun i => 1 - b i) := fun b => by
      funext t
      rw [bitComplement_apply, evalZeroTwoWord_def, evalZeroTwoWord_def]
      simp only [v', List.getElem?_map]
      cases hvt : v[t.val]? with
      | none =>
        have hlt : t.val < v.length := by rw [hv_spec.1]; exact t.isLt
        rw [List.getElem?_eq_getElem hlt] at hvt; cases hvt
      | some x =>
        cases x with
        | inl c => simp
        | inr m =>
          by_cases hm0 : m = 0
          · subst hm0; rfl
          · have hm1 : m = 1 := by
              have hlt : t.val < v.length := (List.getElem?_eq_some_iff.mp hvt).1
              have h2 := hv_spec.2 t.val hlt m (List.getElem?_eq_some_iff.mp hvt).2
              omega
            subst hm1; rfl
    refine (hasHomoTwoVarWord_def f).mpr ⟨v', hv', fun b₁ b₂ => ?_⟩
    let b₁' : BitPair := fun i => 1 - b₁ i
    let b₂' : BitPair := fun i => 1 - b₂ i
    have hinv : ∀ b : BitPair, (fun i => 1 - (1 - b i)) = b := fun b => by
      funext i; ext; have := (b i).isLt; simp [Fin.sub_def]; omega
    have h1 := hconst b₁' b₂'
    dsimp only [compFourColoring] at h1
    rw [heval_comp b₁', heval_comp b₂', hinv b₁, hinv b₂] at h1
    exact h1

/-! ### Main WLOG reductions, case reduction, and main binary theorems -/

/-- Case 2 diagonal reduction: if `WlogSplit (WlogSplit SuffLongRank2) seq`,
`IsFourColoringObstruction seq f`, and `∀ a, f bp00 a ≠ f bp01 a ∧ f bp01 a ≠ f bp11 a`, then
there exist a subsequence `sub` satisfying `SuffLongRank2 sub` and a four-coloring obstruction `g`
preserving the Case 2 hypothesis while additionally satisfying `∀ a, g bp10 a ≠ g bp01 a`. -/
theorem fourColoring_case2_reduce {seq : List ℕ}
    (hlong : WlogSplit (WlogSplit SuffLongRank2) seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f)
    (hcase : ∀ a, f bp00 a ≠ f bp01 a ∧ f bp01 a ≠ f bp11 a) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      SuffLongRank2 sub ∧ IsFourColoringObstruction sub g ∧
      (∀ a, g bp00 a ≠ g bp01 a ∧ g bp01 a ≠ g bp11 a) ∧
      ∀ a, g bp10 a ≠ g bp01 a := by
  have hsingle2 : ∀ {seq0 : List ℕ} {f0 : BitPair → CubeColoring 2 2 (sectionTotal seq0)},
      (∀ a, f0 bp00 a ≠ f0 bp01 a ∧ f0 bp01 a ≠ f0 bp11 a) →
      ∀ {sub : List ℕ} {g : BitPair → CubeColoring 2 2 (sectionTotal sub)},
        (∀ a, ∃ A, ∀ b, g b a = f0 b A) →
        ∀ a, g bp01 a = 0 → g bp10 a = 0 → g bp11 a = 1 := by
    intro seq0 f0 hf0 sub g hlift a h01 _
    obtain ⟨A, hA⟩ := hlift a
    have hne := (hf0 A).2
    rw [← hA bp01, ← hA bp11, h01] at hne
    have := (g bp11 a).isLt; ext; omega
  have hclosed2 : ∀ {seq0 : List ℕ} {f0 : BitPair → CubeColoring 2 2 (sectionTotal seq0)},
      (∀ a, f0 bp00 a ≠ f0 bp01 a ∧ f0 bp01 a ≠ f0 bp11 a) →
      ∀ {sub : List ℕ} {g : BitPair → CubeColoring 2 2 (sectionTotal sub)},
        IsFourColoringObstruction sub g →
        g bp00 (fun _ => 0) = 0 →
        (∀ a, ∃ A, ∀ b, g b a = f0 b A) →
        ∀ (m_val a : Fin (sectionTotal sub) → Fin 2),
          BitDisjoint a m_val → g bp01 m_val = 0 → g bp10 m_val = 0 →
          g bp11 a = 1 → g bp11 (bitUnion a m_val) = 1 := by
    intro seq0 f0 hf0 sub g hg h00 hlift m_val a hd _ hm10 ha11
    by_contra hne
    have h11_0 : g bp11 (bitUnion a m_val) = 0 := by
      have := (g bp11 (bitUnion a m_val)).isLt; ext; omega
    obtain ⟨A, hA⟩ := hlift a
    have hne_a := (hf0 A).2
    rw [← hA bp01, ← hA bp11, ha11] at hne_a
    have ha01 : g bp01 a = 0 := by have := (g bp01 a).isLt; ext; omega
    obtain ⟨v, hv, hv00, hv01, hv10, hv11⟩ := exists_zeroTwoWord_of_disjoint_union a m_val hd
    apply ((isFourColoringObstruction_def _ _).mp hg).2
    exact hasHomoTwoVarWord_of_eq_val hv 0
      (by rw [hv00]; exact h00)
      (by rw [hv01]; exact ha01)
      (by rw [hv10]; exact hm10)
      (by rw [hv11]; exact h11_0)
  obtain ⟨sub1, g1, hP1, hg1, hlift1, hno0⟩ :=
    wlogSplit_diagonal_zero_with_wlog hlong hf 0 (hsingle2 hcase) (hclosed2 hcase)
  have hcase1 : ∀ a, g1 bp00 a ≠ g1 bp01 a ∧ g1 bp01 a ≠ g1 bp11 a := fun a => by
    obtain ⟨A, hA⟩ := hlift1 a
    rw [hA bp00, hA bp01, hA bp11]
    exact hcase A
  let g1f := flipFourColoring g1
  have hg1f : IsFourColoringObstruction sub1 g1f := isFourColoringObstruction_flip hg1
  have hcase1f : ∀ a, g1f bp00 a ≠ g1f bp01 a ∧ g1f bp01 a ≠ g1f bp11 a := fun a => by
    obtain ⟨h01, h11⟩ := hcase1 a
    have ha0 := (g1 bp00 a).isLt
    have ha1 := (g1 bp01 a).isLt
    have ha2 := (g1 bp11 a).isLt
    dsimp only [g1f, flipFourColoring]
    constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
      simp only [Fin.sub_def] at hv
    · exact h01 (Fin.ext (by omega))
    · exact h11 (Fin.ext (by omega))
  have hno1f : ∀ a, ¬ (g1f bp01 a = 1 ∧ g1f bp10 a = 1) := fun a ⟨h01, h10⟩ => by
    dsimp only [g1f, flipFourColoring] at h01 h10
    have ha0 := (g1 bp01 a).isLt
    have ha1 := (g1 bp10 a).isLt
    have hv01 := congrArg Fin.val h01
    have hv10 := congrArg Fin.val h10
    simp only [Fin.sub_def] at hv01 hv10
    exact hno0 a ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  obtain ⟨sub2, g2, hP2, hg2, hlift2, hno0f⟩ :=
    wlogSplit_diagonal_zero_with_wlog hP1 hg1f 0 (hsingle2 hcase1f) (hclosed2 hcase1f)
  refine ⟨sub2, g2, hP2, hg2, fun a => ?_, fun a heq => ?_⟩
  · obtain ⟨A, hA⟩ := hlift2 a
    rw [hA bp00, hA bp01, hA bp11]
    exact hcase1f A
  · obtain ⟨A, hA⟩ := hlift2 a
    have h01 := (g2 bp01 a).isLt
    rcases (by omega : (g2 bp01 a).val = 0 ∨ (g2 bp01 a).val = 1) with c0 | c1
    · exact hno0f a ⟨Fin.ext c0, heq.trans (Fin.ext c0)⟩
    · have hA1 : g1f bp01 A = 1 ∧ g1f bp10 A = 1 := by
        rw [← hA bp01, ← hA bp10]
        exact ⟨Fin.ext c1, heq.trans (Fin.ext c1)⟩
      exact hno1f A hA1

/-- Case 3 diagonal reduction: if `WlogSplit (WlogSplit SuffLongRank0) seq`,
`IsFourColoringObstruction seq f`, and the four Case 3 edge-exclusion conditions hold, then there
exist a subsequence `sub` satisfying `SuffLongRank0 sub` and a four-coloring obstruction `g`
preserving the Case 3 hypothesis while additionally satisfying `∀ a, g bp01 a ≠ g bp10 a`. -/
theorem fourColoring_case3_reduce {seq : List ℕ}
    (hlong : WlogSplit (WlogSplit SuffLongRank0) seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f)
    (hcase : ∀ a, ¬ (f bp00 a = 0 ∧ f bp01 a = 0) ∧ ¬ (f bp00 a = 1 ∧ f bp10 a = 1) ∧
      ¬ (f bp01 a = 0 ∧ f bp11 a = 0) ∧ ¬ (f bp10 a = 1 ∧ f bp11 a = 1)) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      SuffLongRank0 sub ∧ IsFourColoringObstruction sub g ∧
      (∀ a, ¬ (g bp00 a = 0 ∧ g bp01 a = 0) ∧ ¬ (g bp00 a = 1 ∧ g bp10 a = 1) ∧
        ¬ (g bp01 a = 0 ∧ g bp11 a = 0) ∧ ¬ (g bp10 a = 1 ∧ g bp11 a = 1)) ∧
      ∀ a, g bp01 a ≠ g bp10 a := by
  have hsingle3 : ∀ {seq0 : List ℕ} {f0 : BitPair → CubeColoring 2 2 (sectionTotal seq0)},
      (∀ a, ¬ (f0 bp00 a = 0 ∧ f0 bp01 a = 0) ∧ ¬ (f0 bp00 a = 1 ∧ f0 bp10 a = 1) ∧
        ¬ (f0 bp01 a = 0 ∧ f0 bp11 a = 0) ∧ ¬ (f0 bp10 a = 1 ∧ f0 bp11 a = 1)) →
      ∀ {sub : List ℕ} {g : BitPair → CubeColoring 2 2 (sectionTotal sub)},
        (∀ a, ∃ A, ∀ b, g b a = f0 b A) →
        ∀ a, g bp01 a = 0 → g bp10 a = 0 → g bp11 a = 1 := by
    intro seq0 f0 hf0 sub g hlift a h01 _
    obtain ⟨A, hA⟩ := hlift a
    have hno := (hf0 A).2.2.1
    rw [← hA bp01, ← hA bp11, h01] at hno
    have := (g bp11 a).isLt; ext
    by_contra hne
    exact hno ⟨rfl, Fin.ext (by omega)⟩
  have hclosed3 : ∀ {seq0 : List ℕ} {f0 : BitPair → CubeColoring 2 2 (sectionTotal seq0)},
      (∀ a, ¬ (f0 bp00 a = 0 ∧ f0 bp01 a = 0) ∧ ¬ (f0 bp00 a = 1 ∧ f0 bp10 a = 1) ∧
        ¬ (f0 bp01 a = 0 ∧ f0 bp11 a = 0) ∧ ¬ (f0 bp10 a = 1 ∧ f0 bp11 a = 1)) →
      ∀ {sub : List ℕ} {g : BitPair → CubeColoring 2 2 (sectionTotal sub)},
        IsFourColoringObstruction sub g →
        g bp00 (fun _ => 0) = 0 →
        (∀ a, ∃ A, ∀ b, g b a = f0 b A) →
        ∀ (m_val a : Fin (sectionTotal sub) → Fin 2),
          BitDisjoint a m_val → g bp01 m_val = 0 → g bp10 m_val = 0 →
          g bp11 a = 1 → g bp11 (bitUnion a m_val) = 1 := by
    intro seq0 f0 hf0 sub g hg h00 hlift m_val a hd hm01 _ ha11
    by_contra hne
    have h11_0 : g bp11 (bitUnion a m_val) = 0 := by
      have := (g bp11 (bitUnion a m_val)).isLt; ext; omega
    obtain ⟨A, hA⟩ := hlift a
    have hno := (hf0 A).2.2.2
    rw [← hA bp10, ← hA bp11, ha11] at hno
    have ha10 : g bp10 a = 0 := by
      have := (g bp10 a).isLt; ext
      by_contra hne2
      exact hno ⟨Fin.ext (by omega), rfl⟩
    obtain ⟨v, hv, hv00, hv01, hv10, hv11⟩ :=
      exists_zeroTwoWord_of_disjoint_union_swap a m_val hd
    apply ((isFourColoringObstruction_def _ _).mp hg).2
    exact hasHomoTwoVarWord_of_eq_val hv 0
      (by rw [hv00]; exact h00)
      (by rw [hv01]; exact hm01)
      (by rw [hv10]; exact ha10)
      (by rw [hv11]; exact h11_0)
  obtain ⟨sub1, g1, hP1, hg1, hlift1, hno0⟩ :=
    wlogSplit_diagonal_zero_with_wlog hlong hf 0 (hsingle3 hcase) (hclosed3 hcase)
  have hcase1 : ∀ a, ¬ (g1 bp00 a = 0 ∧ g1 bp01 a = 0) ∧ ¬ (g1 bp00 a = 1 ∧ g1 bp10 a = 1) ∧
      ¬ (g1 bp01 a = 0 ∧ g1 bp11 a = 0) ∧ ¬ (g1 bp10 a = 1 ∧ g1 bp11 a = 1) := fun a => by
    obtain ⟨A, hA⟩ := hlift1 a
    rw [hA bp00, hA bp01, hA bp10, hA bp11]
    exact hcase A
  let g1s : BitPair → CubeColoring 2 2 (sectionTotal sub1) :=
    flipFourColoring (compFourColoring g1)
  have hg1s : IsFourColoringObstruction sub1 g1s :=
    isFourColoringObstruction_flip (isFourColoringObstruction_comp hg1)
  have hswap00 : (fun i => 1 - bp00 i) = bp11 := by funext i; fin_cases i <;> simp
  have hswap11 : (fun i => 1 - bp11 i) = bp00 := by funext i; fin_cases i <;> simp
  have hswap01 : (fun i => 1 - bp01 i) = bp10 := by funext i; fin_cases i <;> simp
  have hswap10 : (fun i => 1 - bp10 i) = bp01 := by funext i; fin_cases i <;> simp
  have hcase1s : ∀ a, ¬ (g1s bp00 a = 0 ∧ g1s bp01 a = 0) ∧ ¬ (g1s bp00 a = 1 ∧ g1s bp10 a = 1) ∧
      ¬ (g1s bp01 a = 0 ∧ g1s bp11 a = 0) ∧ ¬ (g1s bp10 a = 1 ∧ g1s bp11 a = 1) := by
    intro a
    obtain ⟨h00_01, h00_10, h01_11, h10_11⟩ := hcase1 (bitComplement a)
    dsimp only [g1s, flipFourColoring, compFourColoring]
    rw [hswap00, hswap01, hswap10, hswap11]
    have ha00 := (g1 bp11 (bitComplement a)).isLt
    have ha01 := (g1 bp10 (bitComplement a)).isLt
    have ha10 := (g1 bp01 (bitComplement a)).isLt
    have ha11 := (g1 bp00 (bitComplement a)).isLt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨hL, hR⟩ <;>
      have hvL := congrArg Fin.val hL <;> have hvR := congrArg Fin.val hR <;>
      simp only [Fin.sub_def] at hvL hvR
    · exact h10_11 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact h01_11 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact h00_10 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact h00_01 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  have hno1s : ∀ a, ¬ (g1s bp01 a = 1 ∧ g1s bp10 a = 1) := by
    intro a ⟨h01, h10⟩
    dsimp only [g1s, flipFourColoring, compFourColoring] at h01 h10
    rw [hswap01] at h01
    rw [hswap10] at h10
    have ha0 := (g1 bp10 (bitComplement a)).isLt
    have ha1 := (g1 bp01 (bitComplement a)).isLt
    have hv01 := congrArg Fin.val h01
    have hv10 := congrArg Fin.val h10
    simp only [Fin.sub_def] at hv01 hv10
    exact hno0 (bitComplement a) ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  obtain ⟨sub2, g2, hP2, hg2, hlift2, hno0s⟩ :=
    wlogSplit_diagonal_zero_with_wlog hP1 hg1s 0 (hsingle3 hcase1s) (hclosed3 hcase1s)
  refine ⟨sub2, g2, hP2, hg2, fun a => ?_, fun a heq => ?_⟩
  · obtain ⟨A, hA⟩ := hlift2 a
    rw [hA bp00, hA bp01, hA bp10, hA bp11]
    exact hcase1s A
  · obtain ⟨A, hA⟩ := hlift2 a
    have h01 := (g2 bp01 a).isLt
    rcases (by omega : (g2 bp01 a).val = 0 ∨ (g2 bp01 a).val = 1) with c0 | c1
    · exact hno0s a ⟨Fin.ext c0, heq.symm.trans (Fin.ext c0)⟩
    · have hA1 : g1s bp01 A = 1 ∧ g1s bp10 A = 1 := by
        rw [← hA bp01, ← hA bp10]
        exact ⟨Fin.ext c1, heq.symm.trans (Fin.ext c1)⟩
      exact hno1s A hA1

/-- Helper transporting `IsFourColoringObstruction` from `subseqAt seq J` across
`hsub : subseqAt seq J = seq'`. -/
private theorem isFourColoringObstruction_cast {seq seq' : List ℕ} (hseq : seq = seq')
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    IsFourColoringObstruction seq' (fun b a => f b (a ∘ Fin.cast (by rw [hseq]))) := by
  subst hseq; exact hf

/-- Descend through one `HalveStep Q` by restricting to the suffix `seq.drop k` with `base = 0`,
preserving `IsFourColoringObstruction` and lifting vectors pointwise. -/
private theorem halveStep_descend {Q : List ℕ → Prop} {seq : List ℕ}
    (hseq : HalveStep Q seq) {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      Q sub ∧ IsFourColoringObstruction sub g ∧ (∀ a, ∃ A, ∀ b, g b a = f b A) := by
  obtain ⟨k, _, hdrop⟩ := (halveStep_def Q seq).mp hseq
  let J₂ := (List.range seq.length).drop k
  have hJ₂ := subseqIndices_range_drop seq k
  have hsub₂ : subseqAt seq J₂ = seq.drop k := subseqAt_range_drop seq k
  let g₂ : BitPair → CubeColoring 2 2 (sectionTotal (seq.drop k)) :=
    fun b a => f b (embedSubseqVec seq J₂ hJ₂ (fun _ => 0) (a ∘ Fin.cast (by rw [hsub₂])))
  have hg₂ := isFourColoringObstruction_cast hsub₂
    (isFourColoringObstruction_embedSubseq hJ₂ (fun _ => 0) hf)
  exact ⟨seq.drop k, g₂, hdrop, hg₂, fun a => ⟨_, fun _ => rfl⟩⟩

private theorem bitPair_eq_of_coord_eq {b₀ b₁ b₂ b₃ : BitPair} {coord : Fin 2}
    (hb01 : b₀ coord = b₁ coord) (hb23 : b₂ coord = b₃ coord) (hne : b₀ coord ≠ b₂ coord)
    (hb00 : b₀ ≠ b₁) (hb22 : b₂ ≠ b₃) :
    (∀ b : BitPair, b coord = b₀ coord → b = b₀ ∨ b = b₁) ∧
    (∀ b : BitPair, b coord ≠ b₀ coord → b = b₂ ∨ b = b₃) := by
  have hpair : ∀ c : Fin 2, ∀ x y : BitPair, x ≠ y → x coord = c → y coord = c →
      ∀ b : BitPair, b coord = c → b = x ∨ b = y := by
    intro c x y hxy hxc hyc b hbc
    let d : Fin 2 := ⟨1 - coord.val, by omega⟩
    have hdc : d ≠ coord := fun h => by have := congrArg Fin.val h; dsimp [d] at this; omega
    have hid : ∀ i : Fin 2, i ≠ coord → i = d := fun i hi => by
      have := i.isLt; have := coord.isLt; have := d.isLt
      have h1 : i.val ≠ coord.val := fun h => hi (Fin.ext h)
      have h2 : d.val ≠ coord.val := fun h => hdc (Fin.ext h)
      exact Fin.ext (by omega)
    have hne_d : x d ≠ y d := fun hxd => hxy <| funext fun i => by
      by_cases hi : i = coord
      · rw [hi, hxc, hyc]
      · rw [hid i hi, hxd]
    have hbc' : b d = x d ∨ b d = y d := by
      have := (b d).isLt; have := (x d).isLt; have := (y d).isLt
      have hne_v : (x d).val ≠ (y d).val := fun h => hne_d (Fin.ext h)
      rcases (by omega : (b d).val = (x d).val ∨ (b d).val = (y d).val) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hbc' with hbd | hbd
    · left; funext i; by_cases hi : i = coord <;> [rw [hi, hbc, hxc]; rw [hid i hi, hbd]]
    · right; funext i; by_cases hi : i = coord <;> [rw [hi, hbc, hyc]; rw [hid i hi, hbd]]
  refine ⟨hpair (b₀ coord) b₀ b₁ hb00 rfl hb01.symm, fun b hb => ?_⟩
  have hbc2 : b coord = b₂ coord := by
    have := (b coord).isLt; have := (b₀ coord).isLt; have := (b₂ coord).isLt
    have h1 : (b coord).val ≠ (b₀ coord).val := fun h => hb (Fin.ext h)
    have h2 : (b₀ coord).val ≠ (b₂ coord).val := fun h => hne (Fin.ext h)
    exact Fin.ext (by omega)
  exact hpair (b₂ coord) b₂ b₃ hb22 rfl hb23.symm b hbc2

/-- One binary halving step (`HalveStep Q`) eliminates one of two complementary half-cube pairs
`{b₀, b₁}` vs `{b₂, b₃}` at color `col` via a `1`-variable word reduction. -/
private theorem halveStep_avoid_pair {Q : List ℕ → Prop} {seq : List ℕ}
    (hseq : HalveStep Q seq) {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f)
    (b₀ b₁ b₂ b₃ : BitPair) (coord : Fin 2)
    (hb01 : b₀ coord = b₁ coord) (hb23 : b₂ coord = b₃ coord) (hne : b₀ coord ≠ b₂ coord)
    (hb00 : b₀ ≠ b₁) (hb22 : b₂ ≠ b₃) (col : Fin 2) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      Q sub ∧ IsFourColoringObstruction sub g ∧
      (∀ a, ∃ A, ∀ b, g b a = f b A) ∧
      ((∀ a, ¬ (g b₀ a = col ∧ g b₁ a = col)) ∨
        (∀ a, ¬ (g b₂ a = col ∧ g b₃ a = col))) := by
  classical
  obtain ⟨k, htake, hdrop⟩ := (halveStep_def Q seq).mp hseq
  let J₁ := (List.range seq.length).take k
  let J₂ := (List.range seq.length).drop k
  have hJ₁ := subseqIndices_range_take seq k
  have hJ₂ := subseqIndices_range_drop seq k
  have hsub₁ : subseqAt seq J₁ = seq.take k := subseqAt_range_take seq k
  have hsub₂ : subseqAt seq J₂ = seq.drop k := subseqAt_range_drop seq k
  let baseVal : Fin 2 := b₀ coord
  have hdisj_12 : ∀ j₁ j₂, embedSubseqCoord seq J₁ hJ₁ j₁ ≠ embedSubseqCoord seq J₂ hJ₂ j₂ := by
    intro j₁ j₂ heq
    obtain ⟨k₁, hk₁, hj₁⟩ := mem_range_sectionTotal_iff_exists.mp j₁.isLt
    obtain ⟨k₂, hk₂, hj₂⟩ := mem_range_sectionTotal_iff_exists.mp j₂.isLt
    have hmem₁ := (embedSubseqCoord_mem_sectionInterval seq J₁ hJ₁ hk₁ hj₁).2
    have hmem₂ := (embedSubseqCoord_mem_sectionInterval seq J₂ hJ₂ hk₂ hj₂).2
    have hk₁J : k₁ < J₁.length := by rw [← subseqAt_length seq J₁]; exact hk₁
    have hk₂J : k₂ < J₂.length := by rw [← subseqAt_length seq J₂]; exact hk₂
    have hJ₁_lt : J₁[k₁]'hk₁J < k := by
      have hk₁' : k₁ < (List.take k (List.range seq.length)).length := hk₁J
      rw [List.length_take] at hk₁'
      have hk_le : k₁ < k := Nat.lt_of_lt_of_le hk₁' (Nat.min_le_left _ _)
      dsimp only [J₁]; rw [List.getElem_take, List.getElem_range]; exact hk_le
    have hJ₂_ge : k ≤ J₂[k₂]'hk₂J := by
      dsimp only [J₂]; rw [List.getElem_drop, List.getElem_range]; omega
    have hne_sec : J₁[k₁]'hk₁J ≠ J₂[k₂]'hk₂J := by omega
    rw [heq] at hmem₁
    exact (Finset.disjoint_left.mp (sectionInterval_disjoint hne_sec) hmem₁ hmem₂).elim
  by_cases hex01 : ∃ a₁ : Fin (sectionTotal (seq.take k)) → Fin 2,
      f b₀ (embedSubseqVec seq J₁ hJ₁ (fun _ => baseVal) (a₁ ∘ Fin.cast (by rw [hsub₁]))) = col ∧
      f b₁ (embedSubseqVec seq J₁ hJ₁ (fun _ => baseVal) (a₁ ∘ Fin.cast (by rw [hsub₁]))) = col
  · obtain ⟨a₁, ha0, ha1⟩ := hex01
    let A₀ := embedSubseqVec seq J₁ hJ₁ (fun _ => baseVal) (a₁ ∘ Fin.cast (by rw [hsub₁]))
    let g₂ : BitPair → CubeColoring 2 2 (sectionTotal (seq.drop k)) :=
      fun b a => f b (embedSubseqVec seq J₂ hJ₂ A₀ (a ∘ Fin.cast (by rw [hsub₂])))
    have hg₂ : IsFourColoringObstruction (seq.drop k) g₂ :=
      isFourColoringObstruction_cast hsub₂ (isFourColoringObstruction_embedSubseq hJ₂ A₀ hf)
    refine ⟨seq.drop k, g₂, hdrop, hg₂, fun a => ⟨_, fun _ => rfl⟩, Or.inr fun a ⟨hb2, hb3⟩ => ?_⟩
    let A₂ := embedSubseqVec seq J₂ hJ₂ A₀ (a ∘ Fin.cast (by rw [hsub₂]))
    let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
      if A₀ t = A₂ t then Sum.inl (A₀ t) else Sum.inr coord.val
    have hv : IsZeroTwoVarWord (sectionTotal seq) v :=
      (isZeroTwoVarWord_def (sectionTotal seq) v).mpr ⟨List.length_ofFn, fun t ht m hvt => by
        have ht' : t < sectionTotal seq := by
          have hvlen : v.length = sectionTotal seq := List.length_ofFn
          rw [← hvlen]; exact ht
        simp only [v, List.getElem_ofFn] at hvt
        by_cases hsame : A₀ ⟨t, ht'⟩ = A₂ ⟨t, ht'⟩
        · rw [ite_eq_left hsame] at hvt; cases hvt
        · rw [ite_eq_right hsame] at hvt; cases hvt; exact coord.isLt⟩
    have heval_eq : ∀ b : BitPair,
        evalZeroTwoWord v b = if b coord = baseVal then A₀ else A₂ := fun b => by
      funext t
      rw [evalZeroTwoWord_def]
      have hvt : v[t.val]? =
          some (if A₀ t = A₂ t then Sum.inl (A₀ t) else Sum.inr coord.val) := by
        simp [v]
      rw [hvt]
      by_cases hsame : A₀ t = A₂ t
      · rw [ite_eq_left hsame]; split_ifs <;> simp [hsame]
      · rw [ite_eq_right hsame]
        have hmem2 : ∃ j₂, embedSubseqCoord seq J₂ hJ₂ j₂ = t := by
          by_contra hno2
          exact hsame (embedSubseqVec_apply_not_mem hJ₂ A₀ _ (fun j₂ h => hno2 ⟨j₂, h⟩)).symm
        obtain ⟨j₂, rfl⟩ := hmem2
        have hA0_base : A₀ (embedSubseqCoord seq J₂ hJ₂ j₂) = baseVal :=
          embedSubseqVec_apply_not_mem hJ₁ (fun _ => baseVal) _ (fun j₁ => hdisj_12 j₁ j₂)
        have hA2_opp : A₂ (embedSubseqCoord seq J₂ hJ₂ j₂) = b₂ coord := by
          have := (A₂ (embedSubseqCoord seq J₂ hJ₂ j₂)).isLt
          have := (b₀ coord).isLt; have := (b₂ coord).isLt
          have hne_v : (b₀ coord).val ≠ (b₂ coord).val := fun h => hne (Fin.ext h)
          have hne_a : (A₀ (embedSubseqCoord seq J₂ hJ₂ j₂)).val ≠
              (A₂ (embedSubseqCoord seq J₂ hJ₂ j₂)).val := fun h => hsame (Fin.ext h)
          rw [hA0_base] at hne_a
          ext; exact (by omega : (A₂ (embedSubseqCoord seq J₂ hJ₂ j₂)).val = (b₂ coord).val)
        have hmatch : (match (some (Sum.inr coord.val) : Option (Fin 2 ⊕ ℕ)) with
            | some (Sum.inl c) => c
            | some (Sum.inr 0) => b 0
            | some (Sum.inr 1) => b 1
            | _ => 0) = b coord := by
          fin_cases coord <;> rfl
        have hgoal_eq : (match (some (Sum.inr coord.val) : Option (Fin 2 ⊕ ℕ)) with
            | some (Sum.inl c) => c
            | some (Sum.inr 0) => b 0
            | some (Sum.inr 1) => b 1
            | _ => 0) = (if b coord = baseVal then A₀ else A₂)
              (embedSubseqCoord seq J₂ hJ₂ j₂) := by
          rw [hmatch]
          split_ifs with hbc
          · rw [hA0_base, hbc]
          · have hb2_eq : b coord = b₂ coord := by
              have := (b coord).isLt; have := (b₀ coord).isLt; have := (b₂ coord).isLt
              have hne1 : (b coord).val ≠ (b₀ coord).val := fun h => hbc (Fin.ext h)
              have hne2 : (b₀ coord).val ≠ (b₂ coord).val := fun h => hne (Fin.ext h)
              ext; omega
            rw [hA2_opp, hb2_eq]
        exact hgoal_eq
    obtain ⟨hside1, hside2⟩ := bitPair_eq_of_coord_eq hb01 hb23 hne hb00 hb22
    have hval_eq : ∀ b : BitPair, f b (evalZeroTwoWord v b) = col := fun b => by
      rw [heval_eq]
      by_cases hb : b coord = baseVal
      · rw [ite_eq_left hb]
        rcases hside1 b hb with rfl | rfl <;> assumption
      · rw [ite_eq_right hb]
        rcases hside2 b hb with rfl | rfl <;> assumption
    exact ((isFourColoringObstruction_def seq f).mp hf).2
      ((hasHomoTwoVarWord_def f).mpr ⟨v, hv, fun c₁ c₂ => (hval_eq c₁).trans (hval_eq c₂).symm⟩)
  · push Not at hex01
    let g₁ : BitPair → CubeColoring 2 2 (sectionTotal (seq.take k)) :=
      fun b a => f b (embedSubseqVec seq J₁ hJ₁ (fun _ => baseVal) (a ∘ Fin.cast (by rw [hsub₁])))
    have hg₁ : IsFourColoringObstruction (seq.take k) g₁ :=
      isFourColoringObstruction_cast hsub₁
        (isFourColoringObstruction_embedSubseq hJ₁ (fun _ => baseVal) hf)
    refine ⟨seq.take k, g₁, htake, hg₁, fun a => ⟨_, fun _ => rfl⟩, Or.inl fun a ⟨h0, h1⟩ => ?_⟩
    exact hex01 a h0 h1

/-- Residual case `(¬(10=11=0) ∧ ¬(00=10=0) ∧ ¬(10=11=1) ∧ ¬(01=11=1))` contradicts
`SuffLongRank4` via `exists_tail_obstruction_with_zero_color` and `exists_disjoint_zero_one_union`.
-/
private theorem residual_case_contradiction {seq : List ℕ} (h4 : SuffLongRank4 seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f)
    (h10_11_0 : ∀ a, ¬ (f bp10 a = 0 ∧ f bp11 a = 0))
    (h10_11_1 : ∀ a, ¬ (f bp10 a = 1 ∧ f bp11 a = 1))
    (h01_11_1 : ∀ a, ¬ (f bp01 a = 1 ∧ f bp11 a = 1)) :
    False := by
  have hs0 : 0 < seq.length := by obtain ⟨h, _⟩ := (suffLongRank4_def seq).mp h4; omega
  obtain ⟨base, _, hf_raw, h00, hlift⟩ := exists_tail_obstruction_with_zero_color hs0 hf bp00 0
  let Jdrop := (List.range seq.length).drop 1
  have hJdrop := subseqIndices_range_drop seq 1
  have hsub_drop : subseqAt seq Jdrop = seq.drop 1 := subseqAt_range_drop seq 1
  have htot_eq : sectionTotal (subseqAt seq Jdrop) = sectionTotal (seq.drop 1) := by
    rw [hsub_drop]
  let g : BitPair → CubeColoring 2 2 (sectionTotal (seq.drop 1)) :=
    fun b a => f b (embedSubseqVec seq Jdrop hJdrop base (a ∘ Fin.cast htot_eq))
  have hg : IsFourColoringObstruction (seq.drop 1) g :=
    isFourColoringObstruction_cast hsub_drop hf_raw
  have hg_lift : ∀ a, ∃ A, ∀ b, g b a = f b A := fun a =>
    hlift (a ∘ Fin.cast htot_eq)
  have hg00 : g bp00 (fun _ => 0) = 0 := by
    have hcast : ((fun _ : Fin (sectionTotal (seq.drop 1)) => (0 : Fin 2)) ∘
        Fin.cast htot_eq) = fun _ => 0 := rfl
    change f bp00 (embedSubseqVec seq Jdrop hJdrop base
      ((fun _ => 0) ∘ Fin.cast htot_eq)) = 0
    rw [hcast]; exact h00
  have hrank3 : SuffLongRank3 (seq.drop 1) := suffLongRank4_tail_rank3 h4
  have hgdef := (isFourColoringObstruction_def _ _).mp hg
  obtain ⟨a₀, a₁, hd, ha0, ha1, ha01⟩ := exists_disjoint_zero_one_union hrank3 (hgdef.1 bp10)
  obtain ⟨A₀, hA₀⟩ := hg_lift a₀
  obtain ⟨A₀₁, hA₀₁⟩ := hg_lift (bitUnion a₀ a₁)
  have h11_a0 : f bp11 A₀ = 1 := by
    have := (f bp11 A₀).isLt
    by_contra hne
    exact h10_11_0 A₀ ⟨by rw [← hA₀ bp10]; exact ha0, Fin.ext (by omega)⟩
  have h01_a0 : f bp01 A₀ = 0 := by
    have := (f bp01 A₀).isLt
    by_contra hne
    exact h01_11_1 A₀ ⟨Fin.ext (by omega), h11_a0⟩
  have h11_a01 : f bp11 A₀₁ = 0 := by
    have := (f bp11 A₀₁).isLt
    by_contra hne
    exact h10_11_1 A₀₁ ⟨by rw [← hA₀₁ bp10]; exact ha01, Fin.ext (by omega)⟩
  obtain ⟨v, hv, hv00, hv01, hv10, hv11⟩ := exists_zeroTwoWord_of_disjoint_union a₀ a₁ hd
  apply hgdef.2
  exact hasHomoTwoVarWord_of_eq_val hv 0
    (by rw [hv00]; exact hg00)
    (by rw [hv01, hA₀ bp01]; exact h01_a0)
    (by rw [hv10]; exact ha1)
    (by rw [hv11, hA₀₁ bp11]; exact h11_a01)

/-- Polymorphic four-halving symmetry reduction: assuming `P` implies `SuffLongRank4`, any
four-coloring obstruction on `HalveStep^[4] P` reduces to a subsequence satisfying `P` and a
transformed obstruction in one of the three canonical cases. -/
private theorem fourColoring_reduction_cases_aux {P : List ℕ → Prop}
    (hP4 : ∀ s, P s → SuffLongRank4 s)
    {seq : List ℕ} (hlong : HalveStep (HalveStep (HalveStep (HalveStep P))) seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      P sub ∧ IsFourColoringObstruction sub g ∧
      ((∀ a, ¬ (g bp01 a = 0 ∧ g bp11 a = 0) ∧ ¬ (g bp10 a = 0 ∧ g bp11 a = 0)) ∨
       (∀ a, g bp00 a ≠ g bp01 a ∧ g bp01 a ≠ g bp11 a) ∨
       (∀ a, ¬ (g bp00 a = 0 ∧ g bp01 a = 0) ∧ ¬ (g bp00 a = 1 ∧ g bp10 a = 1) ∧
         ¬ (g bp01 a = 0 ∧ g bp11 a = 0) ∧ ¬ (g bp10 a = 1 ∧ g bp11 a = 1))) := by
  have hne01 : bp00 ≠ bp01 := fun h => by
    have := congrArg (fun x => x 1) h; simp at this
  have hne23 : bp10 ≠ bp11 := fun h => by
    have := congrArg (fun x => x 1) h; simp at this
  have hne02 : bp00 ≠ bp10 := fun h => by
    have := congrArg (fun x => x 0) h; simp at this
  have hne13 : bp01 ≠ bp11 := fun h => by
    have := congrArg (fun x => x 0) h; simp at this
  obtain ⟨s₁, g₁, hs₁, hg₁, _, hstep1⟩ :=
    halveStep_avoid_pair hlong hf bp00 bp01 bp10 bp11 0
      (by simp) (by simp) (by simp) hne01 hne23 0
  have h1_norm : ∃ (s₁' : List ℕ) (g₁' : BitPair → CubeColoring 2 2 (sectionTotal s₁')),
      HalveStep (HalveStep (HalveStep P)) s₁' ∧ IsFourColoringObstruction s₁' g₁' ∧
      ∀ a, ¬ (g₁' bp10 a = 0 ∧ g₁' bp11 a = 0) := by
    rcases hstep1 with hleft | hright
    · refine ⟨s₁, compFourColoring g₁, hs₁, isFourColoringObstruction_comp hg₁,
        fun a ⟨h1, h2⟩ => ?_⟩
      dsimp only [compFourColoring] at h1 h2
      have hb10 : (fun i => 1 - bp10 i) = bp01 := by funext i; fin_cases i <;> simp
      have hb11 : (fun i => 1 - bp11 i) = bp00 := by funext i; fin_cases i <;> simp
      rw [hb10] at h1; rw [hb11] at h2
      exact hleft (bitComplement a) ⟨h2, h1⟩
    · exact ⟨s₁, g₁, hs₁, hg₁, hright⟩
  obtain ⟨s₁', g₁', hs₁', hg₁', hA1⟩ := h1_norm
  obtain ⟨s₂, g₂, hs₂, hg₂, hlift₂, hstep2⟩ :=
    halveStep_avoid_pair hs₁' hg₁' bp00 bp10 bp01 bp11 1
      (by simp) (by simp) (by simp) hne02 hne13 0
  have hA1_2 : ∀ a, ¬ (g₂ bp10 a = 0 ∧ g₂ bp11 a = 0) := fun a ⟨h1, h2⟩ =>
    let ⟨A, hA⟩ := hlift₂ a; hA1 A ⟨hA bp10 ▸ h1, hA bp11 ▸ h2⟩
  rcases hstep2 with h00_10_0 | h01_11_0
  · obtain ⟨s₃, g₃, hs₃, hg₃, hlift₃, hstep3⟩ :=
      halveStep_avoid_pair hs₂ hg₂ bp00 bp01 bp10 bp11 0
        (by simp) (by simp) (by simp) hne01 hne23 1
    have hA1_3 : ∀ a, ¬ (g₃ bp10 a = 0 ∧ g₃ bp11 a = 0) := fun a h =>
      let ⟨A, hA⟩ := hlift₃ a; hA1_2 A ⟨hA bp10 ▸ h.1, hA bp11 ▸ h.2⟩
    have h00_10_3 : ∀ a, ¬ (g₃ bp00 a = 0 ∧ g₃ bp10 a = 0) := fun a h =>
      let ⟨A, hA⟩ := hlift₃ a; h00_10_0 A ⟨hA bp00 ▸ h.1, hA bp10 ▸ h.2⟩
    obtain ⟨s₄, g₄, hs₄, hg₄, hlift₄, hstep4⟩ :=
      halveStep_avoid_pair hs₃ hg₃ bp00 bp10 bp01 bp11 1
        (by simp) (by simp) (by simp) hne02 hne13 1
    have hA1_4 : ∀ a, ¬ (g₄ bp10 a = 0 ∧ g₄ bp11 a = 0) := fun a h =>
      let ⟨A, hA⟩ := hlift₄ a; hA1_3 A ⟨hA bp10 ▸ h.1, hA bp11 ▸ h.2⟩
    have h00_10_4 : ∀ a, ¬ (g₄ bp00 a = 0 ∧ g₄ bp10 a = 0) := fun a h =>
      let ⟨A, hA⟩ := hlift₄ a; h00_10_3 A ⟨hA bp00 ▸ h.1, hA bp10 ▸ h.2⟩
    rcases hstep3 with h00_01_1 | h10_11_1
    · have h00_01_4 : ∀ a, ¬ (g₄ bp00 a = 1 ∧ g₄ bp01 a = 1) := fun a h =>
        let ⟨A, hA⟩ := hlift₄ a; h00_01_1 A ⟨hA bp00 ▸ h.1, hA bp01 ▸ h.2⟩
      rcases hstep4 with h00_10_1 | h01_11_1
      · exfalso
        let g4' := swapDiagFourColoring (compFourColoring g₄)
        have hg4' : IsFourColoringObstruction s₄ g4' :=
          isFourColoringObstruction_swapDiag (isFourColoringObstruction_comp hg₄)
        refine residual_case_contradiction (hP4 s₄ hs₄) hg4' ?_ ?_ ?_ <;> intro a ⟨hL, hR⟩
        · dsimp only [g4', swapDiagFourColoring, compFourColoring] at hL hR
          have h1 : (fun i => 1 - (fun j => bp10 ⟨1 - j.val, by omega⟩) i) = bp10 := by
            funext i; fin_cases i <;> simp
          have h2 : (fun i => 1 - (fun j => bp11 ⟨1 - j.val, by omega⟩) i) = bp00 := by
            funext i; fin_cases i <;> simp
          rw [h1] at hL; rw [h2] at hR
          exact h00_10_4 (bitComplement a) ⟨hR, hL⟩
        · dsimp only [g4', swapDiagFourColoring, compFourColoring] at hL hR
          have h1 : (fun i => 1 - (fun j => bp10 ⟨1 - j.val, by omega⟩) i) = bp10 := by
            funext i; fin_cases i <;> simp
          have h2 : (fun i => 1 - (fun j => bp11 ⟨1 - j.val, by omega⟩) i) = bp00 := by
            funext i; fin_cases i <;> simp
          rw [h1] at hL; rw [h2] at hR
          exact h00_10_1 (bitComplement a) ⟨hR, hL⟩
        · dsimp only [g4', swapDiagFourColoring, compFourColoring] at hL hR
          have h1 : (fun i => 1 - (fun j => bp01 ⟨1 - j.val, by omega⟩) i) = bp01 := by
            funext i; fin_cases i <;> simp
          have h2 : (fun i => 1 - (fun j => bp11 ⟨1 - j.val, by omega⟩) i) = bp00 := by
            funext i; fin_cases i <;> simp
          rw [h1] at hL; rw [h2] at hR
          exact h00_01_4 (bitComplement a) ⟨hR, hL⟩
      · refine ⟨s₄, flipFourColoring g₄, hs₄, isFourColoringObstruction_flip hg₄,
          Or.inr (Or.inr fun a => ?_)⟩
        dsimp only [flipFourColoring]
        have ha0 := (g₄ bp00 a).isLt; have ha1 := (g₄ bp01 a).isLt
        have ha2 := (g₄ bp10 a).isLt; have ha3 := (g₄ bp11 a).isLt
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨hL, hR⟩ <;>
          have hvL := congrArg Fin.val hL <;> have hvR := congrArg Fin.val hR <;>
          simp only [Fin.sub_def] at hvL hvR
        · exact h00_01_4 a ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact h00_10_4 a ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact h01_11_1 a ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact hA1_4 a ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · have h10_11_4 : ∀ a, ¬ (g₄ bp10 a = 1 ∧ g₄ bp11 a = 1) := fun a h =>
        let ⟨A, hA⟩ := hlift₄ a; h10_11_1 A ⟨hA bp10 ▸ h.1, hA bp11 ▸ h.2⟩
      rcases hstep4 with h00_10_1 | h01_11_1
      · refine ⟨s₄, swapDiagFourColoring g₄, hs₄, isFourColoringObstruction_swapDiag hg₄,
          Or.inr (Or.inl fun a => ?_)⟩
        dsimp only [swapDiagFourColoring]
        have h0 : (fun j => bp00 ⟨1 - j.val, by omega⟩) = bp00 := by funext j; fin_cases j <;> simp
        have h1 : (fun j => bp01 ⟨1 - j.val, by omega⟩) = bp10 := by funext j; fin_cases j <;> simp
        have h2 : (fun j => bp11 ⟨1 - j.val, by omega⟩) = bp11 := by funext j; fin_cases j <;> simp
        rw [h0, h1, h2]
        refine ⟨fun heq => ?_, fun heq => ?_⟩
        · have := (g₄ bp00 a).isLt
          rcases (by omega : (g₄ bp00 a).val = 0 ∨ (g₄ bp00 a).val = 1) with c | c
          · exact h00_10_4 a ⟨Fin.ext c, heq.symm.trans (Fin.ext c)⟩
          · exact h00_10_1 a ⟨Fin.ext c, heq.symm.trans (Fin.ext c)⟩
        · have := (g₄ bp10 a).isLt
          rcases (by omega : (g₄ bp10 a).val = 0 ∨ (g₄ bp10 a).val = 1) with c | c
          · exact hA1_4 a ⟨Fin.ext c, heq.symm.trans (Fin.ext c)⟩
          · exact h10_11_4 a ⟨Fin.ext c, heq.symm.trans (Fin.ext c)⟩
      · exact (residual_case_contradiction (hP4 s₄ hs₄) hg₄ hA1_4 h10_11_4 h01_11_1).elim
  · obtain ⟨s₃, g₃, hs₃, hg₃, hlift₃⟩ := halveStep_descend hs₂ hg₂
    obtain ⟨s₄, g₄, hs₄, hg₄, hlift₄⟩ := halveStep_descend hs₃ hg₃
    refine ⟨s₄, g₄, hs₄, hg₄, Or.inl fun a => ?_⟩
    obtain ⟨A₃, hA₃⟩ := hlift₄ a
    obtain ⟨A₂, hA₂⟩ := hlift₃ A₃
    refine ⟨fun ⟨h1, h2⟩ => h01_11_0 A₂ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => hA1_2 A₂ ⟨?_, ?_⟩⟩
    · rw [← hA₂ bp01, ← hA₃ bp01]; exact h1
    · rw [← hA₂ bp11, ← hA₃ bp11]; exact h2
    · rw [← hA₂ bp10, ← hA₃ bp10]; exact h1
    · rw [← hA₂ bp11, ← hA₃ bp11]; exact h2

/-- Four-coloring case reduction: for every `seq` satisfying `SuffLongRed seq` and every
four-coloring obstruction `f`, there exist a subsequence `sub` satisfying `SuffLongCases sub` and a
transformed four-coloring obstruction `g` satisfying one of the three canonical edge-exclusion
cases. -/
theorem fourColoring_reduction_cases {seq : List ℕ} (hlong : SuffLongRed seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    ∃ (sub : List ℕ) (g : BitPair → CubeColoring 2 2 (sectionTotal sub)),
      SuffLongCases sub ∧ IsFourColoringObstruction sub g ∧
      ((∀ a, ¬ (g bp01 a = 0 ∧ g bp11 a = 0) ∧ ¬ (g bp10 a = 0 ∧ g bp11 a = 0)) ∨
       (∀ a, g bp00 a ≠ g bp01 a ∧ g bp01 a ≠ g bp11 a) ∨
       (∀ a, ¬ (g bp00 a = 0 ∧ g bp01 a = 0) ∧ ¬ (g bp00 a = 1 ∧ g bp10 a = 1) ∧
         ¬ (g bp01 a = 0 ∧ g bp11 a = 0) ∧ ¬ (g bp10 a = 1 ∧ g bp11 a = 1))) :=
  fourColoring_reduction_cases_aux (fun _ h => ((suffLongCases_def _).mp h).1)
    ((suffLongRed_def seq).mp hlong) hf

/-- Four-coloring dichotomy: for every `seq` satisfying `SuffLongRed seq` and every
`f : BitPair → CubeColoring 2 2 (sectionTotal seq)`, either `seq` is sectionally homogeneous for
some `f b` (`b ∈ 2²`), or there exists a `[0, 2]`-variable word `v` where all four evaluations
`f b (v b)` take the same color. -/
theorem fourColoring_criterion {seq : List ℕ} (hlong : SuffLongRed seq)
    (f : BitPair → CubeColoring 2 2 (sectionTotal seq)) :
    (∃ b : BitPair, IsSectionallyHomogeneous seq (f b)) ∨
      HasHomoTwoVarWord f := by
  by_contra hno
  have h1 : ∀ b, ¬ IsSectionallyHomogeneous seq (f b) := fun b hb => hno (Or.inl ⟨b, hb⟩)
  have h2 : ¬ HasHomoTwoVarWord f := fun hv => hno (Or.inr hv)
  have hf : IsFourColoringObstruction seq f := (isFourColoringObstruction_def seq f).mpr ⟨h1, h2⟩
  obtain ⟨sub, g, hcases, hg, hdisj⟩ := fourColoring_reduction_cases hlong hf
  have hcases' := (suffLongCases_def sub).mp hcases
  rcases hdisj with h1' | h2' | h3'
  · exact fourColoring_case1_contradiction hcases'.1 hg h1'
  · obtain ⟨sub2, g2, hP2, hg2, hcase2, hdiag2⟩ :=
      fourColoring_case2_reduce hcases'.2.1 hg h2'
    exact fourColoring_case2_contradiction hP2 hg2
      fun a => ⟨(hcase2 a).1, (hcase2 a).2, (hdiag2 a).symm⟩
  · obtain ⟨sub3, g3, hP3, hg3, hcase3, hdiag3⟩ :=
      fourColoring_case3_reduce hcases'.2.2 hg h3'
    exact fourColoring_case3_contradiction hP3 ((isFourColoringObstruction_def _ _).mp hg3).1
      fun a => ⟨(hcase3 a).1, (hcase3 a).2.1, (hcase3 a).2.2.1, (hcase3 a).2.2.2, hdiag3 a⟩

/-- No sequence `X : ℕ → ℕ` starting with `X 0 = 2` satisfies `Ensh 2 2 X`. -/
theorem not_ensh_two_start (X : ℕ → ℕ) (hX0 : X 0 = 2) : ¬ Ensh 2 2 X := by
  intro hens
  obtain ⟨r, hr, hred⟩ := exists_prefix_suffLongRed X
  let fullSeq := (List.range r).map X
  let seq := fullSeq.tail
  have hfull_eq : fullSeq = 2 :: seq := by
    have hr0 : 0 < r := by omega
    have hcons : List.range r = 0 :: (List.range r).tail := by
      cases r with
      | zero => omega
      | succ m =>
        have hr_ne : List.range (m + 1) ≠ [] := by simp
        conv_lhs => rw [← List.cons_head_tail hr_ne]
        congr 1; simp
    have hmap : fullSeq = X 0 :: ((List.range r).tail.map X) := by
      dsimp only [fullSeq]; conv_lhs => rw [hcons, List.map_cons]
    have htail : seq = (List.range r).tail.map X := by
      dsimp only [seq]; rw [hmap, List.tail_cons]
    rw [hmap, hX0, ← htail]
  have hfull_pos : ∀ s (hs : s < fullSeq.length), 0 < fullSeq[s]'hs := fun s hs => by
    have hmem := List.getElem_mem hs
    simp only [fullSeq, List.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    rw [← hi]; exact hens.pos i
  obtain ⟨f, hf_not⟩ := (enshFin_def _ _ _).mp (hens.enshFin (by omega : 0 < r))
  have htot : sectionTotal fullSeq = 2 + sectionTotal seq := by
    rw [hfull_eq, sectionTotal_cons]
  let g : BitPair → CubeColoring 2 2 (sectionTotal seq) := fun b a =>
    f fun t => if h0 : t.val < 2 then b ⟨t.val, h0⟩ else
      a ⟨t.val - 2, by have ht : t.val < 2 + sectionTotal seq := htot ▸ t.isLt; omega⟩
  rcases fourColoring_criterion hred g with ⟨b, hb_hom⟩ | htwo
  · apply hf_not
    obtain ⟨s, hs, w, hwlen, hwrange, hword, hwfirst, hwconst⟩ :=
      (isSectionallyHomogeneousCanon_def _ _ _).mp
        ((isSectionallyHomogeneous_iff_canon (by omega) _ _).mp hb_hom)
    let w' : FinVarWord 2 := [Sum.inl (b 0), Sum.inl (b 1)] ++ w
    have hw'len : w'.length = sectionTotal fullSeq := by
      rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, hwlen, htot]
    have hw'occ : ∀ m, varOccursFin w' m ↔ varOccursFin w m := fun m => by
      simp only [varOccursFin_iff_mem, w', List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro ((h | h) | h)
        · cases h
        · cases h
        · exact h
      · exact Or.inr
    have hs_full : s + 1 < fullSeq.length := by
      have hlen_seq : fullSeq.length = 1 + seq.length := by
        rw [hfull_eq, List.length_cons]; omega
      have hs' : s < seq.length := hs
      omega
    have hlen_eq : fullSeq[s + 1]'hs_full = seq[s]'hs := by simp [hfull_eq]
    have hw'range : occurringVarsFin w' = Finset.range (fullSeq[s + 1]'hs_full) := by
      rw [hlen_eq]
      ext m; rw [mem_occurringVarsFin, hw'occ, ← mem_occurringVarsFin, hwrange]
    have hge2 : ∀ t (ht : t < w'.length), t < 2 → ∃ c, w'[t]'ht = Sum.inl c := by
      intro t ht ht2
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨b 0, rfl⟩
      · exact ⟨b 1, rfl⟩
    have hw'first : ∀ m, varOccursFin w m → firstOccFin w' m = 2 + firstOccFin w m := by
      intro m hm
      have hm' := (hw'occ m).mpr hm
      apply le_antisymm
      · have hpos_mem := firstOccFin_mem_varPosFin hm
        have hlt_w := varPosFin_lt_length hpos_mem
        have hlt_w' : 2 + firstOccFin w m < w'.length := by
          rw [hw'len, htot, ← hwlen]; omega
        refine firstOccFin_le_of_mem_varPosFin (varPosFin_intro hlt_w' ?_)
        have hpos := varPosFin_getElem hpos_mem
        dsimp only [w']
        rw [List.getElem_append_right (by simp)]
        simpa using hpos
      · have hpos' := firstOccFin_mem_varPosFin hm'
        have hlt' := varPosFin_lt_length hpos'
        have hget' := varPosFin_getElem hpos'
        have hge : 2 ≤ firstOccFin w' m := by
          by_contra hlt2
          obtain ⟨c, hc⟩ := hge2 (firstOccFin w' m) hlt' (by omega)
          rw [hc] at hget'; cases hget'
        have hsub_lt : firstOccFin w' m - 2 < w.length := by
          rw [hw'len, htot, ← hwlen] at hlt'; omega
        have hmem_w : firstOccFin w' m - 2 ∈ varPosFin w m := by
          refine varPosFin_intro hsub_lt ?_
          have hget'' : ([Sum.inl (b 0), Sum.inl (b 1)] ++ w)[firstOccFin w' m]'hlt' =
              Sum.inr m := hget'
          rw [List.getElem_append_right
            (by show [Sum.inl (b 0), Sum.inl (b 1)].length ≤ firstOccFin w' m; exact hge)] at hget''
          simpa using hget''
        have hle := firstOccFin_le_of_mem_varPosFin hmem_w
        omega
    have hw'ord : IsVarOrderedFin w' := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
      rw [hw'first m₁ ((hw'occ m₁).mp h₁), hw'first m₂ ((hw'occ m₂).mp h₂)]
      have := (isVarOrderedFin_def w |>.mp hword) m₁ m₂ ((hw'occ m₁).mp h₁) ((hw'occ m₂).mp h₂) hlt
      omega
    have hw'firstSet : firstOccSetFin w' = sectionInterval fullSeq (s + 1) := by
      ext t
      rw [mem_firstOccSetFin]
      have hoff_s : sectionOffset fullSeq (s + 1) = 2 + sectionOffset seq s := by
        rw [hfull_eq, sectionOffset_cons_succ]
      have hoff_ss : sectionOffset fullSeq (s + 1 + 1) = 2 + sectionOffset seq (s + 1) := by
        rw [hfull_eq, sectionOffset_cons_succ]
      constructor
      · rintro ⟨m, hm', rfl⟩
        have hm := (hw'occ m).mp hm'
        rw [hw'first m hm]
        have hmem_w : firstOccFin w m ∈ sectionInterval seq s := by
          rw [← hwfirst, mem_firstOccSetFin]; exact ⟨m, hm, rfl⟩
        rw [mem_sectionInterval] at hmem_w ⊢
        rw [hoff_s, hoff_ss]
        omega
      · intro ht
        rw [mem_sectionInterval, hoff_s, hoff_ss] at ht
        have hmem_w : t - 2 ∈ sectionInterval seq s := by
          rw [mem_sectionInterval]; omega
        rw [← hwfirst, mem_firstOccSetFin] at hmem_w
        obtain ⟨m, hm, hm_eq⟩ := hmem_w
        refine ⟨m, (hw'occ m).mpr hm, ?_⟩
        rw [hw'first m hm, hm_eq]; omega
    have hNw : IsNVarWord 2 (seq[s]'hs) w :=
      isNVarWord_intro (by rw [hwrange, Finset.card_range]) hword
    have hNw' : IsNVarWord 2 (fullSeq[s + 1]'hs_full) w' :=
      isNVarWord_intro (by rw [hw'range, Finset.card_range]) hw'ord
    have heval_w : ∀ u : Fin (fullSeq[s + 1]'hs_full) → Fin 2,
        evalFinToCube (N := sectionTotal fullSeq) (by omega) w' u =
          fun t => if h0 : t.val < 2 then b ⟨t.val, h0⟩ else
            evalFinToCube (N := sectionTotal seq) (by omega) w
              (fun i => u (i.cast hlen_eq.symm))
              ⟨t.val - 2, by have ht : t.val < 2 + sectionTotal seq := htot ▸ t.isLt; omega⟩ := by
      intro u; funext t
      have htlen' : t.val < w'.length := by rw [hw'len]; exact t.isLt
      by_cases h0 : t.val < 2
      · rw [dite_eq_left h0]
        obtain ⟨c, hc⟩ := hge2 t.val htlen' h0
        have hcval : c = b ⟨t.val, h0⟩ := by
          rcases (by omega : t.val = 0 ∨ t.val = 1) with h0' | h1'
          · have : w'[t.val]'htlen' = Sum.inl (b 0) := by simp [w', h0']
            rw [this] at hc; cases hc; simp [h0']
          · have : w'[t.val]'htlen' = Sum.inl (b 1) := by simp [w', h1']
            rw [this] at hc; cases hc; simp [h1']
        rw [evalFinToCube_of_inl (by omega) hw'len hNw' u t (hcval ▸ hc)]
      · rw [dite_eq_right h0]
        have ht' : t.val < 2 + sectionTotal seq := htot ▸ t.isLt
        have hsub_lt_seq : t.val - 2 < sectionTotal seq := by omega
        have htlen : t.val - 2 < w.length := by rw [hwlen]; exact hsub_lt_seq
        have hw'_tail : w'[t.val]'htlen' = w[t.val - 2]'htlen := by
          dsimp only [w']
          rw [List.getElem_append_right (by simp; omega)]
          simp
        cases hwt : w[t.val - 2]'htlen with
        | inl c =>
          rw [hwt] at hw'_tail
          rw [evalFinToCube_of_inl (by omega) hw'len hNw' u t hw'_tail,
            evalFinToCube_of_inl (by omega) hwlen hNw _ ⟨t.val - 2, hsub_lt_seq⟩ hwt]
        | inr m =>
          rw [hwt] at hw'_tail
          have hL := evalFinToCube_of_inr_range (by omega) hw'len hNw' hw'range u t hw'_tail
          have hR := evalFinToCube_of_inr_range (by omega) hwlen hNw hwrange
            (fun i => u (i.cast hlen_eq.symm)) ⟨t.val - 2, hsub_lt_seq⟩ hwt
          exact hL.trans (by simpa using hR.symm)
    refine (isSectionallyHomogeneous_iff_canon (by omega) _ _).mpr
      ((isSectionallyHomogeneousCanon_def _ _ _).mpr
        ⟨s + 1, hs_full, w', hw'len, hw'range, hw'ord, hw'firstSet, fun u₁ u₂ => ?_⟩)
    rw [heval_w u₁, heval_w u₂]
    exact hwconst (fun i => u₁ (i.cast hlen_eq.symm)) (fun i => u₂ (i.cast hlen_eq.symm))
  · apply hf_not
    obtain ⟨v, hv, hconst⟩ := (hasHomoTwoVarWord_def g).mp htwo
    have hv_spec := (isZeroTwoVarWord_def (sectionTotal seq) v).mp hv
    let v' : FinVarWord 2 := [Sum.inr 0, Sum.inr 1] ++ v
    have hv'len : v'.length = sectionTotal fullSeq := by
      simp [v', hv_spec.1, htot]; omega
    have hfull0 : 0 < fullSeq.length := by rw [hfull_eq]; simp
    have hfull_eq0 : fullSeq[0]'hfull0 = 2 := by simp [hfull_eq]
    have hv'occ : occurringVarsFin v' = Finset.range (fullSeq[0]'hfull0) := by
      rw [hfull_eq0]
      ext m; rw [mem_occurringVarsFin, Finset.mem_range, varOccursFin_iff_mem]
      simp only [v', List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · cases h; decide
        · cases h; decide
        · obtain ⟨t, ht, hvt⟩ := List.mem_iff_getElem.mp h
          exact hv_spec.2 t ht m hvt
      · intro hm
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
    have hv'first0 : firstOccFin v' 0 = 0 := by
      apply le_antisymm
      · exact firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by simp [v']) rfl)
      · exact Nat.zero_le _
    have hv'first1 : firstOccFin v' 1 = 1 := by
      apply le_antisymm
      · exact firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by simp [v']) rfl)
      · have hmem1 : Sum.inr 1 ∈ v' := by simp [v']
        have hpos := firstOccFin_mem_varPosFin (varOccursFin_iff_mem.mpr hmem1)
        have hget := varPosFin_getElem hpos
        by_contra hlt
        have h0 : firstOccFin v' 1 = 0 := by omega
        have hget0 : v'[0]'(by simp [v']) = Sum.inr 1 := by simpa [h0] using hget
        cases hget0
    have hv'ord : IsVarOrderedFin v' := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
      have hm₁ : m₁ < 2 := by
        have := mem_occurringVarsFin.mpr h₁; rw [hv'occ, hfull_eq0, Finset.mem_range] at this
        exact this
      have hm₂ : m₂ < 2 := by
        have := mem_occurringVarsFin.mpr h₂; rw [hv'occ, hfull_eq0, Finset.mem_range] at this
        exact this
      have hm10 : m₁ = 0 := by omega
      have hm21 : m₂ = 1 := by omega
      subst hm10; subst hm21; rw [hv'first0, hv'first1]; decide
    have hv'firstSet : firstOccSetFin v' = sectionInterval fullSeq 0 := by
      have hoff1 : sectionOffset fullSeq 1 = 2 := by
        rw [sectionOffset_succ_of_lt fullSeq hfull0, sectionOffset_zero, hfull_eq0]
      ext t; rw [mem_firstOccSetFin, mem_sectionInterval, sectionOffset_zero, hoff1]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hmr : m < 2 := by
          have := mem_occurringVarsFin.mpr hm; rw [hv'occ, hfull_eq0, Finset.mem_range] at this
          exact this
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
          simp [hv'first0, hv'first1]
      · intro ⟨_, ht⟩
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact ⟨0, varOccursFin_iff_mem.mpr (by simp [v']), hv'first0⟩
        · exact ⟨1, varOccursFin_iff_mem.mpr (by simp [v']), hv'first1⟩
    have hNv' : IsNVarWord 2 (fullSeq[0]'hfull0) v' :=
      isNVarWord_intro (by rw [hv'occ, Finset.card_range]) hv'ord
    have heval_v' : ∀ b : BitPair,
        evalFinToCube (N := sectionTotal fullSeq) (by omega) v'
            (fun i => b (i.cast hfull_eq0)) =
          fun t => if h0 : t.val < 2 then b ⟨t.val, h0⟩ else
            evalZeroTwoWord (N := sectionTotal seq) v b
              ⟨t.val - 2, by have ht : t.val < 2 + sectionTotal seq := htot ▸ t.isLt; omega⟩ := by
      intro b; funext t
      have htlen : t.val < v'.length := by rw [hv'len]; exact t.isLt
      by_cases h0 : t.val < 2
      · rw [dite_eq_left h0]
        rcases (by omega : t.val = 0 ∨ t.val = 1) with h0' | h1'
        · have hvt' : v'[t.val]'htlen = Sum.inr 0 := by simp [v', h0']
          have := evalFinToCube_of_inr_range (N := sectionTotal fullSeq) (by omega) hv'len hNv'
            hv'occ (fun i => b (i.cast hfull_eq0)) t hvt'
          rw [this]; simp [h0']
        · have hvt' : v'[t.val]'htlen = Sum.inr 1 := by simp [v', h1']
          have := evalFinToCube_of_inr_range (N := sectionTotal fullSeq) (by omega) hv'len hNv'
            hv'occ (fun i => b (i.cast hfull_eq0)) t hvt'
          rw [this]; simp [h1']
      · rw [dite_eq_right h0]
        have ht' : t.val < 2 + sectionTotal seq := htot ▸ t.isLt
        have hsub_lt_seq : t.val - 2 < sectionTotal seq := by omega
        have htlen_v : t.val - 2 < v.length := by rw [hv_spec.1]; exact hsub_lt_seq
        have hvt' : v'[t.val]'htlen = v[t.val - 2]'htlen_v := by
          dsimp only [v']; rw [List.getElem_append_right (by simp; omega)]; simp
        rw [evalZeroTwoWord_def, List.getElem?_eq_getElem htlen_v]
        cases hvt : v[t.val - 2]'htlen_v with
        | inl c =>
          rw [hvt] at hvt'
          exact evalFinToCube_of_inl (by omega) hv'len hNv' _ t hvt'
        | inr m =>
          rw [hvt] at hvt'
          have h := evalFinToCube_of_inr_range (by omega) hv'len hNv' hv'occ
            (fun i => b (i.cast hfull_eq0)) t hvt'
          have hm2 := hv_spec.2 (t.val - 2) htlen_v m hvt
          rw [h]
          rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> rfl
    refine (isSectionallyHomogeneous_iff_canon (by omega) _ _).mpr
      ((isSectionallyHomogeneousCanon_def _ _ _).mpr
        ⟨0, hfull0, v', hv'len, hv'occ, hv'ord, hv'firstSet, fun u₁ u₂ => ?_⟩)
    let b₁ : BitPair := fun i => u₁ (i.cast hfull_eq0.symm)
    let b₂ : BitPair := fun i => u₂ (i.cast hfull_eq0.symm)
    have hu1 : (fun i => b₁ (i.cast hfull_eq0)) = u₁ := by funext i; rfl
    have hu2 : (fun i => b₂ (i.cast hfull_eq0)) = u₂ := by funext i; rfl
    have h1 := heval_v' b₁; rw [hu1] at h1
    have h2 := heval_v' b₂; rw [hu2] at h2
    rw [h1, h2]
    exact hconst b₁ b₂

end Papers.arxiv_2012_13588
