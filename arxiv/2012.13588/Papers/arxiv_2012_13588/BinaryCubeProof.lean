module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Liu, "The combinatorial equivalence of a
   computability theoretic question", arXiv:2012.13588v1, https://arxiv.org/abs/2012.13588v1.
   Original paper copyright (c) 2020 Lu Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13588.CubeReduction

/-!
# Subsequence-Depth Hierarchy, Union Lemmas, and Terminal Case Contradictions

This module formalizes the explicit subsequence-depth bounds `SuffLongRank0`–`SuffLongRank4`,
`WlogSplit`, `HalveStep`, `SuffLongCases`, and `SuffLongRed`, together with the binary
disjoint-union lemmas (Lemmas 4.9 and 4.14) and the terminal case contradictions (Lemmas 4.10,
4.15, and 4.18) from Subsection 4.1 of the paper, all in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2012_13588.SuffLongRank0`–`Papers.arxiv_2012_13588.SuffLongRank4`,
  `Papers.arxiv_2012_13588.WlogSplit`, `Papers.arxiv_2012_13588.HalveStep`,
  `Papers.arxiv_2012_13588.SuffLongCases`, `Papers.arxiv_2012_13588.SuffLongRed`: explicit
  constructive length/subsequence hierarchy for Subsection 4.1.
* `Papers.arxiv_2012_13588.exists_disjoint_zero_one_union`: Lemma 4.9.
* `Papers.arxiv_2012_13588.exists_disjoint_diff_one_union`: Lemma 4.14.
* `Papers.arxiv_2012_13588.fourColoring_case1_contradiction`: Lemma 4.10.
* `Papers.arxiv_2012_13588.fourColoring_case2_contradiction`: Lemma 4.15.
* `Papers.arxiv_2012_13588.fourColoring_case3_contradiction`: Lemma 4.18.

## Source correspondence

* Section 4.1, explicit length/subsequence bounds: `SuffLongRank0`–
  `SuffLongRank4`, `WlogSplit`, `HalveStep`, `SuffLongCases`, `SuffLongRed`,
  `exists_prefix_suffLongRed`.
* Section 4.1.1, Lemma 4.9, Lemma 4.10: `exists_disjoint_zero_one_union`,
  `fourColoring_case1_contradiction`.
* Section 4.1.2, Lemma 4.14, Lemma 4.15: `exists_disjoint_diff_one_union`,
  `fourColoring_case2_contradiction`.
* Section 4.1.3, Lemma 4.18: `fourColoring_case3_contradiction`.
-/

public section

namespace Papers.arxiv_2012_13588

/-! ### Explicit subsequence-depth predicates and monotonicity -/

/-- Nonemptiness condition (`0 < seq.length`) in the subsequence-depth hierarchy. -/
def SuffLongRank0 (seq : List ℕ) : Prop := 0 < seq.length

/-- Length at least `seq[0] + 2` (`r ≥ n₀ + 1`) in the subsequence-depth hierarchy. -/
def SuffLongRank1 (seq : List ℕ) : Prop := ∃ h : 0 < seq.length, seq[0]'h + 2 ≤ seq.length

/-- Length at least `seq[1] + 3` (`r - 1 ≥ n₁ + 1`) in the subsequence-depth hierarchy. -/
def SuffLongRank2 (seq : List ℕ) : Prop := ∃ h : 1 < seq.length, seq[1]'h + 3 ≤ seq.length

/-- Length at least `seq[0] + seq[1] + 2` (`r - 1 ≥ n₀ + n₁`) in the subsequence-depth hierarchy. -/
def SuffLongRank3 (seq : List ℕ) : Prop :=
  ∃ h : 1 < seq.length, seq[0]'(by omega) + seq[1]'h + 2 ≤ seq.length

/-- Length at least `seq[1] + seq[2] + 3` (`r - 2 ≥ n₁ + n₂`) in the subsequence-depth hierarchy. -/
def SuffLongRank4 (seq : List ℕ) : Prop :=
  ∃ h : 2 < seq.length, seq[1]'(by omega) + seq[2]'h + 3 ≤ seq.length

theorem suffLongRank4_def (seq : List ℕ) :
    SuffLongRank4 seq ↔ ∃ h : 2 < seq.length, seq[1]'(by omega) + seq[2]'h + 3 ≤ seq.length := by
  rfl

/-- One WLOG-and-disjoint-split reduction step preserving a subsequence property `P`: after
consuming section `0`, the remaining sequence has sections `1` and `2` plus `seq[1] + seq[2]`
mutually disjoint subsequences indexed by positions `≥ 3`, each satisfying `P`. -/
def WlogSplit (P : List ℕ → Prop) (seq : List ℕ) : Prop :=
  ∃ h : 2 < seq.length,
    ∃ J : Fin (seq[1]'(by omega) + seq[2]'h) → List ℕ,
      (∀ m, SubseqIndices seq (J m)) ∧
      (∀ m i, i ∈ J m → 3 ≤ i) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ i, i ∈ J m₁ → i ∉ J m₂) ∧
      (∀ m, P (subseqAt seq (J m)))

/-- Binary prefix/suffix splitting step preserving `P`: `seq` splits at some cut `k` into
`seq.take k` and `seq.drop k`, both satisfying `P`. -/
def HalveStep (P : List ℕ → Prop) (seq : List ℕ) : Prop :=
  ∃ k, P (seq.take k) ∧ P (seq.drop k)

theorem wlogSplit_def (P : List ℕ → Prop) (seq : List ℕ) :
    WlogSplit P seq ↔
      ∃ h : 2 < seq.length,
        ∃ J : Fin (seq[1]'(by omega) + seq[2]'h) → List ℕ,
          (∀ m, SubseqIndices seq (J m)) ∧
          (∀ m i, i ∈ J m → 3 ≤ i) ∧
          (∀ m₁ m₂, m₁ ≠ m₂ → ∀ i, i ∈ J m₁ → i ∉ J m₂) ∧
          (∀ m, P (subseqAt seq (J m))) := by rfl

theorem halveStep_def (P : List ℕ → Prop) (seq : List ℕ) :
    HalveStep P seq ↔ ∃ k, P (seq.take k) ∧ P (seq.drop k) := by rfl

/-- Combined base subsequence-depth predicate reached after four binary halving steps. -/
def SuffLongCases (seq : List ℕ) : Prop :=
  SuffLongRank4 seq ∧ WlogSplit (WlogSplit SuffLongRank2) seq ∧
    WlogSplit (WlogSplit SuffLongRank0) seq

theorem suffLongCases_def (seq : List ℕ) :
    SuffLongCases seq ↔
      SuffLongRank4 seq ∧ WlogSplit (WlogSplit SuffLongRank2) seq ∧
        WlogSplit (WlogSplit SuffLongRank0) seq := by rfl

/-- Top-level constructive subsequence-depth predicate obtained by four binary halving steps over
`SuffLongCases`. -/
def SuffLongRed : List ℕ → Prop :=
  HalveStep (HalveStep (HalveStep (HalveStep SuffLongCases)))

theorem suffLongRed_def (seq : List ℕ) :
    SuffLongRed seq ↔ HalveStep (HalveStep (HalveStep (HalveStep SuffLongCases))) seq := by rfl

/-- `P` is monotone under appending arbitrary sections on the right. -/
def RightAppendMono (P : List ℕ → Prop) : Prop :=
  ∀ seq R : List ℕ, P seq → P (seq ++ R)

/-- Every `ω`-sequence `X : ℕ → ℕ` has arbitrarily long contiguous blocks satisfying `P`. -/
def HasGoodBlocks (P : List ℕ → Prop) : Prop :=
  ∀ (X : ℕ → ℕ) (a : ℕ), ∃ b, a < b ∧ P ((List.range (b - a)).map fun i => X (a + i))

theorem rightAppendMono_rank0 : RightAppendMono SuffLongRank0 := by
  intro seq R h; dsimp only [SuffLongRank0] at h ⊢; simp; omega

theorem rightAppendMono_rank2 : RightAppendMono SuffLongRank2 := by
  rintro seq R ⟨h, hle⟩
  refine ⟨by simp; omega, ?_⟩
  have hget : (seq ++ R)[1]'(by simp; omega) = seq[1]'h := List.getElem_append_left h
  rw [hget]; simp; omega

theorem rightAppendMono_rank4 : RightAppendMono SuffLongRank4 := by
  rintro seq R ⟨h, hle⟩
  refine ⟨by simp; omega, ?_⟩
  have h1 : (seq ++ R)[1]'(by simp; omega) = seq[1]'(by omega) :=
    List.getElem_append_left (by omega)
  have h2 : (seq ++ R)[2]'(by simp; omega) = seq[2]'h := List.getElem_append_left h
  rw [h1, h2]; simp; omega

theorem rightAppendMono_wlogSplit (P : List ℕ → Prop) : RightAppendMono (WlogSplit P) := by
  rintro seq R ⟨h, J, hJ, hge, hdisj, hP⟩
  have hlen : 2 < (seq ++ R).length := by simp; omega
  have h1 : (seq ++ R)[1]'(by omega) = seq[1]'(by omega) := List.getElem_append_left (by omega)
  have h2 : (seq ++ R)[2]'hlen = seq[2]'h := List.getElem_append_left h
  let J' : Fin ((seq ++ R)[1]'(by omega) + (seq ++ R)[2]'hlen) → List ℕ :=
    fun m => J ⟨m.val, by omega⟩
  refine ⟨hlen, J', fun m => ?_, fun m i hi => hge ⟨m.val, by omega⟩ i hi,
    fun m₁ m₂ hne i hi => hdisj ⟨m₁.val, by omega⟩ ⟨m₂.val, by omega⟩
      (fun heq => hne (Fin.ext (Fin.mk.inj heq)))
      i hi, fun m => ?_⟩
  · refine subseqIndices_intro (hJ ⟨m.val, by omega⟩).pairwise fun i hi => ?_
    have := (hJ ⟨m.val, by omega⟩).lt_length hi
    simp; omega
  · have hsubeq : subseqAt (seq ++ R) (J' m) = subseqAt seq (J ⟨m.val, by omega⟩) := by
      apply List.ext_getElem
      · simp [subseqAt_length, J']
      · intro k hk1 hk2
        have hk1' : k < (subseqAt (seq ++ R) (J' m)).length := hk1
        have hk2' : k < (subseqAt seq (J ⟨m.val, by omega⟩)).length := hk2
        have hsubJ1 : SubseqIndices (seq ++ R) (J' m) :=
          subseqIndices_intro (hJ ⟨m.val, by omega⟩).pairwise fun i hi => by
            have := (hJ ⟨m.val, by omega⟩).lt_length hi; simp; omega
        rw [subseqAt_getElem (seq ++ R) (J' m) hsubJ1 hk1',
          subseqAt_getElem seq (J ⟨m.val, by omega⟩) (hJ ⟨m.val, by omega⟩) hk2']
        have hmem_elem : (J ⟨m.val, by omega⟩)[k]'(by
            rw [← subseqAt_length seq (J ⟨m.val, by omega⟩)]; exact hk2') ∈ J ⟨m.val, by omega⟩ :=
          List.getElem_mem _
        have hmem := (hJ ⟨m.val, by omega⟩).lt_length hmem_elem
        dsimp only [J']
        exact List.getElem_append_left hmem
    rw [hsubeq]; exact hP ⟨m.val, by omega⟩

theorem rightAppendMono_halveStep {P : List ℕ → Prop} (hP : RightAppendMono P) :
    RightAppendMono (HalveStep P) := by
  rintro seq R ⟨k, hk1, hk2⟩
  by_cases hk : k ≤ seq.length
  · refine ⟨k, ?_, ?_⟩
    · rw [List.take_append_of_le_length hk]; exact hk1
    · rw [List.drop_append_of_le_length hk]; exact hP _ R hk2
  · have hle : seq.length ≤ k := by omega
    have htake : seq.take k = seq := List.take_of_length_le hle
    have hdrop : seq.drop k = [] := List.drop_eq_nil_of_le hle
    refine ⟨seq.length, ?_, ?_⟩
    · rw [List.take_append_of_le_length le_rfl, List.take_length]; rwa [htake] at hk1
    · rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append]
      rw [hdrop] at hk2; exact hP [] R hk2

theorem rightAppendMono_and {P Q : List ℕ → Prop} (hP : RightAppendMono P)
    (hQ : RightAppendMono Q) : RightAppendMono (fun s => P s ∧ Q s) :=
  fun seq R ⟨hp, hq⟩ => ⟨hP seq R hp, hQ seq R hq⟩

theorem rightAppendMono_suffLongCases : RightAppendMono SuffLongCases :=
  rightAppendMono_and rightAppendMono_rank4
    (rightAppendMono_and (rightAppendMono_wlogSplit _) (rightAppendMono_wlogSplit _))

theorem rightAppendMono_suffLongRed : RightAppendMono SuffLongRed :=
  rightAppendMono_halveStep (rightAppendMono_halveStep (rightAppendMono_halveStep
    (rightAppendMono_halveStep rightAppendMono_suffLongCases)))

theorem hasGoodBlocks_rank0 : HasGoodBlocks SuffLongRank0 := fun X a =>
  ⟨a + 1, Nat.lt_succ_self a, by dsimp [SuffLongRank0]; simp⟩

theorem hasGoodBlocks_rank2 : HasGoodBlocks SuffLongRank2 := fun X a => by
  refine ⟨a + X (a + 1) + 3, by omega, ?_⟩
  have hlen : 1 < ((List.range (a + X (a + 1) + 3 - a)).map fun i => X (a + i)).length := by
    simp; omega
  refine ⟨hlen, ?_⟩
  simp [List.getElem_map, List.getElem_range]; omega

theorem hasGoodBlocks_rank4 : HasGoodBlocks SuffLongRank4 := fun X a => by
  refine ⟨a + X (a + 1) + X (a + 2) + 3, by omega, ?_⟩
  have hlen : 2 < ((List.range (a + X (a + 1) + X (a + 2) + 3 - a)).map
      fun i => X (a + i)).length := by simp; omega
  refine ⟨hlen, ?_⟩
  simp [List.getElem_map, List.getElem_range]; omega

theorem hasGoodBlocks_wlogSplit {P : List ℕ → Prop} (hP : HasGoodBlocks P) :
    HasGoodBlocks (WlogSplit P) := by
  intro X a
  let K : ℕ := X (a + 1) + X (a + 2)
  have hchain : ∀ n : ℕ, ∃ endIdx : ℕ, a + 3 ≤ endIdx ∧
      ∃ bs : Fin (n + 1) → ℕ,
        bs 0 = a + 3 ∧ bs ⟨n, Nat.lt_succ_self n⟩ = endIdx ∧
        (∀ i : Fin n,
          bs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ < bs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∧
        ∀ i : Fin n, P ((List.range (bs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ -
          bs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).map
          fun j => X (bs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + j)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨a + 3, le_rfl, fun _ => a + 3, rfl, rfl, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨e, he, bs, hbs0, hbn, hbsmono, hbsP⟩ := ih
      obtain ⟨e', he', he'P⟩ := hP X e
      refine ⟨e', by omega, fun i => if hi : i.val < n + 1 then bs ⟨i.val, hi⟩ else e',
        by simp [hbs0], by simp, fun i => ?_, fun i => ?_⟩
      · by_cases hi : i.val < n
        · have hi1 : i.val < n + 1 := Nat.lt_succ_of_lt hi
          have hi2 : i.val + 1 < n + 1 := Nat.succ_lt_succ hi
          simp only [dite_eq_left hi1, dite_eq_left hi2]
          exact hbsmono ⟨i.val, hi⟩
        · have hieq : i.val = n := by omega
          have hi1 : i.val < n + 1 := i.isLt
          have hi2 : ¬ i.val + 1 < n + 1 := by omega
          simp only [dite_eq_left hi1, dite_eq_right hi2]
          have hseq : (⟨i.val, hi1⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hieq
          rw [hseq, hbn]; exact he'
      · by_cases hi : i.val < n
        · have hi1 : i.val < n + 1 := Nat.lt_succ_of_lt hi
          have hi2 : i.val + 1 < n + 1 := Nat.succ_lt_succ hi
          simp only [dite_eq_left hi1, dite_eq_left hi2]
          exact hbsP ⟨i.val, hi⟩
        · have hieq : i.val = n := by omega
          have hi1 : i.val < n + 1 := i.isLt
          have hi2 : ¬ i.val + 1 < n + 1 := by omega
          simp only [dite_eq_left hi1, dite_eq_right hi2]
          have hseq : (⟨i.val, hi1⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hieq
          rw [hseq, hbn]; exact he'P
  obtain ⟨endIdx, hend, bs, hbs0, hbn, hbsmono, hbsP⟩ := hchain K
  have hmono_le : ∀ {i j : Fin (K + 1)}, i ≤ j → bs i ≤ bs j := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    change i ≤ j at hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero => exact le_rfl
    | succ d ihd =>
      have hd1 : i + d < K + 1 := by omega
      have hlt := hbsmono ⟨i + d, by omega⟩
      exact (ihd hd1).trans hlt.le
  let seq := (List.range (endIdx - a)).map fun i => X (a + i)
  have hlen : 2 < seq.length := by simp [seq]; omega
  have hKeq : seq[1]'(by omega) + seq[2]'hlen = K := by
    simp [seq, K, List.getElem_map, List.getElem_range]
  refine ⟨endIdx, by omega, hlen, ?_⟩
  let J : Fin (seq[1]'(by omega) + seq[2]'hlen) → List ℕ := fun m =>
    let i := m.val
    let lo := bs ⟨i, by omega⟩ - a
    let hi := bs ⟨i + 1, by omega⟩ - a
    (List.range (hi - lo)).map fun t => lo + t
  refine ⟨J, fun m => ?_, fun m t ht => ?_, fun m₁ m₂ hne t ht1 ht2 => ?_, fun m => ?_⟩
  · have hmK : m.val < K := hKeq ▸ m.isLt
    refine subseqIndices_intro ?_ fun t ht => ?_
    · refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
      simp [J] at hp hq ⊢; omega
    · simp only [J, List.mem_map, List.mem_range] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      have hle_end : bs ⟨m.val + 1, by omega⟩ ≤ endIdx :=
        (hmono_le (Fin.mk_le_mk.mpr (by omega))).trans hbn.le
      simp [seq]; omega
  · have hmK : m.val < K := hKeq ▸ m.isLt
    simp only [J, List.mem_map, List.mem_range] at ht
    obtain ⟨j, _, rfl⟩ := ht
    have hge_3 : a + 3 ≤ bs ⟨m.val, by omega⟩ := by
      rw [← hbs0]; exact hmono_le (Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  · have hm₁K : m₁.val < K := hKeq ▸ m₁.isLt
    have hm₂K : m₂.val < K := hKeq ▸ m₂.isLt
    simp only [J, List.mem_map, List.mem_range] at ht1 ht2
    obtain ⟨j₁, hj₁, rfl⟩ := ht1
    obtain ⟨j₂, hj₂, heq⟩ := ht2
    have hne' : m₁.val ≠ m₂.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have hle : bs ⟨m₁.val + 1, by omega⟩ ≤ bs ⟨m₂.val, by omega⟩ :=
        hmono_le (show (⟨m₁.val + 1, by omega⟩ : Fin (K + 1)) ≤ ⟨m₂.val, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
      have hge0 : a ≤ bs ⟨m₁.val, by omega⟩ := by
        have := hmono_le (show (0 : Fin (K + 1)) ≤ ⟨m₁.val, by omega⟩ from
          Fin.mk_le_mk.mpr (Nat.zero_le m₁.val))
        rw [hbs0] at this; omega
      have hge1 : a ≤ bs ⟨m₂.val, by omega⟩ := by
        have := hmono_le (show (0 : Fin (K + 1)) ≤ ⟨m₂.val, by omega⟩ from
          Fin.mk_le_mk.mpr (Nat.zero_le m₂.val))
        rw [hbs0] at this; omega
      omega
    · have hle : bs ⟨m₂.val + 1, by omega⟩ ≤ bs ⟨m₁.val, by omega⟩ :=
        hmono_le (show (⟨m₂.val + 1, by omega⟩ : Fin (K + 1)) ≤ ⟨m₁.val, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
      have hge0 : a ≤ bs ⟨m₁.val, by omega⟩ := by
        have := hmono_le (show (0 : Fin (K + 1)) ≤ ⟨m₁.val, by omega⟩ from
          Fin.mk_le_mk.mpr (Nat.zero_le m₁.val))
        rw [hbs0] at this; omega
      have hge1 : a ≤ bs ⟨m₂.val, by omega⟩ := by
        have := hmono_le (show (0 : Fin (K + 1)) ≤ ⟨m₂.val, by omega⟩ from
          Fin.mk_le_mk.mpr (Nat.zero_le m₂.val))
        rw [hbs0] at this; omega
      omega
  · have hmK : m.val < K := hKeq ▸ m.isLt
    have hsub_eq : subseqAt seq (J m) =
        (List.range (bs ⟨m.val + 1, by omega⟩ - bs ⟨m.val, by omega⟩)).map
          fun j => X (bs ⟨m.val, by omega⟩ + j) := by
      have hge_a : a ≤ bs ⟨m.val, by omega⟩ := by
        have := hmono_le (show (0 : Fin (K + 1)) ≤ ⟨m.val, by omega⟩ from
          Fin.mk_le_mk.mpr (Nat.zero_le m.val))
        rw [hbs0] at this; omega
      have hlt_b : bs ⟨m.val, by omega⟩ < bs ⟨m.val + 1, by omega⟩ :=
        hbsmono ⟨m.val, hmK⟩
      have hle_end : bs ⟨m.val + 1, by omega⟩ ≤ endIdx :=
        (hmono_le (Fin.mk_le_mk.mpr (by omega))).trans hbn.le
      apply List.ext_getElem
      · simp [subseqAt_length, J]; omega
      · intro j hj1 hj2
        have hsubJ : SubseqIndices seq (J m) := subseqIndices_intro
          (List.pairwise_iff_getElem.mpr fun p q hp hq hpq => by simp [J] at hp hq ⊢; omega)
          fun t ht => by
            simp only [J, List.mem_map, List.mem_range] at ht
            obtain ⟨u, hu, rfl⟩ := ht
            simp [seq]; omega
        rw [subseqAt_getElem seq (J m) hsubJ hj1]
        simp [J, seq, List.getElem_map, List.getElem_range]
        congr 1; omega
    rw [hsub_eq]; exact hbsP ⟨m.val, hmK⟩

theorem hasGoodBlocks_halveStep {P : List ℕ → Prop} (hP : HasGoodBlocks P) :
    HasGoodBlocks (HalveStep P) := by
  intro X a
  obtain ⟨b₁, hb₁, hP1⟩ := hP X a
  obtain ⟨b₂, hb₂, hP2⟩ := hP X b₁
  refine ⟨b₂, hb₁.trans hb₂, b₁ - a, ?_, ?_⟩
  · have htake : ((List.range (b₂ - a)).map fun i => X (a + i)).take (b₁ - a) =
        (List.range (b₁ - a)).map fun i => X (a + i) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp [List.getElem_take, List.getElem_map, List.getElem_range]
    rw [htake]; exact hP1
  · have hdrop : ((List.range (b₂ - a)).map fun i => X (a + i)).drop (b₁ - a) =
        (List.range (b₂ - b₁)).map fun i => X (b₁ + i) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp [List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1; omega
    rw [hdrop]; exact hP2

theorem hasGoodBlocks_and {P Q : List ℕ → Prop} (hP : HasGoodBlocks P) (hQ : HasGoodBlocks Q)
    (hPm : RightAppendMono P) (hQm : RightAppendMono Q) :
    HasGoodBlocks (fun s => P s ∧ Q s) := by
  intro X a
  obtain ⟨b₁, hb₁, hP1⟩ := hP X a
  obtain ⟨b₂, hb₂, hQ2⟩ := hQ X a
  refine ⟨max b₁ b₂, lt_of_lt_of_le hb₁ (le_max_left _ _), ?_, ?_⟩
  · have heq : (List.range (max b₁ b₂ - a)).map (fun i => X (a + i)) =
        (List.range (b₁ - a)).map (fun i => X (a + i)) ++
          (List.range (max b₁ b₂ - b₁)).map (fun i => X (b₁ + i)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        by_cases hi : i < b₁ - a
        · rw [List.getElem_append_left (by simp; omega)]
          simp [List.getElem_map, List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_map, List.getElem_range]
          congr 1; omega
    rw [heq]; exact hPm _ _ hP1
  · have heq : (List.range (max b₁ b₂ - a)).map (fun i => X (a + i)) =
        (List.range (b₂ - a)).map (fun i => X (a + i)) ++
          (List.range (max b₁ b₂ - b₂)).map (fun i => X (b₂ + i)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        by_cases hi : i < b₂ - a
        · rw [List.getElem_append_left (by simp; omega)]
          simp [List.getElem_map, List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_map, List.getElem_range]
          congr 1; omega
    rw [heq]; exact hQm _ _ hQ2

theorem exists_prefix_suffLongRed (X : ℕ → ℕ) :
    ∃ r, 1 < r ∧ SuffLongRed ((List.range r).map X).tail := by
  have hGB_cases : HasGoodBlocks SuffLongCases :=
    hasGoodBlocks_and hasGoodBlocks_rank4
      (hasGoodBlocks_and (hasGoodBlocks_wlogSplit (hasGoodBlocks_wlogSplit hasGoodBlocks_rank2))
        (hasGoodBlocks_wlogSplit (hasGoodBlocks_wlogSplit hasGoodBlocks_rank0))
        (rightAppendMono_wlogSplit _) (rightAppendMono_wlogSplit _))
      rightAppendMono_rank4
      (rightAppendMono_and (rightAppendMono_wlogSplit _) (rightAppendMono_wlogSplit _))
  have hGB_red : HasGoodBlocks SuffLongRed :=
    hasGoodBlocks_halveStep (hasGoodBlocks_halveStep (hasGoodBlocks_halveStep
      (hasGoodBlocks_halveStep hGB_cases)))
  obtain ⟨r, hr, hred⟩ := hGB_red X 1
  refine ⟨r, hr, ?_⟩
  have htail : ((List.range r).map X).tail = (List.range (r - 1)).map fun i => X (1 + i) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getElem_tail, List.getElem_map, List.getElem_range, Nat.add_comm]
  rw [htail]; exact hred

theorem suffLongRank4_tail_rank3 {seq : List ℕ} (h : SuffLongRank4 seq) :
    SuffLongRank3 (seq.drop 1) := by
  obtain ⟨hlen, hle⟩ := h
  refine ⟨by simp; omega, ?_⟩
  have h0 : (seq.drop 1)[0]'(by simp; omega) = seq[1]'(by omega) := List.getElem_drop
  have h1 : (seq.drop 1)[1]'(by simp; omega) = seq[2]'hlen := List.getElem_drop
  rw [h0, h1]; simp; omega

theorem suffLongRank2_tail_rank1 {seq : List ℕ} (h : SuffLongRank2 seq) :
    SuffLongRank1 (seq.drop 1) := by
  obtain ⟨hlen, hle⟩ := h
  refine ⟨by simp; omega, ?_⟩
  have h0 : (seq.drop 1)[0]'(by simp; omega) = seq[1]'hlen := List.getElem_drop
  rw [h0]; simp; omega

/-! ### Disjoint-union lemmas & terminal contradictions -/

/-- Helper: search argument extracting a single vector `a` with `a t = 1` at `t = m₀`, support
contained in `{m₀} ∪ sectionInterval seq s`, and `f a = col`, whenever `seq` is not sectionally
homogeneous for `f` at section `s`. -/
private theorem exists_search_vec_at {seq : List ℕ} {s : ℕ} (hs : s < seq.length)
    {f : CubeColoring 2 2 (sectionTotal seq)}
    (hf : ¬ IsSectionallyHomogeneous seq f)
    {m₀ : Fin (sectionTotal seq)} (hm₀ : m₀.val ∉ sectionInterval seq s) (col : Fin 2) :
    ∃ a : Fin (sectionTotal seq) → Fin 2,
      a m₀ = 1 ∧
      (∀ t : Fin (sectionTotal seq), a t = 1 → t = m₀ ∨ t.val ∈ sectionInterval seq s) ∧
      f a = col := by
  classical
  let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
    if ht : t.val ∈ sectionInterval seq s then
      Sum.inr (t.val - sectionOffset seq s)
    else if t = m₀ then Sum.inl 1 else Sum.inl 0
  have hvlen : v.length = sectionTotal seq := List.length_ofFn
  have hv_occ : ∀ r, varOccursFin v r ↔ r < seq[s] := fun r => by
    simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht with hmem
      have h1 := (mem_sectionInterval.mp hmem).1
      have h2 := (mem_sectionInterval.mp hmem).2
      rw [sectionOffset_succ_of_lt seq hs] at h2
      have hreq := Sum.inr.inj ht
      omega
    · intro hr
      have hrtot : sectionOffset seq s + r < sectionTotal seq := by
        have := sectionOffset_le_sectionTotal seq (s + 1)
        rw [sectionOffset_succ_of_lt seq hs] at this
        omega
      have hmem : sectionOffset seq s + r ∈ sectionInterval seq s :=
        mem_sectionInterval.mpr ⟨Nat.le_add_right _ _, by
          rw [sectionOffset_succ_of_lt seq hs]; omega⟩
      refine ⟨⟨sectionOffset seq s + r, hrtot⟩, ?_⟩
      simp only [dite_eq_left hmem, Sum.inr.injEq]
      omega
  have hv_range : occurringVarsFin v = Finset.range seq[s] := by
    ext r; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
  have hv_first : ∀ r (hr : r < seq[s]), firstOccFin v r = sectionOffset seq s + r := fun r hr => by
    have hm_occ : varOccursFin v r := (hv_occ r).mpr hr
    have hrtot : sectionOffset seq s + r < sectionTotal seq := by
      have := sectionOffset_le_sectionTotal seq (s + 1)
      rw [sectionOffset_succ_of_lt seq hs] at this; omega
    have hmem : sectionOffset seq s + r ∈ sectionInterval seq s :=
      mem_sectionInterval.mpr ⟨Nat.le_add_right _ _, by
        rw [sectionOffset_succ_of_lt seq hs]; omega⟩
    have hv_at : v[sectionOffset seq s + r]'(by rw [hvlen]; exact hrtot) = Sum.inr r := by
      simp only [v, List.getElem_ofFn, dite_eq_left hmem, Sum.inr.injEq]; omega
    refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro
      (by rw [hvlen]; exact hrtot) hv_at)) ?_
    have hf' := firstOccFin_mem_varPosFin hm_occ
    have hfget := varPosFin_getElem hf'
    simp only [v, List.getElem_ofFn] at hfget
    split_ifs at hfget with hmem'
    have hge := (mem_sectionInterval.mp hmem').1
    have hreq := Sum.inr.inj hfget
    change sectionOffset seq s ≤ firstOccFin v r at hge
    change firstOccFin v r - sectionOffset seq s = r at hreq
    change sectionOffset seq s + r ≤ firstOccFin v r
    omega
  have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun r₁ r₂ h₁ h₂ hlt => by
    rw [hv_first r₁ ((hv_occ r₁).mp h₁), hv_first r₂ ((hv_occ r₂).mp h₂)]; omega
  have hv_firstSet : firstOccSetFin v = sectionInterval seq s := by
    ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
      sectionOffset_succ_of_lt seq hs]
    constructor
    · rintro ⟨r, hr, rfl⟩; rw [hv_first r hr]; exact ⟨Nat.le_add_right _ _, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨t - sectionOffset seq s, by omega, by rw [hv_first _ (by omega)]; omega⟩
  have hN : IsNVarWord 2 seq[s] v :=
    isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
  have hex : ∃ u : Fin seq[s] → Fin 2, f (evalFinToCube (by omega) v u) = col := by
    by_contra! hne
    apply hf
    refine isSectionallyHomogeneous_canon_intro (by omega) seq hs
      hvlen hv_range hv_ord hv_firstSet fun u₁ u₂ => ?_
    have h1 : f (evalFinToCube (by omega) v u₁) = 1 - col := by
      have hv1 := (f (evalFinToCube (by omega) v u₁)).isLt
      have hc := col.isLt
      have hne1 := hne u₁
      have hval : (f (evalFinToCube (by omega) v u₁)).val ≠ col.val :=
        fun h => hne1 (Fin.ext h)
      ext; simp [Fin.sub_def]; omega
    have h2 : f (evalFinToCube (by omega) v u₂) = 1 - col := by
      have hv2 := (f (evalFinToCube (by omega) v u₂)).isLt
      have hc := col.isLt
      have hne2 := hne u₂
      have hval : (f (evalFinToCube (by omega) v u₂)).val ≠ col.val :=
        fun h => hne2 (Fin.ext h)
      ext; simp [Fin.sub_def]; omega
    exact h1.trans h2.symm
  obtain ⟨u, hu⟩ := hex
  refine ⟨evalFinToCube (by omega) v u, ?_, ?_, hu⟩
  · have hvt : v[m₀.val]'(by rw [hvlen]; exact m₀.isLt) = Sum.inl 1 := by
      simp only [v, List.getElem_ofFn, dite_eq_right hm₀, ite_true]
    exact evalFinToCube_of_inl (by omega) hvlen hN u m₀ hvt
  · intro t ht
    by_cases hmem : t.val ∈ sectionInterval seq s
    · exact Or.inr hmem
    · by_cases htm : t = m₀
      · exact Or.inl htm
      · have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inl 0 := by
          simp only [v, List.getElem_ofFn, dite_eq_right hmem, ite_eq_right htm]
        rw [evalFinToCube_of_inl (by omega) hvlen hN u t hvt] at ht
        cases ht

/-- If `seq` has length at least `seq[0] + seq[1] + 2` (`SuffLongRank3 seq`) and is not
sectionally homogeneous for `f`, then there exist disjoint `a₀, a₁ : Fin (sectionTotal seq) → Fin 2`
such that `f a₀ = 0`, `f a₁ = 0`, and `f (bitUnion a₀ a₁) = 1`. -/
theorem exists_disjoint_zero_one_union {seq : List ℕ} (hlong : SuffLongRank3 seq)
    {f : CubeColoring 2 2 (sectionTotal seq)}
    (hf : ¬ IsSectionallyHomogeneous seq f) :
    ∃ a₀ a₁ : Fin (sectionTotal seq) → Fin 2,
      BitDisjoint a₀ a₁ ∧ f a₀ = 0 ∧ f a₁ = 0 ∧ f (bitUnion a₀ a₁) = 1 := by
  classical
  by_contra! hcontra
  have hclosed : ∀ a₀ a₁ : Fin (sectionTotal seq) → Fin 2,
      BitDisjoint a₀ a₁ → f a₀ = 0 → f a₁ = 0 → f (bitUnion a₀ a₁) = 0 := by
    intro a₀ a₁ hd h0 h1
    have hne := hcontra a₀ a₁ hd h0 h1
    have hlt := (f (bitUnion a₀ a₁)).isLt
    have hval : (f (bitUnion a₀ a₁)).val ≠ 1 := fun h => hne (Fin.ext h)
    ext; omega
  obtain ⟨hs1, hlen⟩ := hlong
  have hs0 : 0 < seq.length := by omega
  have hn0 : 0 < seq[0] := pos_of_not_isSectionallyHomogeneous hf hs0
  have hn1 : 0 < seq[1] := pos_of_not_isSectionallyHomogeneous hf hs1
  have hmem_choice : ∀ m : Fin (seq[0] + seq[1]),
      ∃ a : Fin (sectionTotal seq) → Fin 2,
        a ⟨m.val, by
          have := sectionOffset_le_sectionTotal seq 2
          rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
            sectionOffset_zero, Nat.zero_add] at this
          omega⟩ = 1 ∧
        (∀ t : Fin (sectionTotal seq),
          a t = 1 → t.val = m.val ∨ t.val ∈ sectionInterval seq (m.val + 2)) ∧
        f a = 0 := by
    intro m
    have hms : m.val + 2 < seq.length := by omega
    have hmtot : m.val < sectionTotal seq := by
      have := sectionOffset_le_sectionTotal seq 2
      rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
        sectionOffset_zero, Nat.zero_add] at this
      omega
    have hm_not : (⟨m.val, hmtot⟩ : Fin (sectionTotal seq)).val ∉
        sectionInterval seq (m.val + 2) := by
      intro hmem
      have h1 := (mem_sectionInterval.mp hmem).1
      change sectionOffset seq (m.val + 2) ≤ m.val at h1
      have hle := sectionOffset_le_of_le seq (by omega : 2 ≤ m.val + 2)
      rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
        sectionOffset_zero, Nat.zero_add] at hle
      have hm_lt := m.isLt
      omega
    obtain ⟨a, ha1, hasupp, hfa⟩ := exists_search_vec_at hms hf hm_not 0
    refine ⟨a, ha1, fun t ht => ?_, hfa⟩
    rcases hasupp t ht with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr hmem
  let a : Fin (seq[0] + seq[1]) → (Fin (sectionTotal seq) → Fin 2) :=
    fun m => Classical.choose (hmem_choice m)
  have ha_spec : ∀ m : Fin (seq[0] + seq[1]),
      a m ⟨m.val, by
        have := sectionOffset_le_sectionTotal seq 2
        rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
          sectionOffset_zero, Nat.zero_add] at this
        omega⟩ = 1 ∧
      (∀ t : Fin (sectionTotal seq),
        a m t = 1 → t.val = m.val ∨ t.val ∈ sectionInterval seq (m.val + 2)) ∧
      f (a m) = 0 := fun m => Classical.choose_spec (hmem_choice m)
  have hmin : ∀ m : Fin (seq[0] + seq[1]), ∀ t : Fin (sectionTotal seq),
      t.val < seq[0] + seq[1] → (a m t = 1 ↔ t.val = m.val) := by
    intro m t ht
    constructor
    · intro hat
      rcases (ha_spec m).2.1 t hat with htm | hmem
      · exact htm
      · have h1 := (mem_sectionInterval.mp hmem).1
        have hle := sectionOffset_le_of_le seq (by omega : 2 ≤ m.val + 2)
        rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
          sectionOffset_zero, Nat.zero_add] at hle
        omega
    · intro htm
      have htfin : t = ⟨m.val, by
          have := sectionOffset_le_sectionTotal seq 2
          rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
            sectionOffset_zero, Nat.zero_add] at this
          omega⟩ := Fin.ext htm
      rw [htfin]; exact (ha_spec m).1
  have hdisj : ∀ m₁ m₂ : Fin (seq[0] + seq[1]), m₁ ≠ m₂ → BitDisjoint (a m₁) (a m₂) := by
    intro m₁ m₂ hne
    rw [bitDisjoint_def]
    intro t ⟨h1, h2⟩
    rcases (ha_spec m₁).2.1 t h1 with ht1 | hmem1 <;>
      rcases (ha_spec m₂).2.1 t h2 with ht2 | hmem2
    · exact hne (Fin.ext (ht1.symm.trans ht2))
    · have h1' := (mem_sectionInterval.mp hmem2).1
      have hle := sectionOffset_le_of_le seq (by omega : 2 ≤ m₂.val + 2)
      rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
        sectionOffset_zero, Nat.zero_add] at hle
      have := m₁.isLt; omega
    · have h1' := (mem_sectionInterval.mp hmem1).1
      have hle := sectionOffset_le_of_le seq (by omega : 2 ≤ m₁.val + 2)
      rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq hs0,
        sectionOffset_zero, Nat.zero_add] at hle
      have := m₂.isLt; omega
    · have hne2 : m₁.val + 2 ≠ m₂.val + 2 := fun h => hne (Fin.ext (by omega))
      exact (Finset.disjoint_left.mp (sectionInterval_disjoint hne2) hmem1 hmem2).elim
  have hmono : ∀ I : Finset (Fin (seq[0] + seq[1])), I.Nonempty →
      f (bitUnionFinset I a) = 0 := by
    intro I hI
    induction I using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hI).elim
    | @insert m S hmS ih =>
      by_cases hS : S.Nonempty
      · have hd : BitDisjoint (a m) (bitUnionFinset S a) := by
          rw [bitDisjoint_def]
          intro t ⟨hm1, hS1⟩
          have hmem : ∃ m' ∈ S, a m' t = 1 := by
            by_contra hno
            have h0 : bitUnionFinset S a t = 0 := by
              clear hm1 hS1 hmS ih hI hS
              induction S using Finset.induction_on with
              | empty => simp [bitUnionFinset_empty]
              | @insert m'' S'' _ ih'' =>
                rw [bitUnionFinset_insert, bitUnion_apply]
                have hm''0 : a m'' t = 0 := by
                  have := (a m'' t).isLt
                  have hne : a m'' t ≠ 1 := fun h => hno ⟨m'', Finset.mem_insert_self _ _, h⟩
                  ext; omega
                have ih0 := ih'' fun ⟨x, hx, hx1⟩ =>
                  hno ⟨x, Finset.mem_insert_of_mem hx, hx1⟩
                simp [hm''0, ih0]
            rw [h0] at hS1; cases hS1
          obtain ⟨m', hm'S, hm'1⟩ := hmem
          have hne : m ≠ m' := fun h => hmS (h ▸ hm'S)
          exact (bitDisjoint_def _ _).mp (hdisj m m' hne) t ⟨hm1, hm'1⟩
        rw [bitUnionFinset_insert]
        exact hclosed (a m) (bitUnionFinset S a) hd (ha_spec m).2.2 (ih hS)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, bitUnionFinset_insert,
          bitUnionFinset_empty]
        have heq : bitUnion (a m) (fun _ => 0) = a m := by
          funext t; rw [bitUnion_apply]; ext; have := (a m t).isLt; simp
        rw [heq]; exact (ha_spec m).2.2
  exact hf (isSectionallyHomogeneous_of_disjoint_union_family hs1 hn0 hn1 a hmin hdisj 0 hmono)

/-- If `seq` has length at least `seq[0] + 2` (`SuffLongRank1 seq`) and is not sectionally
homogeneous for `f`, then there exist disjoint `a₀, a₁` such that `f a₀ ≠ f a₁` and
`f (bitUnion a₀ a₁) = 1`. -/
theorem exists_disjoint_diff_one_union {seq : List ℕ} (hlong : SuffLongRank1 seq)
    {f : CubeColoring 2 2 (sectionTotal seq)}
    (hf : ¬ IsSectionallyHomogeneous seq f) :
    ∃ a₀ a₁ : Fin (sectionTotal seq) → Fin 2,
      BitDisjoint a₀ a₁ ∧ f a₀ ≠ f a₁ ∧ f (bitUnion a₀ a₁) = 1 := by
  classical
  by_contra! hcontra
  have hclosed : ∀ a₀ a₁ : Fin (sectionTotal seq) → Fin 2,
      BitDisjoint a₀ a₁ → f (bitUnion a₀ a₁) = 1 → f a₀ = f a₁ := by
    intro a₀ a₁ hd h1
    by_contra hne
    exact hcontra a₀ a₁ hd hne h1
  obtain ⟨hs0, hlen⟩ := hlong
  have hn0 : 0 < seq[0] := pos_of_not_isSectionallyHomogeneous hf hs0
  have ha_ex : ∃ a : Fin (sectionTotal seq) → Fin 2,
      (∀ t : Fin (sectionTotal seq), t.val < sectionOffset seq (seq[0] + 1) → a t = 1) ∧
      f a = 1 := by
    have hs_last : seq[0] + 1 < seq.length := by omega
    let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
      if ht : t.val ∈ sectionInterval seq (seq[0] + 1) then
        Sum.inr (t.val - sectionOffset seq (seq[0] + 1))
      else if t.val < sectionOffset seq (seq[0] + 1) then Sum.inl 1 else Sum.inl 0
    have hvlen : v.length = sectionTotal seq := List.length_ofFn
    have hv_occ : ∀ r, varOccursFin v r ↔ r < seq[seq[0] + 1] := fun r => by
      simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
      constructor
      · rintro ⟨t, ht⟩
        split_ifs at ht with hmem
        have h1 := (mem_sectionInterval.mp hmem).1
        have h2 := (mem_sectionInterval.mp hmem).2
        rw [sectionOffset_succ_of_lt seq hs_last] at h2
        have hreq := Sum.inr.inj ht
        omega
      · intro hr
        have hrtot : sectionOffset seq (seq[0] + 1) + r < sectionTotal seq := by
          have := sectionOffset_le_sectionTotal seq (seq[0] + 2)
          rw [sectionOffset_succ_of_lt seq hs_last] at this
          omega
        have hmem : sectionOffset seq (seq[0] + 1) + r ∈ sectionInterval seq (seq[0] + 1) :=
          mem_sectionInterval.mpr ⟨Nat.le_add_right _ _, by
            rw [sectionOffset_succ_of_lt seq hs_last]; omega⟩
        refine ⟨⟨sectionOffset seq (seq[0] + 1) + r, hrtot⟩, ?_⟩
        simp only [dite_eq_left hmem, Sum.inr.injEq]
        omega
    have hv_range : occurringVarsFin v = Finset.range seq[seq[0] + 1] := by
      ext r; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
    have hv_first : ∀ r (hr : r < seq[seq[0] + 1]),
        firstOccFin v r = sectionOffset seq (seq[0] + 1) + r := fun r hr => by
      have hm_occ : varOccursFin v r := (hv_occ r).mpr hr
      have hrtot : sectionOffset seq (seq[0] + 1) + r < sectionTotal seq := by
        have := sectionOffset_le_sectionTotal seq (seq[0] + 2)
        rw [sectionOffset_succ_of_lt seq hs_last] at this; omega
      have hmem : sectionOffset seq (seq[0] + 1) + r ∈ sectionInterval seq (seq[0] + 1) :=
        mem_sectionInterval.mpr ⟨Nat.le_add_right _ _, by
          rw [sectionOffset_succ_of_lt seq hs_last]; omega⟩
      have hv_at : v[sectionOffset seq (seq[0] + 1) + r]'(by rw [hvlen]; exact hrtot) =
          Sum.inr r := by
        simp only [v, List.getElem_ofFn, dite_eq_left hmem, Sum.inr.injEq]; omega
      refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro
        (by rw [hvlen]; exact hrtot) hv_at)) ?_
      have hf' := firstOccFin_mem_varPosFin hm_occ
      have hfget := varPosFin_getElem hf'
      simp only [v, List.getElem_ofFn] at hfget
      split_ifs at hfget with hmem'
      have hge := (mem_sectionInterval.mp hmem').1
      have hreq := Sum.inr.inj hfget
      change sectionOffset seq (seq[0] + 1) ≤ firstOccFin v r at hge
      change firstOccFin v r - sectionOffset seq (seq[0] + 1) = r at hreq
      change sectionOffset seq (seq[0] + 1) + r ≤ firstOccFin v r
      omega
    have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun r₁ r₂ h₁ h₂ hlt => by
      rw [hv_first r₁ ((hv_occ r₁).mp h₁), hv_first r₂ ((hv_occ r₂).mp h₂)]; omega
    have hv_firstSet : firstOccSetFin v = sectionInterval seq (seq[0] + 1) := by
      ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
        sectionOffset_succ_of_lt seq hs_last]
      constructor
      · rintro ⟨r, hr, rfl⟩; rw [hv_first r hr]; exact ⟨Nat.le_add_right _ _, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨t - sectionOffset seq (seq[0] + 1), by omega, by rw [hv_first _ (by omega)]; omega⟩
    have hN : IsNVarWord 2 seq[seq[0] + 1] v :=
      isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
    have hex1 : ∃ u : Fin seq[seq[0] + 1] → Fin 2, f (evalFinToCube (by omega) v u) = 1 := by
      by_contra! hne
      apply hf
      refine isSectionallyHomogeneous_canon_intro (by omega) seq hs_last
        hvlen hv_range hv_ord hv_firstSet fun u₁ u₂ => ?_
      have h1 : f (evalFinToCube (by omega) v u₁) = 0 := by
        have := (f (evalFinToCube (by omega) v u₁)).isLt
        have hne1 := hne u₁
        have hval : (f (evalFinToCube (by omega) v u₁)).val ≠ 1 := fun h => hne1 (Fin.ext h)
        ext; omega
      have h2 : f (evalFinToCube (by omega) v u₂) = 0 := by
        have := (f (evalFinToCube (by omega) v u₂)).isLt
        have hne2 := hne u₂
        have hval : (f (evalFinToCube (by omega) v u₂)).val ≠ 1 := fun h => hne2 (Fin.ext h)
        ext; omega
      exact h1.trans h2.symm
    obtain ⟨u, hu⟩ := hex1
    refine ⟨evalFinToCube (by omega) v u, fun t ht => ?_, hu⟩
    have hnot : t.val ∉ sectionInterval seq (seq[0] + 1) := by
      intro hmem
      have h1 := (mem_sectionInterval.mp hmem).1
      omega
    have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inl 1 := by
      simp only [v, List.getElem_ofFn, dite_eq_right hnot, ite_eq_left ht]
    exact evalFinToCube_of_inl (by omega) hvlen hN u t hvt
  obtain ⟨a, ha_all, hfa⟩ := ha_ex
  have hb_choice : ∀ m : Fin seq[0],
      ∃ b : Fin (sectionTotal seq) → Fin 2,
        b ⟨m.val, by
          have := sectionOffset_le_sectionTotal seq 1
          rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at this
          omega⟩ = 1 ∧
        (∀ t : Fin (sectionTotal seq),
          b t = 1 → t.val = m.val ∨ t.val ∈ sectionInterval seq (m.val + 1)) ∧
        f b = 1 := by
    intro m
    have hms : m.val + 1 < seq.length := by omega
    have hmtot : m.val < sectionTotal seq := by
      have := sectionOffset_le_sectionTotal seq 1
      rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at this
      omega
    have hm_not : (⟨m.val, hmtot⟩ : Fin (sectionTotal seq)).val ∉
        sectionInterval seq (m.val + 1) := by
      intro hmem
      have h1 := (mem_sectionInterval.mp hmem).1
      change sectionOffset seq (m.val + 1) ≤ m.val at h1
      have hle := sectionOffset_le_of_le seq (by omega : 1 ≤ m.val + 1)
      rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at hle
      have hm_lt := m.isLt
      omega
    obtain ⟨b, hb1, hbsupp, hfb⟩ := exists_search_vec_at hms hf hm_not 1
    refine ⟨b, hb1, fun t ht => ?_, hfb⟩
    rcases hbsupp t ht with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr hmem
  let b : Fin seq[0] → (Fin (sectionTotal seq) → Fin 2) :=
    fun m => Classical.choose (hb_choice m)
  have hb_spec : ∀ m : Fin seq[0],
      b m ⟨m.val, by
        have := sectionOffset_le_sectionTotal seq 1
        rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at this
        omega⟩ = 1 ∧
      (∀ t : Fin (sectionTotal seq),
        b m t = 1 → t.val = m.val ∨ t.val ∈ sectionInterval seq (m.val + 1)) ∧
      f (b m) = 1 := fun m => Classical.choose_spec (hb_choice m)
  have hb_sub : ∀ m t, b m t = 1 → a t = 1 := by
    intro m t hbt
    apply ha_all
    rcases (hb_spec m).2.1 t hbt with htm | hmem
    · have hle := sectionOffset_le_of_le seq (by omega : 1 ≤ seq[0] + 1)
      rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at hle
      have := m.isLt; omega
    · have h2 := (mem_sectionInterval.mp hmem).2
      have hle := sectionOffset_le_of_le seq (by omega : m.val + 1 + 1 ≤ seq[0] + 1)
      omega
  have hb_min : ∀ m : Fin seq[0], ∀ t : Fin (sectionTotal seq),
      t.val < seq[0] → (b m t = 1 ↔ t.val = m.val) := by
    intro m t ht
    constructor
    · intro hbt
      rcases (hb_spec m).2.1 t hbt with htm | hmem
      · exact htm
      · have h1 := (mem_sectionInterval.mp hmem).1
        have hle := sectionOffset_le_of_le seq (by omega : 1 ≤ m.val + 1)
        rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at hle
        omega
    · intro htm
      have htfin : t = ⟨m.val, by
          have := sectionOffset_le_sectionTotal seq 1
          rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at this
          omega⟩ := Fin.ext htm
      rw [htfin]; exact (hb_spec m).1
  have hb_disj : ∀ m₁ m₂ : Fin seq[0], m₁ ≠ m₂ → BitDisjoint (b m₁) (b m₂) := by
    intro m₁ m₂ hne
    rw [bitDisjoint_def]
    intro t ⟨h1, h2⟩
    rcases (hb_spec m₁).2.1 t h1 with ht1 | hmem1 <;>
      rcases (hb_spec m₂).2.1 t h2 with ht2 | hmem2
    · exact hne (Fin.ext (ht1.symm.trans ht2))
    · have h1' := (mem_sectionInterval.mp hmem2).1
      have hle := sectionOffset_le_of_le seq (by omega : 1 ≤ m₂.val + 1)
      rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at hle
      have := m₁.isLt; omega
    · have h1' := (mem_sectionInterval.mp hmem1).1
      have hle := sectionOffset_le_of_le seq (by omega : 1 ≤ m₁.val + 1)
      rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at hle
      have := m₂.isLt; omega
    · have hne2 : m₁.val + 1 ≠ m₂.val + 1 := fun h => hne (Fin.ext (by omega))
      exact (Finset.disjoint_left.mp (sectionInterval_disjoint hne2) hmem1 hmem2).elim
  have hmono : ∀ I : Finset (Fin seq[0]), f (bitDiff a (bitUnionFinset I b)) = 1 := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      have heq : bitDiff a (bitUnionFinset ∅ b) = a := by
        funext t; rw [bitUnionFinset_empty, bitDiff_apply]
        by_cases hat : a t = 1
        · rw [ite_eq_left ⟨hat, rfl⟩, hat]
        · have ha0 : a t = 0 := by have := (a t).isLt; ext; omega
          rw [ite_eq_right (fun ⟨h1, _⟩ => hat h1), ha0]
      rw [heq]; exact hfa
    | @insert m S hmS ih =>
      let aHat := bitDiff a (bitUnionFinset S b)
      let aHat0 := b m
      let aHat1 := bitDiff aHat aHat0
      have hd : BitDisjoint aHat0 aHat1 := bitDisjoint_of_sub aHat aHat0
      have hsub_m : ∀ t, aHat0 t = 1 → aHat t = 1 := by
        intro t hmt
        have hat : a t = 1 := hb_sub m t hmt
        have hno : ∀ m' ∈ S, b m' t ≠ 1 := by
          intro m' hm'S hm't
          have hne : m ≠ m' := fun h => hmS (h ▸ hm'S)
          exact (bitDisjoint_def _ _).mp (hb_disj m m' hne) t ⟨hmt, hm't⟩
        have huni : bitUnionFinset S b t = 0 := by
          clear hmt hat hmS ih aHat aHat1 hd
          induction S using Finset.induction_on with
          | empty => simp [bitUnionFinset_empty]
          | @insert m'' S'' _ ih'' =>
            rw [bitUnionFinset_insert, bitUnion_apply]
            have hm''0 : b m'' t = 0 := by
              have := (b m'' t).isLt
              have hne := hno m'' (Finset.mem_insert_self _ _)
              ext; omega
            have ih0 := ih'' fun x hx => hno x (Finset.mem_insert_of_mem hx)
            simp [hm''0, ih0]
        change bitDiff a (bitUnionFinset S b) t = 1
        rw [bitDiff_apply, huni]; exact ite_eq_left ⟨hat, rfl⟩
      have hunion_eq : bitUnion aHat0 aHat1 = aHat := bitUnion_diff_of_sub hsub_m
      have hdiff_eq : aHat1 = bitDiff a (bitUnionFinset (insert m S) b) := by
        funext t
        change bitDiff (bitDiff a (bitUnionFinset S b)) (b m) t =
          bitDiff a (bitUnionFinset (insert m S) b) t
        rw [bitDiff_apply, bitDiff_apply, bitDiff_apply, bitUnionFinset_insert, bitUnion_apply]
        by_cases hat : a t = 1 <;> by_cases hmt : b m t = 1 <;>
          by_cases hSt : bitUnionFinset S b t = 1
        · simp [hat, hmt, hSt]
        · have hS0 : bitUnionFinset S b t = 0 := by
            have := (bitUnionFinset S b t).isLt; ext; omega
          simp [hat, hmt, hS0]
        · have hm0 : b m t = 0 := by have := (b m t).isLt; ext; omega
          simp [hat, hm0, hSt]
        · have hm0 : b m t = 0 := by have := (b m t).isLt; ext; omega
          have hS0 : bitUnionFinset S b t = 0 := by
            have := (bitUnionFinset S b t).isLt; ext; omega
          simp [hat, hm0, hS0]
        · have ha0 : a t = 0 := by have := (a t).isLt; ext; omega
          simp [ha0]
        · have ha0 : a t = 0 := by have := (a t).isLt; ext; omega
          simp [ha0]
        · have ha0 : a t = 0 := by have := (a t).isLt; ext; omega
          simp [ha0]
        · have ha0 : a t = 0 := by have := (a t).isLt; ext; omega
          simp [ha0]
      have h1_union : f (bitUnion aHat0 aHat1) = 1 := by rw [hunion_eq]; exact ih
      have hcol_eq : f aHat0 = f aHat1 := hclosed aHat0 aHat1 hd h1_union
      rw [← hdiff_eq, ← hcol_eq]
      exact (hb_spec m).2.2
  exact hf (isSectionallyHomogeneous_of_diff_family hs0 a b hb_sub hb_min hb_disj 1 hmono)

/-- Case 1 (`¬ f bp01 = f bp11 = 0 ∧ ¬ f bp10 = f bp11 = 0`) yields a contradiction whenever
`SuffLongRank4 seq` and `IsFourColoringObstruction seq f`. -/
theorem fourColoring_case1_contradiction {seq : List ℕ} (hlong : SuffLongRank4 seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f)
    (hcase : ∀ a, ¬ (f bp01 a = 0 ∧ f bp11 a = 0) ∧ ¬ (f bp10 a = 0 ∧ f bp11 a = 0)) :
    False := by
  have hs0 : 0 < seq.length := by obtain ⟨h, _⟩ := hlong; omega
  obtain ⟨base, _, hf', h00, hlift⟩ :=
    exists_tail_obstruction_with_zero_color hs0 hf bp00 1
  let J := (List.range seq.length).drop 1
  let hJ := subseqIndices_range_drop seq 1
  let sub := subseqAt seq J
  let f' : BitPair → CubeColoring 2 2 (sectionTotal sub) :=
    fun b a => f b (embedSubseqVec seq J hJ base a)
  have hsub_eq : sub = seq.drop 1 := subseqAt_range_drop seq 1
  have hrank3 : SuffLongRank3 sub := by
    rw [hsub_eq]; exact suffLongRank4_tail_rank3 hlong
  have hcase' : ∀ a, ¬ (f' bp01 a = 0 ∧ f' bp11 a = 0) ∧ ¬ (f' bp10 a = 0 ∧ f' bp11 a = 0) := by
    intro a; obtain ⟨A, hA⟩ := hlift a
    dsimp only [f'] at hA ⊢
    rw [hA bp01, hA bp11, hA bp10]
    exact hcase A
  have hf'hom : ¬ IsSectionallyHomogeneous sub (f' bp11) :=
    ((isFourColoringObstruction_def _ _).mp hf').1 bp11
  obtain ⟨a₀, a₁, hdisj, ha0, ha1, ha01⟩ := exists_disjoint_zero_one_union hrank3 hf'hom
  obtain ⟨v, hv, hv00, hv01, hv10, hv11⟩ := exists_zeroTwoWord_of_disjoint_union a₀ a₁ hdisj
  have h01_val : f' bp01 a₀ = 1 := by
    by_contra hne
    have h0 : f' bp01 a₀ = 0 := by have := (f' bp01 a₀).isLt; ext; omega
    exact (hcase' a₀).1 ⟨h0, ha0⟩
  have h10_val : f' bp10 a₁ = 1 := by
    by_contra hne
    have h0 : f' bp10 a₁ = 0 := by have := (f' bp10 a₁).isLt; ext; omega
    exact (hcase' a₁).2 ⟨h0, ha1⟩
  apply ((isFourColoringObstruction_def _ _).mp hf').2
  exact hasHomoTwoVarWord_of_eq_val hv 1
    (by rw [hv00]; exact h00)
    (by rw [hv01]; exact h01_val)
    (by rw [hv10]; exact h10_val)
    (by rw [hv11]; exact ha01)

/-- Case 2 strengthened by diagonal separation (`f bp01 ≠ f bp10`) yields a contradiction whenever
`SuffLongRank2 seq` and `IsFourColoringObstruction seq f`. -/
theorem fourColoring_case2_contradiction {seq : List ℕ} (hlong : SuffLongRank2 seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f)
    (hcase : ∀ a, f bp00 a ≠ f bp01 a ∧ f bp01 a ≠ f bp11 a ∧ f bp01 a ≠ f bp10 a) :
    False := by
  have hs0 : 0 < seq.length := by obtain ⟨h, _⟩ := hlong; omega
  obtain ⟨base, _, hf', h00, hlift⟩ :=
    exists_tail_obstruction_with_zero_color hs0 hf bp00 0
  let J := (List.range seq.length).drop 1
  let hJ := subseqIndices_range_drop seq 1
  let sub := subseqAt seq J
  let f' : BitPair → CubeColoring 2 2 (sectionTotal sub) :=
    fun b a => f b (embedSubseqVec seq J hJ base a)
  have hsub_eq : sub = seq.drop 1 := subseqAt_range_drop seq 1
  have hrank1 : SuffLongRank1 sub := by
    rw [hsub_eq]; exact suffLongRank2_tail_rank1 hlong
  have hcase' : ∀ a, f' bp00 a ≠ f' bp01 a ∧ f' bp01 a ≠ f' bp11 a ∧ f' bp01 a ≠ f' bp10 a := by
    intro a; obtain ⟨A, hA⟩ := hlift a
    dsimp only [f'] at hA ⊢
    rw [hA bp00, hA bp01, hA bp11, hA bp10]
    exact hcase A
  have hf'hom : ¬ IsSectionallyHomogeneous sub (f' bp01) :=
    ((isFourColoringObstruction_def _ _).mp hf').1 bp01
  obtain ⟨a₀, a₁, hdisj, hdiff, ha01⟩ := exists_disjoint_diff_one_union hrank1 hf'hom
  have ha_cases : (f' bp01 a₀ = 0 ∧ f' bp01 a₁ = 1) ∨ (f' bp01 a₀ = 1 ∧ f' bp01 a₁ = 0) := by
    have h0 := (f' bp01 a₀).isLt
    have h1 := (f' bp01 a₁).isLt
    have hne : (f' bp01 a₀).val ≠ (f' bp01 a₁).val := fun h => hdiff (Fin.ext h)
    rcases (by omega : (f' bp01 a₀).val = 0 ∨ (f' bp01 a₀).val = 1) with c0 | c0 <;>
      rcases (by omega : (f' bp01 a₁).val = 0 ∨ (f' bp01 a₁).val = 1) with c1 | c1
    · omega
    · exact Or.inl ⟨Fin.ext c0, Fin.ext c1⟩
    · exact Or.inr ⟨Fin.ext c0, Fin.ext c1⟩
    · omega
  rcases ha_cases with ⟨h_a0, h_a1⟩ | ⟨h_a0, h_a1⟩
  · obtain ⟨v, hv, hv00, hv01, hv10, hv11⟩ := exists_zeroTwoWord_of_disjoint_union a₀ a₁ hdisj
    have h10_val : f' bp10 a₁ = 0 := by
      have hne := (hcase' a₁).2.2
      rw [h_a1] at hne
      have := (f' bp10 a₁).isLt; ext; omega
    have h11_val : f' bp11 (bitUnion a₀ a₁) = 0 := by
      have hne := (hcase' (bitUnion a₀ a₁)).2.1
      rw [ha01] at hne
      have := (f' bp11 (bitUnion a₀ a₁)).isLt; ext; omega
    apply ((isFourColoringObstruction_def _ _).mp hf').2
    exact hasHomoTwoVarWord_of_eq_val hv 0
      (by rw [hv00]; exact h00)
      (by rw [hv01]; exact h_a0)
      (by rw [hv10]; exact h10_val)
      (by rw [hv11]; exact h11_val)
  · obtain ⟨v, hv, hv00, hv01, hv10, hv11⟩ :=
      exists_zeroTwoWord_of_disjoint_union_swap a₀ a₁ hdisj
    have h10_val : f' bp10 a₀ = 0 := by
      have hne := (hcase' a₀).2.2
      rw [h_a0] at hne
      have := (f' bp10 a₀).isLt; ext; omega
    have h11_val : f' bp11 (bitUnion a₀ a₁) = 0 := by
      have hne := (hcase' (bitUnion a₀ a₁)).2.1
      rw [ha01] at hne
      have := (f' bp11 (bitUnion a₀ a₁)).isLt; ext; omega
    apply ((isFourColoringObstruction_def _ _).mp hf').2
    exact hasHomoTwoVarWord_of_eq_val hv 0
      (by rw [hv00]; exact h00)
      (by rw [hv01]; exact h_a1)
      (by rw [hv10]; exact h10_val)
      (by rw [hv11]; exact h11_val)

/-- Case 3 strengthened by diagonal separation (`f bp01 ≠ f bp10`) yields an immediate
contradiction whenever `SuffLongRank0 seq` (`0 < seq.length`) and
`∀ b : BitPair, ¬ IsSectionallyHomogeneous seq (f b)`. -/
theorem fourColoring_case3_contradiction {seq : List ℕ} (hlong : SuffLongRank0 seq)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : ∀ b : BitPair, ¬ IsSectionallyHomogeneous seq (f b))
    (hcase : ∀ a, ¬ (f bp00 a = 0 ∧ f bp01 a = 0) ∧ ¬ (f bp00 a = 1 ∧ f bp10 a = 1) ∧
      ¬ (f bp01 a = 0 ∧ f bp11 a = 0) ∧ ¬ (f bp10 a = 1 ∧ f bp11 a = 1) ∧ f bp01 a ≠ f bp10 a) :
    False := by
  have hconst : ∀ a : Fin (sectionTotal seq) → Fin 2, f bp01 a = 1 := by
    intro a
    obtain ⟨h00_01, h00_10, h01_11, _, h01_10⟩ := hcase a
    have ha00 := (f bp00 a).isLt
    have ha01 := (f bp01 a).isLt
    have ha10 := (f bp10 a).isLt
    have ha11 := (f bp11 a).isLt
    by_contra hne
    have h01_0 : f bp01 a = 0 := by ext; omega
    have h00_1 : f bp00 a = 1 := by
      ext; by_contra h; exact h00_01 ⟨Fin.ext (by omega), h01_0⟩
    have h11_1 : f bp11 a = 1 := by
      ext; by_contra h; exact h01_11 ⟨h01_0, Fin.ext (by omega)⟩
    have h10_0 : f bp10 a = 0 := by
      ext; by_contra h; exact h00_10 ⟨h00_1, Fin.ext (by omega)⟩
    exact h01_10 (h01_0.trans h10_0.symm)
  have hf01 : ¬ IsSectionallyHomogeneous seq (f bp01) := hf bp01
  apply hf01
  have hs0 : 0 < seq.length := hlong
  have hn0 : 0 < seq[0] := pos_of_not_isSectionallyHomogeneous hf01 hs0
  let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
    if ht : t.val < seq[0] then Sum.inr t.val else Sum.inl 0
  have hvlen : v.length = sectionTotal seq := List.length_ofFn
  have hv_occ : ∀ m, varOccursFin v m ↔ m < seq[0] := fun m => by
    simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
    constructor
    · rintro ⟨t, ht⟩; split_ifs at ht with h; exact Sum.inr.inj ht ▸ h
    · intro hm
      have hmtot : m < sectionTotal seq := by
        have := sectionOffset_le_sectionTotal seq 1
        rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero] at this; omega
      exact ⟨⟨m, hmtot⟩, by simp only [dite_eq_left hm]⟩
  have hv_range : occurringVarsFin v = Finset.range seq[0] := by
    ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
  have hv_first : ∀ m (hm : m < seq[0]), firstOccFin v m = m := fun m hm => by
    have hm_occ : varOccursFin v m := (hv_occ m).mpr hm
    have hmtot : m < sectionTotal seq := by
      have := sectionOffset_le_sectionTotal seq 1
      rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero] at this; omega
    refine le_antisymm
      (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by rw [hvlen]; exact hmtot)
        (by simp [v, hm]))) ?_
    have hf' := firstOccFin_mem_varPosFin hm_occ
    have hget := varPosFin_getElem hf'
    simp only [v, List.getElem_ofFn] at hget
    split_ifs at hget with h
    exact (Sum.inr.inj hget).symm.le
  have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
    rw [hv_first m₁ ((hv_occ m₁).mp h₁), hv_first m₂ ((hv_occ m₂).mp h₂)]; exact hlt
  have hv_firstSet : firstOccSetFin v = sectionInterval seq 0 := by
    ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
      sectionOffset_zero, sectionOffset_succ_of_lt seq hs0, Nat.zero_add]
    exact ⟨fun ⟨m, hm, ht⟩ => by rw [← ht, hv_first m hm]; exact ⟨Nat.zero_le _, hm⟩,
      fun ⟨_, ht⟩ => ⟨t, ht, hv_first t ht⟩⟩
  exact isSectionallyHomogeneous_canon_intro (by omega) seq hs0
    hvlen hv_range hv_ord hv_firstSet fun u₁ u₂ => by
      rw [hconst _, hconst _]

end Papers.arxiv_2012_13588
