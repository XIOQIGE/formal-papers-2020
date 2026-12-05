module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cory V. Frontin, Gage S. Walters, Freddie D. Witherden, Carl W. Lee, David M. Williams, and
David L. Darmofal, "Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation,
and Integration", arXiv:2012.08701, https://arxiv.org/abs/2012.08701. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, constructions, and theorems translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08701.PolytopeSequences

/-!
# Decreasing Binary 0/1-Polytope Sequence (`arXiv:2012.08701`, Section 2)

Formalization of the second (decreasing binary) `0/1`-polytope sequence from Section 2
(Table 2, lines 318–372) of Frontin, Walters, Witherden, Lee, Williams, and Darmofal,
*Foundations of Space-Time Finite Element Methods: Polytopes, Interpolation, and Integration*
(`main.tex`).

## Main declarations

- **Binary encoding & vertex sequence**: `Papers.«arxiv-2012.08701».binaryCode`,
  `Papers.«arxiv-2012.08701».binaryVertexList`, `Papers.«arxiv-2012.08701».binaryPolyVerts`,
  `Papers.«arxiv-2012.08701».binaryPoly`, `Papers.«arxiv-2012.08701».binaryVertexList_length`,
  `Papers.«arxiv-2012.08701».binaryVertexList_nodup`,
  `Papers.«arxiv-2012.08701».binaryVertexList_toFinset`,
  `Papers.«arxiv-2012.08701».binaryPoly_zero`, `Papers.«arxiv-2012.08701».binaryPoly_last`,
  `Papers.«arxiv-2012.08701».binaryPoly_isZeroOnePolytope`,
  `Papers.«arxiv-2012.08701».binaryPoly_isFullDimensional`,
  `Papers.«arxiv-2012.08701».binaryVertex_mem_extremePoints`,
  `Papers.«arxiv-2012.08701».binaryPoly_succ`.
- **Table 2 comparisons & combinatorial inequivalence in 4D**:
  `Papers.«arxiv-2012.08701».binaryVertexList_two_eq`,
  `Papers.«arxiv-2012.08701».binaryVertexList_three_eq`,
  `Papers.«arxiv-2012.08701».binaryVertexList_ne_degenVertexList`,
  `Papers.«arxiv-2012.08701».binaryPoly_four_ne_tetPrism`,
  `Papers.«arxiv-2012.08701».not_combinatoriallyEquivalent_binaryPoly_four_tetPrism`.

## Source correspondence

`main.tex`, Section 2 (lines 318–372, Table 2).
-/

@[expose] public section

open Set Finset

namespace Papers.arxiv_2012_08701

/-! ### 4. Second (decreasing binary) sequence and inequivalence in dimension `4` -/

section SecondSequence

/-- Encode `n` as a `0/1`-vector in `EuclideanSpace ℝ (Fin d)` via its `d`-bit binary expansion
(most significant bit at index `0`). -/
noncomputable def binaryCode (d n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  toLp2 fun i : Fin d ↦ if (n / 2 ^ (d - 1 - i.val)) % 2 = 1 then (1 : ℝ) else 0
theorem binaryCode_def (d n : ℕ) : binaryCode d n =
    toLp2 fun i : Fin d ↦ if (n / 2 ^ (d - 1 - i.val)) % 2 = 1 then (1 : ℝ) else 0 := rfl
@[simp, grind =] theorem binaryCode_apply (d n : ℕ) (i : Fin d) :
    binaryCode d n i = if (n / 2 ^ (d - 1 - i.val)) % 2 = 1 then (1 : ℝ) else 0 := rfl

/-- Every `binaryCode d n` is a vertex of the unit `d`-cube. -/
theorem binaryCode_mem_unitCubeVerts (d n : ℕ) : binaryCode d n ∈ unitCubeVerts d := by
  rw [mem_unitCubeVerts_iff]; intro i; by_cases h : (n / 2 ^ (d - 1 - i.val)) % 2 = 1 <;> simp [h]

private lemma binaryCode_succ_of_div_mod {d n : ℕ} :
    binaryCode (d + 1) n = snoc2 (binaryCode d (n / 2)) (if n % 2 = 1 then 1 else 0) := by
  ext i; refine Fin.lastCases (by simp [binaryCode_apply]) (fun j ↦ ?_) i
  simp only [snoc2_castSucc, binaryCode_apply, Fin.val_castSucc]
  have hexp : d + 1 - 1 - j.val = (d - 1 - j.val) + 1 := by omega
  simp only [hexp, pow_succ', Nat.div_div_eq_div_mul]

/-- `binaryCode d` is injective on `{n | n < 2 ^ d}`. -/
theorem binaryCode_injOn (d : ℕ) : Set.InjOn (binaryCode d) {n : ℕ | n < 2 ^ d} := by
  induction d with
  | zero =>
    intro m hm n hn _; simp only [Set.mem_ofPred_eq, pow_zero, Nat.lt_one_iff] at hm hn
    exact hm.trans hn.symm
  | succ d ih =>
    intro m hm n hn hEq; simp only [Set.mem_ofPred_eq, pow_succ'] at hm hn
    rw [binaryCode_succ_of_div_mod, binaryCode_succ_of_div_mod, snoc2_inj] at hEq
    have hdiv : m / 2 = n / 2 :=
      ih (by change m / 2 < 2 ^ d; omega) (by change n / 2 < 2 ^ d; omega) hEq.1
    have hmod : m % 2 = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1 <;>
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1 <;> simp_all
    omega

private lemma exists_binaryCode_eq_of_mem_unitCubeVerts {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ unitCubeVerts d) : ∃ n < 2 ^ d, binaryCode d n = v := by
  induction d with
  | zero => refine ⟨0, by simp, ?_⟩; ext i; exact Fin.elim0 i
  | succ d ih =>
    have hinit : toLp2 (Fin.init v) ∈ unitCubeVerts d := mem_unitCubeVerts_iff.mpr fun j ↦ by
      simpa [Fin.init] using mem_unitCubeVerts_iff.mp hv j.castSucc
    obtain ⟨m, hm, hm_eq⟩ := ih hinit
    rcases mem_unitCubeVerts_iff.mp hv (Fin.last d) with h0 | h1
    · refine ⟨2 * m, by rw [pow_succ']; omega, ?_⟩
      rw [binaryCode_succ_of_div_mod, Nat.mul_div_right _ (by norm_num), hm_eq,
        Nat.mul_mod_right]; simp [← h0]
    · refine ⟨2 * m + 1, by rw [pow_succ']; omega, ?_⟩
      rw [binaryCode_succ_of_div_mod]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      simp [hdiv, hmod, hm_eq, ← h1]

private lemma binaryCode_zero (d : ℕ) : binaryCode d 0 = 0 := by ext i; simp

private lemma binaryCode_two_pow (d : ℕ) (k : Fin d) :
    binaryCode d (2 ^ (d - 1 - k.val)) = toLp2 (Pi.single k (1 : ℝ)) := by
  ext i; simp only [binaryCode_apply, toLp2_apply, Pi.single_apply]
  by_cases hik : i = k
  · subst hik; simp [Nat.div_self (Nat.pow_pos (a := 2) (by norm_num))]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]; simp [hik]
    · have hexp : d - 1 - k.val = (d - 1 - i.val) + (i.val - k.val) := by omega
      rw [hexp, pow_add, Nat.mul_div_cancel_left _ (Nat.pow_pos (a := 2) (by norm_num)),
        Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))]; simp [hik]

private lemma binaryCode_mem_stdSimplexVerts_iff {d n : ℕ} (hn : n < 2 ^ d) :
    binaryCode d n ∈ stdSimplexVerts d ↔ n = 0 ∨ ∃ k : Fin d, n = 2 ^ k.val := by
  constructor
  · intro hS; rcases mem_stdSimplexVerts_iff.mp hS with h0 | ⟨j, hj⟩
    · exact Or.inl (binaryCode_injOn d hn (Nat.pow_pos (by norm_num : 0 < 2))
        (h0.trans (binaryCode_zero d).symm))
    · let k : Fin d := ⟨d - 1 - j.val, by omega⟩
      refine Or.inr ⟨k, binaryCode_injOn d hn (Nat.pow_lt_pow_right (by norm_num) k.isLt) ?_⟩
      have hk : k.val = d - 1 - j.val := rfl
      rw [hk, hj, binaryCode_two_pow d j]
  · rintro (rfl | ⟨k, rfl⟩)
    · rw [binaryCode_zero]; exact mem_stdSimplexVerts_iff.mpr (Or.inl rfl)
    · let j : Fin d := ⟨d - 1 - k.val, by omega⟩
      have hk : d - 1 - j.val = k.val := by dsimp [j]; omega
      rw [← hk, binaryCode_two_pow d j]; exact mem_stdSimplexVerts_iff.mpr (Or.inr ⟨j, rfl⟩)

/-- Decreasing binary sequence of non-simplex `0/1`-vertices in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def binaryVertexList (d : ℕ) : List (EuclideanSpace ℝ (Fin d)) :=
  ((List.range (2 ^ d)).reverse.filter
    (fun n ↦ decide (n ≠ 0 ∧ ∀ k : Fin d, n ≠ 2 ^ k.val))).map (binaryCode d)

theorem binaryVertexList_def (d : ℕ) :
    binaryVertexList d = ((List.range (2 ^ d)).reverse.filter
      (fun n ↦ decide (n ≠ 0 ∧ ∀ k : Fin d, n ≠ 2 ^ k.val))).map (binaryCode d) := rfl

/-- The elements of `binaryVertexList d` form precisely `unitCubeVerts d \ stdSimplexVerts d`. -/
theorem binaryVertexList_toFinset (d : ℕ) :
    (by classical exact (binaryVertexList d).toFinset) = unitCubeVerts d \ stdSimplexVerts d := by
  classical
  ext v; simp only [binaryVertexList, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_reverse, List.mem_range, decide_eq_true_eq, Finset.mem_sdiff]
  constructor
  · rintro ⟨n, ⟨hn, h0, hk⟩, rfl⟩
    refine ⟨binaryCode_mem_unitCubeVerts d n, fun hvS ↦ ?_⟩
    rw [binaryCode_mem_stdSimplexVerts_iff hn] at hvS
    rcases hvS with rfl | ⟨k, rfl⟩ <;> [exact h0 rfl; exact hk k rfl]
  · rintro ⟨hvU, hvS⟩; obtain ⟨n, hn, rfl⟩ := exists_binaryCode_eq_of_mem_unitCubeVerts hvU
    refine ⟨n, ⟨hn, ?_, fun k hk ↦ ?_⟩, rfl⟩
    · rintro rfl; exact hvS (binaryCode_zero d ▸ mem_stdSimplexVerts_iff.mpr (Or.inl rfl))
    · subst hk; exact hvS ((binaryCode_mem_stdSimplexVerts_iff hn).mpr (Or.inr ⟨k, rfl⟩))

/-- The vertex list `binaryVertexList d` has no duplicate entries. -/
theorem binaryVertexList_nodup (d : ℕ) : (binaryVertexList d).Nodup := by
  rw [binaryVertexList]
  refine List.Nodup.map_on (fun m hm n hn hEq ↦ ?_)
    ((List.nodup_reverse.mpr List.nodup_range).filter _)
  rw [List.mem_filter, List.mem_reverse, List.mem_range] at hm hn
  exact binaryCode_injOn d hm.1 hn.1 hEq

/-- Length of `binaryVertexList d`: `2 ^ d - d - 1` for all `d`. -/
theorem binaryVertexList_length (d : ℕ) : (binaryVertexList d).length = 2 ^ d - d - 1 := by
  classical
  have h1 := List.toFinset_card_of_nodup (binaryVertexList_nodup d)
  rw [binaryVertexList_toFinset,
    Finset.card_sdiff_of_subset (stdSimplexVerts_subset_unitCubeVerts d),
    card_unitCubeVerts, card_stdSimplexVerts] at h1
  omega

/-- Remaining `0/1`-vertices at step `i` of the decreasing binary sequence. -/
noncomputable def binaryPolyVerts (d i : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact unitCubeVerts d \ ((binaryVertexList d).take i).toFinset

@[simp, grind =] theorem mem_binaryPolyVerts_iff {d i : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ binaryPolyVerts d i ↔ v ∈ unitCubeVerts d ∧ v ∉ (binaryVertexList d).take i := by
  classical simp [binaryPolyVerts]

/-- Set-level definitional unfolding of `Papers.«arxiv-2012.08701».binaryPolyVerts`. -/
theorem binaryPolyVerts_def (d i : ℕ) :
    (binaryPolyVerts d i : Set (EuclideanSpace ℝ (Fin d))) =
      {v ∈ (unitCubeVerts d : Set (EuclideanSpace ℝ (Fin d))) |
        v ∉ (binaryVertexList d).take i} := by ext v; simp

/-- The `i`-th polytope in the decreasing binary sequence in dimension `d`. -/
noncomputable def binaryPoly (d i : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (binaryPolyVerts d i : Set (EuclideanSpace ℝ (Fin d)))
theorem binaryPoly_def (d i : ℕ) :
    binaryPoly d i = convexHull ℝ (binaryPolyVerts d i : Set (EuclideanSpace ℝ (Fin d))) := rfl

private lemma binaryPolyVerts_subset (d i : ℕ) : binaryPolyVerts d i ⊆ unitCubeVerts d :=
  fun _ hv ↦ (mem_binaryPolyVerts_iff.mp hv).1

@[simp] theorem binaryPoly_zero (d : ℕ) : binaryPoly d 0 = unitCube d := by
  rw [binaryPoly, show binaryPolyVerts d 0 = unitCubeVerts d from by ext v; simp,
    convexHull_unitCubeVerts]

/-- Last polytope (`i = 2 ^ d - d - 1`) of the decreasing binary sequence is `stdSimplex d`. -/
theorem binaryPoly_last (d : ℕ) : binaryPoly d (2 ^ d - d - 1) = stdSimplex d := by
  rw [binaryPoly, seqVerts_last _ (binaryVertexList_length d) (binaryVertexList_toFinset d)
    (binaryPolyVerts d (2 ^ d - d - 1)) (fun _ ↦ mem_binaryPolyVerts_iff), stdSimplex_def]

/-- Every polytope in the decreasing binary sequence is a `0/1`-polytope. -/
theorem binaryPoly_isZeroOnePolytope (d i : ℕ) : IsZeroOnePolytope d (binaryPoly d i) :=
  ⟨binaryPolyVerts d i, binaryPolyVerts_subset d i, (stdSimplexVerts_nonempty d).mono
    (stdSimplexVerts_subset_sdiff_take _ (binaryVertexList_toFinset d) i _ fun _ ↦
      mem_binaryPolyVerts_iff), rfl⟩

/-- Every polytope in the decreasing binary sequence is full-dimensional. -/
theorem binaryPoly_isFullDimensional (d i : ℕ) : Convex.IsFullDimensional (binaryPoly d i) :=
  isFullDimensional_of_stdSimplex_subset (convexHull_mono (Finset.coe_subset.mpr
    (stdSimplexVerts_subset_sdiff_take _ (binaryVertexList_toFinset d) i _ fun _ ↦
      mem_binaryPolyVerts_iff)))

/-- At step `i < 2 ^ d - d - 1`, `v_i` is an extreme point of `binaryPoly d i`. -/
theorem binaryVertex_mem_extremePoints {d i : ℕ} (hi : i < 2 ^ d - d - 1) :
    (binaryVertexList d)[i]'(by rw [binaryVertexList_length]; exact hi) ∈
      (binaryPoly d i).extremePoints ℝ :=
  seqVertex_mem_extremePoints (binaryVertexList d) (binaryVertexList_nodup d)
    (binaryVertexList_length d) (binaryVertexList_toFinset d) (binaryPolyVerts d i)
    (fun _ ↦ mem_binaryPolyVerts_iff) hi

/-- Degeneration step for the decreasing binary sequence. -/
theorem binaryPoly_succ {d i : ℕ} (hi : i < 2 ^ d - d - 1) :
    binaryPoly d (i + 1) = convexHull ℝ ((binaryPoly d i).extremePoints ℝ \
      {(binaryVertexList d)[i]'(by rw [binaryVertexList_length]; exact hi)}) :=
  seqPoly_succ (binaryVertexList d) (binaryVertexList_length d) (binaryPolyVerts d (i + 1))
    (binaryPolyVerts d i) (fun _ ↦ mem_binaryPolyVerts_iff) (fun _ ↦ mem_binaryPolyVerts_iff) hi

/-- In dimension `2`, the decreasing binary sequence coincides with the first sequence. -/
theorem binaryVertexList_two_eq : binaryVertexList 2 = degenVertexList 2 := by
  have hfilter : ((List.range (2 ^ 2)).reverse.filter
      (fun n ↦ decide (n ≠ 0 ∧ ∀ k : Fin 2, n ≠ 2 ^ k.val))) = [3] := by decide
  rw [binaryVertexList, hfilter, List.map_cons, List.map_nil, degenVertexList_two]
  congr 1; ext i; fin_cases i <;> norm_num [binaryCode_apply]

/-- In dimension `3`, the decreasing binary sequence coincides with the first sequence. -/
theorem binaryVertexList_three_eq : binaryVertexList 3 = degenVertexList 3 := by
  have hfilter : ((List.range (2 ^ 3)).reverse.filter
      (fun n ↦ decide (n ≠ 0 ∧ ∀ k : Fin 3, n ≠ 2 ^ k.val))) = [7, 6, 5, 3] := by decide
  rw [binaryVertexList, hfilter, degenVertexList_three]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> norm_num [binaryCode_apply])

private lemma pairwise_map_of_mem {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) {L : List α} (hL : L.Pairwise R)
    (hmap : ∀ a ∈ L, ∀ b ∈ L, R a b → S (f a) (f b)) : (L.map f).Pairwise S := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.pairwise_cons] at hL ⊢
    refine ⟨fun y hy ↦ ?_, ih hL.2 fun x hx y hy hxy ↦
      hmap x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hmap a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hL.1 b hb)

private lemma exists_mem_degenVertexList_zero_coord {d : ℕ} (hd : 3 ≤ d) :
    ∃ u ∈ degenVertexList d, u ⟨0, by omega⟩ = 0 := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨toLp2 ![0, 1, 1], by rw [degenVertexList_three]; simp, by simp⟩
  | succ d hd ih =>
    obtain ⟨u, hu, hu0⟩ := ih; refine ⟨snoc2 u 1, ?_, ?_⟩
    · rw [degenVertexList_succ]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hu, by simp⟩)
    · exact (snoc2_castSucc u 1 ⟨0, by omega⟩).trans hu0

/-- For every `d ≥ 4`, the decreasing binary sequence differs from the first degeneration
sequence. -/
theorem binaryVertexList_ne_degenVertexList {d : ℕ} (hd : 4 ≤ d) :
    binaryVertexList d ≠ degenVertexList d := by
  intro hEq; obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk3 : 3 ≤ k := by omega
  let idx0 : Fin (k + 1) := ⟨0, by omega⟩
  have hpair_bin :
      List.Pairwise (fun u w : EuclideanSpace ℝ (Fin (k + 1)) ↦ u idx0 = 0 → w idx0 = 0)
        (binaryVertexList (k + 1)) := by
    rw [binaryVertexList]
    have hfilt := (List.pairwise_reverse.mpr (List.pairwise_lt_range (n := 2 ^ (k + 1)))).filter
      (fun n ↦ decide (n ≠ 0 ∧ ∀ j : Fin (k + 1), n ≠ 2 ^ j.val))
    refine pairwise_map_of_mem (binaryCode (k + 1)) hfilt fun m hm n hn hlt hm0 ↦ ?_
    rw [List.mem_filter, List.mem_reverse, List.mem_range] at hm hn
    have hmk : m < 2 ^ k := by
      have hm_lt : m < 2 ^ k * 2 := by rw [← pow_succ]; exact hm.1
      have hdiv_lt : m / 2 ^ k < 2 := Nat.div_lt_of_lt_mul hm_lt
      simp only [binaryCode_apply, idx0, Nat.add_sub_cancel] at hm0
      have hdiv0 : m / 2 ^ k = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt) with h0 | h1
        · exact h0
        · simp [h1] at hm0
      exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hdiv0
    have hnk : n / 2 ^ k = 0 := (Nat.div_eq_zero_iff_lt (by positivity)).mpr (hlt.trans hmk)
    simp [binaryCode_apply, idx0, hnk]
  rw [hEq, degenVertexList_succ] at hpair_bin
  obtain ⟨u, hu, hu0⟩ := exists_mem_degenVertexList_zero_coord hk3
  have hu_mem : snoc2 u 1 ∈ (degenVertexList k).flatMap (fun v ↦ [snoc2 v 1, snoc2 v 0]) :=
    List.mem_flatMap.mpr ⟨u, hu, by simp⟩
  let j0 : Fin k := ⟨0, by omega⟩
  let w : EuclideanSpace ℝ (Fin (k + 1)) :=
    toLp2 (Pi.single j0.castSucc (1 : ℝ) + Pi.single (Fin.last k) (1 : ℝ))
  have hw_mem : w ∈ (List.finRange k).map fun j ↦
      toLp2 (Pi.single j.castSucc (1 : ℝ) + Pi.single (Fin.last k) (1 : ℝ)) :=
    List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩
  have hrel := (List.pairwise_append.mp hpair_bin).2.2 _ hu_mem _ hw_mem
  have hus : snoc2 u 1 idx0 = 0 := (snoc2_castSucc u 1 ⟨0, by omega⟩).trans hu0
  have hw1 : w idx0 = 1 := by
    have hne : idx0 ≠ Fin.last k := by simp [Fin.ext_iff, idx0]; omega
    have hcast : idx0 = j0.castSucc := rfl
    simp [w, hcast]
  have h01 := (hrel hus).symm.trans hw1; norm_num at h01

private lemma mem_face_contains_vertex {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : Convex.IsFace (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) F)
    (hFne : F.Nonempty) : ∃ v ∈ V, v ∈ F := by
  obtain ⟨x₀, hx₀⟩ := hFne; obtain ⟨l, hFl⟩ := (Convex.isFace_iff.mp hF) ⟨x₀, hx₀⟩
  have hx₀' : x₀ ∈ convexHull ℝ (V : Set _) ∧
      ∀ y ∈ convexHull ℝ (V : Set _), l y ≤ l x₀ := by rwa [hFl] at hx₀
  obtain ⟨w, hw_nn, hw_sum, hwx₀⟩ := Finset.mem_convexHull'.mp hx₀'.1
  obtain ⟨v₀, hv₀, hwv₀⟩ : ∃ v ∈ V, w v ≠ 0 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ v ∈ V, w v = 0 := Finset.sum_eq_zero hnone; linarith
  have hle : ∀ v ∈ V, 0 ≤ w v * (l x₀ - l v) := fun v hv ↦ mul_nonneg (hw_nn v hv)
    (sub_nonneg.mpr (hx₀'.2 v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))))
  have hsum0 : ∑ v ∈ V, w v * (l x₀ - l v) = 0 := by
    have hsub : ∀ v ∈ V, w v * (l x₀ - l v) = w v * l x₀ - l (w v • v) := fun v _ ↦ by
      rw [map_smul, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
      ← map_sum, hwx₀, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum0 v₀ hv₀
  have hlv : l v₀ = l x₀ := by
    rcases mul_eq_zero.mp hzero with hw0 | hl0
    · exact absurd hw0 hwv₀
    · linarith
  refine ⟨v₀, hv₀, ?_⟩; rw [hFl]
  exact ⟨subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₀), fun y hy ↦ hlv ▸ hx₀'.2 y hy⟩

private def IsAtomFace {d : ℕ} (P F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Convex.IsFace P F ∧ F.Nonempty ∧ ∀ G, Convex.IsFace P G → G.Nonempty → G ⊆ F → G = F

private lemma isAtomFace_iff_exists {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    (hV : V ⊆ unitCubeVerts d) {F : Set (EuclideanSpace ℝ (Fin d))} :
    IsAtomFace (convexHull ℝ (V : Set _)) F ↔ ∃ v ∈ V, F = {v} := by
  constructor
  · rintro ⟨hF, hFne, hmin⟩; obtain ⟨v, hvV, hvF⟩ := mem_face_contains_vertex hF hFne
    exact ⟨v, hvV, (hmin {v} (isFace_singleton_of_mem_unitCubeVerts hV hvV)
      (Set.singleton_nonempty v) (Set.singleton_subset_iff.mpr hvF)).symm⟩
  · rintro ⟨v, hvV, rfl⟩
    refine ⟨isFace_singleton_of_mem_unitCubeVerts hV hvV, Set.singleton_nonempty v,
      fun G _ hGne hGsub ↦ Set.Subset.antisymm hGsub ?_⟩
    obtain ⟨y, hy⟩ := hGne; rwa [Set.singleton_subset_iff, ← Set.mem_singleton_iff.mp (hGsub hy)]

private lemma orderIso_preserves_empty {d₁ d₂ : ℕ}
    {P₁ : Set (EuclideanSpace ℝ (Fin d₁))} {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (e : {F : Set (EuclideanSpace ℝ (Fin d₁)) // Convex.IsFace P₁ F} ≃o
      {F : Set (EuclideanSpace ℝ (Fin d₂)) // Convex.IsFace P₂ F}) :
    (e ⟨∅, Convex.isFace_empty P₁⟩).1 = ∅ := by
  have hle : (⟨∅, Convex.isFace_empty P₁⟩ : {F // Convex.IsFace P₁ F}) ≤
      e.symm ⟨∅, Convex.isFace_empty P₂⟩ := Set.empty_subset _
  have hle' := e.monotone hle
  rw [e.apply_symm_apply] at hle'; exact Set.subset_empty_iff.mp hle'

private lemma orderIso_preserves_self {d₁ d₂ : ℕ}
    {P₁ : Set (EuclideanSpace ℝ (Fin d₁))} {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (e : {F : Set (EuclideanSpace ℝ (Fin d₁)) // Convex.IsFace P₁ F} ≃o
      {F : Set (EuclideanSpace ℝ (Fin d₂)) // Convex.IsFace P₂ F}) :
    (e ⟨P₁, Convex.isFace_self P₁⟩).1 = P₂ := by
  have hle : e.symm ⟨P₂, Convex.isFace_self P₂⟩ ≤
      (⟨P₁, Convex.isFace_self P₁⟩ : {F // Convex.IsFace P₁ F}) :=
    (Convex.isFace_iff.mp (e.symm ⟨P₂, Convex.isFace_self P₂⟩).2).subset
  have hle' := e.monotone hle
  rw [e.apply_symm_apply] at hle'
  exact Set.Subset.antisymm (Convex.isFace_iff.mp (e ⟨P₁, Convex.isFace_self P₁⟩).2).subset hle'

private lemma orderIso_nonempty_iff {d₁ d₂ : ℕ}
    {P₁ : Set (EuclideanSpace ℝ (Fin d₁))} {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (e : {F : Set (EuclideanSpace ℝ (Fin d₁)) // Convex.IsFace P₁ F} ≃o
      {F : Set (EuclideanSpace ℝ (Fin d₂)) // Convex.IsFace P₂ F})
    (A : {F // Convex.IsFace P₁ F}) : (e A).1.Nonempty ↔ A.1.Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs : A = e.symm ⟨∅, Convex.isFace_empty P₂⟩ := e.eq_symm_apply.mpr (Subtype.ext h)
    rw [hs, orderIso_preserves_empty e.symm]
  · rw [show A = ⟨∅, Convex.isFace_empty P₁⟩ from Subtype.ext h, orderIso_preserves_empty e]

private lemma orderIso_atom_map {d₁ d₂ : ℕ}
    {P₁ : Set (EuclideanSpace ℝ (Fin d₁))} {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (e : {F : Set (EuclideanSpace ℝ (Fin d₁)) // Convex.IsFace P₁ F} ≃o
      {F : Set (EuclideanSpace ℝ (Fin d₂)) // Convex.IsFace P₂ F})
    {A : {F // Convex.IsFace P₁ F}} (hA : IsAtomFace P₁ A.1) : IsAtomFace P₂ (e A).1 := by
  refine ⟨(e A).2, (orderIso_nonempty_iff e A).mpr hA.2.1, fun G hG hGne hGsub ↦ ?_⟩
  have heq : e.symm ⟨G, hG⟩ = A := Subtype.ext (hA.2.2 _ (e.symm ⟨G, hG⟩).2
    ((orderIso_nonempty_iff e.symm ⟨G, hG⟩).mpr hGne) (e.symm_apply_le.mpr hGsub))
  exact (congrArg Subtype.val (e.apply_symm_apply _)).symm.trans (congrArg (fun x ↦ (e x).1) heq)

private lemma atomVert_exists {d₁ d₂ : ℕ}
    {V₁ : Finset (EuclideanSpace ℝ (Fin d₁))} {V₂ : Finset (EuclideanSpace ℝ (Fin d₂))}
    (hV₁ : V₁ ⊆ unitCubeVerts d₁) (hV₂ : V₂ ⊆ unitCubeVerts d₂)
    (e : {F : Set (EuclideanSpace ℝ (Fin d₁)) // Convex.IsFace (convexHull ℝ (V₁ : Set _)) F} ≃o
      {F : Set (EuclideanSpace ℝ (Fin d₂)) // Convex.IsFace (convexHull ℝ (V₂ : Set _)) F})
    {v : EuclideanSpace ℝ (Fin d₁)} (hv : v ∈ V₁) :
    ∃ w ∈ V₂, (e ⟨{v}, isFace_singleton_of_mem_unitCubeVerts hV₁ hv⟩).1 = {w} :=
  (isAtomFace_iff_exists hV₂).mp (orderIso_atom_map e
    ((isAtomFace_iff_exists hV₁).mpr ⟨v, hv, rfl⟩))

private lemma face_filter_card_eq_of_orderIso {d₁ d₂ : ℕ}
    {V₁ : Finset (EuclideanSpace ℝ (Fin d₁))} {V₂ : Finset (EuclideanSpace ℝ (Fin d₂))}
    (hV₁ : V₁ ⊆ unitCubeVerts d₁) (hV₂ : V₂ ⊆ unitCubeVerts d₂)
    (e : {F : Set (EuclideanSpace ℝ (Fin d₁)) // Convex.IsFace (convexHull ℝ (V₁ : Set _)) F} ≃o
      {F : Set (EuclideanSpace ℝ (Fin d₂)) // Convex.IsFace (convexHull ℝ (V₂ : Set _)) F})
    (F : {F : Set (EuclideanSpace ℝ (Fin d₁)) // Convex.IsFace (convexHull ℝ (V₁ : Set _)) F}) :
    (by classical exact (V₁.filter (· ∈ F.1)).card) =
      (by classical exact (V₂.filter (· ∈ (e F).1)).card) := by
  classical
  refine Finset.card_bij
    (fun v hv ↦ Classical.choose (atomVert_exists hV₁ hV₂ e (Finset.mem_filter.mp hv).1))
    (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_) (fun w hw ↦ ?_)
  · have hspec := Classical.choose_spec (atomVert_exists hV₁ hV₂ e (Finset.mem_filter.mp hv).1)
    exact Finset.mem_filter.mpr ⟨hspec.1, Set.singleton_subset_iff.mp (hspec.2 ▸ e.monotone
      (show (⟨{v}, _⟩ : {G // Convex.IsFace _ G}) ≤ F from
        Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hv).2))⟩
  · have h1 := (Classical.choose_spec (atomVert_exists hV₁ hV₂ e (Finset.mem_filter.mp hv₁).1)).2
    have h2 := (Classical.choose_spec (atomVert_exists hV₁ hV₂ e (Finset.mem_filter.mp hv₂).1)).2
    have heq : e ⟨{v₁}, isFace_singleton_of_mem_unitCubeVerts hV₁ (Finset.mem_filter.mp hv₁).1⟩ =
        e ⟨{v₂}, isFace_singleton_of_mem_unitCubeVerts hV₁ (Finset.mem_filter.mp hv₂).1⟩ :=
      Subtype.ext (by rw [h1, h2, hEq])
    exact Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val (e.injective heq))
  · have hwV := (Finset.mem_filter.mp hw).1
    obtain ⟨v, hvV, hv_eq⟩ := atomVert_exists hV₂ hV₁ e.symm hwV
    have hvF : v ∈ F.1 := Set.singleton_subset_iff.mp (hv_eq ▸ e.symm_apply_le.mpr
      (show (⟨{w}, _⟩ : {G // Convex.IsFace _ G}) ≤ e F from
        Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hw).2))
    refine ⟨v, Finset.mem_filter.mpr ⟨hvV, hvF⟩, ?_⟩
    have hspec := (Classical.choose_spec (atomVert_exists hV₁ hV₂ e hvV)).2
    have heq : (⟨{v}, isFace_singleton_of_mem_unitCubeVerts hV₁ hvV⟩ : {G // Convex.IsFace _ G}) =
        e.symm ⟨{w}, isFace_singleton_of_mem_unitCubeVerts hV₂ hwV⟩ := Subtype.ext hv_eq.symm
    have heq' := congrArg (fun x ↦ (e x).1) heq
    rw [e.apply_symm_apply, hspec] at heq'
    exact Set.singleton_eq_singleton_iff.mp heq'

private noncomputable def tetPrismVerts : Finset (EuclideanSpace ℝ (Fin 4)) := by
  classical exact (stdSimplexVerts 3).image (snoc2 · 0) ∪ (stdSimplexVerts 3).image (snoc2 · 1)

private lemma tetPrismVerts_subset : tetPrismVerts ⊆ unitCubeVerts 4 := by
  classical intro w hw
  rcases Finset.mem_union.mp hw with h | h <;> rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
  · exact snoc2_mem_unitCubeVerts (stdSimplexVerts_subset_unitCubeVerts 3 hv) (Or.inl rfl)
  · exact snoc2_mem_unitCubeVerts (stdSimplexVerts_subset_unitCubeVerts 3 hv) (Or.inr rfl)

private lemma tetPrism_eq_convexHull :
    polytopePrism (stdSimplex 3) =
      convexHull ℝ (tetPrismVerts : Set (EuclideanSpace ℝ (Fin 4))) := by
  classical rw [stdSimplex_def, polytopePrism_convexHull]; simp [tetPrismVerts]

private lemma card_tetPrismVerts : tetPrismVerts.card = 8 := by
  classical
  have hdisj : Disjoint ((stdSimplexVerts 3).image (snoc2 · 0))
      ((stdSimplexVerts 3).image (snoc2 · 1)) := by
    rw [Finset.disjoint_left]; rintro _ h0 h1
    rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
    exact zero_ne_one (snoc2_inj.mp heq).2.symm
  rw [tetPrismVerts, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (snoc2_inj.mp h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (snoc2_inj.mp h).1), card_stdSimplexVerts]

private lemma card_tetPrism_proper_face_le_six
    {G : Set (EuclideanSpace ℝ (Fin 4))} (hG : Convex.IsFace (polytopePrism (stdSimplex 3)) G)
    (hGne_top : G ≠ polytopePrism (stdSimplex 3)) :
    (by classical exact (tetPrismVerts.filter (· ∈ G)).card) ≤ 6 := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hGne
  · simp
  obtain ⟨l, hGl⟩ := (Convex.isFace_iff.mp hG) hGne; obtain ⟨x₀, hx₀⟩ := hGne
  have hx₀' : x₀ ∈ polytopePrism (stdSimplex 3) ∧
      ∀ y ∈ polytopePrism (stdSimplex 3), l y ≤ l x₀ := by rwa [hGl] at hx₀
  have hmemT : ∀ v ∈ stdSimplexVerts 3,
      snoc2 v 0 ∈ polytopePrism (stdSimplex 3) ∧ snoc2 v 1 ∈ polytopePrism (stdSimplex 3) :=
    fun v hv ↦ ⟨⟨by simpa [stdSimplex_def] using subset_convexHull ℝ _ (Finset.mem_coe.mpr hv),
        by norm_num⟩,
      ⟨by simpa [stdSimplex_def] using subset_convexHull ℝ _ (Finset.mem_coe.mpr hv), by norm_num⟩⟩
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin 3),
      l (snoc2 v 1) - l (snoc2 v 0) = l (snoc2 (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun v ↦ by
    rw [← map_sub]; congr 1; ext i; simp only [PiLp.sub_apply]
    refine Fin.lastCases (by simp only [snoc2_last, sub_zero])
      (fun j ↦ by simp only [snoc2_castSucc, sub_self, PiLp.zero_apply]) i
  rcases lt_trichotomy (l (snoc2 (0 : EuclideanSpace ℝ (Fin 3)) 1)) 0 with hlt | heq0 | hgt
  · have hsub : tetPrismVerts.filter (· ∈ G) ⊆ (stdSimplexVerts 3).image (snoc2 · 0) := by
      intro w hw; obtain ⟨hwT, hwG⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_union.mp hwT with h | h
      · exact h
      · exfalso; rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
        have hw' : l (snoc2 v 1) = l x₀ := le_antisymm (hx₀'.2 _ (hmemT v hv).2)
          ((hGl ▸ hwG).2 x₀ hx₀'.1)
        linarith [hdiff v, hx₀'.2 _ (hmemT v hv).1]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · have hnotall : ∃ v₀ ∈ stdSimplexVerts 3, snoc2 v₀ 0 ∉ G ∧ snoc2 v₀ 1 ∉ G := by
      by_contra hall; push Not at hall
      have hsubT : (tetPrismVerts : Set (EuclideanSpace ℝ (Fin 4))) ⊆ G := by
        intro w hw; rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with h | h <;>
          rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
        · by_contra h0; have h1 := hall v hv h0
          have hl1 : l (snoc2 v 1) = l x₀ := le_antisymm (hx₀'.2 _ (hmemT v hv).2)
            ((hGl ▸ h1).2 x₀ hx₀'.1)
          exact h0 (hGl ▸ ⟨(hmemT v hv).1, fun y hy ↦
            (by linarith [hdiff v] : l (snoc2 v 0) = l x₀) ▸ hx₀'.2 y hy⟩)
        · by_contra h1
          have h0 : snoc2 v 0 ∈ G := by by_contra h0'; exact h1 (hall v hv h0')
          have hl0 : l (snoc2 v 0) = l x₀ := le_antisymm (hx₀'.2 _ (hmemT v hv).1)
            ((hGl ▸ h0).2 x₀ hx₀'.1)
          exact h1 (hGl ▸ ⟨(hmemT v hv).2, fun y hy ↦
            (by linarith [hdiff v] : l (snoc2 v 1) = l x₀) ▸ hx₀'.2 y hy⟩)
      exact hGne_top (Set.Subset.antisymm (Convex.isFace_iff.mp hG).subset
        (tetPrism_eq_convexHull ▸ convexHull_min hsubT
          ((Convex.isFace_iff.mp hG).convex
            (by rw [tetPrism_eq_convexHull]; exact convex_convexHull ℝ _))))
    obtain ⟨v₀, hv₀, hv0G, hv1G⟩ := hnotall
    have hsub : tetPrismVerts.filter (· ∈ G) ⊆ tetPrismVerts \ {snoc2 v₀ 0, snoc2 v₀ 1} := by
      intro w hw; obtain ⟨hwT, hwG⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_sdiff.mpr ⟨hwT, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction
    have hmem_pair : ({snoc2 v₀ 0, snoc2 v₀ 1} : Finset _) ⊆ tetPrismVerts := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv₀)
      · rw [Finset.mem_singleton.mp hw']
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv₀)
    have hsdiff := Finset.card_sdiff_of_subset hmem_pair
    rw [card_tetPrismVerts, Finset.card_pair fun h ↦ zero_ne_one (snoc2_inj.mp h).2] at hsdiff
    exact (Finset.card_le_card hsub).trans (by omega)
  · have hsub : tetPrismVerts.filter (· ∈ G) ⊆ (stdSimplexVerts 3).image (snoc2 · 1) := by
      intro w hw; obtain ⟨hwT, hwG⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_union.mp hwT with h | h
      · exfalso; rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
        have hw' : l (snoc2 v 0) = l x₀ := le_antisymm (hx₀'.2 _ (hmemT v hv).1)
          ((hGl ▸ hwG).2 x₀ hx₀'.1)
        linarith [hdiff v, hx₀'.2 _ (hmemT v hv).2]
      · exact h
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- No polytope in the decreasing binary sequence in dimension `4` is combinatorially equivalent to
the tetrahedral prism `polytopePrism (stdSimplex 3)`. -/
theorem not_combinatoriallyEquivalent_binaryPoly_four_tetPrism (i : ℕ) :
    ¬ Convex.CombinatoriallyEquivalent (binaryPoly 4 i) (polytopePrism (stdSimplex 3)) := by
  rw [Convex.combinatoriallyEquivalent_def]; rintro ⟨e⟩; classical
  have he' : {F : Set (EuclideanSpace ℝ (Fin 4)) //
        Convex.IsFace (convexHull ℝ (binaryPolyVerts 4 i : Set _)) F} ≃o
      {F : Set (EuclideanSpace ℝ (Fin 4)) //
        Convex.IsFace (convexHull ℝ (tetPrismVerts : Set _)) F} := by
    rw [← binaryPoly_def, ← tetPrism_eq_convexHull]; exact e
  by_cases hi8 : i = 8
  · subst hi8
    let F₀ : Set (EuclideanSpace ℝ (Fin 4)) := {x ∈ binaryPoly 4 8 | x 0 = 0}
    have hF₀_face : Convex.IsFace (convexHull ℝ (binaryPolyVerts 4 8 : Set _)) F₀ := by
      rw [← binaryPoly_def, Convex.isFace_iff]; intro _
      refine ⟨-EuclideanSpace.proj (0 : Fin 4), ?_⟩
      have hsub : binaryPoly 4 8 ⊆ unitCube 4 := convexHull_min (fun w hw k ↦ by
        rcases mem_unitCubeVerts_iff.mp (binaryPolyVerts_subset 4 8 (Finset.mem_coe.mp hw)) k with
          h | h <;> simp [h]) (convex_unitCube 4)
      have h0mem : (0 : EuclideanSpace ℝ (Fin 4)) ∈ binaryPoly 4 8 :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (stdSimplexVerts_subset_sdiff_take _
          (binaryVertexList_toFinset 4) 8 _ (fun _ ↦ mem_binaryPolyVerts_iff)
          (mem_stdSimplexVerts_iff.mpr (Or.inl rfl))))
      ext x; simp only [F₀, Set.mem_ofPred_eq, neg_apply, PiLp.proj_apply]
      refine ⟨fun ⟨hx, hx0⟩ ↦ ⟨hx, fun y hy ↦ by have hy0 := (hsub hy 0).1; linarith⟩,
        fun ⟨hx, hmax⟩ ↦ ⟨hx, by have h0 := hmax 0 h0mem; have hx0 := (hsub hx 0).1
                                 simp only [PiLp.zero_apply] at h0; linarith⟩⟩
    have hF₀_ne : F₀ ≠ binaryPoly 4 8 := fun hEq ↦ by
      have he0 : toLp2 (Pi.single (0 : Fin 4) (1 : ℝ)) ∈ binaryPoly 4 8 :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (stdSimplexVerts_subset_sdiff_take _
          (binaryVertexList_toFinset 4) 8 _ (fun _ ↦ mem_binaryPolyVerts_iff)
          (mem_stdSimplexVerts_iff.mpr (Or.inr ⟨0, rfl⟩))))
      have hval : (toLp2 (Pi.single (0 : Fin 4) (1 : ℝ))) 0 = 0 := (hEq.symm ▸ he0).2
      norm_num [toLp2_apply, Pi.single_eq_same] at hval
    let F₀' : {G : Set (EuclideanSpace ℝ (Fin 4)) //
        Convex.IsFace (convexHull ℝ (binaryPolyVerts 4 8 : Set _)) G} := ⟨F₀, hF₀_face⟩
    have hG_ne : (he' F₀').1 ≠ polytopePrism (stdSimplex 3) := fun hEq ↦ by
      have heq1 : he' F₀' = ⟨convexHull ℝ (tetPrismVerts : Set _), Convex.isFace_self _⟩ :=
        Subtype.ext (hEq.trans tetPrism_eq_convexHull)
      have heq2 := congrArg (fun x ↦ (he'.symm x).1) heq1
      rw [he'.symm_apply_apply, orderIso_preserves_self he'.symm] at heq2; exact hF₀_ne heq2
    have hcard_eq := face_filter_card_eq_of_orderIso (binaryPolyVerts_subset 4 8)
      tetPrismVerts_subset he' F₀'
    have hcard_G : (tetPrismVerts.filter (· ∈ (he' F₀').1)).card ≤ 6 := by
      have hG_face : Convex.IsFace (polytopePrism (stdSimplex 3)) (he' F₀').1 := by
        rw [tetPrism_eq_convexHull]; exact (he' F₀').2
      exact card_tetPrism_proper_face_le_six hG_face hG_ne
    have htake4 : ((List.range (2 ^ 4)).reverse.filter
        (fun n ↦ decide (n ≠ 0 ∧ ∀ k : Fin 4, n ≠ 2 ^ k.val))).take 8 =
        [15, 14, 13, 12, 11, 10, 9, 7] := by decide
    let S7 : Finset (EuclideanSpace ℝ (Fin 4)) := (Finset.range 7).image (binaryCode 4)
    have hS7_sub : S7 ⊆ (binaryPolyVerts 4 8).filter (· ∈ F₀'.1) := by
      intro v hv; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
      have hn7 : n < 7 := Finset.mem_range.mp hn
      have hnot : binaryCode 4 n ∉ (binaryVertexList 4).take 8 := by
        rw [binaryVertexList, ← List.map_take, htake4, List.mem_map]
        rintro ⟨m, hm, hmEq⟩
        have hm16 : m < 16 := (by decide : ∀ y ∈ [15, 14, 13, 12, 11, 10, 9, 7], y < 16) m hm
        rw [binaryCode_injOn 4 hm16 (lt_trans hn7 (by norm_num)) hmEq] at hm
        exact (by decide : ∀ x < 7, x ∉ [15, 14, 13, 12, 11, 10, 9, 7]) n hn7 hm
      have hv_mem := mem_binaryPolyVerts_iff.mpr ⟨binaryCode_mem_unitCubeVerts 4 n, hnot⟩
      have hv0 : binaryCode 4 n 0 = 0 := by
        have hdiv : n / 8 = 0 := Nat.div_eq_of_lt (lt_trans hn7 (by norm_num))
        simp [binaryCode_apply, hdiv]
      exact Finset.mem_filter.mpr ⟨hv_mem, subset_convexHull ℝ _ (Finset.mem_coe.mpr hv_mem), hv0⟩
    have hS7_card : S7.card = 7 := by
      rw [Finset.card_image_of_injOn (fun m hm n hn hEq ↦ binaryCode_injOn 4
        ((Finset.mem_range.mp hm).trans (by norm_num))
        ((Finset.mem_range.mp hn).trans (by norm_num)) hEq), Finset.card_range]
    have hle1 : S7.card ≤ ((binaryPolyVerts 4 8).filter (· ∈ F₀'.1)).card :=
      Finset.card_le_card hS7_sub
    have hle2 : ((binaryPolyVerts 4 8).filter (· ∈ F₀'.1)).card ≤ 6 := by
      rw [show ((binaryPolyVerts 4 8).filter (· ∈ F₀'.1)).card =
        (tetPrismVerts.filter (· ∈ (he' F₀').1)).card by convert hcard_eq]; exact hcard_G
    omega
  · let F_top : {G : Set (EuclideanSpace ℝ (Fin 4)) //
        Convex.IsFace (convexHull ℝ (binaryPolyVerts 4 i : Set _)) G} :=
      ⟨convexHull ℝ (binaryPolyVerts 4 i : Set _), Convex.isFace_self _⟩
    have hcard_eq : ((binaryPolyVerts 4 i).filter (· ∈ F_top.1)).card =
        (tetPrismVerts.filter (· ∈ (he' F_top).1)).card := by
      convert face_filter_card_eq_of_orderIso (binaryPolyVerts_subset 4 i) tetPrismVerts_subset he'
        F_top
    have hL : ((binaryPolyVerts 4 i).filter (· ∈ F_top.1)).card = (binaryPolyVerts 4 i).card := by
      congr 1; ext v; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    have hR : (tetPrismVerts.filter (· ∈ (he' F_top).1)).card = tetPrismVerts.card := by
      congr 1; rw [orderIso_preserves_self he']; ext v
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    rw [hL, hR, card_tetPrismVerts] at hcard_eq
    have hcard_bv : (binaryPolyVerts 4 i).card = 16 - min i 11 := by
      have hsub_take : ((binaryVertexList 4).take i).toFinset ⊆ unitCubeVerts 4 := fun v hv ↦ by
        have hv' := List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
        rw [binaryVertexList_toFinset] at hv'; exact (Finset.mem_sdiff.mp hv').1
      have hbv : binaryPolyVerts 4 i =
          unitCubeVerts 4 \ ((binaryVertexList 4).take i).toFinset := by
        ext v; simp [mem_binaryPolyVerts_iff]
      rw [hbv, Finset.card_sdiff_of_subset hsub_take, card_unitCubeVerts,
        List.toFinset_card_of_nodup ((binaryVertexList_nodup 4).sublist (List.take_sublist _ _)),
        List.length_take, binaryVertexList_length]; norm_num
    rw [hcard_bv] at hcard_eq; omega

/-- No polytope in the decreasing binary sequence in dimension `4` equals the tetrahedral prism
`polytopePrism (stdSimplex 3)`. -/
theorem binaryPoly_four_ne_tetPrism (i : ℕ) :
    binaryPoly 4 i ≠ polytopePrism (stdSimplex 3) := fun hEq ↦
  not_combinatoriallyEquivalent_binaryPoly_four_tetPrism i
    (hEq ▸ Convex.CombinatoriallyEquivalent.refl _)

end SecondSequence

end Papers.arxiv_2012_08701
