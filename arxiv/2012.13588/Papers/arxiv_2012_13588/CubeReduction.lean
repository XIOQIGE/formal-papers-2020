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

public import Papers.arxiv_2012_13588.EnshWitnesses

/-!
# Cube Embedding and Family Builders for $\mathrm{Ensh}_2^2$

This module formalizes the `[0, 2]`-variable word evaluation, four-coloring obstruction predicate,
subsequence coordinate/vector embeddings, WLOG first-section fixing, and disjoint-family
sectionally homogeneous builders used in Subsection 4.1 of the paper, all in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13588.BitPair`, `Papers.arxiv_2012_13588.IsZeroTwoVarWord`,
  `Papers.arxiv_2012_13588.evalZeroTwoWord`, `Papers.arxiv_2012_13588.HasHomoTwoVarWord`,
  `Papers.arxiv_2012_13588.IsFourColoringObstruction`: `[0, 2]`-variable words and the
  four-coloring obstruction predicate of Theorem 4.7 (`combth3`).
* `Papers.arxiv_2012_13588.SubseqIndices`, `Papers.arxiv_2012_13588.subseqAt`,
  `Papers.arxiv_2012_13588.embedSubseqCoord`, `Papers.arxiv_2012_13588.embedSubseqVec`,
  `Papers.arxiv_2012_13588.isFourColoringObstruction_embedSubseq`: subsequence restriction and
  obstruction preservation.
* `Papers.arxiv_2012_13588.exists_tail_obstruction_with_zero_color`: first-section WLOG fixing.
* `Papers.arxiv_2012_13588.isSectionallyHomogeneous_of_disjoint_union_family`,
  `Papers.arxiv_2012_13588.isSectionallyHomogeneous_of_diff_family`: disjoint-union and
  relative-difference family builders.

## Source correspondence

* Section 4.1, `[0, 2]`-variable words (lines 1272–1281) and Theorem 4.7 setup:
  `IsZeroTwoVarWord`, `evalZeroTwoWord`, `HasHomoTwoVarWord`,
  `IsFourColoringObstruction`.
* Section 4.1.1–4.1.3 (`\label{combsubsec0}`–`\label{combsubsec2}`), subsequence restriction and
  WLOG first-section fixing: `embedSubseqVec`, `isFourColoringObstruction_embedSubseq`,
  `exists_tail_obstruction_with_zero_color`.
* Section 4.1.1–4.1.2, disjoint-union and relative-difference builders (used in Lemmas 4.9, 4.11,
  4.12, and 4.14): `isSectionallyHomogeneous_of_disjoint_union_family`,
  `isSectionallyHomogeneous_of_diff_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

/-! ### `[0, 2]`-variable words and $2^2$-cube colorings -/

/-- A $2$-bit evaluation vector `Fin 2 → Fin 2` indexing the four corners `00, 01, 10, 11` of the
$2^2$-cube. -/
abbrev BitPair : Type := Fin 2 → Fin 2

/-- Canonical corner `00` of `BitPair`. -/
def bp00 : BitPair := fun _ => 0

/-- Canonical corner `01` of `BitPair`. -/
def bp01 : BitPair := fun i => if i.val = 0 then 0 else 1

/-- Canonical corner `10` of `BitPair`. -/
def bp10 : BitPair := fun i => if i.val = 0 then 1 else 0

/-- Canonical corner `11` of `BitPair`. -/
def bp11 : BitPair := fun _ => 1

@[simp] theorem bp00_apply (i : Fin 2) : bp00 i = 0 := by rfl
@[simp] theorem bp01_apply_zero : bp01 0 = 0 := by rfl
@[simp] theorem bp01_apply_one : bp01 1 = 1 := by rfl
@[simp] theorem bp10_apply_zero : bp10 0 = 1 := by rfl
@[simp] theorem bp10_apply_one : bp10 1 = 0 := by rfl
@[simp] theorem bp11_apply (i : Fin 2) : bp11 i = 1 := by rfl

theorem bitPair_cases (b : BitPair) :
    b = bp00 ∨ b = bp01 ∨ b = bp10 ∨ b = bp11 := by
  have hb0 : b 0 = 0 ∨ b 0 = 1 := by have := (b 0).isLt; omega
  have hb1 : b 1 = 0 ∨ b 1 = 1 := by have := (b 1).isLt; omega
  have fin2_eq : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by
    have := i.isLt
    rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1
  · left; funext i; rcases fin2_eq i with rfl | rfl <;> simp [bp00, h0, h1]
  · right; left; funext i; rcases fin2_eq i with rfl | rfl <;> simp [bp01, h0, h1]
  · right; right; left; funext i; rcases fin2_eq i with rfl | rfl <;> simp [bp10, h0, h1]
  · right; right; right; funext i; rcases fin2_eq i with rfl | rfl <;> simp [bp11, h0, h1]

/-- Bitwise complement `1 - a` of a binary cube vector `a : Fin N → Fin 2`. -/
def bitComplement {N : ℕ} (a : Fin N → Fin 2) : Fin N → Fin 2 := fun i => 1 - a i

@[simp] theorem bitComplement_apply {N : ℕ} (a : Fin N → Fin 2) (i : Fin N) :
    bitComplement a i = 1 - a i := by rfl

@[simp] theorem bitComplement_bitComplement {N : ℕ} (a : Fin N → Fin 2) :
    bitComplement (bitComplement a) = a := by
  funext i; ext; have := (a i).isLt; simp [Fin.sub_def]; omega

/-- Pointwise maximum (union of `1`-supports) of two vectors in `Fin N → Fin 2`. -/
def bitUnion {N : ℕ} (a b : Fin N → Fin 2) : Fin N → Fin 2 := fun i => max (a i) (b i)

@[simp] theorem bitUnion_apply {N : ℕ} (a b : Fin N → Fin 2) (i : Fin N) :
    bitUnion a b i = max (a i) (b i) := by rfl

/-- Indexed finite union of vectors in `Fin N → Fin 2`. -/
def bitUnionFinset {N ι : ℕ} (S : Finset (Fin ι)) (a : Fin ι → (Fin N → Fin 2)) :
    Fin N → Fin 2 :=
  fun t => if ∃ m ∈ S, a m t = 1 then 1 else 0

@[simp] theorem bitUnionFinset_empty {N ι : ℕ} (a : Fin ι → (Fin N → Fin 2)) :
    bitUnionFinset (∅ : Finset (Fin ι)) a = (fun _ => 0) := by
  funext t; simp [bitUnionFinset]

theorem bitUnionFinset_insert {N ι : ℕ} (m : Fin ι) (S : Finset (Fin ι))
    (a : Fin ι → (Fin N → Fin 2)) :
    bitUnionFinset (insert m S) a = bitUnion (a m) (bitUnionFinset S a) := by
  funext t
  simp only [bitUnionFinset, Finset.mem_insert, bitUnion_apply]
  by_cases hm : a m t = 1 <;> by_cases hS : ∃ m' ∈ S, a m' t = 1
  · simp [hm, hS]
  · simp only [hm, true_or, exists_eq_or_imp, ite_true, hS, ite_false]
    ext; simp
  · have h0 : a m t = 0 := by have := (a m t).isLt; ext; omega
    simp only [h0, hS, ite_true]
    ext; simp [hS]
  · have h0 : a m t = 0 := by have := (a m t).isLt; ext; omega
    simp [h0, hS]

theorem bitUnionFinset_sdiff {N ι : ℕ} (S : Finset (Fin ι)) {m : Fin ι} (hm : m ∈ S)
    (a : Fin ι → (Fin N → Fin 2)) :
    bitUnionFinset S a = bitUnion (a m) (bitUnionFinset (S.erase m) a) := by
  rw [← bitUnionFinset_insert m (S.erase m) a, Finset.insert_erase hm]

/-- Relative difference `a \ b` on `{0, 1}`-vectors. -/
def bitDiff {N : ℕ} (a b : Fin N → Fin 2) : Fin N → Fin 2 :=
  fun i => if a i = 1 ∧ b i = 0 then 1 else 0

@[simp] theorem bitDiff_apply {N : ℕ} (a b : Fin N → Fin 2) (i : Fin N) :
    bitDiff a b i = if a i = 1 ∧ b i = 0 then 1 else 0 := by rfl

/-- Two `{0, 1}`-vectors `a, b` have disjoint `1`-supports. -/
def BitDisjoint {N : ℕ} (a b : Fin N → Fin 2) : Prop :=
  ∀ i : Fin N, ¬ (a i = 1 ∧ b i = 1)

theorem bitDisjoint_def {N : ℕ} (a b : Fin N → Fin 2) :
    BitDisjoint a b ↔ ∀ i : Fin N, ¬ (a i = 1 ∧ b i = 1) := by rfl

theorem bitDisjoint_symm {N : ℕ} {a b : Fin N → Fin 2} (h : BitDisjoint a b) : BitDisjoint b a :=
  fun i ⟨hb, ha⟩ => h i ⟨ha, hb⟩

theorem bitDisjoint_of_sub {N : ℕ} (u a : Fin N → Fin 2) :
    BitDisjoint a (bitDiff u a) := by
  intro i ⟨ha, hd⟩
  rw [bitDiff_apply] at hd
  split_ifs at hd with h
  · rw [ha] at h; cases h.2
  · cases hd

theorem bitUnion_diff_of_le {N : ℕ} {u a : Fin N → Fin 2} (hle : ∀ i, a i ≤ u i) :
    bitUnion a (bitDiff u a) = u := by
  funext i
  rw [bitUnion_apply, bitDiff_apply]
  have ha : (a i).val < 2 := (a i).isLt
  have hu : (u i).val < 2 := (u i).isLt
  have hle' : (a i).val ≤ (u i).val := hle i
  rcases (by omega : (a i).val = 0 ∨ (a i).val = 1) with ha0 | ha1 <;>
    rcases (by omega : (u i).val = 0 ∨ (u i).val = 1) with hu0 | hu1
  · have h1 : a i = 0 := Fin.ext ha0
    have h2 : u i = 0 := Fin.ext hu0
    simp [h1, h2]
  · have h1 : a i = 0 := Fin.ext ha0
    have h2 : u i = 1 := Fin.ext hu1
    simp [h1, h2]
  · omega
  · have h1 : a i = 1 := Fin.ext ha1
    have h2 : u i = 1 := Fin.ext hu1
    simp [h1, h2]

theorem bitUnion_diff_of_sub {N : ℕ} {u a : Fin N → Fin 2}
    (hsub : ∀ i, a i = 1 → u i = 1) :
    bitUnion a (bitDiff u a) = u :=
  bitUnion_diff_of_le fun i => by
    have ha : (a i).val < 2 := (a i).isLt
    have hu : (u i).val < 2 := (u i).isLt
    by_cases h1 : a i = 1
    · rw [h1, hsub i h1]
    · have : (a i).val = 0 := by
        have hne : (a i).val ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      change (a i).val ≤ (u i).val; omega

/-- A `[0, 2]`-variable word `v` of length `N`: all occurring variables in `v` lie in
`{x_0, x_1}`. -/
def IsZeroTwoVarWord (N : ℕ) (v : FinVarWord 2) : Prop :=
  v.length = N ∧ ∀ t (ht : t < v.length), ∀ m, v[t]'ht = Sum.inr m → m < 2

theorem isZeroTwoVarWord_def (N : ℕ) (v : FinVarWord 2) :
    IsZeroTwoVarWord N v ↔
      v.length = N ∧ ∀ t (ht : t < v.length), ∀ m, v[t]'ht = Sum.inr m → m < 2 := by rfl

/-- Evaluation of a `[0, 2]`-variable word `v` of length `N` at `b : BitPair` by substituting
`x_m ↦ b ⟨m, _⟩`. -/
def evalZeroTwoWord {N : ℕ} (v : FinVarWord 2) (b : BitPair) : Fin N → Fin 2 :=
  fun t => match v[t.val]? with
    | some (Sum.inl c) => c
    | some (Sum.inr 0) => b 0
    | some (Sum.inr 1) => b 1
    | _ => 0

theorem evalZeroTwoWord_def {N : ℕ} (v : FinVarWord 2) (b : BitPair) (t : Fin N) :
    evalZeroTwoWord v b t = match v[t.val]? with
      | some (Sum.inl c) => c
      | some (Sum.inr 0) => b 0
      | some (Sum.inr 1) => b 1
      | _ => 0 := by rfl

/-- Existence of a `[0, 2]`-variable word `v` of length `N` making `b ↦ f b (v(b))` constant across
all `b : BitPair`. -/
def HasHomoTwoVarWord {N : ℕ} (f : BitPair → CubeColoring 2 2 N) : Prop :=
  ∃ v : FinVarWord 2, IsZeroTwoVarWord N v ∧
    ∀ b₁ b₂ : BitPair, f b₁ (evalZeroTwoWord v b₁) = f b₂ (evalZeroTwoWord v b₂)

theorem hasHomoTwoVarWord_def {N : ℕ} (f : BitPair → CubeColoring 2 2 N) :
    HasHomoTwoVarWord f ↔
      ∃ v : FinVarWord 2, IsZeroTwoVarWord N v ∧
        ∀ b₁ b₂ : BitPair, f b₁ (evalZeroTwoWord v b₁) = f b₂ (evalZeroTwoWord v b₂) := by rfl

/-- Four-coloring obstruction predicate: `seq` is not sectionally homogeneous for any `f b`
(`b ∈ 2^2`), and there is no `[0, 2]`-variable word `v` making `f b (v(b))` constant. -/
def IsFourColoringObstruction (seq : List ℕ)
    (f : BitPair → CubeColoring 2 2 (sectionTotal seq)) : Prop :=
  (∀ b : BitPair, ¬ IsSectionallyHomogeneous seq (f b)) ∧
    ¬ HasHomoTwoVarWord f

theorem isFourColoringObstruction_def (seq : List ℕ)
    (f : BitPair → CubeColoring 2 2 (sectionTotal seq)) :
    IsFourColoringObstruction seq f ↔
      (∀ b : BitPair, ¬ IsSectionallyHomogeneous seq (f b)) ∧
        ¬ HasHomoTwoVarWord f := by rfl

/-- Monotone inclusion between `u₀` and `u₁` (`u₀ ≤ u₁` coordinatewise as `{0, 1}`-vectors) allows
realizing `(u₀, u₀, u₁, u₁)` by a `[0, 2]`-word using `x₀` on `u₁ \ u₀` and constants elsewhere. -/
theorem exists_zeroTwoWord_of_le_first {N : ℕ} (u₀ u₁ : Fin N → Fin 2) (hle : ∀ t, u₀ t ≤ u₁ t) :
    ∃ v : FinVarWord 2, IsZeroTwoVarWord N v ∧
      evalZeroTwoWord v bp00 = u₀ ∧
      evalZeroTwoWord v bp01 = u₀ ∧
      evalZeroTwoWord v bp10 = u₁ ∧
      evalZeroTwoWord v bp11 = u₁ := by
  let v : FinVarWord 2 := List.ofFn fun t : Fin N =>
    if u₀ t = u₁ t then Sum.inl (u₀ t) else Sum.inr 0
  have hvlen : v.length = N := List.length_ofFn
  have hv : IsZeroTwoVarWord N v := ⟨hvlen, fun t ht m hvt => by
    have ht' : t < N := by rw [← hvlen]; exact ht
    simp only [v, List.getElem_ofFn] at hvt
    by_cases h : u₀ ⟨t, ht'⟩ = u₁ ⟨t, ht'⟩
    · rw [ite_eq_left h] at hvt; cases hvt
    · rw [ite_eq_right h] at hvt; cases hvt; exact Nat.zero_lt_two⟩
  have hcoord : ∀ b : BitPair, ∀ t : Fin N,
      evalZeroTwoWord v b t = if u₀ t = u₁ t then u₀ t else b 0 := fun b t => by
    have hvt : v[t.val]? = some (if u₀ t = u₁ t then Sum.inl (u₀ t) else Sum.inr 0) := by
      simp [v]
    simp only [evalZeroTwoWord, hvt]
    split_ifs <;> rfl
  refine ⟨v, hv, ?_, ?_, ?_, ?_⟩
  · funext t; rw [hcoord]
    split_ifs with heq
    · rfl
    · have h0 := (u₀ t).isLt; have h1 := (u₁ t).isLt; have hle' := hle t
      have hne : (u₀ t).val ≠ (u₁ t).val := fun h => heq (Fin.ext h)
      ext; simp [bp00]; omega
  · funext t; rw [hcoord]
    split_ifs with heq
    · rfl
    · have h0 := (u₀ t).isLt; have h1 := (u₁ t).isLt; have hle' := hle t
      have hne : (u₀ t).val ≠ (u₁ t).val := fun h => heq (Fin.ext h)
      ext; simp [bp01]; omega
  · funext t; rw [hcoord]
    split_ifs with heq
    · exact heq
    · have h0 := (u₀ t).isLt; have h1 := (u₁ t).isLt; have hle' := hle t
      have hne : (u₀ t).val ≠ (u₁ t).val := fun h => heq (Fin.ext h)
      ext; simp [bp10]; omega
  · funext t; rw [hcoord]
    split_ifs with heq
    · exact heq
    · have h0 := (u₀ t).isLt; have h1 := (u₁ t).isLt; have hle' := hle t
      have hne : (u₀ t).val ≠ (u₁ t).val := fun h => heq (Fin.ext h)
      ext; simp [bp11]; omega

/-- Any quadruple `(0, a₀, a₁, a₀ ∪ a₁)` with `BitDisjoint a₀ a₁` is realized by a `[0, 2]`-variable
word. -/
theorem exists_zeroTwoWord_of_disjoint_union {N : ℕ}
    (u₀₁ u₁₀ : Fin N → Fin 2) (hdisj : BitDisjoint u₀₁ u₁₀) :
    ∃ v : FinVarWord 2, IsZeroTwoVarWord N v ∧
      evalZeroTwoWord (N := N) v bp00 = (fun _ => 0) ∧
      evalZeroTwoWord (N := N) v bp01 = u₀₁ ∧
      evalZeroTwoWord (N := N) v bp10 = u₁₀ ∧
      evalZeroTwoWord (N := N) v bp11 = bitUnion u₀₁ u₁₀ := by
  let v : FinVarWord 2 := List.ofFn fun t : Fin N =>
    if u₀₁ t = 1 then Sum.inr 1 else if u₁₀ t = 1 then Sum.inr 0 else Sum.inl 0
  have hvlen : v.length = N := List.length_ofFn
  have hv : IsZeroTwoVarWord N v := ⟨hvlen, fun t ht m hvt => by
    have ht' : t < N := by rw [← hvlen]; exact ht
    simp only [v, List.getElem_ofFn] at hvt
    split_ifs at hvt <;> cases hvt <;> decide⟩
  refine ⟨v, hv, ?_, ?_, ?_, ?_⟩
  · funext t
    have hvt : v[t.val]? = some (if u₀₁ t = 1 then Sum.inr 1
      else if u₁₀ t = 1 then Sum.inr 0 else Sum.inl 0) := by simp [v]
    simp only [evalZeroTwoWord, hvt]
    split_ifs <;> rfl
  · funext t
    have hvt : v[t.val]? = some (if u₀₁ t = 1 then Sum.inr 1
      else if u₁₀ t = 1 then Sum.inr 0 else Sum.inl 0) := by simp [v]
    simp only [evalZeroTwoWord, hvt]
    by_cases h1 : u₀₁ t = 1
    · rw [ite_eq_left h1, h1]; rfl
    · rw [ite_eq_right h1]
      have h0 : u₀₁ t = 0 := by have := (u₀₁ t).isLt; ext; omega
      split_ifs <;> simp [h0, bp01]
  · funext t
    have hvt : v[t.val]? = some (if u₀₁ t = 1 then Sum.inr 1
      else if u₁₀ t = 1 then Sum.inr 0 else Sum.inl 0) := by simp [v]
    simp only [evalZeroTwoWord, hvt]
    by_cases h1 : u₀₁ t = 1
    · rw [ite_eq_left h1]
      have h2 : u₁₀ t = 0 := by
        have hnot := hdisj t
        have := (u₁₀ t).isLt
        by_contra hne; exact hnot ⟨h1, by ext; omega⟩
      simp [h2, bp10]
    · rw [ite_eq_right h1]
      by_cases h2 : u₁₀ t = 1
      · rw [ite_eq_left h2, h2]; rfl
      · rw [ite_eq_right h2]
        have := (u₁₀ t).isLt
        ext; change 0 = (u₁₀ t).val; omega
  · funext t
    have hvt : v[t.val]? = some (if u₀₁ t = 1 then Sum.inr 1
      else if u₁₀ t = 1 then Sum.inr 0 else Sum.inl 0) := by simp [v]
    simp only [evalZeroTwoWord, hvt]
    by_cases h1 : u₀₁ t = 1
    · rw [ite_eq_left h1]
      have hmax : max (u₀₁ t) (u₁₀ t) = 1 := by
        rw [h1]; ext; have := (u₁₀ t).isLt; simp; omega
      exact hmax.symm
    · rw [ite_eq_right h1]
      by_cases h2 : u₁₀ t = 1
      · rw [ite_eq_left h2]
        have hmax : max (u₀₁ t) (u₁₀ t) = 1 := by
          rw [h2]; ext; have := (u₀₁ t).isLt; simp; omega
        exact hmax.symm
      · rw [ite_eq_right h2]
        have h01 : u₀₁ t = 0 := by have := (u₀₁ t).isLt; ext; omega
        have h10 : u₁₀ t = 0 := by have := (u₁₀ t).isLt; ext; omega
        simp [bitUnion, h01, h10]

theorem exists_zeroTwoWord_of_disjoint_union_swap {N : ℕ}
    (u₀₁ u₁₀ : Fin N → Fin 2) (hdisj : BitDisjoint u₀₁ u₁₀) :
    ∃ v : FinVarWord 2, IsZeroTwoVarWord N v ∧
      evalZeroTwoWord (N := N) v bp00 = (fun _ => 0) ∧
      evalZeroTwoWord (N := N) v bp01 = u₁₀ ∧
      evalZeroTwoWord (N := N) v bp10 = u₀₁ ∧
      evalZeroTwoWord (N := N) v bp11 = bitUnion u₀₁ u₁₀ := by
  obtain ⟨v, hv, h0, h1, h2, h3⟩ :=
    exists_zeroTwoWord_of_disjoint_union u₁₀ u₀₁ (bitDisjoint_symm hdisj)
  refine ⟨v, hv, h0, h1, h2, ?_⟩
  rw [h3]; funext t; simp [bitUnion, max_comm]

theorem hasHomoTwoVarWord_of_eq {N : ℕ} {f : BitPair → CubeColoring 2 2 N}
    {v : FinVarWord 2} (hv : IsZeroTwoVarWord N v)
    (hconst : ∀ b : BitPair, f b (evalZeroTwoWord v b) = f bp00 (evalZeroTwoWord v bp00)) :
    HasHomoTwoVarWord f :=
  ⟨v, hv, fun b₁ b₂ => (hconst b₁).trans (hconst b₂).symm⟩

theorem hasHomoTwoVarWord_of_eq_val {N : ℕ} {f : BitPair → CubeColoring 2 2 N}
    {v : FinVarWord 2} (hv : IsZeroTwoVarWord N v) (col : Fin 2)
    (h00 : f bp00 (evalZeroTwoWord v bp00) = col)
    (h01 : f bp01 (evalZeroTwoWord v bp01) = col)
    (h10 : f bp10 (evalZeroTwoWord v bp10) = col)
    (h11 : f bp11 (evalZeroTwoWord v bp11) = col) :
    HasHomoTwoVarWord f := by
  refine hasHomoTwoVarWord_of_eq hv fun b => ?_
  rcases bitPair_cases b with rfl | rfl | rfl | rfl <;> simp [h00, h01, h10, h11]

/-! ### Explicit subsequence-depth hierarchy ("sufficiently long") -/

/-- Index list `J` extracts a strictly increasing subsequence of `seq`. -/
def SubseqIndices (seq J : List ℕ) : Prop :=
  J.Pairwise (· < ·) ∧ ∀ i ∈ J, i < seq.length

theorem subseqIndices_intro {seq J : List ℕ} (hpw : J.Pairwise (· < ·))
    (hlt : ∀ i ∈ J, i < seq.length) : SubseqIndices seq J := ⟨hpw, hlt⟩

theorem SubseqIndices.pairwise {seq J : List ℕ} (h : SubseqIndices seq J) : J.Pairwise (· < ·) :=
  h.1

theorem SubseqIndices.lt_length {seq J : List ℕ} (h : SubseqIndices seq J) {i : ℕ} (hi : i ∈ J) :
    i < seq.length := h.2 i hi

/-- Subsequence of `seq` at indices `J`. -/
def subseqAt (seq J : List ℕ) : List ℕ :=
  J.map fun i => seq.getD i 0

theorem subseqAt_length (seq J : List ℕ) : (subseqAt seq J).length = J.length :=
  List.length_map _

theorem subseqAt_getElem (seq J : List ℕ) (hJ : SubseqIndices seq J) {k : ℕ}
    (hk : k < (subseqAt seq J).length) :
    (subseqAt seq J)[k]'hk = seq[J[k]'(by rw [← subseqAt_length seq J]; exact hk)]'(
      hJ.lt_length (List.getElem_mem _)) := by
  simp [subseqAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hJ.lt_length (List.getElem_mem _))]

theorem isSubseq_subseqAt (seq J : List ℕ) (hJ : SubseqIndices seq J) :
    IsSubseq (subseqAt seq J) seq := by
  have hk_lt : ∀ k : Fin (subseqAt seq J).length, J[k.val]'(by
      rw [← subseqAt_length seq J]; exact k.isLt) < seq.length := fun k =>
    hJ.lt_length (List.getElem_mem _)
  refine (isSubseq_def _ _).mpr ⟨fun k => ⟨J[k.val]'(by
      rw [← subseqAt_length seq J]; exact k.isLt), hk_lt k⟩, fun k₁ k₂ hlt => ?_, fun k => ?_⟩
  · exact List.pairwise_iff_getElem.mp hJ.pairwise k₁.val k₂.val
      (by rw [← subseqAt_length seq J]; exact k₁.isLt)
      (by rw [← subseqAt_length seq J]; exact k₂.isLt) hlt
  · exact subseqAt_getElem seq J hJ k.isLt

/-- Explicit strictly increasing coordinate map from `sectionTotal (subseqAt seq J)` to
`sectionTotal seq`. -/
noncomputable def embedSubseqCoord (seq J : List ℕ) (hJ : SubseqIndices seq J) :
    Fin (sectionTotal (subseqAt seq J)) → Fin (sectionTotal seq) := fun j =>
  let sub := subseqAt seq J
  let h := mem_range_sectionTotal_iff_exists.mp j.isLt
  let s : ℕ := Classical.choose h
  let hs : s < sub.length := (Classical.choose_spec h).1
  let hmem : j.val ∈ sectionInterval sub s := (Classical.choose_spec h).2
  let hsJ : s < J.length := by rw [← subseqAt_length seq J]; exact hs
  let t : ℕ := sectionOffset seq (J[s]'hsJ) + (j.val - sectionOffset sub s)
  ⟨t, by
    have hlt1 := (mem_sectionInterval.mp hmem).2
    have hge1 := (mem_sectionInterval.mp hmem).1
    have hlen2 : J[s]'hsJ < seq.length := hJ.lt_length (List.getElem_mem hsJ)
    have heq_s : sub[s]'hs = seq[J[s]'hsJ]'hlen2 := subseqAt_getElem seq J hJ hs
    have hlt2 : t < sectionOffset seq (J[s]'hsJ + 1) := by
      rw [sectionOffset_succ_of_lt sub hs] at hlt1
      rw [sectionOffset_succ_of_lt seq hlen2, ← heq_s]
      omega
    exact hlt2.trans_le (sectionOffset_le_sectionTotal seq _)⟩

theorem embedSubseqCoord_mem_sectionInterval (seq J : List ℕ) (hJ : SubseqIndices seq J)
    {s : ℕ} (hs : s < (subseqAt seq J).length) {j : Fin (sectionTotal (subseqAt seq J))}
    (hj : j.val ∈ sectionInterval (subseqAt seq J) s) :
    let hsJ : s < J.length := by rw [← subseqAt_length seq J]; exact hs
    (embedSubseqCoord seq J hJ j).val =
      sectionOffset seq (J[s]'hsJ) + (j.val - sectionOffset (subseqAt seq J) s) ∧
    (embedSubseqCoord seq J hJ j).val ∈ sectionInterval seq (J[s]'hsJ) := by
  intro hsJ
  let sub := subseqAt seq J
  let s' := Classical.choose (mem_range_sectionTotal_iff_exists.mp j.isLt)
  have hs'_spec := Classical.choose_spec (mem_range_sectionTotal_iff_exists.mp j.isLt)
  have hs_eq : s' = s := by
    by_contra hne
    exact (Finset.disjoint_left.mp (sectionInterval_disjoint hne) hs'_spec.2 hj).elim
  dsimp only [embedSubseqCoord]
  have hcoord : sectionOffset seq (J[s']'(by rw [← subseqAt_length seq J]; exact hs'_spec.1)) +
      (j.val - sectionOffset sub s') =
      sectionOffset seq (J[s]'hsJ) + (j.val - sectionOffset sub s) := by
    subst hs_eq; rfl
  rw [hcoord]
  have hlen2 : J[s]'hsJ < seq.length := hJ.lt_length (List.getElem_mem hsJ)
  have heq_s : sub[s]'hs = seq[J[s]'hsJ]'hlen2 := subseqAt_getElem seq J hJ hs
  refine ⟨rfl, mem_sectionInterval.mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
  have hlt1 := (mem_sectionInterval.mp hj).2
  have hge1 := (mem_sectionInterval.mp hj).1
  have hs1 : sectionOffset sub (s + 1) = sectionOffset sub s + sub[s] :=
    sectionOffset_succ_of_lt sub hs
  have hs2 : sectionOffset seq (J[s]'hsJ + 1) = sectionOffset seq (J[s]'hsJ) + seq[J[s]'hsJ] :=
    sectionOffset_succ_of_lt seq hlen2
  dsimp only [sub] at hlt1 hge1 heq_s hs1 ⊢
  rw [hs1] at hlt1
  rw [hs2, ← heq_s]
  omega

theorem embedSubseqCoord_strictMono (seq J : List ℕ) (hJ : SubseqIndices seq J) :
    StrictMono (embedSubseqCoord seq J hJ) := by
  intro j₁ j₂ hj_lt
  let sub := subseqAt seq J
  obtain ⟨s₁, hs₁, hmem₁⟩ := mem_range_sectionTotal_iff_exists.mp j₁.isLt
  obtain ⟨s₂, hs₂, hmem₂⟩ := mem_range_sectionTotal_iff_exists.mp j₂.isLt
  obtain ⟨heq₁, hin₁⟩ := embedSubseqCoord_mem_sectionInterval seq J hJ hs₁ hmem₁
  obtain ⟨heq₂, hin₂⟩ := embedSubseqCoord_mem_sectionInterval seq J hJ hs₂ hmem₂
  change (embedSubseqCoord seq J hJ j₁).val < (embedSubseqCoord seq J hJ j₂).val
  have hle_s : s₁ ≤ s₂ := by
    by_contra! hgt
    have hj_ge := (mem_sectionInterval.mp hmem₁).1
    have hj_lt2 := (mem_sectionInterval.mp hmem₂).2
    have hle := sectionOffset_le_of_le sub (Nat.succ_le_of_lt hgt)
    exact ((hj_lt2.trans_le (hle.trans hj_ge)).trans hj_lt).false
  rcases hle_s.eq_or_lt with rfl | hslt
  · have hge₁ := (mem_sectionInterval.mp hmem₁).1
    have hge₂ := (mem_sectionInterval.mp hmem₂).1
    rw [heq₁, heq₂]
    have hjv : j₁.val < j₂.val := hj_lt
    omega
  · have hs₁J : s₁ < J.length := by rw [← subseqAt_length seq J]; exact hs₁
    have hs₂J : s₂ < J.length := by rw [← subseqAt_length seq J]; exact hs₂
    have hidx_lt : J[s₁]'hs₁J < J[s₂]'hs₂J :=
      List.pairwise_iff_getElem.mp hJ.pairwise s₁ s₂ hs₁J hs₂J hslt
    have h1 := (mem_sectionInterval.mp hin₁).2
    have h2 := (mem_sectionInterval.mp hin₂).1
    exact h1.trans_le ((sectionOffset_le_of_le seq (Nat.succ_le_of_lt hidx_lt)).trans h2)

/-- Embedding a vector from `Fin (sectionTotal (subseqAt seq J)) → Fin 2` into
`Fin (sectionTotal seq) → Fin 2` using a fixed background vector `base` on coordinates outside
the sections indexed by `J`. -/
noncomputable def embedSubseqVec (seq J : List ℕ) (hJ : SubseqIndices seq J)
    (base : Fin (sectionTotal seq) → Fin 2)
    (a : Fin (sectionTotal (subseqAt seq J)) → Fin 2) :
    Fin (sectionTotal seq) → Fin 2 := fun t =>
  if h : ∃ j : Fin (sectionTotal (subseqAt seq J)), embedSubseqCoord seq J hJ j = t then
    a (Classical.choose h)
  else base t

theorem embedSubseqVec_apply_coord {seq J : List ℕ} (hJ : SubseqIndices seq J)
    (base : Fin (sectionTotal seq) → Fin 2)
    (a : Fin (sectionTotal (subseqAt seq J)) → Fin 2)
    (j : Fin (sectionTotal (subseqAt seq J))) :
    embedSubseqVec seq J hJ base a (embedSubseqCoord seq J hJ j) = a j := by
  have h : ∃ j', embedSubseqCoord seq J hJ j' = embedSubseqCoord seq J hJ j := ⟨j, rfl⟩
  dsimp only [embedSubseqVec]
  rw [dite_eq_left h]
  exact congrArg a ((embedSubseqCoord_strictMono seq J hJ).injective (Classical.choose_spec h))

theorem embedSubseqVec_apply_not_mem {seq J : List ℕ} (hJ : SubseqIndices seq J)
    (base : Fin (sectionTotal seq) → Fin 2)
    (a : Fin (sectionTotal (subseqAt seq J)) → Fin 2)
    {t : Fin (sectionTotal seq)} (ht : ∀ j, embedSubseqCoord seq J hJ j ≠ t) :
    embedSubseqVec seq J hJ base a t = base t := by
  have hno : ¬ ∃ j, embedSubseqCoord seq J hJ j = t := fun ⟨j, hj⟩ => ht j hj
  dsimp only [embedSubseqVec]
  rw [dite_eq_right hno]

theorem embedSubseqVec_mem_sectionInterval {seq J : List ℕ} (hJ : SubseqIndices seq J)
    (base : Fin (sectionTotal seq) → Fin 2)
    (a : Fin (sectionTotal (subseqAt seq J)) → Fin 2)
    {t : Fin (sectionTotal seq)} (ht_base : base t = 0)
    (h1 : embedSubseqVec seq J hJ base a t = 1) :
    ∃ s ∈ J, t.val ∈ sectionInterval seq s := by
  by_cases hex : ∃ j, embedSubseqCoord seq J hJ j = t
  · obtain ⟨j, rfl⟩ := hex
    obtain ⟨s, hs, hj⟩ := mem_range_sectionTotal_iff_exists.mp j.isLt
    have hsJ : s < J.length := by rw [← subseqAt_length seq J]; exact hs
    exact ⟨J[s]'hsJ, List.getElem_mem hsJ,
      (embedSubseqCoord_mem_sectionInterval seq J hJ hs hj).2⟩
  · have hno : ∀ j, embedSubseqCoord seq J hJ j ≠ t := fun j h => hex ⟨j, h⟩
    rw [embedSubseqVec_apply_not_mem hJ base a hno, ht_base] at h1
    cases h1

/-- If `seq` is not sectionally homogeneous for `f`, then restricting `f` along any subsequence
`J` via a fixed background `base` yields a coloring for which `subseqAt seq J` is not sectionally
homogeneous (generalizing `enshFin_of_isSubseq` from `0`-padding to arbitrary `base`). -/
theorem not_isSectionallyHomogeneous_embedSubseq {seq J : List ℕ} (hJ : SubseqIndices seq J)
    (base : Fin (sectionTotal seq) → Fin 2) {f : CubeColoring 2 2 (sectionTotal seq)}
    (hf : ¬ IsSectionallyHomogeneous seq f) :
    ¬ IsSectionallyHomogeneous (subseqAt seq J)
      (fun a => f (embedSubseqVec seq J hJ base a)) := by
  classical
  intro hhom
  apply hf
  let sub := subseqAt seq J
  let emb := embedSubseqCoord seq J hJ
  have hemb_strict : StrictMono emb := embedSubseqCoord_strictMono seq J hJ
  let inv : Fin (sectionTotal seq) → Option (Fin (sectionTotal sub)) := fun t =>
    if h : ∃ j : Fin (sectionTotal sub), emb j = t then some (Classical.choose h) else none
  have hinv_emb : ∀ j, inv (emb j) = some j := fun j => by
    have h : ∃ j', emb j' = emb j := ⟨j, rfl⟩
    dsimp only [inv]
    rw [dite_eq_left h]
    exact congrArg some (hemb_strict.injective (Classical.choose_spec h))
  obtain ⟨s, hs, v₁, hv₁len, hv₁range, hv₁ord, hv₁first, hmono₁⟩ :=
    (isSectionallyHomogeneousCanon_def _ _ _).mp
      ((isSectionallyHomogeneous_iff_canon (by omega) sub _).mp hhom)
  have hsJ : s < J.length := by rw [← subseqAt_length seq J]; exact hs
  let s₂ : ℕ := J[s]'hsJ
  have hs₂ : s₂ < seq.length := hJ.lt_length (List.getElem_mem hsJ)
  have hseq_eq : seq[s₂] = sub[s] := (subseqAt_getElem seq J hJ hs).symm
  let v₂ : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
    match inv t with
    | some j => v₁[j.val]'(by rw [hv₁len]; exact j.isLt)
    | none => Sum.inl (base t)
  have hv₂len : v₂.length = sectionTotal seq := List.length_ofFn
  have hv₂_sym_eq : ∀ j : Fin (sectionTotal sub),
      v₂[(emb j).val]'(by rw [hv₂len]; exact (emb j).isLt) =
        v₁[j.val]'(by rw [hv₁len]; exact j.isLt) := fun j => by
    simp [v₂, hinv_emb j]
  have hv₂_pos : ∀ m, varPosFin v₂ m =
      (fun j : Fin (sectionTotal sub) => (emb j).val) ''
        {j : Fin (sectionTotal sub) | j.val ∈ varPosFin v₁ m} := fun m => by
    ext t; simp only [mem_varPosFin, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hvt⟩
      have hinv_t : ∃ j : Fin (sectionTotal sub), emb j = ⟨t, by rw [← hv₂len]; exact ht⟩ := by
        by_contra hno
        have hnone : inv ⟨t, by rw [← hv₂len]; exact ht⟩ = none := dite_eq_right hno
        have hv₂_at : v₂[t]'ht = Sum.inl (base ⟨t, by rw [← hv₂len]; exact ht⟩) := by
          simp [v₂, hnone]
        rw [hv₂_at] at hvt; cases hvt
      obtain ⟨j, hj⟩ := hinv_t
      have hjt : (emb j).val = t := congrArg Fin.val hj
      refine ⟨j, ⟨by rw [hv₁len]; exact j.isLt, ?_⟩, hjt⟩
      have := hv₂_sym_eq j
      have hvt' : v₂[(emb j).val]'(by rw [hv₂len]; exact (emb j).isLt) = Sum.inr m := by
        simpa [hjt] using hvt
      exact this.symm.trans hvt'
    · rintro ⟨j, ⟨_, hjv⟩, rfl⟩
      exact ⟨by rw [hv₂len]; exact (emb j).isLt, (hv₂_sym_eq j).trans hjv⟩
  have hv₂_occ_iff : ∀ m, varOccursFin v₂ m ↔ varOccursFin v₁ m := fun m => by
    simp only [varOccursFin_def, hv₂_pos m, Set.Nonempty, Set.mem_image, Set.mem_ofPred_eq,
      mem_varPosFin]
    constructor
    · rintro ⟨_, ⟨j, ⟨hjlen, hjv⟩, rfl⟩⟩; exact ⟨j.val, hjlen, hjv⟩
    · rintro ⟨t, htlen, htv⟩
      have ht' : t < sectionTotal sub := by rw [← hv₁len]; exact htlen
      exact ⟨(emb ⟨t, ht'⟩).val, ⟨⟨t, ht'⟩, ⟨htlen, htv⟩, rfl⟩⟩
  have hv₂_range : occurringVarsFin v₂ = Finset.range seq[s₂] := by
    rw [hseq_eq, ← hv₁range]; ext m; simp only [mem_occurringVarsFin, hv₂_occ_iff]
  have hv₂_first_eq : ∀ m (hm : varOccursFin v₁ m),
      firstOccFin v₂ m =
        (emb ⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm⟩).val := by
    intro m hm
    have hm₂ : varOccursFin v₂ m := (hv₂_occ_iff m).mpr hm
    refine le_antisymm (firstOccFin_le_of_mem_varPosFin ?_) ?_
    · rw [hv₂_pos m]
      exact ⟨⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm⟩,
        firstOccFin_mem_varPosFin hm, rfl⟩
    · have hf₂_in : firstOccFin v₂ m ∈ varPosFin v₂ m := firstOccFin_mem_varPosFin hm₂
      rw [hv₂_pos m] at hf₂_in
      obtain ⟨j, hjpos, hjval⟩ := hf₂_in
      rw [← hjval]
      change (emb ⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm⟩).val ≤
        (emb j).val
      exact hemb_strict.monotone (firstOccFin_le_of_mem_varPosFin hjpos)
  have hv₂_ord : IsVarOrderedFin v₂ := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
    have hm₁' := (hv₂_occ_iff m₁).mp hm₁
    have hm₂' := (hv₂_occ_iff m₂).mp hm₂
    rw [hv₂_first_eq m₁ hm₁', hv₂_first_eq m₂ hm₂']
    exact hemb_strict (hv₁ord.lt hm₁' hm₂' hlt)
  have hv₂_firstSet : firstOccSetFin v₂ = sectionInterval seq s₂ := by
    ext t; simp only [mem_firstOccSetFin]
    constructor
    · rintro ⟨m, hm₂, rfl⟩
      have hm₁ := (hv₂_occ_iff m).mp hm₂
      rw [hv₂_first_eq m hm₁]
      have hmem1 : firstOccFin v₁ m ∈ sectionInterval sub s := by
        rw [← hv₁first, mem_firstOccSetFin]; exact ⟨m, hm₁, rfl⟩
      exact (embedSubseqCoord_mem_sectionInterval seq J hJ hs hmem1).2
    · intro ht
      have himg : ((sectionInterval sub s).attach.image fun p =>
          (emb ⟨p.val, Finset.mem_range.mp (sectionInterval_subset_range _ s p.prop)⟩).val) =
          sectionInterval seq s₂ := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu; rw [Finset.mem_image] at hu; obtain ⟨p, _, rfl⟩ := hu
          exact (embedSubseqCoord_mem_sectionInterval seq J hJ hs p.prop).2
        · rw [Finset.card_image_of_injOn]
          · simp [sectionInterval_card sub hs, sectionInterval_card seq hs₂, hseq_eq]
          · intro p₁ _ p₂ _ h
            exact Subtype.ext (congrArg Fin.val (hemb_strict.injective (Fin.ext h)))
      rw [← himg, Finset.mem_image] at ht
      obtain ⟨⟨u, hu_mem⟩, _, rfl⟩ := ht
      have hu_in_first : u ∈ firstOccSetFin v₁ := by rwa [hv₁first]
      obtain ⟨m, hm₁, hfirst_u⟩ := mem_firstOccSetFin.mp hu_in_first
      refine ⟨m, (hv₂_occ_iff m).mpr hm₁, ?_⟩
      rw [hv₂_first_eq m hm₁]
      have hfin : (⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm₁⟩ :
          Fin (sectionTotal sub)) =
          ⟨u, Finset.mem_range.mp (sectionInterval_subset_range _ s hu_mem)⟩ :=
        Fin.ext hfirst_u
      rw [hfin]
  have hN₁ : IsNVarWord 2 sub[s] v₁ :=
    isNVarWord_intro (by rw [hv₁range, Finset.card_range]) hv₁ord
  have hN₂ : IsNVarWord 2 seq[s₂] v₂ :=
    isNVarWord_intro (by rw [hv₂_range, Finset.card_range]) hv₂_ord
  have hemb_eval : ∀ a : Fin seq[s₂] → Fin 2,
      evalFinToCube (by omega) v₂ a =
        embedSubseqVec seq J hJ base
          (evalFinToCube (by omega) v₁ (fun i => a (i.cast hseq_eq.symm))) := by
    intro a
    funext t
    have ht_v₂ : t.val < v₂.length := by rw [hv₂len]; exact t.isLt
    cases hinv : inv t with
    | none =>
      have hno : ∀ j : Fin (sectionTotal sub), emb j ≠ t := fun j hj => by
        have := hinv_emb j; rw [hj, hinv] at this; cases this
      have hv₂_at : v₂[t.val]'ht_v₂ = Sum.inl (base t) := by simp [v₂, hinv]
      rw [evalFinToCube_of_inl (by omega) hv₂len hN₂ a t hv₂_at,
        embedSubseqVec_apply_not_mem hJ base _ hno]
    | some j =>
      have hj_emb : emb j = t := by
        have h : ∃ j', emb j' = t := by
          by_contra hno
          have : inv t = none := by dsimp only [inv]; rw [dite_eq_right hno]
          rw [this] at hinv; cases hinv
        have h' : inv t = some (Classical.choose h) := by dsimp only [inv]; rw [dite_eq_left h]
        rw [h'] at hinv
        exact (Option.some.inj hinv) ▸ Classical.choose_spec h
      have hj_v₁ : j.val < v₁.length := by rw [hv₁len]; exact j.isLt
      have hv₂_at : v₂[(emb j).val]'(by rw [hv₂len]; exact (emb j).isLt) = v₁[j.val]'hj_v₁ :=
        hv₂_sym_eq j
      subst hj_emb
      rw [embedSubseqVec_apply_coord hJ base _ j]
      cases hv₁j : v₁[j.val]'hj_v₁ with
      | inl c =>
        rw [evalFinToCube_of_inl (by omega) hv₂len hN₂ a (emb j) (hv₂_at.trans hv₁j)]
        exact (evalFinToCube_of_inl (by omega) hv₁len hN₁ _ j hv₁j).symm
      | inr m =>
        have hL :=
          evalFinToCube_of_inr_range (by omega) hv₂len hN₂ hv₂_range a (emb j) (hv₂_at.trans hv₁j)
        have hR := evalFinToCube_of_inr_range (by omega) hv₁len hN₁ hv₁range
          (fun i => a (i.cast hseq_eq.symm)) j hv₁j
        exact hL.trans (by simpa using hR.symm)
  refine isSectionallyHomogeneous_canon_intro (by omega) seq hs₂
    hv₂len hv₂_range hv₂_ord hv₂_firstSet fun a b => ?_
  rw [hemb_eval a, hemb_eval b]
  exact hmono₁ (fun i => a (i.cast hseq_eq.symm)) (fun i => b (i.cast hseq_eq.symm))

/-- Embedding along `J` with background `base` also preserves `¬ HasHomoTwoVarWord`. -/
theorem not_hasHomoTwoVarWord_embedSubseq {seq J : List ℕ} (hJ : SubseqIndices seq J)
    (base : Fin (sectionTotal seq) → Fin 2)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : ¬ HasHomoTwoVarWord f) :
    ¬ HasHomoTwoVarWord (fun b a => f b (embedSubseqVec seq J hJ base a)) := by
  classical
  rintro ⟨v₁, hv₁, hconst⟩
  apply hf
  let sub := subseqAt seq J
  let emb := embedSubseqCoord seq J hJ
  have hemb_strict : StrictMono emb := embedSubseqCoord_strictMono seq J hJ
  let inv : Fin (sectionTotal seq) → Option (Fin (sectionTotal sub)) := fun t =>
    if h : ∃ j : Fin (sectionTotal sub), emb j = t then some (Classical.choose h) else none
  have hinv_emb : ∀ j, inv (emb j) = some j := fun j => by
    have h : ∃ j', emb j' = emb j := ⟨j, rfl⟩
    dsimp only [inv]
    rw [dite_eq_left h]
    exact congrArg some (hemb_strict.injective (Classical.choose_spec h))
  let v₂ : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
    match inv t with
    | some j => v₁[j.val]'(by rw [hv₁.1]; exact j.isLt)
    | none => Sum.inl (base t)
  have hv₂len : v₂.length = sectionTotal seq := List.length_ofFn
  have hv₂ : IsZeroTwoVarWord (sectionTotal seq) v₂ := ⟨hv₂len, fun t ht m hvt => by
    have ht' : t < sectionTotal seq := by rw [← hv₂len]; exact ht
    simp only [v₂, List.getElem_ofFn] at hvt
    cases hinv : inv ⟨t, ht'⟩ with
    | none => rw [hinv] at hvt; cases hvt
    | some j =>
      rw [hinv] at hvt
      exact hv₁.2 j.val (by rw [hv₁.1]; exact j.isLt) m hvt⟩
  have heval_eq : ∀ b : BitPair,
      evalZeroTwoWord v₂ b = embedSubseqVec seq J hJ base (evalZeroTwoWord v₁ b) := fun b => by
    funext t
    have ht_v₂ : v₂[t.val]? = some (match inv t with
        | some j => v₁[j.val]'(by rw [hv₁.1]; exact j.isLt)
        | none => Sum.inl (base t)) := by simp [v₂]
    simp only [evalZeroTwoWord, ht_v₂]
    cases hinv : inv t with
    | none =>
      have hno : ∀ j : Fin (sectionTotal sub), emb j ≠ t := fun j hj => by
        have := hinv_emb j; rw [hj, hinv] at this; cases this
      rw [embedSubseqVec_apply_not_mem hJ base _ hno]
    | some j =>
      have hj_emb : emb j = t := by
        have h : ∃ j', emb j' = t := by
          by_contra hno
          have : inv t = none := by dsimp only [inv]; rw [dite_eq_right hno]
          rw [this] at hinv; cases hinv
        have h' : inv t = some (Classical.choose h) := by dsimp only [inv]; rw [dite_eq_left h]
        rw [h'] at hinv
        exact (Option.some.inj hinv) ▸ Classical.choose_spec h
      rw [← hj_emb, embedSubseqVec_apply_coord hJ base _ j]
      have hj_v₁ : v₁[j.val]? = some (v₁[j.val]'(by rw [hv₁.1]; exact j.isLt)) :=
        List.getElem?_eq_getElem (by rw [hv₁.1]; exact j.isLt)
      simp only [evalZeroTwoWord, hj_v₁]
  refine ⟨v₂, hv₂, fun b₁ b₂ => ?_⟩
  rw [heval_eq b₁, heval_eq b₂]
  exact hconst b₁ b₂

theorem isFourColoringObstruction_embedSubseq {seq J : List ℕ} (hJ : SubseqIndices seq J)
    (base : Fin (sectionTotal seq) → Fin 2)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) :
    IsFourColoringObstruction (subseqAt seq J)
      (fun b a => f b (embedSubseqVec seq J hJ base a)) :=
  ⟨fun b => not_isSectionallyHomogeneous_embedSubseq hJ base (hf.1 b),
    not_hasHomoTwoVarWord_embedSubseq hJ base hf.2⟩

/-- Any section of length `0` makes a sequence trivially sectionally homogeneous for every coloring;
contrapositively, `¬ IsSectionallyHomogeneous seq f` guarantees every section has positive length.
-/
theorem pos_of_not_isSectionallyHomogeneous {k : ℕ} {seq : List ℕ}
    {f : CubeColoring 2 k (sectionTotal seq)}
    (hf : ¬ IsSectionallyHomogeneous seq f) {s : ℕ} (hs : s < seq.length) :
    0 < seq[s] := by
  by_contra! h0
  have hzero : seq[s] = 0 := Nat.eq_zero_of_le_zero h0
  apply hf
  let v : FinVarWord 2 := List.replicate (sectionTotal seq) (Sum.inl 0)
  have hvlen : v.length = sectionTotal seq := List.length_replicate
  have hv_occ : ∀ m, ¬ varOccursFin v m := fun m hm => by
    rw [varOccursFin_iff_mem] at hm
    rcases List.mem_replicate.mp hm with ⟨_, h⟩
    cases h
  have hv_range : occurringVarsFin v = Finset.range seq[s] := by
    rw [hzero, Finset.range_zero]; ext m
    simp [mem_occurringVarsFin, varOccursFin_iff_mem, v]
  have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m _ hm =>
    (hv_occ m hm).elim
  have hv_first : firstOccSetFin v = sectionInterval seq s := by
    ext t; simp only [mem_firstOccSetFin, mem_sectionInterval, sectionOffset_succ_of_lt seq hs,
      hzero]
    exact ⟨fun ⟨m, hm, _⟩ => (hv_occ m hm).elim, fun ⟨h1, h2⟩ => by omega⟩
  exact isSectionallyHomogeneous_canon_intro (by omega) seq hs hvlen hv_range hv_ord hv_first
    fun a b => by
      have ha : a = b := funext fun i => Fin.elim0 (i.cast hzero)
      rw [ha]

/-! ### Family-to-homogeneous builders -/

theorem subseqIndices_range_drop (seq : List ℕ) (k : ℕ) :
    SubseqIndices seq ((List.range seq.length).drop k) :=
  ⟨List.pairwise_lt_range.drop, fun _ hi =>
    List.mem_range.mp (List.mem_of_mem_drop hi)⟩

theorem subseqAt_range_drop (seq : List ℕ) (k : ℕ) :
    subseqAt seq ((List.range seq.length).drop k) = seq.drop k := by
  apply List.ext_getElem
  · simp [subseqAt_length]
  · intro i h1 h2
    have h1' : i < (subseqAt seq ((List.range seq.length).drop k)).length := h1
    rw [subseqAt_getElem seq ((List.range seq.length).drop k)
      (subseqIndices_range_drop seq k) h1']
    simp

theorem subseqIndices_range_take (seq : List ℕ) (k : ℕ) :
    SubseqIndices seq ((List.range seq.length).take k) :=
  ⟨List.pairwise_lt_range.take, fun _ hi =>
    List.mem_range.mp (List.mem_of_mem_take hi)⟩

theorem subseqAt_range_take (seq : List ℕ) (k : ℕ) :
    subseqAt seq ((List.range seq.length).take k) = seq.take k := by
  apply List.ext_getElem
  · simp [subseqAt_length]
  · intro i h1 h2
    have h1' : i < (subseqAt seq ((List.range seq.length).take k)).length := h1
    rw [subseqAt_getElem seq ((List.range seq.length).take k)
      (subseqIndices_range_take seq k) h1']
    simp

/-- Given `a₀` supported in `N₀` (zero outside `sectionInterval seq 0`), pass from `seq` to
`seq.drop 1` fixing `a₀` on the first section `seq[0]`. This preserves `IsFourColoringObstruction`
and any pointwise relation among `f b`. -/
theorem exists_tail_obstruction_with_zero_color {seq : List ℕ} (hs0 : 0 < seq.length)
    {f : BitPair → CubeColoring 2 2 (sectionTotal seq)}
    (hf : IsFourColoringObstruction seq f) (b₀ : BitPair) (col : Fin 2) :
    ∃ (base : Fin (sectionTotal seq) → Fin 2),
      (∀ t, seq[0] ≤ t.val → base t = 0) ∧
      (let J := (List.range seq.length).drop 1
       let hJ := subseqIndices_range_drop seq 1
       let f' : BitPair → CubeColoring 2 2 (sectionTotal (subseqAt seq J)) :=
         fun b a => f b (embedSubseqVec seq J hJ base a)
       IsFourColoringObstruction (subseqAt seq J) f' ∧
       f' b₀ (fun _ => 0) = col ∧
       ∀ a : Fin (sectionTotal (subseqAt seq J)) → Fin 2,
         ∃ A : Fin (sectionTotal seq) → Fin 2, ∀ b : BitPair, f' b a = f b A) := by
  classical
  have hcol : ∃ u : Fin seq[0] → Fin 2,
      let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
        if ht : t.val < seq[0] then Sum.inr t.val else Sum.inl 0
      f b₀ (evalFinToCube (by omega) v u) = col := by
    let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
      if ht : t.val < seq[0] then Sum.inr t.val else Sum.inl 0
    have hvlen : v.length = sectionTotal seq := List.length_ofFn
    have hv_occ : ∀ m, varOccursFin v m ↔ m < seq[0] := fun m => by
      simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
      constructor
      · rintro ⟨t, ht⟩
        split_ifs at ht with h
        exact Sum.inr.inj ht ▸ h
      · intro hm
        have hmtot : m < sectionTotal seq := by
          have := sectionOffset_le_sectionTotal seq 1
          rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero] at this
          omega
        exact ⟨⟨m, hmtot⟩, by simp only [dite_eq_left hm]⟩
    have hv_range : occurringVarsFin v = Finset.range seq[0] := by
      ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
    have hv_first : ∀ m (hm : m < seq[0]), firstOccFin v m = m := fun m hm => by
      have hm_occ : varOccursFin v m := (hv_occ m).mpr hm
      have hmtot : m < sectionTotal seq := by
        have := sectionOffset_le_sectionTotal seq 1
        rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero] at this
        omega
      refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro
        (by rw [hvlen]; exact hmtot) (by simp [v, hm]))) ?_
      have hf' := firstOccFin_mem_varPosFin hm_occ
      have hfget := varPosFin_getElem hf'
      simp only [v, List.getElem_ofFn] at hfget
      split_ifs at hfget with h
      exact (Sum.inr.inj hfget).symm.le
    have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
      rw [hv_first m₁ ((hv_occ m₁).mp h₁), hv_first m₂ ((hv_occ m₂).mp h₂)]; exact hlt
    have hv_firstSet : firstOccSetFin v = sectionInterval seq 0 := by
      ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
        sectionOffset_zero, sectionOffset_succ_of_lt seq hs0, Nat.zero_add]
      exact ⟨fun ⟨m, hm, ht⟩ => by rw [← ht, hv_first m hm]; exact ⟨Nat.zero_le _, hm⟩,
        fun ⟨_, ht⟩ => ⟨t, ht, hv_first t ht⟩⟩
    by_contra! hne
    apply hf.1 b₀
    refine isSectionallyHomogeneous_canon_intro (by omega) seq hs0
      hvlen hv_range hv_ord hv_firstSet fun u₁ u₂ => ?_
    have h1 : f b₀ (evalFinToCube (by omega) v u₁) = 1 - col := by
      have hv1 := (f b₀ (evalFinToCube (by omega) v u₁)).isLt
      have hc := col.isLt
      have hne1 := hne u₁
      have hval : (f b₀ (evalFinToCube (by omega) v u₁)).val ≠ col.val :=
        fun h => hne1 (Fin.ext h)
      ext; simp [Fin.sub_def]; omega
    have h2 : f b₀ (evalFinToCube (by omega) v u₂) = 1 - col := by
      have hv2 := (f b₀ (evalFinToCube (by omega) v u₂)).isLt
      have hc := col.isLt
      have hne2 := hne u₂
      have hval : (f b₀ (evalFinToCube (by omega) v u₂)).val ≠ col.val :=
        fun h => hne2 (Fin.ext h)
      ext; simp [Fin.sub_def]; omega
    exact h1.trans h2.symm
  obtain ⟨u, hu⟩ := hcol
  let base : Fin (sectionTotal seq) → Fin 2 := fun t =>
    if ht : t.val < seq[0] then u ⟨t.val, ht⟩ else 0
  have hbase_ge : ∀ t : Fin (sectionTotal seq), seq[0] ≤ t.val → base t = 0 := fun t ht => by
    dsimp only [base]; rw [dite_eq_right (by omega)]
  let J := (List.range seq.length).drop 1
  have hJ := subseqIndices_range_drop seq 1
  refine ⟨base, hbase_ge, isFourColoringObstruction_embedSubseq hJ base hf, ?_,
    fun a => ⟨embedSubseqVec seq J hJ base a, fun _ => rfl⟩⟩
  have heq : embedSubseqVec seq J hJ base (fun _ => 0) =
      evalFinToCube (by omega)
        (List.ofFn fun t : Fin (sectionTotal seq) =>
          if ht : t.val < seq[0] then Sum.inr t.val else Sum.inl 0) u := by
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
    have hN : IsNVarWord 2 seq[0] v :=
      isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
    funext t
    by_cases hex : ∃ j, embedSubseqCoord seq J hJ j = t
    · obtain ⟨j, rfl⟩ := hex
      rw [embedSubseqVec_apply_coord hJ base (fun _ => 0) j]
      obtain ⟨s, hs, hj⟩ := mem_range_sectionTotal_iff_exists.mp j.isLt
      have hsJ : s < J.length := by rw [← subseqAt_length seq J]; exact hs
      have hmem := (embedSubseqCoord_mem_sectionInterval seq J hJ hs hj).2
      have hJ_pos : 1 ≤ J[s]'hsJ := by
        have hJ_val : J[s]'hsJ = 1 + s := by simp [J]
        omega
      have hge_s0 : seq[0] ≤ (embedSubseqCoord seq J hJ j).val := by
        have h1 := (mem_sectionInterval.mp hmem).1
        have hle := sectionOffset_le_of_le seq hJ_pos
        rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at hle
        exact hle.trans h1
      have hvt : v[(embedSubseqCoord seq J hJ j).val]'(
          by rw [hvlen]; exact (embedSubseqCoord seq J hJ j).isLt) = Sum.inl 0 := by
        simp [v, Nat.not_lt.mpr hge_s0]
      exact (evalFinToCube_of_inl (by omega) hvlen hN u _ hvt).symm
    · have hno : ∀ j, embedSubseqCoord seq J hJ j ≠ t := fun j h => hex ⟨j, h⟩
      rw [embedSubseqVec_apply_not_mem hJ base (fun _ => 0) hno]
      by_cases ht : t.val < seq[0]
      · have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inr t.val := by
          simp [v, ht]
        rw [evalFinToCube_of_inr_range (by omega) hvlen hN hv_range u t hvt]
        simp [base, ht]
      · have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inl 0 := by
          simp [v, ht]
        rw [evalFinToCube_of_inl (by omega) hvlen hN u t hvt]
        simp [base, ht]
  dsimp only []
  rw [heq]; exact hu

/-- Family-to-homogeneous disjoint-union builder: given disjoint vectors
`a : Fin (seq[0] + seq[1]) → (Fin (sectionTotal seq) → Fin 2)` such that
`∀ t < seq[0] + seq[1], a m t = 1 ↔ t = m`, if `f (bitUnionFinset I a) = col` for every
nonempty `I`, then `seq` is sectionally homogeneous for `f` on section `1`. -/
theorem isSectionallyHomogeneous_of_disjoint_union_family {k : ℕ} {seq : List ℕ}
    (hs1 : 1 < seq.length) (hn0 : 0 < seq[0]) (hn1 : 0 < seq[1])
    {f : CubeColoring 2 k (sectionTotal seq)}
    (a : Fin (seq[0] + seq[1]) → (Fin (sectionTotal seq) → Fin 2))
    (hmin : ∀ m : Fin (seq[0] + seq[1]), ∀ t : Fin (sectionTotal seq),
      t.val < seq[0] + seq[1] → (a m t = 1 ↔ t.val = m.val))
    (hdisj : ∀ m₁ m₂ : Fin (seq[0] + seq[1]), m₁ ≠ m₂ → BitDisjoint (a m₁) (a m₂))
    (col : Fin k)
    (hmono : ∀ I : Finset (Fin (seq[0] + seq[1])), I.Nonempty → f (bitUnionFinset I a) = col) :
    IsSectionallyHomogeneous seq f := by
  classical
  let m₀ : Fin (seq[0] + seq[1]) := ⟨0, by omega⟩
  let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
    if h : ∃ r : Fin seq[1], a ⟨seq[0] + r.val, by omega⟩ t = 1 then
      Sum.inr (Classical.choose h).val
    else if a m₀ t = 1 then Sum.inl 1 else Sum.inl 0
  have hvlen : v.length = sectionTotal seq := List.length_ofFn
  have hv_at_var : ∀ (r : Fin seq[1]) (t : Fin (sectionTotal seq)),
      a ⟨seq[0] + r.val, by omega⟩ t = 1 → v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inr r.val :=
    fun r t hat => by
      have hex : ∃ r' : Fin seq[1], a ⟨seq[0] + r'.val, by omega⟩ t = 1 := ⟨r, hat⟩
      simp only [v, List.getElem_ofFn, dite_eq_left hex, Sum.inr.injEq]
      by_contra hne
      have hne_fin : (⟨seq[0] + (Classical.choose hex).val, by omega⟩ :
          Fin (seq[0] + seq[1])) ≠ ⟨seq[0] + r.val, by omega⟩ := fun h =>
        hne (by have := congrArg Fin.val h; dsimp only at this; omega)
      exact hdisj _ _ hne_fin t ⟨Classical.choose_spec hex, hat⟩
  have hv_occ : ∀ r, varOccursFin v r ↔ r < seq[1] := fun r => by
    simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht with hex
      exact Sum.inr.inj ht ▸ (Classical.choose hex).isLt
    · intro hr
      have hrtot : seq[0] + r < sectionTotal seq := by
        have hle := sectionOffset_le_sectionTotal seq 2
        rw [sectionOffset_succ_of_lt seq hs1, sectionOffset_succ_of_lt seq (by omega),
          sectionOffset_zero, Nat.zero_add] at hle
        omega
      have ha_self : a ⟨seq[0] + r, by omega⟩ ⟨seq[0] + r, hrtot⟩ = 1 :=
        (hmin ⟨seq[0] + r, by omega⟩ ⟨seq[0] + r, hrtot⟩ (by dsimp only; omega)).mpr rfl
      have hget := hv_at_var ⟨r, hr⟩ ⟨seq[0] + r, hrtot⟩ ha_self
      simp only [v, List.getElem_ofFn] at hget
      exact ⟨⟨seq[0] + r, hrtot⟩, hget⟩
  have hv_range : occurringVarsFin v = Finset.range seq[1] := by
    ext r; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
  have hv_first : ∀ r (hr : r < seq[1]), firstOccFin v r = sectionOffset seq 1 + r := by
    intro r hr
    have hoff1 : sectionOffset seq 1 = seq[0] := by
      rw [sectionOffset_succ_of_lt seq (by omega), sectionOffset_zero, Nat.zero_add]
    rw [hoff1]
    have hrtot : seq[0] + r < sectionTotal seq := by
      have hle := sectionOffset_le_sectionTotal seq 2
      rw [sectionOffset_succ_of_lt seq hs1, hoff1] at hle
      omega
    have ha_self : a ⟨seq[0] + r, by omega⟩ ⟨seq[0] + r, hrtot⟩ = 1 :=
      (hmin ⟨seq[0] + r, by omega⟩ ⟨seq[0] + r, hrtot⟩ (by dsimp only; omega)).mpr rfl
    have hget := hv_at_var ⟨r, hr⟩ ⟨seq[0] + r, hrtot⟩ ha_self
    refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro
      (by rw [hvlen]; exact hrtot) hget)) ?_
    have hf := firstOccFin_mem_varPosFin ((hv_occ r).mpr hr)
    have hfget := varPosFin_getElem hf
    have hftot : firstOccFin v r < sectionTotal seq := by rw [← hvlen]; exact varPosFin_lt_length hf
    simp only [v, List.getElem_ofFn] at hfget
    split_ifs at hfget with hex
    have hreq : (Classical.choose hex).val = r := Sum.inr.inj hfget
    have hspec : a ⟨seq[0] + r, by omega⟩ ⟨firstOccFin v r, hftot⟩ = 1 := by
      have := Classical.choose_spec hex
      have hfin : (⟨seq[0] + (Classical.choose hex).val, by omega⟩ : Fin (seq[0] + seq[1])) =
          ⟨seq[0] + r, by omega⟩ := Fin.ext (by dsimp only; omega)
      rwa [hfin] at this
    by_contra! hlt
    have hlt_sum : firstOccFin v r < seq[0] + seq[1] := by omega
    have heq := (hmin ⟨seq[0] + r, by omega⟩ ⟨firstOccFin v r, hftot⟩ hlt_sum).mp hspec
    dsimp only at heq; omega
  have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun r₁ r₂ h₁ h₂ hlt => by
    rw [hv_first r₁ ((hv_occ r₁).mp h₁), hv_first r₂ ((hv_occ r₂).mp h₂)]; omega
  have hv_firstSet : firstOccSetFin v = sectionInterval seq 1 := by
    ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
      sectionOffset_succ_of_lt seq hs1]
    constructor
    · rintro ⟨r, hr, rfl⟩; rw [hv_first r hr]; exact ⟨Nat.le_add_right _ _, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨t - sectionOffset seq 1, by omega, by rw [hv_first _ (by omega)]; omega⟩
  have hN : IsNVarWord 2 seq[1] v :=
    isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
  have heval_union : ∀ u : Fin seq[1] → Fin 2,
      evalFinToCube (by omega) v u =
        bitUnionFinset (insert m₀ ((Finset.univ.filter fun r : Fin seq[1] => u r = 1).image
          fun r => (⟨seq[0] + r.val, by omega⟩ : Fin (seq[0] + seq[1])))) a := by
    intro u
    let I : Finset (Fin (seq[0] + seq[1])) :=
      insert m₀ ((Finset.univ.filter fun r : Fin seq[1] => u r = 1).image
        fun r => (⟨seq[0] + r.val, by omega⟩ : Fin (seq[0] + seq[1])))
    funext t
    have hvt_eq : v[t.val]'(by rw [hvlen]; exact t.isLt) =
        if h : ∃ r : Fin seq[1], a ⟨seq[0] + r.val, by omega⟩ t = 1 then
          Sum.inr (Classical.choose h).val
        else if a m₀ t = 1 then Sum.inl 1 else Sum.inl 0 := by simp [v]
    by_cases hex : ∃ r : Fin seq[1], a ⟨seq[0] + r.val, by omega⟩ t = 1
    · obtain ⟨r, hr⟩ := hex
      have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inr r.val := hv_at_var r t hr
      rw [evalFinToCube_of_inr_range (by omega) hvlen hN hv_range u t hvt]
      dsimp only [bitUnionFinset]
      by_cases hur : u r = 1
      · have hmem : (⟨seq[0] + r.val, by omega⟩ : Fin (seq[0] + seq[1])) ∈ I :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hur⟩, rfl⟩)
        rw [ite_eq_left ⟨_, hmem, hr⟩, hur]
      · have hu0 : u r = 0 := by have := (u r).isLt; ext; omega
        have hno : ¬ ∃ m ∈ I, a m t = 1 := by
          rintro ⟨m, hmI, hmat⟩
          rcases Finset.mem_insert.mp hmI with rfl | hmimg
          · have hne : m₀ ≠ ⟨seq[0] + r.val, by omega⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only [m₀] at this; omega
            exact hdisj _ _ hne t ⟨hmat, hr⟩
          · obtain ⟨r', hr'f, rfl⟩ := Finset.mem_image.mp hmimg
            have hur' : u r' = 1 := (Finset.mem_filter.mp hr'f).2
            by_cases hrr' : r' = r
            · subst hrr'; rw [hu0] at hur'; cases hur'
            · have hne : (⟨seq[0] + r'.val, by omega⟩ : Fin (seq[0] + seq[1])) ≠
                  ⟨seq[0] + r.val, by omega⟩ := fun h =>
                hrr' (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
              exact hdisj _ _ hne t ⟨hmat, hr⟩
        rw [ite_eq_right hno, hu0]
    · by_cases hm0 : a m₀ t = 1
      · have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inl 1 := by
          rw [hvt_eq, dite_eq_right hex, ite_eq_left hm0]
        rw [evalFinToCube_of_inl (by omega) hvlen hN u t hvt]
        dsimp only [bitUnionFinset]
        rw [ite_eq_left ⟨m₀, Finset.mem_insert_self _ _, hm0⟩]
      · have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inl 0 := by
          rw [hvt_eq, dite_eq_right hex, ite_eq_right hm0]
        rw [evalFinToCube_of_inl (by omega) hvlen hN u t hvt]
        dsimp only [bitUnionFinset]
        have hno : ¬ ∃ m ∈ I, a m t = 1 := by
          rintro ⟨m, hmI, hmat⟩
          rcases Finset.mem_insert.mp hmI with rfl | hmimg
          · exact hm0 hmat
          · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hmimg
            exact hex ⟨r', hmat⟩
        rw [ite_eq_right hno]
  refine isSectionallyHomogeneous_canon_intro (by omega) seq hs1
    hvlen hv_range hv_ord hv_firstSet fun u₁ u₂ => ?_
  rw [heval_union u₁, heval_union u₂, hmono _ (Finset.insert_nonempty _ _),
    hmono _ (Finset.insert_nonempty _ _)]

/-- Family-to-homogeneous relative-difference builder: given `a` and disjoint vectors
`b : Fin seq[0] → (Fin (sectionTotal seq) → Fin 2)` with `b m ⊆ a` and
`∀ t < seq[0], b m t = 1 ↔ t = m`, if `f (bitDiff a (bitUnionFinset I b)) = col` for every `I`,
then `seq` is sectionally homogeneous for `f` on section `0`. -/
theorem isSectionallyHomogeneous_of_diff_family {k : ℕ} {seq : List ℕ}
    (hs0 : 0 < seq.length)
    {f : CubeColoring 2 k (sectionTotal seq)}
    (a : Fin (sectionTotal seq) → Fin 2)
    (b : Fin seq[0] → (Fin (sectionTotal seq) → Fin 2))
    (hsub : ∀ m t, b m t = 1 → a t = 1)
    (hmin : ∀ m : Fin seq[0], ∀ t : Fin (sectionTotal seq),
      t.val < seq[0] → (b m t = 1 ↔ t.val = m.val))
    (hdisj : ∀ m₁ m₂ : Fin seq[0], m₁ ≠ m₂ → BitDisjoint (b m₁) (b m₂))
    (col : Fin k)
    (hmono : ∀ I : Finset (Fin seq[0]), f (bitDiff a (bitUnionFinset I b)) = col) :
    IsSectionallyHomogeneous seq f := by
  classical
  let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal seq) =>
    if h : ∃ m : Fin seq[0], b m t = 1 then Sum.inr (Classical.choose h).val else Sum.inl (a t)
  have hvlen : v.length = sectionTotal seq := List.length_ofFn
  have hv_at_var : ∀ (m : Fin seq[0]) (t : Fin (sectionTotal seq)),
      b m t = 1 → v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inr m.val := fun m t hbt => by
    have hex : ∃ m' : Fin seq[0], b m' t = 1 := ⟨m, hbt⟩
    simp only [v, List.getElem_ofFn, dite_eq_left hex, Sum.inr.injEq]
    by_contra hne
    exact hdisj _ _ (fun h => hne (congrArg Fin.val h)) t ⟨Classical.choose_spec hex, hbt⟩
  have hv_occ : ∀ m, varOccursFin v m ↔ m < seq[0] := fun m => by
    simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
    constructor
    · rintro ⟨t, ht⟩
      split_ifs at ht with hex
      exact Sum.inr.inj ht ▸ (Classical.choose hex).isLt
    · intro hm
      have hmtot : m < sectionTotal seq := by
        have := sectionOffset_le_sectionTotal seq 1
        rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at this
        omega
      have hb_self : b ⟨m, hm⟩ ⟨m, hmtot⟩ = 1 :=
        (hmin ⟨m, hm⟩ ⟨m, hmtot⟩ hm).mpr rfl
      have hget := hv_at_var ⟨m, hm⟩ ⟨m, hmtot⟩ hb_self
      simp only [v, List.getElem_ofFn] at hget
      exact ⟨⟨m, hmtot⟩, hget⟩
  have hv_range : occurringVarsFin v = Finset.range seq[0] := by
    ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
  have hv_first : ∀ m (hm : m < seq[0]), firstOccFin v m = sectionOffset seq 0 + m := by
    intro m hm
    rw [sectionOffset_zero, Nat.zero_add]
    have hmtot : m < sectionTotal seq := by
      have := sectionOffset_le_sectionTotal seq 1
      rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at this
      omega
    have hb_self : b ⟨m, hm⟩ ⟨m, hmtot⟩ = 1 :=
      (hmin ⟨m, hm⟩ ⟨m, hmtot⟩ hm).mpr rfl
    have hget := hv_at_var ⟨m, hm⟩ ⟨m, hmtot⟩ hb_self
    refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro
      (by rw [hvlen]; exact hmtot) hget)) ?_
    have hf := firstOccFin_mem_varPosFin ((hv_occ m).mpr hm)
    have hfget := varPosFin_getElem hf
    have hftot : firstOccFin v m < sectionTotal seq := by rw [← hvlen]; exact varPosFin_lt_length hf
    simp only [v, List.getElem_ofFn] at hfget
    split_ifs at hfget with hex
    have hmeq : (Classical.choose hex).val = m := Sum.inr.inj hfget
    have hspec : b ⟨m, hm⟩ ⟨firstOccFin v m, hftot⟩ = 1 := by
      have := Classical.choose_spec hex
      have hfin : (⟨m, hm⟩ : Fin seq[0]) = Classical.choose hex := Fin.ext hmeq.symm
      rwa [hfin]
    by_contra! hlt
    have heq := (hmin ⟨m, hm⟩ ⟨firstOccFin v m, hftot⟩ (hlt.trans hm)).mp hspec
    dsimp only at heq; omega
  have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
    rw [hv_first m₁ ((hv_occ m₁).mp h₁), hv_first m₂ ((hv_occ m₂).mp h₂)]; omega
  have hv_firstSet : firstOccSetFin v = sectionInterval seq 0 := by
    ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
      sectionOffset_zero, sectionOffset_succ_of_lt seq hs0, Nat.zero_add]
    constructor
    · rintro ⟨m, hm, rfl⟩; rw [hv_first m hm, sectionOffset_zero, Nat.zero_add]; omega
    · rintro ⟨_, ht⟩; exact ⟨t, ht, by rw [hv_first t ht, sectionOffset_zero, Nat.zero_add]⟩
  have hN : IsNVarWord 2 seq[0] v :=
    isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
  have heval_diff : ∀ u : Fin seq[0] → Fin 2,
      evalFinToCube (by omega) v u =
        bitDiff a (bitUnionFinset (Finset.univ.filter fun m : Fin seq[0] => u m = 0) b) := by
    intro u
    let I : Finset (Fin seq[0]) := Finset.univ.filter fun m : Fin seq[0] => u m = 0
    funext t
    have hvt_eq : v[t.val]'(by rw [hvlen]; exact t.isLt) =
        if h : ∃ m : Fin seq[0], b m t = 1 then
          Sum.inr (Classical.choose h).val
        else Sum.inl (a t) := by
      simp [v]
    by_cases hex : ∃ m : Fin seq[0], b m t = 1
    · obtain ⟨m, hm⟩ := hex
      have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inr m.val := hv_at_var m t hm
      rw [evalFinToCube_of_inr_range (by omega) hvlen hN hv_range u t hvt]
      have hat : a t = 1 := hsub m t hm
      by_cases hum : u m = 0
      · have hmI : m ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hum⟩
        have huni : bitUnionFinset I b t = 1 := by
          dsimp only [bitUnionFinset]; rw [ite_eq_left ⟨m, hmI, hm⟩]
        dsimp only [bitDiff]; rw [huni]
        have hneg : ¬ (a t = 1 ∧ (1 : Fin 2) = 0) := fun ⟨_, h0⟩ => by cases h0
        rw [ite_eq_right hneg, hum]
      · have hu1 : u m = 1 := by have := (u m).isLt; ext; omega
        have hno : ¬ ∃ m' ∈ I, b m' t = 1 := by
          rintro ⟨m', hm'I, hm't⟩
          have hum' : u m' = 0 := (Finset.mem_filter.mp hm'I).2
          by_cases hmm' : m' = m
          · subst hmm'; rw [hu1] at hum'; cases hum'
          · exact hdisj m' m hmm' t ⟨hm't, hm⟩
        have huni : bitUnionFinset I b t = 0 := by
          dsimp only [bitUnionFinset]; rw [ite_eq_right hno]
        dsimp only [bitDiff]; rw [huni, ite_eq_left ⟨hat, rfl⟩, hu1]
    · have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inl (a t) := by
        rw [hvt_eq, dite_eq_right hex]
      rw [evalFinToCube_of_inl (by omega) hvlen hN u t hvt]
      have hno : ¬ ∃ m' ∈ I, b m' t = 1 := fun ⟨m', _, hm't⟩ => hex ⟨m', hm't⟩
      have huni : bitUnionFinset I b t = 0 := by
        dsimp only [bitUnionFinset]; rw [ite_eq_right hno]
      dsimp only [bitDiff]; rw [huni]
      by_cases hat : a t = 1
      · rw [ite_eq_left ⟨hat, rfl⟩, hat]
      · have ha0 : a t = 0 := by have := (a t).isLt; ext; omega
        rw [ite_eq_right (fun ⟨h1, _⟩ => hat h1), ha0]
  refine isSectionallyHomogeneous_canon_intro (by omega) seq hs0
    hvlen hv_range hv_ord hv_firstSet fun u₁ u₂ => ?_
  rw [heval_diff u₁, heval_diff u₂, hmono _, hmono _]

end Papers.arxiv_2012_13588

