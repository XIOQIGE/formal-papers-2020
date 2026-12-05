module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Gates, Robert Kelvey, "Relator
   Games on Groups", arXiv:2011.08915v2, https://arxiv.org/abs/2011.08915v2, DOI:
   https://doi.org/10.5281/zenodo.10939703. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08915.Games
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Relator Avoidance and Even-Index Relator Achievement Games on Dicyclic Groups

Formalizes the dicyclic group generators, normal-form arithmetic, triangle relators, winning
strategies for Player 1 in $\mathrm{RAV}(\mathrm{Dic}_n, S)$ with both the two-generator
presentation $\{a, x\}$ and the three-generator triangle presentation $\{a, b, c\}$, and mirroring
winning strategies for Player 2 in $\mathrm{REL}(\mathrm{Dic}_n, S)$ when $n$ is even, from
Section 4 of Zachary Gates and Robert Kelvey, *Relator Games on Groups* (`arXiv:2011.08915v2`).

## Main declarations

* `Papers.arxiv_2011_08915.aGen`, `Papers.arxiv_2011_08915.xGen`,
  `Papers.arxiv_2011_08915.bGen`, `Papers.arxiv_2011_08915.cGen`,
  `Papers.arxiv_2011_08915.twoGenSet`, `Papers.arxiv_2011_08915.threeGenSet`: canonical
  generators and generating sets of `QuaternionGroup n`.
* `Papers.arxiv_2011_08915.triangleRelators`: the twelve length-three triangle relators for
  $\{a, b, c\}$.
* `Papers.arxiv_2011_08915.hasWinningStrategyRAV_dicyclic_twoGen`: Player 1 wins
  $\mathrm{RAV}(\mathrm{Dic}_n, \{a, x\})$.
* `Papers.arxiv_2011_08915.hasWinningStrategyRAV_dicyclic_threeGen`: Player 1 wins
  $\mathrm{RAV}(\mathrm{Dic}_n, \{a, b, c\})$.
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_dicyclic_twoGen_even`: Player 2 wins
  $\mathrm{REL}(\mathrm{Dic}_n, \{a, x\})$ when $n$ is even.
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_dicyclic_threeGen_even`: Player 2 wins
  $\mathrm{REL}(\mathrm{Dic}_n, \{a, b, c\})$ when $n$ is even.

## Source correspondence

* Section 4.1 normal form and presentation relations (`RelatorGames.tex:696-707`).
* Theorem 4.1 (`RelatorGames.tex:789-816`).
* Triangle presentation and Theorem 4.2 (`RelatorGames.tex:910-928`).
* Theorem 4.4 (`RelatorGames.tex:1060-1074`).
* Remark 4.5 (`RelatorGames.tex:1077-1097`).
* Theorem 4.6 (`RelatorGames.tex:1101-1105`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Generators and Normal-Form Arithmetic in `QuaternionGroup n` -/

section DicyclicGenerators

private lemma zmod_two_mul_natCast_add_self (n : ℕ) : (n : ZMod (2 * n)) + n = 0 := by
  have h : ((n : ZMod (2 * n)) + n) = ((2 * n : ℕ) : ZMod (2 * n)) := by
    rw [two_mul, Nat.cast_add]
  rw [h, ZMod.natCast_self]

private lemma zmod_two_mul_natCast_mul_two (n : ℕ) : (n : ZMod (2 * n)) * 2 = 0 := by
  rw [← add_self_eq_mul_two_zmod]
  exact zmod_two_mul_natCast_add_self n
where
  add_self_eq_mul_two_zmod (x : ZMod (2 * n)) : x + x = x * 2 := by ring

/-- The rotation generator `a = QuaternionGroup.a 1` of order `2 * n` in `QuaternionGroup n`. -/
def aGen (n : ℕ) : QuaternionGroup n := QuaternionGroup.a 1

/-- Definitional unfolding of `aGen`. -/
lemma aGen_def (n : ℕ) : aGen n = QuaternionGroup.a 1 := rfl

/-- The order-four generator `x = QuaternionGroup.xa 0` in the standard presentation
`⟨a, x | a^(2n) = x^4 = x⁻¹ a x a = 1⟩`. -/
def xGen (n : ℕ) : QuaternionGroup n := QuaternionGroup.xa 0

/-- Definitional unfolding of `xGen`. -/
lemma xGen_def (n : ℕ) : xGen n = QuaternionGroup.xa 0 := rfl

/-- The triangle-presentation generator `b = x⁻¹ = QuaternionGroup.xa n`. -/
def bGen (n : ℕ) : QuaternionGroup n := QuaternionGroup.xa n

/-- Definitional unfolding of `bGen`. -/
lemma bGen_def (n : ℕ) : bGen n = QuaternionGroup.xa n := rfl

/-- The triangle-presentation generator `c = a * x⁻¹ = a * b = QuaternionGroup.xa (n - 1)`. -/
def cGen (n : ℕ) : QuaternionGroup n := QuaternionGroup.xa ((n : ZMod (2 * n)) - 1)

/-- Definitional unfolding of `cGen`. -/
lemma cGen_def (n : ℕ) : cGen n = QuaternionGroup.xa ((n : ZMod (2 * n)) - 1) := rfl

/-- When `n ≥ 1`, `cGen n` equals `QuaternionGroup.xa ↑(n - 1 : ℕ)`. -/
lemma cGen_eq_xa_natSub {n : ℕ} [NeZero n] :
    cGen n = QuaternionGroup.xa ((n - 1 : ℕ) : ZMod (2 * n)) := by
  rw [cGen_def, Nat.cast_sub (NeZero.one_le), Nat.cast_one]

/-- The canonical two-element generating set `{a, x}` of `QuaternionGroup n`. -/
def twoGenSet (n : ℕ) : Set (QuaternionGroup n) := {aGen n, xGen n}

/-- Definitional unfolding of `twoGenSet`. -/
lemma twoGenSet_def (n : ℕ) : twoGenSet n = {aGen n, xGen n} := rfl

/-- The triangle three-element generating set `{a, b, c}` of `QuaternionGroup n`. -/
def threeGenSet (n : ℕ) : Set (QuaternionGroup n) := {aGen n, bGen n, cGen n}

/-- Definitional unfolding of `threeGenSet`. -/
lemma threeGenSet_def (n : ℕ) : threeGenSet n = {aGen n, bGen n, cGen n} := rfl

/-- `threeGenSet n` coincides with `{a 1, xa n, xa (n - 1)}`. -/
lemma threeGenSet_eq {n : ℕ} :
    threeGenSet n = {QuaternionGroup.a 1, QuaternionGroup.xa n, QuaternionGroup.xa (n - 1)} :=
  rfl

@[simp, grind =]
lemma quaternionGroup_a_inv {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.a i : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-i) := rfl

@[simp, grind =]
lemma quaternionGroup_xa_inv {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.xa i : QuaternionGroup n)⁻¹ =
      QuaternionGroup.xa ((n : ZMod (2 * n)) + i) := rfl

@[simp, grind =]
lemma aGen_inv (n : ℕ) : (aGen n)⁻¹ = QuaternionGroup.a (-1) := rfl

@[simp, grind =]
lemma xGen_inv (n : ℕ) : (xGen n)⁻¹ = bGen n := by
  simp [xGen, bGen]

@[simp, grind =]
lemma bGen_inv (n : ℕ) : (bGen n)⁻¹ = xGen n := by
  simp only [bGen, xGen, quaternionGroup_xa_inv]
  rw [zmod_two_mul_natCast_add_self]

@[simp, grind =]
lemma cGen_inv (n : ℕ) : (cGen n)⁻¹ = QuaternionGroup.xa (-1) := by
  simp only [cGen, quaternionGroup_xa_inv]
  congr 1
  calc
    (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) - 1)
        = (n : ZMod (2 * n)) + n - 1 := by ring
    _ = -1 := by rw [zmod_two_mul_natCast_add_self, zero_sub]

@[simp]
lemma aGen_pow (n k : ℕ) : (aGen n) ^ k = QuaternionGroup.a k :=
  QuaternionGroup.a_one_pow k

lemma aGen_zpow (n : ℕ) (k : ℤ) : (aGen n) ^ k = QuaternionGroup.a k := by
  cases k with
  | ofNat m => simp
  | negSucc m =>
      rw [zpow_negSucc, aGen_pow, quaternionGroup_a_inv, Int.cast_negSucc]

lemma aGen_pow_two_mul (n : ℕ) : (aGen n) ^ (2 * n) = 1 :=
  QuaternionGroup.a_one_pow_n

@[simp]
lemma xGen_sq (n : ℕ) : (xGen n) ^ 2 = QuaternionGroup.a n := by
  simp [xGen]

@[simp]
lemma bGen_sq (n : ℕ) : (bGen n) ^ 2 = QuaternionGroup.a n := by
  simp [bGen]

@[simp]
lemma cGen_sq (n : ℕ) : (cGen n) ^ 2 = QuaternionGroup.a n := by
  simp [cGen]

@[simp]
lemma xGen_pow_four (n : ℕ) : (xGen n) ^ 4 = 1 := by
  simp [xGen]

lemma xGen_inv_mul_aGen_mul_xGen_mul_aGen (n : ℕ) :
    (xGen n)⁻¹ * aGen n * xGen n * aGen n = 1 := by
  rw [xGen_inv, bGen_def, aGen_def, xGen_def]
  simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
  rw [← QuaternionGroup.a_zero]
  congr 1
  calc
    (n : ZMod (2 * n)) + 0 - (n + 1) + 1 = (n : ZMod (2 * n)) - n := by ring
    _ = 0 := sub_self _

@[simp]
lemma aGen_mul_bGen (n : ℕ) : aGen n * bGen n = cGen n := by
  simp [aGen, bGen, cGen]

lemma cGen_eq_aGen_mul_xGen_inv (n : ℕ) : cGen n = aGen n * (xGen n)⁻¹ := by
  simp

lemma aGen_pow_n_eq_bGen_sq (n : ℕ) : (aGen n) ^ n = (bGen n) ^ 2 := by
  simp

lemma bGen_sq_eq_cGen_sq (n : ℕ) : (bGen n) ^ 2 = (cGen n) ^ 2 := by
  simp

lemma aGen_mul_bGen_mul_cGen (n : ℕ) : aGen n * bGen n * cGen n = (bGen n) ^ 2 := by
  simp only [aGen_mul_bGen, cGen, bGen_sq, QuaternionGroup.xa_mul_xa]
  congr 1
  ring

lemma bGen_mul_cGen {n : ℕ} [NeZero n] :
    bGen n * cGen n = QuaternionGroup.a ((n - 1 : ℕ) : ZMod (2 * n)) := by
  rw [bGen_def, cGen_eq_xa_natSub, QuaternionGroup.xa_mul_xa]
  congr 1
  ring

lemma bGen_mul_cGen_inv (n : ℕ) : bGen n * (cGen n)⁻¹ = QuaternionGroup.a (-1) := by
  simp only [bGen_def, cGen_inv, QuaternionGroup.xa_mul_xa]
  congr 1
  ring

/-! #### Normal-form arithmetic -/

lemma a_mul_xGen (n : ℕ) (k : ZMod (2 * n)) :
    QuaternionGroup.a k * xGen n = QuaternionGroup.xa (-k) := by
  simp [xGen]

lemma a_mul_a_mul_xGen (n : ℕ) (k l : ZMod (2 * n)) :
    (QuaternionGroup.a k * QuaternionGroup.a l) * xGen n =
      QuaternionGroup.a (k + l) * xGen n := by
  simp

lemma a_mul_xGen_mul_a (n : ℕ) (k l : ZMod (2 * n)) :
    (QuaternionGroup.a k * xGen n) * QuaternionGroup.a l =
      QuaternionGroup.a (k - l) * xGen n := by
  simp only [a_mul_xGen, QuaternionGroup.xa_mul_a]
  congr 1
  ring

lemma a_mul_xGen_mul_a_mul_xGen (n : ℕ) (k l : ZMod (2 * n)) :
    (QuaternionGroup.a k * xGen n) * (QuaternionGroup.a l * xGen n) =
      QuaternionGroup.a (k - l + (n : ZMod (2 * n))) := by
  simp only [a_mul_xGen, QuaternionGroup.xa_mul_xa]
  congr 1
  ring

lemma a_mul_bGen (n : ℕ) (k : ZMod (2 * n)) :
    QuaternionGroup.a k * bGen n = QuaternionGroup.xa ((n : ZMod (2 * n)) - k) := by
  simp [bGen]

lemma a_mul_a_mul_bGen (n : ℕ) (k l : ZMod (2 * n)) :
    (QuaternionGroup.a k * QuaternionGroup.a l) * bGen n =
      QuaternionGroup.a (k + l) * bGen n := by
  simp

lemma a_mul_bGen_mul_a (n : ℕ) (k l : ZMod (2 * n)) :
    (QuaternionGroup.a k * bGen n) * QuaternionGroup.a l =
      QuaternionGroup.a (k - l) * bGen n := by
  simp only [a_mul_bGen, QuaternionGroup.xa_mul_a]
  congr 1
  ring

lemma a_mul_bGen_mul_a_mul_bGen (n : ℕ) (k l : ZMod (2 * n)) :
    (QuaternionGroup.a k * bGen n) * (QuaternionGroup.a l * bGen n) =
      QuaternionGroup.a (k - l + (n : ZMod (2 * n))) := by
  simp only [a_mul_bGen, QuaternionGroup.xa_mul_xa]
  congr 1
  ring

lemma eq_a_or_a_mul_xGen {n : ℕ} (g : QuaternionGroup n) :
    (∃ k : ZMod (2 * n), g = QuaternionGroup.a k) ∨
      (∃ k : ZMod (2 * n), g = QuaternionGroup.a k * xGen n) := by
  cases g with
  | a k => exact Or.inl ⟨k, rfl⟩
  | xa k =>
      refine Or.inr ⟨-k, ?_⟩
      rw [a_mul_xGen, neg_neg]

lemma eq_a_or_a_mul_bGen {n : ℕ} (g : QuaternionGroup n) :
    (∃ k : ZMod (2 * n), g = QuaternionGroup.a k) ∨
      (∃ k : ZMod (2 * n), g = QuaternionGroup.a k * bGen n) := by
  cases g with
  | a k => exact Or.inl ⟨k, rfl⟩
  | xa k =>
      refine Or.inr ⟨(n : ZMod (2 * n)) - k, ?_⟩
      rw [a_mul_bGen, sub_sub_cancel]

/-! #### Basic properties of the generating sets -/

lemma zmod_two_mul_n_ne_zero {n : ℕ} [NeZero n] : (n : ZMod (2 * n)) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hpos : 0 < n := NeZero.pos n
  have hle : 2 * n ≤ n := Nat.le_of_dvd hpos h
  omega

lemma zmod_two_mul_one_ne_zero {n : ℕ} [NeZero n] : (1 : ZMod (2 * n)) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod (2 * n)) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hpos : 0 < n := NeZero.pos n
  have hle : 2 * n ≤ 1 := Nat.le_of_dvd (by decide) h'
  omega

lemma zmod_two_mul_one_ne_neg_one {n : ℕ} (hn : 2 ≤ n) :
    (1 : ZMod (2 * n)) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
    calc
      ((2 : ℕ) : ZMod (2 * n)) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [← h]
      _ = 0 := neg_add_cancel 1
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hle : 2 * n ≤ 2 := Nat.le_of_dvd (by decide) h2
  omega

lemma aGen_ne_one {n : ℕ} [NeZero n] : aGen n ≠ 1 := by
  intro h
  rw [aGen_def, ← QuaternionGroup.a_zero] at h
  injection h with hk
  exact zmod_two_mul_one_ne_zero hk

lemma xGen_ne_one (n : ℕ) : xGen n ≠ 1 := by
  intro h
  simp [xGen, ← QuaternionGroup.a_zero] at h

lemma bGen_ne_one (n : ℕ) : bGen n ≠ 1 := by
  intro h
  simp [bGen, ← QuaternionGroup.a_zero] at h

lemma cGen_ne_one (n : ℕ) : cGen n ≠ 1 := by
  intro h
  simp [cGen, ← QuaternionGroup.a_zero] at h

lemma one_not_mem_twoGenSet {n : ℕ} [NeZero n] : (1 : QuaternionGroup n) ∉ twoGenSet n := by
  rintro (h | h)
  · exact aGen_ne_one h.symm
  · exact xGen_ne_one n h.symm

lemma one_not_mem_threeGenSet {n : ℕ} [NeZero n] :
    (1 : QuaternionGroup n) ∉ threeGenSet n := by
  rintro (h | h | h)
  · exact aGen_ne_one h.symm
  · exact bGen_ne_one n h.symm
  · exact cGen_ne_one n h.symm

private lemma zmod_intCast_surj (m : ℕ) : Function.Surjective (Int.cast : ℤ → ZMod m) := by
  intro k
  cases m with
  | zero => exact ⟨k, rfl⟩
  | succ m' => exact ⟨(k.val : ℤ), by simp⟩

lemma closure_twoGenSet (n : ℕ) : Subgroup.closure (twoGenSet n) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have ha : aGen n ∈ Subgroup.closure (twoGenSet n) :=
    Subgroup.subset_closure (by simp [twoGenSet])
  have hx : xGen n ∈ Subgroup.closure (twoGenSet n) :=
    Subgroup.subset_closure (by simp [twoGenSet])
  have ha_all : ∀ k : ZMod (2 * n), QuaternionGroup.a k ∈ Subgroup.closure (twoGenSet n) := by
    intro k
    obtain ⟨m, rfl⟩ := zmod_intCast_surj (2 * n) k
    rw [← aGen_zpow]
    exact Subgroup.zpow_mem _ ha m
  cases g with
  | a k => exact ha_all k
  | xa k =>
      have hmul : xGen n * QuaternionGroup.a k = QuaternionGroup.xa k := by
        simp [xGen]
      rw [← hmul]
      exact Subgroup.mul_mem _ hx (ha_all k)

lemma closure_threeGenSet (n : ℕ) : Subgroup.closure (threeGenSet n) = ⊤ := by
  rw [eq_top_iff, ← closure_twoGenSet n, Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl
  · exact Subgroup.subset_closure (by simp [threeGenSet])
  · have hb : bGen n ∈ Subgroup.closure (threeGenSet n) :=
      Subgroup.subset_closure (by simp [threeGenSet])
    rw [← bGen_inv]
    exact Subgroup.inv_mem _ hb

lemma symmGenSet_twoGenSet (n : ℕ) :
    symmGenSet (twoGenSet n) = {aGen n, (aGen n)⁻¹, xGen n, (xGen n)⁻¹} := by
  ext g
  simp only [mem_symmGenSet, twoGenSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    inv_eq_iff_eq_inv]
  tauto

lemma symmGenSet_threeGenSet (n : ℕ) :
    symmGenSet (threeGenSet n) =
      {aGen n, (aGen n)⁻¹, bGen n, (bGen n)⁻¹, cGen n, (cGen n)⁻¹} := by
  ext g
  simp only [mem_symmGenSet, threeGenSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    inv_eq_iff_eq_inv]
  tauto

lemma exists_isLegalMove_twoGen {n : ℕ} [NeZero n] (st : RelatorState (QuaternionGroup n)) :
    ∃ s, st.IsLegalMove (twoGenSet n) s := by
  have hcard : 3 ≤ Nat.card (QuaternionGroup n) := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have hpos : 0 < n := NeZero.pos n
    omega
  exact RelatorState.exists_isLegalMove_of_two_le_ncard
    (RelatorState.two_le_ncard_symmGenSet_of_closure_eq_top (closure_twoGenSet n) hcard) st

lemma exists_isLegalMove_threeGen {n : ℕ} [NeZero n] (st : RelatorState (QuaternionGroup n)) :
    ∃ s, st.IsLegalMove (threeGenSet n) s := by
  have hcard : 3 ≤ Nat.card (QuaternionGroup n) := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have hpos : 0 < n := NeZero.pos n
    omega
  exact RelatorState.exists_isLegalMove_of_two_le_ncard
    (RelatorState.two_le_ncard_symmGenSet_of_closure_eq_top (closure_threeGenSet n) hcard) st

lemma inv_ne_self_of_mem_sixGenSet {n : ℕ} (hn : 2 ≤ n) {s : QuaternionGroup n}
    (hs : s ∈ ({aGen n, (aGen n)⁻¹, xGen n, bGen n, cGen n, (cGen n)⁻¹} :
      Set (QuaternionGroup n))) :
    s ≠ s⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  have hne_n : (n : ZMod (2 * n)) ≠ 0 := zmod_two_mul_n_ne_zero
  have hne_a : (1 : ZMod (2 * n)) ≠ -1 := zmod_two_mul_one_ne_neg_one hn
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · intro h
    rw [aGen_inv, aGen_def] at h
    injection h with h'
    exact hne_a h'
  · intro h
    rw [inv_inv, aGen_inv, aGen_def] at h
    injection h with h'
    exact hne_a h'.symm
  · intro h
    rw [xGen_inv, xGen_def, bGen_def] at h
    injection h with h'
    exact hne_n h'.symm
  · intro h
    rw [bGen_inv, bGen_def, xGen_def] at h
    injection h with h'
    exact hne_n h'
  · intro h
    rw [cGen_inv, cGen_def] at h
    injection h with h'
    have hn0 : (n : ZMod (2 * n)) = 0 := by
      calc
        (n : ZMod (2 * n)) = ((n : ZMod (2 * n)) - 1) + 1 := by ring
        _ = (-1 : ZMod (2 * n)) + 1 := by rw [h']
        _ = 0 := neg_add_cancel 1
    exact hne_n hn0
  · intro h
    rw [inv_inv, cGen_inv, cGen_def] at h
    injection h with h'
    have hn0 : (n : ZMod (2 * n)) = 0 := by
      calc
        (n : ZMod (2 * n)) = ((n : ZMod (2 * n)) - 1) + 1 := by ring
        _ = (-1 : ZMod (2 * n)) + 1 := by rw [← h']
        _ = 0 := neg_add_cancel 1
    exact hne_n hn0

lemma inv_ne_self_of_mem_symmGenSet_twoGen {n : ℕ} (hn : 2 ≤ n) {s : QuaternionGroup n}
    (hs : s ∈ symmGenSet (twoGenSet n)) : s ≠ s⁻¹ := by
  apply inv_ne_self_of_mem_sixGenSet hn
  rw [symmGenSet_twoGenSet, xGen_inv] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp

lemma inv_ne_self_of_mem_symmGenSet_threeGen {n : ℕ} (hn : 2 ≤ n) {s : QuaternionGroup n}
    (hs : s ∈ symmGenSet (threeGenSet n)) : s ≠ s⁻¹ := by
  apply inv_ne_self_of_mem_sixGenSet hn
  rw [symmGenSet_threeGenSet, bGen_inv] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end DicyclicGenerators

/-! ### 2. Triangle Relators (Remark 4.5) -/

section TriangleRelators

lemma triangleRelator_a_b_cinv (n : ℕ) : aGen n * bGen n * (cGen n)⁻¹ = 1 := by
  rw [aGen_mul_bGen, mul_inv_cancel]

lemma triangleRelator_b_ainv_cinv (n : ℕ) : bGen n * (aGen n)⁻¹ * (cGen n)⁻¹ = 1 := by
  simp only [bGen, aGen_inv, cGen_inv, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring

lemma triangleRelator_c_binv_ainv (n : ℕ) : cGen n * (bGen n)⁻¹ * (aGen n)⁻¹ = 1 := by
  simp only [cGen, bGen_inv, xGen, aGen_inv, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring

lemma triangleRelator_ainv_c_binv (n : ℕ) : (aGen n)⁻¹ * cGen n * (bGen n)⁻¹ = 1 := by
  simp only [aGen_inv, cGen, bGen_inv, xGen, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring

lemma triangleRelator_binv_ainv_c (n : ℕ) : (bGen n)⁻¹ * (aGen n)⁻¹ * cGen n = 1 := by
  simp only [bGen_inv, xGen, aGen_inv, cGen, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring_nf
  rw [zmod_two_mul_natCast_mul_two]

lemma triangleRelator_cinv_a_b (n : ℕ) : (cGen n)⁻¹ * aGen n * bGen n = 1 := by
  simp only [cGen_inv, aGen, bGen, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring_nf
  rw [zmod_two_mul_natCast_mul_two]

lemma triangleRelator_a_binv_c (n : ℕ) : aGen n * (bGen n)⁻¹ * cGen n = 1 := by
  simp only [aGen, bGen_inv, xGen, cGen, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring_nf
  rw [zmod_two_mul_natCast_mul_two]

lemma triangleRelator_b_cinv_a (n : ℕ) : bGen n * (cGen n)⁻¹ * aGen n = 1 := by
  simp only [bGen, cGen_inv, aGen, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring

lemma triangleRelator_c_a_binv (n : ℕ) : cGen n * aGen n * (bGen n)⁻¹ = 1 := by
  simp only [cGen, aGen, bGen_inv, xGen, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring

lemma triangleRelator_ainv_cinv_b (n : ℕ) : (aGen n)⁻¹ * (cGen n)⁻¹ * bGen n = 1 := by
  simp only [aGen_inv, cGen_inv, bGen, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring_nf
  rw [zmod_two_mul_natCast_mul_two]

lemma triangleRelator_binv_c_a (n : ℕ) : (bGen n)⁻¹ * cGen n * aGen n = 1 := by
  simp only [bGen_inv, xGen, cGen, aGen, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring_nf
  rw [zmod_two_mul_natCast_mul_two]

lemma triangleRelator_cinv_b_ainv (n : ℕ) : (cGen n)⁻¹ * bGen n * (aGen n)⁻¹ = 1 := by
  simp only [cGen_inv, bGen, aGen_inv, QuaternionGroup.xa_mul_xa, QuaternionGroup.a_mul_a]
  rw [← QuaternionGroup.a_zero]
  congr 1
  ring_nf
  rw [zmod_two_mul_natCast_mul_two]

/-- The twelve length-three triangle relators of `QuaternionGroup n` with generating set
`{aGen n, bGen n, cGen n}`. -/
def triangleRelators (n : ℕ) :
    List (QuaternionGroup n × QuaternionGroup n × QuaternionGroup n) :=
  [ (aGen n, bGen n, (cGen n)⁻¹),
    (bGen n, (aGen n)⁻¹, (cGen n)⁻¹),
    (cGen n, (bGen n)⁻¹, (aGen n)⁻¹),
    ((aGen n)⁻¹, cGen n, (bGen n)⁻¹),
    ((bGen n)⁻¹, (aGen n)⁻¹, cGen n),
    ((cGen n)⁻¹, aGen n, bGen n),
    (aGen n, (bGen n)⁻¹, cGen n),
    (bGen n, (cGen n)⁻¹, aGen n),
    (cGen n, aGen n, (bGen n)⁻¹),
    ((aGen n)⁻¹, (cGen n)⁻¹, bGen n),
    ((bGen n)⁻¹, cGen n, aGen n),
    ((cGen n)⁻¹, bGen n, (aGen n)⁻¹) ]

@[simp]
lemma length_triangleRelators (n : ℕ) : (triangleRelators n).length = 12 := rfl

/-- Every triple `(x, y, z)` in `triangleRelators n` satisfies `x * y * z = 1`. -/
theorem triangleRelators_prod_eq_one (n : ℕ) :
    ∀ t ∈ triangleRelators n, t.1 * t.2.1 * t.2.2 = 1 := by
  intro t ht
  simp only [triangleRelators, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact triangleRelator_a_b_cinv n
  · exact triangleRelator_b_ainv_cinv n
  · exact triangleRelator_c_binv_ainv n
  · exact triangleRelator_ainv_c_binv n
  · exact triangleRelator_binv_ainv_c n
  · exact triangleRelator_cinv_a_b n
  · exact triangleRelator_a_binv_c n
  · exact triangleRelator_b_cinv_a n
  · exact triangleRelator_c_a_binv n
  · exact triangleRelator_ainv_cinv_b n
  · exact triangleRelator_binv_c_a n
  · exact triangleRelator_cinv_b_ainv n

/-- Every letter appearing in a triple of `triangleRelators n` lies in
`symmGenSet (threeGenSet n)`. -/
theorem triangleRelators_mem_symmGenSet (n : ℕ) :
    ∀ t ∈ triangleRelators n,
      t.1 ∈ symmGenSet (threeGenSet n) ∧
        t.2.1 ∈ symmGenSet (threeGenSet n) ∧
        t.2.2 ∈ symmGenSet (threeGenSet n) := by
  intro t ht
  simp only [triangleRelators, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [symmGenSet_threeGenSet]

/-- For `n ≥ 1`, no consecutive pair (nor wraparound pair) in any triple of `triangleRelators n`
consists of mutual inverses. -/
theorem triangleRelators_no_backtrack {n : ℕ} [NeZero n] :
    ∀ t ∈ triangleRelators n, t.2.1 ≠ t.1⁻¹ ∧ t.2.2 ≠ t.2.1⁻¹ ∧ t.1 ≠ t.2.2⁻¹ := by
  intro t ht
  have hprod : t.1 * t.2.1 * t.2.2 = 1 := triangleRelators_prod_eq_one n t ht
  have hmem := triangleRelators_mem_symmGenSet n t ht
  have hne1 : ∀ s ∈ symmGenSet (threeGenSet n), s ≠ (1 : QuaternionGroup n) := by
    intro s hs h1
    subst h1
    rw [symmGenSet_threeGenSet] at hs
    rcases hs with h | h | h | h | h | h
    · exact aGen_ne_one h.symm
    · exact aGen_ne_one (inv_eq_one.mp h.symm)
    · exact bGen_ne_one n h.symm
    · exact bGen_ne_one n (inv_eq_one.mp h.symm)
    · exact cGen_ne_one n h.symm
    · exact cGen_ne_one n (inv_eq_one.mp h.symm)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, mul_inv_cancel, one_mul] at hprod
    exact hne1 t.2.2 hmem.2.2 hprod
  · intro h
    rw [mul_assoc, h, mul_inv_cancel, mul_one] at hprod
    exact hne1 t.1 hmem.1 hprod
  · intro h
    have hrot : t.2.1 * t.2.2 * t.1 = 1 := by
      calc
        t.2.1 * t.2.2 * t.1 = (t.1⁻¹ * t.1) * (t.2.1 * t.2.2 * t.1) := by
            rw [inv_mul_cancel, one_mul]
        _ = t.1⁻¹ * (t.1 * t.2.1 * t.2.2) * t.1 := by simp only [mul_assoc]
        _ = 1 := by rw [hprod, mul_one, inv_mul_cancel]
    rw [mul_assoc, h, mul_inv_cancel, mul_one] at hrot
    exact hne1 t.2.1 hmem.2.1 hrot

/-- Every triangle relator `(x, y, z)` yields a legal three-step relator continuation from any
position `st` after playing `x`. -/
theorem triangleRelators_legal_and_relator {n : ℕ} [NeZero n]
    {t : QuaternionGroup n × QuaternionGroup n × QuaternionGroup n}
    (ht : t ∈ triangleRelators n) (st : RelatorState (QuaternionGroup n)) :
    (st.step t.1).IsLegalMove (threeGenSet n) t.2.1 ∧
      ((st.step t.1).step t.2.1).IsLegalMove (threeGenSet n) t.2.2 ∧
      ((st.step t.1).step t.2.1).IsRelatorMove t.2.2 := by
  have hmem := triangleRelators_mem_symmGenSet n t ht
  have hnb := triangleRelators_no_backtrack t ht
  have hprod := triangleRelators_prod_eq_one n t ht
  refine ⟨?_, ?_, ?_⟩
  · exact RelatorState.isLegalMove_step_iff.mpr ⟨hmem.2.1, hnb.1⟩
  · exact RelatorState.isLegalMove_step_iff.mpr ⟨hmem.2.2, hnb.2.1⟩
  · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_step]
    have hword : ((st.word * t.1) * t.2.1) * t.2.2 = st.word := by
      calc
        ((st.word * t.1) * t.2.1) * t.2.2 = st.word * (t.1 * t.2.1 * t.2.2) := by
            simp only [mul_assoc]
        _ = st.word := by rw [hprod, mul_one]
    rw [hword]
    simp only [RelatorState.visited_step, List.mem_cons]
    right
    right
    exact RelatorState.word_mem_visited st

end TriangleRelators

/-! ### 3. Relator Avoidance Game on Dicyclic Groups (`RAV`) -/

section DicyclicRAV

private def InvolutionRAVInv {G : Type*} [Group G] (pair : G → G)
    (st : RelatorState G) : Prop :=
  st.IsNoRepeat ∧
    if st.turn % 2 = 0 then
      pair st.word ∉ st.visited ∧
        ∀ g ∈ st.visited, g ≠ st.word → pair g ∈ st.visited
    else
      ∀ g ∈ st.visited, pair g ∈ st.visited

/-- General involution-pairing principle for Player 1 winning `RAV(G, S)`. -/
theorem hasWinningStrategyRAV_of_involution {G : Type*} [Group G] [Finite G]
    (S : Set G) (pair : G → G) (hinv : ∀ g : G, pair (pair g) = g)
    (hne : ∀ g : G, pair g ≠ g) (hmem : ∀ g : G, g⁻¹ * pair g ∈ symmGenSet S) :
    HasWinningStrategyRAV S 0 := by
  let σ : RelatorStrategy G := fun st ↦ st.word⁻¹ * pair st.word
  refine hasWinningStrategyRAV_of_invariant σ (InvolutionRAVInv pair) ?_ ?_ ?_ ?_
  · refine ⟨RelatorState.isNoRepeat_initial, ?_⟩
    simp only [RelatorState.turn_initial, Nat.zero_mod, ↓reduceIte,
      RelatorState.word_initial, RelatorState.visited_initial, List.mem_singleton]
    refine ⟨hne 1, fun g hg hne1 ↦ False.elim (hne1 hg)⟩
  · intro st hst
    exact hst.1
  · intro st hst hturn
    obtain ⟨hno, hcond⟩ := hst
    change st.turn % 2 = 0 at hturn
    simp only [hturn, ↓reduceIte] at hcond
    obtain ⟨hp_nmem, hp_closed⟩ := hcond
    have hnotrel : ¬ st.IsRelatorMove (σ st) := by
      simpa [RelatorState.isRelatorMove_def, σ] using hp_nmem
    have hleg : st.IsLegalMove S (σ st) := by
      refine ⟨hmem st.word, ?_⟩
      rcases st with ⟨_ | ⟨prev, ms⟩⟩
      · intro p hp
        rw [← initialState_def, RelatorState.lastMove_initial] at hp
        cases hp
      · intro p hp heq
        simp only [RelatorState.lastMove_mk_cons, Option.mem_def, Option.some.injEq] at hp
        rw [← hp] at heq
        have hprev_mem : (⟨ms⟩ : RelatorState G).word ∈
            (⟨prev :: ms⟩ : RelatorState G).visited := by
          simp only [RelatorState.visited_mk_cons, List.mem_cons]
          right
          exact RelatorState.word_mem_visited ⟨ms⟩
        have hp_eq : pair (⟨prev :: ms⟩ : RelatorState G).word =
            (⟨ms⟩ : RelatorState G).word := by
          have hσ : (⟨prev :: ms⟩ : RelatorState G).word * σ ⟨prev :: ms⟩ =
              pair (⟨prev :: ms⟩ : RelatorState G).word :=
            mul_inv_cancel_left _ _
          rw [← hσ, heq, RelatorState.word_mk_cons, mul_inv_cancel_right]
        exact hp_nmem (hp_eq ▸ hprev_mem)
    refine ⟨hleg, hnotrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, ?_⟩
    have hnext_turn : (st.step (σ st)).turn % 2 ≠ 0 := by
      simp only [RelatorState.turn_step]
      omega
    simp only [hnext_turn, ↓reduceIte, RelatorState.visited_step, List.mem_cons]
    have hword_step : st.word * σ st = pair st.word := by simp [σ]
    rw [hword_step]
    intro g hg
    rcases hg with rfl | hg
    · right
      rw [hinv]
      exact RelatorState.word_mem_visited st
    · by_cases hgw : g = st.word
      · left
        exact hgw ▸ rfl
      · right
        exact hp_closed g hg hgw
  · intro st hst hturn s _hs_leg hnotrel
    obtain ⟨hno, hcond⟩ := hst
    change st.turn % 2 ≠ 0 at hturn
    simp only [hturn, ↓reduceIte] at hcond
    have hnext_turn : (st.step s).turn % 2 = 0 := by
      simp only [RelatorState.turn_step]
      omega
    refine ⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, ?_⟩
    simp only [hnext_turn, ↓reduceIte, RelatorState.word_step, RelatorState.visited_step,
      List.mem_cons]
    refine ⟨?_, ?_⟩
    · rintro (heq | hmem)
      · exact hne _ heq
      · have hmem2 := hcond _ hmem
        rw [hinv] at hmem2
        exact hnotrel hmem2
    · intro g hg hgne
      rcases hg with rfl | hg
      · exact False.elim (hgne rfl)
      · right
        exact hcond g hg

private def pairX {n : ℕ} : QuaternionGroup n → QuaternionGroup n
  | QuaternionGroup.a i => QuaternionGroup.a i * xGen n
  | QuaternionGroup.xa i => QuaternionGroup.xa i * (xGen n)⁻¹

private lemma pairX_involutive {n : ℕ} (g : QuaternionGroup n) :
    pairX (pairX g) = g := by
  cases g with
  | a i =>
      simp only [pairX, a_mul_xGen, xGen_inv, bGen_def, QuaternionGroup.xa_mul_xa]
      congr 1
      ring_nf
      rw [zmod_two_mul_natCast_mul_two, zero_add]
  | xa i =>
      simp only [pairX, xGen_inv, bGen_def, QuaternionGroup.xa_mul_xa, a_mul_xGen]
      congr 1
      ring_nf
      rw [zmod_two_mul_natCast_mul_two, neg_zero, zero_add]

private lemma pairX_ne_self {n : ℕ} (g : QuaternionGroup n) : pairX g ≠ g := by
  cases g with
  | a i => simp [pairX, xGen_def]
  | xa i => simp [pairX, xGen_inv, bGen_def]

private lemma inv_mul_pairX_mem {n : ℕ} (g : QuaternionGroup n) :
    g⁻¹ * pairX g ∈ symmGenSet (twoGenSet n) := by
  cases g with
  | a i =>
      rw [pairX, inv_mul_cancel_left]
      exact Or.inl (by simp [twoGenSet])
  | xa i =>
      rw [pairX, inv_mul_cancel_left]
      exact Or.inr (by simp [twoGenSet])

/-- Player 1 has a winning strategy for `RAV(Dic_n, twoGenSet n)` for all `n ≥ 1`. -/
theorem hasWinningStrategyRAV_twoGenSet {n : ℕ} [NeZero n] :
    HasWinningStrategyRAV (twoGenSet n) 0 :=
  hasWinningStrategyRAV_of_involution (twoGenSet n) pairX
    pairX_involutive pairX_ne_self inv_mul_pairX_mem

/-- Player 1 has a winning strategy for `RAV(Dic_n, {a, x})` for `n ≥ 2` (and in fact all
`n ≥ 1`). -/
theorem hasWinningStrategyRAV_dicyclic_twoGen {n : ℕ} [NeZero n] :
    HasWinningStrategyRAV
      ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup n)) 0 :=
  hasWinningStrategyRAV_twoGenSet

private def pairB {n : ℕ} : QuaternionGroup n → QuaternionGroup n
  | QuaternionGroup.a i => QuaternionGroup.a i * bGen n
  | QuaternionGroup.xa i => QuaternionGroup.xa i * (bGen n)⁻¹

private lemma pairB_involutive {n : ℕ} (g : QuaternionGroup n) :
    pairB (pairB g) = g := by
  cases g with
  | a i =>
      simp only [pairB, a_mul_bGen, bGen_inv, xGen_def, QuaternionGroup.xa_mul_xa]
      congr 1
      ring
  | xa i =>
      simp only [pairB, bGen_inv, xGen_def, QuaternionGroup.xa_mul_xa, a_mul_bGen]
      congr 1
      ring

private lemma pairB_ne_self {n : ℕ} (g : QuaternionGroup n) : pairB g ≠ g := by
  cases g with
  | a i => simp [pairB, bGen_def]
  | xa i => simp [pairB, bGen_inv, xGen_def]

private lemma inv_mul_pairB_mem {n : ℕ} (g : QuaternionGroup n) :
    g⁻¹ * pairB g ∈ symmGenSet (threeGenSet n) := by
  cases g with
  | a i =>
      rw [pairB, inv_mul_cancel_left]
      exact Or.inl (by simp [threeGenSet])
  | xa i =>
      rw [pairB, inv_mul_cancel_left]
      exact Or.inr (by simp [threeGenSet])

/-- Player 1 has a winning strategy for `RAV(Dic_n, threeGenSet n)` for all `n ≥ 1`. -/
theorem hasWinningStrategyRAV_threeGenSet {n : ℕ} [NeZero n] :
    HasWinningStrategyRAV (threeGenSet n) 0 :=
  hasWinningStrategyRAV_of_involution (threeGenSet n) pairB
    pairB_involutive pairB_ne_self inv_mul_pairB_mem

/-- Player 1 has a winning strategy for `RAV(Dic_n, {a, b, c})` for all `n ≥ 1`. -/
theorem hasWinningStrategyRAV_dicyclic_threeGen {n : ℕ} [NeZero n] :
    HasWinningStrategyRAV
      ({QuaternionGroup.a 1, QuaternionGroup.xa n, QuaternionGroup.xa (n - 1)} :
        Set (QuaternionGroup n)) 0 := by
  rw [← threeGenSet_eq]
  exact hasWinningStrategyRAV_threeGenSet

end DicyclicRAV

/-! ### 4. Relator Achievement Game on Even Dicyclic Groups (`REL`) -/

section DicyclicEvenREL

private def dicyclicParity (n : ℕ) : ZMod (2 * n) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)

private lemma dicyclicParity_one (n : ℕ) : dicyclicParity n 1 = 1 :=
  map_one (dicyclicParity n)

private lemma dicyclicParity_neg_one (n : ℕ) : dicyclicParity n (-1) = 1 := by
  rw [map_neg, map_one]
  decide

private lemma dicyclicParity_n_of_even {n : ℕ} (heven : Even n) :
    dicyclicParity n n = 0 := by
  rw [map_natCast]
  rcases heven with ⟨m, rfl⟩
  have h : ((m + m : ℕ) : ZMod 2) = ((2 * m : ℕ) : ZMod 2) := by rw [two_mul]
  rw [h, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma two_le_of_neZero_even {n : ℕ} [NeZero n] (heven : Even n) : 2 ≤ n := by
  have hpos : 0 < n := NeZero.pos n
  rcases heven with ⟨m, rfl⟩
  omega

private def MirrorEvenInv {n : ℕ} (st : RelatorState (QuaternionGroup n)) : Prop :=
  st.IsNoRepeat ∧
    (∃ k : ZMod (2 * n), dicyclicParity n k = 0 ∧ st.word = QuaternionGroup.a k) ∧
    ∀ v ∈ st.visited,
      (∃ r : ZMod (2 * n), dicyclicParity n r = 0 ∧ v = QuaternionGroup.a r) ∨
      (∃ m : ZMod (2 * n), dicyclicParity n m = 1 ∧ v = QuaternionGroup.a m ∧
        ∀ t ∈ ({aGen n, (aGen n)⁻¹} : Set (QuaternionGroup n)),
          v * t ∈ st.visited ∧ (v * t = st.word → st.lastMove = some t)) ∨
      (∃ l : ZMod (2 * n), dicyclicParity n l = 0 ∧ v = QuaternionGroup.xa l ∧
        ∀ t ∈ ({xGen n, bGen n} : Set (QuaternionGroup n)),
          v * t ∈ st.visited ∧ (v * t = st.word → st.lastMove = some t)) ∨
      (∃ l : ZMod (2 * n), dicyclicParity n l = 1 ∧ v = QuaternionGroup.xa l ∧
        ∀ t ∈ ({cGen n, (cGen n)⁻¹} : Set (QuaternionGroup n)),
          v * t ∈ st.visited ∧ (v * t = st.word → st.lastMove = some t))

private def MirrorInv {n : ℕ} (S : Set (QuaternionGroup n))
    (st : RelatorState (QuaternionGroup n)) : Prop :=
  if st.turn % 2 = 0 then MirrorEvenInv st
  else ∃ st₀ s₀, st = st₀.step s₀ ∧ MirrorEvenInv st₀ ∧
    st₀.IsLegalMove S s₀ ∧ ¬ st₀.IsRelatorMove s₀

private lemma mirrorEvenInv_not_relator {n : ℕ} (heven : Even n) {S : Set (QuaternionGroup n)}
    (hS : symmGenSet S ⊆ {aGen n, (aGen n)⁻¹, xGen n, bGen n, cGen n, (cGen n)⁻¹})
    {st : RelatorState (QuaternionGroup n)} (hinv : MirrorEvenInv st)
    {s : QuaternionGroup n} (hs : st.IsLegalMove S s) : ¬ st.IsRelatorMove s := by
  intro hrel
  rw [RelatorState.isRelatorMove_def] at hrel
  obtain ⟨_, ⟨k, hk, hword⟩, hvis⟩ := hinv
  have hs_sub := hS hs.1
  have hdisj := hvis (st.word * s) hrel
  have hn_even : dicyclicParity n n = 0 := dicyclicParity_n_of_even heven
  have check_inv : ∀ t : QuaternionGroup n,
      (st.word * s) * t = st.word → st.lastMove = some t → t = s⁻¹ → False := by
    intro t _ hlast hts
    rw [hts] at hlast
    exact hs.2 s⁻¹ hlast (inv_inv s).symm
  rcases hs_sub with rfl | rfl | rfl | rfl | rfl | rfl
  · have hpar : dicyclicParity n (k + 1) = 1 := by
      rw [map_add, hk, zero_add, dicyclicParity_one]
    have hprod : st.word * aGen n = QuaternionGroup.a (k + 1) := by
      rw [hword, aGen_def, QuaternionGroup.a_mul_a]
    rcases hdisj with ⟨r, hr, heq⟩ | ⟨m, _, _, hnbr⟩ | ⟨l, _, heq, _⟩ | ⟨l, _, heq, _⟩
    · rw [hprod] at heq
      injection heq with heq'
      rw [heq', hr] at hpar
      exact absurd hpar (by decide)
    · have hback : (st.word * aGen n) * (aGen n)⁻¹ = st.word := mul_inv_cancel_right _ _
      exact check_inv (aGen n)⁻¹ hback ((hnbr (aGen n)⁻¹ (by simp)).2 hback) rfl
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq; simp at heq
  · have hpar : dicyclicParity n (k + (-1)) = 1 := by
      rw [map_add, hk, zero_add, dicyclicParity_neg_one]
    have hprod : st.word * (aGen n)⁻¹ = QuaternionGroup.a (k + (-1)) := by
      rw [hword, aGen_inv, QuaternionGroup.a_mul_a]
    rcases hdisj with ⟨r, hr, heq⟩ | ⟨m, _, _, hnbr⟩ | ⟨l, _, heq, _⟩ | ⟨l, _, heq, _⟩
    · rw [hprod] at heq
      injection heq with heq'
      rw [heq', hr] at hpar
      exact absurd hpar (by decide)
    · have hback : (st.word * (aGen n)⁻¹) * aGen n = st.word := inv_mul_cancel_right _ _
      exact check_inv (aGen n) hback ((hnbr (aGen n) (by simp)).2 hback) (inv_inv _).symm
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq; simp at heq
  · have hpar : dicyclicParity n (-k) = 0 := by rw [map_neg, hk, neg_zero]
    have hprod : st.word * xGen n = QuaternionGroup.xa (-k) := by
      rw [hword, a_mul_xGen]
    rcases hdisj with ⟨r, _, heq⟩ | ⟨m, _, heq, _⟩ | ⟨l, _, _, hnbr⟩ | ⟨l, hl, heq, _⟩
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq; simp at heq
    · have hback : (st.word * xGen n) * bGen n = st.word := by
        rw [← xGen_inv, mul_inv_cancel_right]
      exact check_inv (bGen n) hback ((hnbr (bGen n) (by simp)).2 hback) (xGen_inv n).symm
    · rw [hprod] at heq
      injection heq with heq'
      rw [heq', hl] at hpar
      exact absurd hpar (by decide)
  · have hpar : dicyclicParity n ((n : ZMod (2 * n)) - k) = 0 := by
      rw [map_sub, hn_even, hk, sub_zero]
    have hprod : st.word * bGen n = QuaternionGroup.xa ((n : ZMod (2 * n)) - k) := by
      rw [hword, a_mul_bGen]
    rcases hdisj with ⟨r, _, heq⟩ | ⟨m, _, heq, _⟩ | ⟨l, _, _, hnbr⟩ | ⟨l, hl, heq, _⟩
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq; simp at heq
    · have hback : (st.word * bGen n) * xGen n = st.word := by
        rw [← bGen_inv, mul_inv_cancel_right]
      exact check_inv (xGen n) hback ((hnbr (xGen n) (by simp)).2 hback) (bGen_inv n).symm
    · rw [hprod] at heq
      injection heq with heq'
      rw [heq', hl] at hpar
      exact absurd hpar (by decide)
  · have hpar : dicyclicParity n ((n : ZMod (2 * n)) - 1 - k) = 1 := by
      rw [map_sub, map_sub, hn_even, dicyclicParity_one, hk, zero_sub, sub_zero]
      decide
    have hprod : st.word * cGen n = QuaternionGroup.xa ((n : ZMod (2 * n)) - 1 - k) := by
      rw [hword, cGen_def, QuaternionGroup.a_mul_xa]
    rcases hdisj with ⟨r, _, heq⟩ | ⟨m, _, heq, _⟩ | ⟨l, hl, heq, _⟩ | ⟨l, _, _, hnbr⟩
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq
      injection heq with heq'
      rw [heq', hl] at hpar
      exact absurd hpar (by decide)
    · have hback : (st.word * cGen n) * (cGen n)⁻¹ = st.word := mul_inv_cancel_right _ _
      exact check_inv (cGen n)⁻¹ hback ((hnbr (cGen n)⁻¹ (by simp)).2 hback) rfl
  · have hpar : dicyclicParity n ((-1 : ZMod (2 * n)) - k) = 1 := by
      rw [map_sub, dicyclicParity_neg_one, hk, sub_zero]
    have hprod : st.word * (cGen n)⁻¹ = QuaternionGroup.xa ((-1 : ZMod (2 * n)) - k) := by
      rw [hword, cGen_inv, QuaternionGroup.a_mul_xa]
    rcases hdisj with ⟨r, _, heq⟩ | ⟨m, _, heq, _⟩ | ⟨l, hl, heq, _⟩ | ⟨l, _, _, hnbr⟩
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq; simp at heq
    · rw [hprod] at heq
      injection heq with heq'
      rw [heq', hl] at hpar
      exact absurd hpar (by decide)
    · have hback : (st.word * (cGen n)⁻¹) * cGen n = st.word := inv_mul_cancel_right _ _
      exact check_inv (cGen n) hback ((hnbr (cGen n) (by simp)).2 hback) (inv_inv _).symm

private lemma mirrorEvenInv_step {n : ℕ} (heven : Even n) {S : Set (QuaternionGroup n)}
    (hS : symmGenSet S ⊆ {aGen n, (aGen n)⁻¹, xGen n, bGen n, cGen n, (cGen n)⁻¹})
    {st₀ : RelatorState (QuaternionGroup n)} (hinv₀ : MirrorEvenInv st₀)
    {s₀ : QuaternionGroup n} (hs₀ : st₀.IsLegalMove S s₀)
    (hnot₀ : ¬ st₀.IsRelatorMove s₀)
    (hnot₁ : ¬ (st₀.step s₀).IsRelatorMove s₀) :
    MirrorEvenInv ((st₀.step s₀).step s₀) := by
  set st₁ := st₀.step s₀
  set st₂ := st₁.step s₀
  have hno₂ : st₂.IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr
      ⟨hnot₁, RelatorState.isNoRepeat_step_iff.mpr ⟨hnot₀, hinv₀.1⟩⟩
  have hst₂_nmem : st₂.word ∉ st₀.visited := by
    intro hmem
    apply hnot₁
    rw [RelatorState.isRelatorMove_def, ← RelatorState.word_step]
    change st₂.word ∈ st₁.visited
    simp only [st₁, RelatorState.visited_step, List.mem_cons]
    exact Or.inr hmem
  obtain ⟨hno₀, ⟨k₀, hk₀, hword₀⟩, hvis₀⟩ := hinv₀
  have hn_even : dicyclicParity n n = 0 := dicyclicParity_n_of_even heven
  have hword₂_even :
      ∃ k : ZMod (2 * n), dicyclicParity n k = 0 ∧ st₂.word = QuaternionGroup.a k := by
    have hs_sub := hS hs₀.1
    simp only [st₂, st₁, RelatorState.word_step]
    rcases hs_sub with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨k₀ + (1 + 1), ?_, ?_⟩
      · rw [map_add, map_add, hk₀, dicyclicParity_one]
        decide
      · rw [hword₀, aGen_def, mul_assoc, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]
    · refine ⟨k₀ + (-1 + -1), ?_, ?_⟩
      · rw [map_add, map_add, hk₀, dicyclicParity_neg_one]
        decide
      · rw [hword₀, aGen_inv, mul_assoc, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a]
    · refine ⟨k₀ + n, by rw [map_add, hk₀, hn_even, add_zero], ?_⟩
      rw [hword₀, mul_assoc, ← sq, xGen_sq, QuaternionGroup.a_mul_a]
    · refine ⟨k₀ + n, by rw [map_add, hk₀, hn_even, add_zero], ?_⟩
      rw [hword₀, mul_assoc, ← sq, bGen_sq, QuaternionGroup.a_mul_a]
    · refine ⟨k₀ + n, by rw [map_add, hk₀, hn_even, add_zero], ?_⟩
      rw [hword₀, mul_assoc, ← sq, cGen_sq, QuaternionGroup.a_mul_a]
    · refine ⟨k₀ + n, by rw [map_add, hk₀, hn_even, add_zero], ?_⟩
      rw [hword₀, mul_assoc, ← sq, inv_pow, cGen_sq, quaternionGroup_a_inv,
        QuaternionGroup.a_mul_a]
      congr 1
      calc
        k₀ + -n = k₀ + (-n + (n + n)) := by rw [zmod_two_mul_natCast_add_self, add_zero]
        _ = k₀ + n := by ring
  refine ⟨hno₂, hword₂_even, ?_⟩
  have hvis_sub : ∀ x ∈ st₀.visited, x ∈ st₂.visited := by
    intro x hx
    simp only [st₂, st₁, RelatorState.visited_step, List.mem_cons]
    exact Or.inr (Or.inr hx)
  intro v hv
  simp only [st₂, st₁, RelatorState.visited_step, List.mem_cons] at hv
  rcases hv with rfl | rfl | hv₀
  · left
    simpa [st₂, st₁] using hword₂_even
  · have hpair_step : ∀ {p₁ p₂ : QuaternionGroup n},
        (p₁ = s₀ ∨ p₁ = s₀⁻¹) → (p₂ = s₀ ∨ p₂ = s₀⁻¹) →
        ∀ t ∈ ({p₁, p₂} : Set (QuaternionGroup n)),
          (st₀.word * s₀) * t ∈ st₂.visited ∧
            ((st₀.word * s₀) * t = st₂.word → st₂.lastMove = some t) := by
      intro p₁ p₂ hp1 hp2 t ht
      have ht_cases : t = s₀ ∨ t = s₀⁻¹ := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl
        · exact hp1
        · exact hp2
      rcases ht_cases with rfl | rfl
      · refine ⟨?_, fun _ ↦ rfl⟩
        simp [st₂, st₁]
      · have hprod : (st₀.word * s₀) * s₀⁻¹ = st₀.word := mul_inv_cancel_right _ _
        rw [hprod]
        refine ⟨hvis_sub _ (RelatorState.word_mem_visited st₀), fun heq ↦ ?_⟩
        exact False.elim (hst₂_nmem (heq ▸ RelatorState.word_mem_visited st₀))
    have hs_sub := hS hs₀.1
    rcases hs_sub with rfl | rfl | rfl | rfl | rfl | rfl
    · right; left
      refine ⟨k₀ + 1, by rw [map_add, hk₀, zero_add, dicyclicParity_one], ?_, ?_⟩
      · simp [hword₀, aGen_def]
      · exact hpair_step (Or.inl rfl) (Or.inr rfl)
    · right; left
      refine ⟨k₀ + (-1), by rw [map_add, hk₀, zero_add, dicyclicParity_neg_one], ?_, ?_⟩
      · simp [hword₀, aGen_inv]
      · exact hpair_step (Or.inr (inv_inv _).symm) (Or.inl rfl)
    · right; right; left
      refine ⟨-k₀, by rw [map_neg, hk₀, neg_zero], ?_, ?_⟩
      · simp [hword₀, a_mul_xGen]
      · exact hpair_step (Or.inl rfl) (Or.inr (xGen_inv n).symm)
    · right; right; left
      refine ⟨(n : ZMod (2 * n)) - k₀, by rw [map_sub, hn_even, hk₀, sub_zero], ?_, ?_⟩
      · simp [hword₀, a_mul_bGen]
      · exact hpair_step (Or.inr (bGen_inv n).symm) (Or.inl rfl)
    · right; right; right
      refine ⟨(n : ZMod (2 * n)) - 1 - k₀, ?_, ?_, ?_⟩
      · rw [map_sub, map_sub, hn_even, dicyclicParity_one, hk₀, zero_sub, sub_zero]
        decide
      · simp [hword₀, cGen_def]
      · exact hpair_step (Or.inl rfl) (Or.inr rfl)
    · right; right; right
      refine ⟨(-1 : ZMod (2 * n)) - k₀, ?_, ?_, ?_⟩
      · rw [map_sub, dicyclicParity_neg_one, hk₀, sub_zero]
      · simp [hword₀, cGen_inv]
      · exact hpair_step (Or.inr (inv_inv _).symm) (Or.inl rfl)
  · rcases hvis₀ v hv₀ with h1 | ⟨m, hm, hv_eq, hnbr⟩ | ⟨l, hl, hv_eq, hnbr⟩ |
        ⟨l, hl, hv_eq, hnbr⟩
    · exact Or.inl h1
    · right; left
      refine ⟨m, hm, hv_eq, fun t ht ↦ ?_⟩
      have hmem := (hnbr t ht).1
      exact ⟨hvis_sub _ hmem, fun heq ↦ False.elim (hst₂_nmem (heq ▸ hmem))⟩
    · right; right; left
      refine ⟨l, hl, hv_eq, fun t ht ↦ ?_⟩
      have hmem := (hnbr t ht).1
      exact ⟨hvis_sub _ hmem, fun heq ↦ False.elim (hst₂_nmem (heq ▸ hmem))⟩
    · right; right; right
      refine ⟨l, hl, hv_eq, fun t ht ↦ ?_⟩
      have hmem := (hnbr t ht).1
      exact ⟨hvis_sub _ hmem, fun heq ↦ False.elim (hst₂_nmem (heq ▸ hmem))⟩

/-- General mirroring theorem for Player 2 winning `REL(Dic_n, S)` when `n ≥ 1` is even and
`symmGenSet S ⊆ {a, a⁻¹, x, b, c, c⁻¹}`. -/
theorem hasWinningStrategyREL_dicyclic_mirror {n : ℕ} [NeZero n] (heven : Even n)
    {S : Set (QuaternionGroup n)}
    (hS : symmGenSet S ⊆ {aGen n, (aGen n)⁻¹, xGen n, bGen n, cGen n, (cGen n)⁻¹}) :
    HasWinningStrategyREL S 1 := by
  have hn2 : 2 ≤ n := two_le_of_neZero_even heven
  let σ : RelatorStrategy (QuaternionGroup n) := fun st ↦ st.lastMove.getD 1
  refine hasWinningStrategyREL_of_invariant σ (MirrorInv S) ?_ ?_ ?_ ?_
  · simp only [MirrorInv, RelatorState.turn_initial, Nat.zero_mod, ↓reduceIte]
    refine ⟨RelatorState.isNoRepeat_initial, ⟨0, map_zero _, rfl⟩, ?_⟩
    intro v hv
    simp only [RelatorState.visited_initial, List.mem_singleton] at hv
    subst hv
    exact Or.inl ⟨0, map_zero _, rfl⟩
  · intro st hinv
    by_cases hturn : st.turn % 2 = 0
    · simp only [MirrorInv, hturn, ↓reduceIte] at hinv
      exact hinv.1
    · simp only [MirrorInv, hturn, ↓reduceIte] at hinv
      rcases hinv with ⟨st₀, s₀, rfl, hinv₀, _, hnot₀⟩
      exact RelatorState.isNoRepeat_step_iff.mpr ⟨hnot₀, hinv₀.1⟩
  · intro st hinv hturn
    have hturn0 : st.turn % 2 ≠ 0 := by omega
    simp only [MirrorInv, hturn0, ↓reduceIte] at hinv
    rcases hinv with ⟨st₀, s₀, rfl, hinv₀, hs₀, hnot₀⟩
    have hσ : σ (st₀.step s₀) = s₀ := by simp [σ]
    rw [hσ]
    have hne : s₀ ≠ s₀⁻¹ := inv_ne_self_of_mem_sixGenSet hn2 (hS hs₀.1)
    refine ⟨RelatorState.isLegalMove_step_iff.mpr ⟨hs₀.1, hne⟩, ?_⟩
    by_cases hrel : (st₀.step s₀).IsRelatorMove s₀
    · exact Or.inl hrel
    · right
      have hturn₂ : ((st₀.step s₀).step s₀).turn % 2 = 0 := by
        simp only [RelatorState.turn_step] at hturn ⊢
        omega
      simp only [MirrorInv, hturn₂, ↓reduceIte]
      exact mirrorEvenInv_step heven hS hinv₀ hs₀ hnot₀ hrel
  · intro st hinv hturn s hs
    have hturn0 : st.turn % 2 = 0 := by omega
    simp only [MirrorInv, hturn0, ↓reduceIte] at hinv
    have hnot : ¬ st.IsRelatorMove s := mirrorEvenInv_not_relator heven hS hinv hs
    refine ⟨hnot, ?_⟩
    have hturn₁ : (st.step s).turn % 2 ≠ 0 := by
      simp only [RelatorState.turn_step]
      omega
    simp only [MirrorInv, hturn₁, ↓reduceIte]
    exact ⟨st, s, rfl, hinv, hs, hnot⟩

/-- Player 2 has a winning strategy for `REL(Dic_n, twoGenSet n)` when `n ≥ 1` is even. -/
theorem hasWinningStrategyREL_twoGenSet_even {n : ℕ} [NeZero n] (heven : Even n) :
    HasWinningStrategyREL (twoGenSet n) 1 := by
  refine hasWinningStrategyREL_dicyclic_mirror heven ?_
  rw [symmGenSet_twoGenSet, xGen_inv]
  intro s hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp

/-- Player 2 has a winning strategy for `REL(Dic_n, {a, x})` when `n ≥ 1` is even. -/
theorem hasWinningStrategyREL_dicyclic_twoGen_even {n : ℕ} [NeZero n] (heven : Even n) :
    HasWinningStrategyREL
      ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup n)) 1 :=
  hasWinningStrategyREL_twoGenSet_even heven

/-- Player 2 has a winning strategy for `REL(Dic_n, threeGenSet n)` when `n ≥ 1` is even. -/
theorem hasWinningStrategyREL_threeGenSet_even {n : ℕ} [NeZero n] (heven : Even n) :
    HasWinningStrategyREL (threeGenSet n) 1 := by
  refine hasWinningStrategyREL_dicyclic_mirror heven ?_
  rw [symmGenSet_threeGenSet, bGen_inv]
  intro s hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Player 2 has a winning strategy for `REL(Dic_n, {a, b, c})` when `n ≥ 1` is even. -/
theorem hasWinningStrategyREL_dicyclic_threeGen_even {n : ℕ} [NeZero n] (heven : Even n) :
    HasWinningStrategyREL
      ({QuaternionGroup.a 1, QuaternionGroup.xa n, QuaternionGroup.xa (n - 1)} :
        Set (QuaternionGroup n)) 1 := by
  rw [← threeGenSet_eq]
  exact hasWinningStrategyREL_threeGenSet_even heven

end DicyclicEvenREL

end Papers.arxiv_2011_08915
