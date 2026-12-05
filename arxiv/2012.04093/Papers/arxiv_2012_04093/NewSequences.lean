module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Diego Jaramillo, "Hyperoperations in
   exponential fields", arXiv:2012.04093, https://arxiv.org/abs/2012.04093. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04093.Defs

/-!
# New Sequences of Regular Hyperoperations on Level Sets

This module develops the level-wise successor functions `S_n` and Peano systems on
`NatLevel w₀ n`, the regular hyperoperation sequences `[n : m]` (`levelHyperop`), the commutative
semiring structures `(NatLevel w₀ n, [n : 1], [n : 2])`, the shifting isomorphism theorem
(`th:oxford`), and the bridge identities connecting `[n : m]` with the commutative hyperoperations
`F w₀ n` under standard Lean axioms.

## Main declarations

- `levelSuccNat`, `levelSucc`, `levelPredNat`, `levelPred`: Recursive successor `S_n` and inverse
  predecessor `S_n⁻¹` on `NatLevel w₀ n`, together with Peano axioms and induction.
- `levelHyperop`: Regular hyperoperation sequence `a [n : m] b` on `NatLevel w₀ n`.
- `levelHyperopCommSemiring`: Verification that `(NatLevel w₀ n, [n : 1], [n : 2])` is a
  commutative semiring with identities `0` and `1`.
- `levelHyperop_succ_eq_E`, `th_oxford`, `levelHyperop_toNatLevel`: Shifting identity
  `a [n + 1 : m] b = E (L a [n : m] L b)` and transport from `H m`.
- `coro_cromwell`, `lem_cornell`, `prop_janeiro`, `prop_3to2`, `prop_manchester`: Identities
  equating `[n : 1]`, `[n : 2]`, and `[n : 3]` with `F w₀ n`, `F w₀ (n + 1)`, and iterated lower
  operations.

## Source correspondence

- `2-new-seq.tex`: Definition `def:seneca`, Remark (Peano systems), Definition `def:liverpool`,
  Proposition (`(\stackrel{n}{\mathbb{N}}, [n:1], [n:2])`), Theorem `th:oxford`, Corollary
  `coro:cromwell`, Lemma `lem:cornell`, Proposition `prop:janeiro`, Proposition `prop:3to2`,
  Proposition `prop:manchester`.
- Preprint: `arXiv:2012.04093` (Juan D. Jaramillo, *Hyperoperations in Exponential Fields*).

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2012_04093

/-! ### Successor `S_n`, Predecessor `S_n⁻¹`, and Peano Systems -/

/-- Recursive successor `S_n` on `ℕ` preserving `natLevelSet w₀ n`. -/
def levelSuccNat (w₀ : ℕ) : ℕ → ℕ → ℕ
  | 0 => Nat.succ
  | n + 1 => fun a ↦ E w₀ (levelSuccNat w₀ n (L w₀ a))

@[simp]
theorem levelSuccNat_zero (w₀ a : ℕ) : levelSuccNat w₀ 0 a = a + 1 := by rfl

@[simp]
theorem levelSuccNat_succ (w₀ n a : ℕ) :
    levelSuccNat w₀ (n + 1) a = E w₀ (levelSuccNat w₀ n (L w₀ a)) := by rfl

theorem levelSuccNat_iterate_E {w₀ : ℕ} (hw : 2 ≤ w₀) (n k : ℕ) :
    levelSuccNat w₀ n ((E w₀)^[n] k) = (E w₀)^[n] (k + 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', levelSuccNat_succ, L_E hw, ih,
      Function.iterate_succ_apply']

theorem levelSuccNat_mem_natLevelSet {w₀ : ℕ} (hw : 2 ≤ w₀) {n a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : levelSuccNat w₀ n a ∈ natLevelSet w₀ n := by
  rcases mem_natLevelSet_iff.mp ha with ⟨k, rfl⟩
  rw [levelSuccNat_iterate_E hw n k]
  exact iterate_E_mem_natLevelSet w₀ n (k + 1)

/-- Successor `S_n` on `NatLevel w₀ n`. -/
def levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) : NatLevel w₀ n :=
  ⟨levelSuccNat w₀ n a.val, levelSuccNat_mem_natLevelSet hw a.mem⟩

@[simp]
theorem levelSucc_val {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    (levelSucc hw n a).val = levelSuccNat w₀ n a.val := by rfl

theorem levelSucc_zero_val {w₀ : ℕ} (hw : 2 ≤ w₀) (a : NatLevel w₀ 0) :
    (levelSucc hw 0 a).val = a.val + 1 := by rfl

@[simp]
theorem NatLevel.stepL_toNatLevel {w₀ : ℕ} (hw : 2 ≤ w₀) (n k : ℕ) :
    NatLevel.stepL hw (toNatLevel w₀ (n + 1) k) = toNatLevel w₀ n k := by
  rw [← NatLevel.stepE_toNatLevel, NatLevel.stepL_stepE]

theorem levelSucc_succ {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ (n + 1)) :
    levelSucc hw (n + 1) a = NatLevel.stepE (levelSucc hw n (NatLevel.stepL hw a)) := by
  ext
  rw [levelSucc_val, NatLevel.stepE_val, levelSucc_val, NatLevel.stepL_val, levelSuccNat_succ]

@[simp]
theorem levelSucc_toNatLevel {w₀ : ℕ} (hw : 2 ≤ w₀) (n k : ℕ) :
    levelSucc hw n (toNatLevel w₀ n k) = toNatLevel w₀ n (k + 1) := by
  ext
  rw [levelSucc_val, toNatLevel_val, toNatLevel_val]
  exact levelSuccNat_iterate_E hw n k

@[simp]
theorem ofNatLevel_levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    ofNatLevel w₀ n (levelSucc hw n a) = ofNatLevel w₀ n a + 1 := by
  conv_lhs => rw [← toNatLevel_ofNatLevel hw n a]
  rw [levelSucc_toNatLevel, ofNatLevel_toNatLevel hw]

theorem levelSucc_stepE {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    levelSucc hw (n + 1) (NatLevel.stepE a) = NatLevel.stepE (levelSucc hw n a) := by
  rw [levelSucc_succ, NatLevel.stepL_stepE]

theorem stepL_levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ (n + 1)) :
    NatLevel.stepL hw (levelSucc hw (n + 1) a) = levelSucc hw n (NatLevel.stepL hw a) := by
  rw [levelSucc_succ, NatLevel.stepL_stepE]

theorem levelSucc_ne_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    levelSucc hw n a ≠ 0 := by
  intro h
  have h' := congrArg (ofNatLevel w₀ n) h
  rw [ofNatLevel_levelSucc hw, ← toNatLevel_zero, ofNatLevel_toNatLevel hw] at h'
  omega

theorem levelSucc_injective {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    Function.Injective (levelSucc hw n) := by
  intro a b h
  have h' := congrArg (ofNatLevel w₀ n) h
  rw [ofNatLevel_levelSucc hw, ofNatLevel_levelSucc hw] at h'
  have hk : ofNatLevel w₀ n a = ofNatLevel w₀ n b := by omega
  rw [← toNatLevel_ofNatLevel hw n a, ← toNatLevel_ofNatLevel hw n b, hk]

/-- Peano induction principle on `(NatLevel w₀ n, 0, levelSucc hw n)`. -/
theorem levelSucc_induction {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ)
    {P : NatLevel w₀ n → Prop} (h0 : P 0)
    (hs : ∀ a : NatLevel w₀ n, P a → P (levelSucc hw n a)) (a : NatLevel w₀ n) : P a := by
  have hnat : ∀ k : ℕ, P (toNatLevel w₀ n k) := by
    intro k
    induction k with
    | zero => simpa only [toNatLevel_zero] using h0
    | succ k ih =>
      rw [← levelSucc_toNatLevel hw]
      exact hs _ ih
  simpa only [toNatLevel_ofNatLevel hw] using hnat (ofNatLevel w₀ n a)

theorem eq_zero_or_exists_levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    a = 0 ∨ ∃ b : NatLevel w₀ n, a = levelSucc hw n b := by
  induction a using levelSucc_induction hw n with
  | h0 => exact Or.inl rfl
  | hs a _ => exact Or.inr ⟨a, rfl⟩

/-- Recursive predecessor `S_n⁻¹` on `ℕ` (totalized to `0` at `0`). -/
def levelPredNat (w₀ : ℕ) : ℕ → ℕ → ℕ
  | 0 => Nat.pred
  | n + 1 => fun a ↦ E w₀ (levelPredNat w₀ n (L w₀ a))

@[simp]
theorem levelPredNat_zero (w₀ a : ℕ) : levelPredNat w₀ 0 a = a - 1 := by rfl

@[simp]
theorem levelPredNat_succ (w₀ n a : ℕ) :
    levelPredNat w₀ (n + 1) a = E w₀ (levelPredNat w₀ n (L w₀ a)) := by rfl

theorem levelPredNat_iterate_E {w₀ : ℕ} (hw : 2 ≤ w₀) (n k : ℕ) :
    levelPredNat w₀ n ((E w₀)^[n] k) = (E w₀)^[n] (k - 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', levelPredNat_succ, L_E hw, ih,
      Function.iterate_succ_apply']

theorem levelPredNat_mem_natLevelSet {w₀ : ℕ} (hw : 2 ≤ w₀) {n a : ℕ}
    (ha : a ∈ natLevelSet w₀ n) : levelPredNat w₀ n a ∈ natLevelSet w₀ n := by
  rcases mem_natLevelSet_iff.mp ha with ⟨k, rfl⟩
  rw [levelPredNat_iterate_E hw n k]
  exact iterate_E_mem_natLevelSet w₀ n (k - 1)

/-- Inverse predecessor `S_n⁻¹` on `NatLevel w₀ n` (sending `0` to `0`). -/
def levelPred {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) : NatLevel w₀ n :=
  ⟨levelPredNat w₀ n a.val, levelPredNat_mem_natLevelSet hw a.mem⟩

@[simp]
theorem levelPred_val {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    (levelPred hw n a).val = levelPredNat w₀ n a.val := by rfl

theorem levelPred_succ {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ (n + 1)) :
    levelPred hw (n + 1) a = NatLevel.stepE (levelPred hw n (NatLevel.stepL hw a)) := by
  ext
  rw [levelPred_val, NatLevel.stepE_val, levelPred_val, NatLevel.stepL_val, levelPredNat_succ]

@[simp]
theorem levelPred_toNatLevel {w₀ : ℕ} (hw : 2 ≤ w₀) (n k : ℕ) :
    levelPred hw n (toNatLevel w₀ n k) = toNatLevel w₀ n (k - 1) := by
  ext
  rw [levelPred_val, toNatLevel_val, toNatLevel_val]
  exact levelPredNat_iterate_E hw n k

@[simp]
theorem levelPred_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    levelPred hw n 0 = 0 := by
  rw [← toNatLevel_zero, levelPred_toNatLevel]

@[simp]
theorem levelPred_levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    levelPred hw n (levelSucc hw n a) = a := by
  conv_lhs => rw [← toNatLevel_ofNatLevel hw n a]
  rw [levelSucc_toNatLevel, levelPred_toNatLevel, Nat.add_sub_cancel, toNatLevel_ofNatLevel hw]

theorem levelSucc_levelPred {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : NatLevel w₀ n}
    (ha : a ≠ 0) : levelSucc hw n (levelPred hw n a) = a := by
  rcases eq_zero_or_exists_levelSucc hw n a with rfl | ⟨b, rfl⟩
  · exact (ha rfl).elim
  · rw [levelPred_levelSucc]

@[simp]
theorem ofNatLevel_levelPred {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    ofNatLevel w₀ n (levelPred hw n a) = ofNatLevel w₀ n a - 1 := by
  conv_lhs => rw [← toNatLevel_ofNatLevel hw n a]
  rw [levelPred_toNatLevel, ofNatLevel_toNatLevel hw]

theorem ofNatLevel_levelPred_lt {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {a : NatLevel w₀ n}
    (ha : a ≠ 0) : ofNatLevel w₀ n (levelPred hw n a) < ofNatLevel w₀ n a := by
  rw [ofNatLevel_levelPred]
  rcases eq_zero_or_exists_levelSucc hw n a with rfl | ⟨b, rfl⟩
  · exact (ha rfl).elim
  · rw [ofNatLevel_levelSucc]
    omega

/-! ### Regular Hyperoperations `[n : m]` -/

/-- Sequence of regular hyperoperations `a [n : m] b` on `NatLevel w₀ n`. -/
def levelHyperop {w₀ : ℕ} (hw : 2 ≤ w₀) (n m : ℕ) (a b : NatLevel w₀ n) : NatLevel w₀ n :=
  match m with
  | 0 => levelSucc hw n b
  | m' + 1 =>
    if hb : b = 0 then
      match m' with
      | 0 => a
      | 1 => 0
      | _ + 2 => 1
    else
      levelHyperop hw n m' a (levelHyperop hw n (m' + 1) a (levelPred hw n b))
termination_by (m, ofNatLevel w₀ n b)
decreasing_by
  · exact Prod.Lex.right _ (ofNatLevel_levelPred_lt hw n hb)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self m')

@[simp]
theorem levelHyperop_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    levelHyperop hw n 0 a b = levelSucc hw n b := by
  rw [levelHyperop]

@[simp]
theorem levelHyperop_one_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    levelHyperop hw n 1 a 0 = a := by
  rw [levelHyperop]
  simp

@[simp]
theorem levelHyperop_two_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    levelHyperop hw n 2 a 0 = 0 := by
  rw [levelHyperop]
  simp

@[simp]
theorem levelHyperop_add_three_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n m : ℕ) (a : NatLevel w₀ n) :
    levelHyperop hw n (m + 3) a 0 = 1 := by
  rw [levelHyperop]
  simp

theorem levelHyperop_ge_three_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) {m : ℕ} (hm : 3 ≤ m)
    (a : NatLevel w₀ n) : levelHyperop hw n m a 0 = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact levelHyperop_add_three_zero hw n k a

theorem levelHyperop_succ_ne_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n m : ℕ) (a : NatLevel w₀ n)
    {b : NatLevel w₀ n} (hb : b ≠ 0) :
    levelHyperop hw n (m + 1) a b =
      levelHyperop hw n m a (levelHyperop hw n (m + 1) a (levelPred hw n b)) := by
  rw [levelHyperop.eq_def]
  simp [hb]

theorem levelHyperop_succ_levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n m : ℕ) (a b : NatLevel w₀ n) :
    levelHyperop hw n (m + 1) a (levelSucc hw n b) =
      levelHyperop hw n m a (levelHyperop hw n (m + 1) a b) := by
  rw [levelHyperop_succ_ne_zero hw n m a (levelSucc_ne_zero hw n b), levelPred_levelSucc]

theorem levelHyperop_zero_level {w₀ : ℕ} (hw : 2 ≤ w₀) (m a b : ℕ) :
    levelHyperop hw 0 m (toNatLevel w₀ 0 a) (toNatLevel w₀ 0 b) = toNatLevel w₀ 0 (H m a b) := by
  induction m generalizing a b with
  | zero => rw [levelHyperop_zero, levelSucc_toNatLevel, H_zero]
  | succ m ihm =>
    induction b with
    | zero =>
      cases m with
      | zero => rw [toNatLevel_zero, levelHyperop_one_zero, H_one_zero]
      | succ m =>
        cases m with
        | zero => rw [toNatLevel_zero, levelHyperop_two_zero, ← toNatLevel_zero, H_two_zero]
        | succ m =>
          rw [toNatLevel_zero, levelHyperop_add_three_zero, ← toNatLevel_one, H_ge_three_zero]
    | succ b ihb =>
      rw [← levelSucc_toNatLevel hw, levelHyperop_succ_levelSucc, ihb, ihm, H_recursion]

theorem levelHyperop_zero_level_val {w₀ : ℕ} (hw : 2 ≤ w₀) (m : ℕ) (a b : NatLevel w₀ 0) :
    (levelHyperop hw 0 m a b).val = H m a.val b.val := by
  have ha : toNatLevel w₀ 0 a.val = a := by
    ext
    rw [toNatLevel_val, Function.iterate_zero_apply]
  have hb : toNatLevel w₀ 0 b.val = b := by
    ext
    rw [toNatLevel_val, Function.iterate_zero_apply]
  have h := congrArg Order.NatLevel.val (levelHyperop_zero_level hw m a.val b.val)
  rwa [ha, hb, toNatLevel_val, Function.iterate_zero_apply] at h

/-! ### Semiring Structure `(NatLevel w₀ n, [n : 1], [n : 2])` -/

theorem levelHyperop_one_levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    levelHyperop hw n 1 a (levelSucc hw n b) = levelSucc hw n (levelHyperop hw n 1 a b) := by
  rw [levelHyperop_succ_levelSucc, levelHyperop_zero]

theorem zero_levelHyperop_one {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (b : NatLevel w₀ n) :
    levelHyperop hw n 1 0 b = b := by
  induction b using levelSucc_induction hw n with
  | h0 => exact levelHyperop_one_zero hw n 0
  | hs b ih => rw [levelHyperop_one_levelSucc, ih]

theorem levelSucc_levelHyperop_one {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    levelHyperop hw n 1 (levelSucc hw n a) b = levelSucc hw n (levelHyperop hw n 1 a b) := by
  induction b using levelSucc_induction hw n with
  | h0 => rw [levelHyperop_one_zero, levelHyperop_one_zero]
  | hs b ih => rw [levelHyperop_one_levelSucc, levelHyperop_one_levelSucc, ih]

theorem levelHyperop_one_comm {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    levelHyperop hw n 1 a b = levelHyperop hw n 1 b a := by
  induction b using levelSucc_induction hw n with
  | h0 => rw [levelHyperop_one_zero, zero_levelHyperop_one]
  | hs b ih => rw [levelHyperop_one_levelSucc, levelSucc_levelHyperop_one, ih]

theorem levelHyperop_one_assoc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b c : NatLevel w₀ n) :
    levelHyperop hw n 1 (levelHyperop hw n 1 a b) c =
      levelHyperop hw n 1 a (levelHyperop hw n 1 b c) := by
  induction c using levelSucc_induction hw n with
  | h0 => rw [levelHyperop_one_zero, levelHyperop_one_zero]
  | hs c ih =>
    rw [levelHyperop_one_levelSucc, levelHyperop_one_levelSucc, levelHyperop_one_levelSucc, ih]

theorem levelHyperop_two_levelSucc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    levelHyperop hw n 2 a (levelSucc hw n b) =
      levelHyperop hw n 1 a (levelHyperop hw n 2 a b) :=
  levelHyperop_succ_levelSucc hw n 1 a b

theorem levelHyperop_two_one {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ n) :
    levelHyperop hw n 2 a 1 = a := by
  rw [← toNatLevel_one, ← levelSucc_toNatLevel hw, toNatLevel_zero, levelHyperop_two_levelSucc,
    levelHyperop_two_zero, levelHyperop_one_zero]

theorem zero_levelHyperop_two {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (b : NatLevel w₀ n) :
    levelHyperop hw n 2 0 b = 0 := by
  induction b using levelSucc_induction hw n with
  | h0 => exact levelHyperop_two_zero hw n 0
  | hs b ih => rw [levelHyperop_two_levelSucc, ih, levelHyperop_one_zero]

theorem one_levelHyperop_two {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (b : NatLevel w₀ n) :
    levelHyperop hw n 2 1 b = b := by
  induction b using levelSucc_induction hw n with
  | h0 => exact levelHyperop_two_zero hw n 1
  | hs b ih =>
    rw [levelHyperop_two_levelSucc, ih, ← toNatLevel_one, ← levelSucc_toNatLevel hw,
      toNatLevel_zero, levelSucc_levelHyperop_one, zero_levelHyperop_one]

theorem levelHyperop_two_left_distrib {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ)
    (a b c : NatLevel w₀ n) :
    levelHyperop hw n 2 a (levelHyperop hw n 1 b c) =
      levelHyperop hw n 1 (levelHyperop hw n 2 a b) (levelHyperop hw n 2 a c) := by
  induction c using levelSucc_induction hw n with
  | h0 => rw [levelHyperop_one_zero, levelHyperop_two_zero, levelHyperop_one_zero]
  | hs c ih =>
    rw [levelHyperop_one_levelSucc, levelHyperop_two_levelSucc, ih, levelHyperop_two_levelSucc,
      ← levelHyperop_one_assoc, levelHyperop_one_comm hw n a (levelHyperop hw n 2 a b),
      levelHyperop_one_assoc]

theorem levelHyperop_two_right_distrib {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ)
    (a b c : NatLevel w₀ n) :
    levelHyperop hw n 2 (levelHyperop hw n 1 a b) c =
      levelHyperop hw n 1 (levelHyperop hw n 2 a c) (levelHyperop hw n 2 b c) := by
  induction c using levelSucc_induction hw n with
  | h0 => rw [levelHyperop_two_zero, levelHyperop_two_zero, levelHyperop_two_zero,
    levelHyperop_one_zero]
  | hs c ih =>
    rw [levelHyperop_two_levelSucc, ih, levelHyperop_two_levelSucc, levelHyperop_two_levelSucc]
    rw [levelHyperop_one_assoc, levelHyperop_one_assoc]
    congr 1
    rw [← levelHyperop_one_assoc, levelHyperop_one_comm hw n b (levelHyperop hw n 2 a c),
      levelHyperop_one_assoc]

theorem levelHyperop_two_comm {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    levelHyperop hw n 2 a b = levelHyperop hw n 2 b a := by
  induction b using levelSucc_induction hw n with
  | h0 => rw [levelHyperop_two_zero, zero_levelHyperop_two]
  | hs b ih =>
    rw [levelHyperop_two_levelSucc, ih]
    have h1 : levelSucc hw n b = levelHyperop hw n 1 1 b := by
      rw [← toNatLevel_one, ← levelSucc_toNatLevel hw, toNatLevel_zero,
        levelSucc_levelHyperop_one, zero_levelHyperop_one]
    rw [h1, levelHyperop_two_right_distrib, one_levelHyperop_two, levelHyperop_one_comm]

theorem levelHyperop_two_assoc {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b c : NatLevel w₀ n) :
    levelHyperop hw n 2 (levelHyperop hw n 2 a b) c =
      levelHyperop hw n 2 a (levelHyperop hw n 2 b c) := by
  induction c using levelSucc_induction hw n with
  | h0 => rw [levelHyperop_two_zero, levelHyperop_two_zero, levelHyperop_two_zero]
  | hs c ih => rw [levelHyperop_two_levelSucc, levelHyperop_two_levelSucc,
    levelHyperop_two_left_distrib, ih]

private theorem levelHyperop_one_toNatLevel_add {w₀ : ℕ} (hw : 2 ≤ w₀) (n x y : ℕ) :
    levelHyperop hw n 1 (toNatLevel w₀ n x) (toNatLevel w₀ n y) = toNatLevel w₀ n (x + y) := by
  induction y with
  | zero => rw [toNatLevel_zero, levelHyperop_one_zero, Nat.add_zero]
  | succ y ih =>
    rw [← levelSucc_toNatLevel hw, levelHyperop_one_levelSucc, ih, levelSucc_toNatLevel,
      Nat.add_assoc]

/-- The tuple `(NatLevel w₀ n, [n : 1], [n : 2])` forms a commutative semiring with additive
identity `0` and multiplicative identity `1`. -/
@[instance_reducible]
def levelHyperopCommSemiring {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    CommSemiring (NatLevel w₀ n) where
  add := levelHyperop hw n 1
  add_assoc := levelHyperop_one_assoc hw n
  zero := 0
  zero_add := zero_levelHyperop_one hw n
  add_zero := levelHyperop_one_zero hw n
  nsmul := @nsmulRec (NatLevel w₀ n) ⟨0⟩ ⟨levelHyperop hw n 1⟩
  add_comm := levelHyperop_one_comm hw n
  mul := levelHyperop hw n 2
  left_distrib := levelHyperop_two_left_distrib hw n
  right_distrib := levelHyperop_two_right_distrib hw n
  zero_mul := zero_levelHyperop_two hw n
  mul_zero := levelHyperop_two_zero hw n
  mul_assoc := levelHyperop_two_assoc hw n
  one := 1
  one_mul := one_levelHyperop_two hw n
  mul_one := levelHyperop_two_one hw n
  mul_comm := levelHyperop_two_comm hw n
  natCast := toNatLevel w₀ n
  natCast_zero := rfl
  natCast_succ k := (levelHyperop_one_toNatLevel_add hw n k 1).symm
  npow := @npowRec (NatLevel w₀ n) ⟨1⟩ ⟨levelHyperop hw n 2⟩

theorem levelHyperopCommSemiring_add {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    (levelHyperopCommSemiring hw n).add = levelHyperop hw n 1 := by rfl

theorem levelHyperopCommSemiring_mul {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    (levelHyperopCommSemiring hw n).mul = levelHyperop hw n 2 := by rfl

theorem levelHyperopCommSemiring_zero {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    (levelHyperopCommSemiring hw n).zero = 0 := by rfl

theorem levelHyperopCommSemiring_one {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) :
    (levelHyperopCommSemiring hw n).one = 1 := by rfl

/-! ### Shifting Theorem, Commutative Hyperoperations, and Recursive Identities -/

/-- Shifting theorem (`th:oxford`): `a [n + 1 : m] b = E (L a [n : m] L b)`. -/
theorem levelHyperop_succ_eq_E {w₀ : ℕ} (hw : 2 ≤ w₀) (n m : ℕ)
    (a b : NatLevel w₀ (n + 1)) :
    levelHyperop hw (n + 1) m a b =
      NatLevel.stepE (levelHyperop hw n m (NatLevel.stepL hw a) (NatLevel.stepL hw b)) := by
  induction m generalizing a b with
  | zero =>
    rw [levelHyperop_zero, levelHyperop_zero, levelSucc_succ]
  | succ m ihm =>
    induction b using levelSucc_induction hw (n + 1) with
    | h0 =>
      have h0L : NatLevel.stepL hw (0 : NatLevel w₀ (n + 1)) = 0 := by
        rw [← toNatLevel_zero, NatLevel.stepL_toNatLevel, toNatLevel_zero]
      rw [h0L]
      cases m with
      | zero => rw [levelHyperop_one_zero, levelHyperop_one_zero, NatLevel.stepE_stepL]
      | succ m =>
        cases m with
        | zero =>
          rw [levelHyperop_two_zero, levelHyperop_two_zero, ← toNatLevel_zero (n := n),
            NatLevel.stepE_toNatLevel, toNatLevel_zero]
        | succ m =>
          rw [levelHyperop_add_three_zero, levelHyperop_add_three_zero,
            ← toNatLevel_one (n := n), NatLevel.stepE_toNatLevel, toNatLevel_one]
    | hs b ihb =>
      rw [levelHyperop_succ_levelSucc, ihb, ihm, NatLevel.stepL_stepE, stepL_levelSucc,
        levelHyperop_succ_levelSucc]

/-- Value-level form of Theorem `th:oxford` for `1 ≤ n`. -/
theorem th_oxford {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (a b : NatLevel w₀ n) :
    (levelHyperop hw n m a b).val =
      E w₀ (levelHyperop hw (n - 1) m
        ⟨L w₀ a.val, L_mem_natLevelSet hw (by rw [Nat.sub_add_cancel hn]; exact a.mem)⟩
        ⟨L w₀ b.val, L_mem_natLevelSet hw (by rw [Nat.sub_add_cancel hn]; exact b.mem)⟩).val := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hL : ∀ (x : NatLevel w₀ (k + 1)) (hx : L w₀ x.val ∈ natLevelSet w₀ ((k + 1) - 1)),
      (⟨L w₀ x.val, hx⟩ : NatLevel w₀ ((k + 1) - 1)) = NatLevel.stepL hw x := fun x _ ↦ by
    ext
    rw [NatLevel.stepL_val]
  rw [hL a, hL b]
  have h := congrArg Order.NatLevel.val (levelHyperop_succ_eq_E hw k m a b)
  rw [NatLevel.stepE_val] at h
  exact h

theorem levelHyperop_toNatLevel {w₀ : ℕ} (hw : 2 ≤ w₀) (n m x y : ℕ) :
    levelHyperop hw n m (toNatLevel w₀ n x) (toNatLevel w₀ n y) = toNatLevel w₀ n (H m x y) := by
  induction n with
  | zero => exact levelHyperop_zero_level hw m x y
  | succ n ih =>
    rw [levelHyperop_succ_eq_E, NatLevel.stepL_toNatLevel, NatLevel.stepL_toNatLevel, ih,
      NatLevel.stepE_toNatLevel]

/-- Corollary `coro:cromwell`: `a [n : 2] b = F_{n + 1}(a, b)`. -/
theorem coro_cromwell {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    (levelHyperop hw n 2 a b).val = F w₀ (n + 1) a.val b.val := by
  induction n with
  | zero => rw [levelHyperop_zero_level_val, F_one, H_two]
  | succ n ih =>
    rw [levelHyperop_succ_eq_E, NatLevel.stepE_val, ih, NatLevel.stepL_val, NatLevel.stepL_val,
      F_add_two]

theorem levelHyperop_two_eq_mul {w₀ : ℕ} [Fact (2 ≤ w₀)] {hw : 2 ≤ w₀} (n : ℕ)
    (a b : NatLevel w₀ n) : levelHyperop hw n 2 a b = a * b := by
  ext
  rw [coro_cromwell hw n a b, NatLevel.mul_val]

/-- `k`-fold right-associated iterated binary operation (`1` copy for `k ≤ 1`, `op a (...)` for
`k + 1`). -/
def iterBinOp {α : Type*} (op : α → α → α) (a : α) : ℕ → α
  | 0 => a
  | 1 => a
  | k + 2 => op a (iterBinOp op a (k + 1))

theorem iterBinOp_zero {α : Type*} (op : α → α → α) (a : α) : iterBinOp op a 0 = a := by rfl

@[simp]
theorem iterBinOp_one {α : Type*} (op : α → α → α) (a : α) : iterBinOp op a 1 = a := by rfl

theorem iterBinOp_succ {α : Type*} (op : α → α → α) (a : α) {k : ℕ} (hk : 1 ≤ k) :
    iterBinOp op a (k + 1) = op a (iterBinOp op a k) := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem map_iterBinOp {α β : Type*} (f : α → β) (op₁ : α → α → α)
    (op₂ : β → β → β) (hf : ∀ x y, f (op₁ x y) = op₂ (f x) (f y)) (a : α) (k : ℕ) :
    f (iterBinOp op₁ a k) = iterBinOp op₂ (f a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k => rw [iterBinOp_succ op₁ a (Nat.succ_pos k), hf, ih,
      iterBinOp_succ op₂ (f a) (Nat.succ_pos k)]

private theorem levelHyperop_two_toNatLevel_eq_iterBinOp {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ)
    (a : NatLevel w₀ n) {k : ℕ} (hk : 1 ≤ k) :
    levelHyperop hw n 2 a (toNatLevel w₀ n k) = iterBinOp (levelHyperop hw n 1) a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [toNatLevel_one, levelHyperop_two_one, iterBinOp_one]
    | succ k =>
      rw [← levelSucc_toNatLevel hw, levelHyperop_two_levelSucc, ih (Nat.succ_pos k),
        iterBinOp_succ _ _ (Nat.succ_pos k)]

private theorem iterate_L_natLevel_succ_pos {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ)
    (b : NatLevel w₀ (n + 1)) : 1 ≤ (L w₀)^[n] b.val := by
  have hb : b = toNatLevel w₀ (n + 1) (ofNatLevel w₀ (n + 1) b) :=
    (toNatLevel_ofNatLevel hw (n + 1) b).symm
  rw [hb, toNatLevel_val, Function.iterate_succ_apply, iterate_L_iterate_E hw, E_eq_pow]
  exact Nat.one_le_pow _ _ (by omega)

private theorem toNatLevel_iterate_L_eq_castPred {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ)
    (b : NatLevel w₀ (n + 1)) :
    toNatLevel w₀ n ((L w₀)^[n] b.val) = b.castPred := by
  ext
  rw [toNatLevel_val, NatLevel.castPred_val,
    iterate_E_iterate_L_eq_self hw (natLevelSet_succ_subset w₀ n b.mem)]

private theorem stepE_stepL_castPred {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ}
    (a : NatLevel w₀ (n + 2)) :
    NatLevel.stepE (NatLevel.stepL hw a).castPred = a.castPred := by
  ext
  rw [NatLevel.stepE_val, NatLevel.castPred_val, NatLevel.stepL_val, NatLevel.castPred_val]
  exact E_L_eq_self_of_succ hw (natLevelSet_succ_subset w₀ (n + 1) a.mem)

private theorem iterate_L_stepL_val {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (b : NatLevel w₀ (n + 2)) :
    (L w₀)^[n] (NatLevel.stepL hw b).val = (L w₀)^[n + 1] b.val := by
  rw [NatLevel.stepL_val, Function.iterate_succ_apply]

/-- Lemma `lem:cornell`: `a [n + 1 : 1] b` equals the `L^[n](b)`-fold iterated `[n : 1]`
application on `a`. -/
theorem lem_cornell {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ (n + 1)) :
    (levelHyperop hw (n + 1) 1 a b).castPred =
      iterBinOp (levelHyperop hw n 1) a.castPred ((L w₀)^[n] b.val) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, ← levelHyperop_two_toNatLevel_eq_iterBinOp hw 0 a.castPred
      (by simpa using iterate_L_natLevel_succ_pos hw 0 b)]
    ext
    rw [NatLevel.castPred_val, levelHyperop_succ_eq_E, NatLevel.stepE_val,
      levelHyperop_zero_level_val, levelHyperop_zero_level_val, NatLevel.castPred_val,
      toNatLevel_val, Function.iterate_zero_apply, prop_mrule hw a.mem b.mem,
      NatLevel.stepL_val, NatLevel.stepL_val]
  | succ n ih =>
    have hstep : (levelHyperop hw (n + 2) 1 a b).castPred =
        NatLevel.stepE
          (levelHyperop hw (n + 1) 1 (NatLevel.stepL hw a) (NatLevel.stepL hw b)).castPred := by
      ext
      rw [NatLevel.castPred_val, NatLevel.stepE_val, NatLevel.castPred_val,
        levelHyperop_succ_eq_E, NatLevel.stepE_val]
    have hmap := map_iterBinOp (NatLevel.stepE (w₀ := w₀) (n := n)) (levelHyperop hw n 1)
      (levelHyperop hw (n + 1) 1) (fun x y ↦ by
        rw [levelHyperop_succ_eq_E, NatLevel.stepL_stepE, NatLevel.stepL_stepE])
      (NatLevel.stepL hw a).castPred ((L w₀)^[n] (NatLevel.stepL hw b).val)
    rw [hstep, ih (NatLevel.stepL hw a) (NatLevel.stepL hw b), hmap, stepE_stepL_castPred hw a,
      iterate_L_stepL_val hw n b]

theorem lem_cornell_val {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ (n + 1)) :
    (levelHyperop hw (n + 1) 1 a b).val =
      (iterBinOp (levelHyperop hw n 1) a.castPred ((L w₀)^[n] b.val)).val := by
  rw [← NatLevel.castPred_val (levelHyperop hw (n + 1) 1 a b), lem_cornell hw n a b]

theorem lem_cornell_ge_one {w₀ : ℕ} (hw : 2 ≤ w₀) {n : ℕ} (hn : 1 ≤ n)
    (a b : NatLevel w₀ n) :
    (levelHyperop hw n 1 a b).val =
      (iterBinOp (levelHyperop hw (n - 1) 1)
        ⟨a.val, natLevelSet_subset_of_le (Nat.sub_le n 1) a.mem⟩
        ((L w₀)^[n - 1] b.val)).val := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have ha : (⟨a.val, natLevelSet_subset_of_le (Nat.sub_le k.succ 1) a.mem⟩ :
      NatLevel w₀ k) = a.castPred := by
    ext
    rw [NatLevel.castPred_val]
  rw [ha]
  exact lem_cornell_val hw k a b

theorem prop_janeiro_castPred {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ (n + 1)) :
    levelHyperop hw n 2 a.castPred b.castPred = (levelHyperop hw (n + 1) 1 a b).castPred := by
  rw [← toNatLevel_iterate_L_eq_castPred hw n b,
    levelHyperop_two_toNatLevel_eq_iterBinOp hw n a.castPred (iterate_L_natLevel_succ_pos hw n b),
    lem_cornell hw n a b]

/-- Proposition `prop:janeiro`: for `a, b ∈ NatLevel w₀ (n + 1)`,
`a [n : 2] b = a [n + 1 : 1] b`. -/
theorem prop_janeiro {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ (n + 1)) :
    (levelHyperop hw n 2 a.castPred b.castPred).val = (levelHyperop hw (n + 1) 1 a b).val := by
  rw [← NatLevel.castPred_val (levelHyperop hw (n + 1) 1 a b), prop_janeiro_castPred hw n a b]

/-- Proposition `prop:3to2`: for `a ∈ NatLevel w₀ (n + 1)` and `b ∈ NatLevel w₀ n`,
`a [n : 3] b = a [n + 1 : 2] E b`. -/
theorem prop_3to2 {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a : NatLevel w₀ (n + 1))
    (b : NatLevel w₀ n) :
    (levelHyperop hw n 3 a.castPred b).val =
      (levelHyperop hw (n + 1) 2 a b.stepE).val := by
  induction b using levelSucc_induction hw n with
  | h0 =>
    have h0E : (0 : NatLevel w₀ n).stepE = (0 : NatLevel w₀ (n + 1)) := by
      rw [← toNatLevel_zero, NatLevel.stepE_toNatLevel, toNatLevel_zero]
    rw [levelHyperop_add_three_zero, h0E, levelHyperop_two_zero, natLevel_one_eq_next_zero]
  | hs b ih =>
    have hsuccE : (levelSucc hw n b).stepE = levelSucc hw (n + 1) b.stepE :=
      (levelSucc_stepE hw n b).symm
    have hcast : levelHyperop hw n 3 a.castPred b =
        (levelHyperop hw (n + 1) 2 a b.stepE).castPred := by
      ext
      rw [NatLevel.castPred_val]
      exact ih
    rw [hsuccE, levelHyperop_succ_levelSucc, levelHyperop_succ_levelSucc, hcast,
      prop_janeiro hw n a (levelHyperop hw (n + 1) 2 a b.stepE)]

/-- Proposition `prop:manchester`: for `a, b ∈ NatLevel w₀ n`, `a [n : 1] b = F_n(a, b)`. -/
theorem prop_manchester {w₀ : ℕ} (hw : 2 ≤ w₀) (n : ℕ) (a b : NatLevel w₀ n) :
    (levelHyperop hw n 1 a b).val = F w₀ n a.val b.val := by
  cases n with
  | zero => rw [levelHyperop_zero_level_val, F_zero, H_one]
  | succ n =>
    rw [← prop_janeiro hw n a b, coro_cromwell hw n a.castPred b.castPred,
      NatLevel.castPred_val, NatLevel.castPred_val]

theorem levelHyperop_one_eq_add {w₀ : ℕ} [Fact (2 ≤ w₀)] {hw : 2 ≤ w₀} (n : ℕ)
    (a b : NatLevel w₀ n) : levelHyperop hw n 1 a b = a + b := by
  ext
  rw [prop_manchester hw n a b, NatLevel.add_val]

end Papers.arxiv_2012_04093
