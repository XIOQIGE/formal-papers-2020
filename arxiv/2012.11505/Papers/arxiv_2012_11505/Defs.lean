module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Ilyuta, "The generalized
   Gassert-Shor formula as combinatorial Stokes theorem", arXiv:2012.11505 (v1),
   https://arxiv.org/abs/2012.11505. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.NumericalSemigroup.Basic
public import TauCeti.NumberTheory.NumericalSemigroup.Apery
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Generalized Gassert–Shor Formula: Foundations and Canonical Path

This file formalizes Sections 1 and 2 of Gennadiy Ilyuta, *"The generalized Gassert-Shor formula
as combinatorial Stokes theorem"* (`arXiv:2012.11505v1`):

1. **Section 1 (Equations (1)–(3))**: For a numerical semigroup `S : AddSubmonoid ℕ` and nonzero
   `m ∈ S`, the residue-class gap counts `A_i = aperyMin S m i / m` for `i ∈ I_m = {0, …, m - 1}`,
   the residue-class gap decomposition `{i, i + m, …, i + m (A_i - 1)} ⊆ C(S)` (Equation (1)),
   the decomposition `S = S^{(m)} + m ℤ_{≥ 0}` (Equation (2)), the relation `a_i = m A_i + i`, and
   the Gassert–Shor formula (Equation (3)) proved via residue-class telescoping.
2. **Section 2 (Equations (4)–(5))**: The Apéry-set update under adjoining the Frobenius number
   `F(S)` (`S̄^{(m)} \ {F(S)} = S^{(m)} \ {F(S) + m}`), the determinant telescoping identity along
   a path `V_0 - V_1 - … - V_l` and its `p = 1` additive (`sum_path_diff`, Equation (4)) and
   multiplicative specializations, the canonical path `S = S_n - S_{n-1} - … - S_1 - S_0 = ℤ_{≥ 0}`
   with `F(S_i) = c_i` and `T_i = S_i^{(m)} \ {c_i + m} = S_{i-1}^{(m)} \ {c_i}`, Equation (5),
   and the canonical-path derivation of the Gassert–Shor formula (3).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2012_11505

/-! ## Section 1: Numerical Semigroups, Apéry Sets, and the Gassert–Shor Formula -/

/-- The minimal element `a_i` of `S` congruent to `i` modulo `m` (`main.tex` line 72). -/
noncomputable def aperyMin (S : AddSubmonoid ℕ) (m i : ℕ) : ℕ :=
  sInf {u : ℕ | u ∈ S ∧ u ≡ i [MOD m]}

theorem aperyMin_def (S : AddSubmonoid ℕ) (m i : ℕ) :
    aperyMin S m i = sInf {u : ℕ | u ∈ S ∧ u ≡ i [MOD m]} := by rfl

theorem aperyMin_zero_right (S : AddSubmonoid ℕ) (m : ℕ) :
    aperyMin S m 0 = 0 :=
  le_antisymm (Nat.sInf_le ⟨S.zero_mem, rfl⟩) (Nat.zero_le _)

theorem aperyMin_le_of_mem_of_modEq {S : AddSubmonoid ℕ} {m i u : ℕ}
    (hu : u ∈ S) (hmod : u ≡ i [MOD m]) : aperyMin S m i ≤ u :=
  Nat.sInf_le ⟨hu, hmod⟩

theorem isLeast_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) (i : ℕ) :
    IsLeast {u : ℕ | u ∈ S ∧ u ≡ i [MOD m]} (aperyMin S m i) := by
  obtain ⟨w, hw, hmod⟩ := hS.exists_mem_aperySet_modEq hm_pos.ne' i
  have hmem : aperyMin S m i ∈ {u : ℕ | u ∈ S ∧ u ≡ i [MOD m]} :=
    Nat.sInf_mem ⟨w, (AddSubmonoid.mem_aperySet.mp hw).1, hmod⟩
  exact ⟨hmem, fun _ hu ↦ aperyMin_le_of_mem_of_modEq hu.1 hu.2⟩

theorem aperyMin_eq_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) (i w : ℕ) :
    aperyMin S m i = w ↔ IsLeast {u : ℕ | u ∈ S ∧ u ≡ i [MOD m]} w :=
  ⟨fun h ↦ h ▸ isLeast_aperyMin hS hm_pos i,
   fun hw ↦ (isLeast_aperyMin hS hm_pos i).unique hw⟩

theorem aperyMin_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) (i : ℕ) : aperyMin S m i ∈ S :=
  (isLeast_aperyMin hS hm_pos i).1.1

theorem aperyMin_modEq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) (i : ℕ) : aperyMin S m i ≡ i [MOD m] :=
  (isLeast_aperyMin hS hm_pos i).1.2

theorem aperyMin_mod {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m i : ℕ} (hi : i < m) : aperyMin S m i % m = i := by
  have hmod := aperyMin_modEq hS (Nat.zero_lt_of_lt hi) i
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using hmod

theorem div_mul_add_eq_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m i : ℕ} (hi : i < m) : m * (aperyMin S m i / m) + i = aperyMin S m i := by
  have h := Nat.div_add_mod (aperyMin S m i) m
  rwa [aperyMin_mod hS hi] at h

theorem injOn_aperyMin_range {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (_hm_pos : 0 < m) : Set.InjOn (aperyMin S m) (Finset.range m) := by
  intro i₁ hi₁ i₂ hi₂ hxy
  rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
  have h1 := aperyMin_mod hS hi₁
  have h2 := aperyMin_mod hS hi₂
  rw [hxy, h2] at h1
  exact h1.symm

private noncomputable def insertFrobeniusRaw {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : AddSubmonoid ℕ where
  carrier := insert S.numericalFrobenius.toNat (S : Set ℕ)
  zero_mem' := Set.mem_insert_of_mem _ S.zero_mem
  add_mem' := by
    intro a b ha hb
    have hF_nonneg := AddSubmonoid.numericalFrobenius_nonneg hS hne
    have hF_notMem := AddSubmonoid.numericalFrobenius_toNat_notMem hS hne
    have hF_pos : 0 < S.numericalFrobenius.toNat :=
      Nat.pos_of_ne_zero (fun h0 ↦ hF_notMem (h0 ▸ S.zero_mem))
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Set.mem_insert_of_mem _ (AddSubmonoid.mem_of_numericalFrobenius_lt hS (by omega))
    · by_cases hb0 : b = 0
      · subst hb0; simp
      · exact Set.mem_insert_of_mem _ (AddSubmonoid.mem_of_numericalFrobenius_lt hS (by omega))
    · by_cases ha0 : a = 0
      · subst ha0; simp
      · exact Set.mem_insert_of_mem _ (AddSubmonoid.mem_of_numericalFrobenius_lt hS (by omega))
    · exact Set.mem_insert_of_mem _ (S.add_mem ha hb)

/-- Adjoining the Frobenius number `F(S)` to a proper numerical semigroup `S`
(`main.tex` line 97). -/
noncomputable def insertFrobenius (S : AddSubmonoid ℕ) : AddSubmonoid ℕ :=
  @dite _ (S.IsNumericalSemigroup ∧ S ≠ ⊤) (Classical.propDecidable _)
    (fun h ↦ insertFrobeniusRaw h.1 h.2) (fun _ ↦ S)

theorem insertFrobenius_def (S : AddSubmonoid ℕ) :
    (insertFrobenius S : Set ℕ) =
      @ite (Set ℕ) (S.IsNumericalSemigroup ∧ S ≠ ⊤) (Classical.propDecidable _)
        (insert S.numericalFrobenius.toNat (S : Set ℕ)) (S : Set ℕ) := by
  by_cases h : S.IsNumericalSemigroup ∧ S ≠ ⊤
  · simp [insertFrobenius, insertFrobeniusRaw, h]
  · simp [insertFrobenius, h]

theorem mem_insertFrobenius_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {n : ℕ} :
    n ∈ insertFrobenius S ↔ n = S.numericalFrobenius.toNat ∨ n ∈ S := by
  rw [← SetLike.mem_coe, insertFrobenius_def]
  simp [hS, hne]

theorem isNumericalSemigroup_insertFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : (insertFrobenius S).IsNumericalSemigroup := by
  by_cases hne : S = ⊤
  · simp [insertFrobenius, hne]
  · have hfin : (S : Set ℕ)ᶜ.Finite := by rwa [← AddSubmonoid.isNumericalSemigroup_def]
    rw [AddSubmonoid.isNumericalSemigroup_def]
    refine hfin.subset fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_insertFrobenius_iff hS hne, not_or] at hn ⊢
    exact hn.2

theorem numericalGenus_insertFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : (insertFrobenius S).numericalGenus + 1 = S.numericalGenus := by
  have hS' := isNumericalSemigroup_insertFrobenius hS
  have hF_notMem : S.numericalFrobenius.toNat ∉ S :=
    AddSubmonoid.numericalFrobenius_toNat_notMem hS hne
  have hset : S.numericalGaps =
    insert S.numericalFrobenius.toNat (insertFrobenius S).numericalGaps := by
    ext x
    simp only [AddSubmonoid.mem_numericalGaps, Set.mem_insert_iff,
      mem_insertFrobenius_iff hS hne, not_or]
    by_cases hx : x = S.numericalFrobenius.toNat
    · subst hx; simp [hF_notMem]
    · simp [hx]
  have hnot : S.numericalFrobenius.toNat ∉ (insertFrobenius S).numericalGaps := by
    simp [AddSubmonoid.mem_numericalGaps, mem_insertFrobenius_iff hS hne]
  rw [AddSubmonoid.numericalGenus_def, AddSubmonoid.numericalGenus_def, hset,
    Set.ncard_insert_of_notMem hnot hS'.finite_numericalGaps]

theorem numericalFrobenius_insertFrobenius_lt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : (insertFrobenius S).numericalFrobenius < S.numericalFrobenius := by
  have hS' := isNumericalSemigroup_insertFrobenius hS
  have hF_nonneg := AddSubmonoid.numericalFrobenius_nonneg hS hne
  by_cases htop : insertFrobenius S = ⊤
  · rw [htop, AddSubmonoid.numericalFrobenius_top]
    omega
  · have hF'_not : (insertFrobenius S).numericalFrobenius.toNat ∉ insertFrobenius S :=
      AddSubmonoid.numericalFrobenius_toNat_notMem hS' htop
    have hF'_nonneg := AddSubmonoid.numericalFrobenius_nonneg hS' htop
    rw [mem_insertFrobenius_iff hS hne, not_or] at hF'_not
    have hle : (insertFrobenius S).numericalFrobenius.toNat ≤ S.numericalFrobenius.toNat := by
      by_contra hgt
      have hmemS : (insertFrobenius S).numericalFrobenius.toNat ∈ S :=
        AddSubmonoid.mem_of_numericalFrobenius_lt hS (by omega)
      exact hF'_not.2 hmemS
    omega

/-- The finite set of gaps `C(S) = ℕ \ S` of a numerical semigroup `S`, as a `Finset ℕ`
(`main.tex` line 56). -/
noncomputable def gapFinset (S : AddSubmonoid ℕ) : Finset ℕ :=
  @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
    (fun hS ↦ hS.finite_numericalGaps.toFinset) (fun _ ↦ ∅)

theorem gapFinset_def (S : AddSubmonoid ℕ) :
    gapFinset S =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun hS ↦ hS.finite_numericalGaps.toFinset) (fun _ ↦ ∅) := by rfl

theorem gapFinset_of_isNumericalSemigroup {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    gapFinset S = hS.finite_numericalGaps.toFinset := by
  simp [gapFinset, hS]

@[simp]
theorem mem_gapFinset_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {c : ℕ} :
    c ∈ gapFinset S ↔ c ∉ S := by
  simp [gapFinset, hS, AddSubmonoid.mem_numericalGaps]

@[simp]
theorem card_gapFinset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (gapFinset S).card = S.numericalGenus := by
  rw [gapFinset_of_isNumericalSemigroup hS, AddSubmonoid.numericalGenus_def,
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

@[simp]
theorem gapFinset_top : gapFinset (⊤ : AddSubmonoid ℕ) = ∅ := by
  ext x
  simp [AddSubmonoid.isNumericalSemigroup_top]

/-- The Apéry set `S^{(m)}` of a numerical semigroup `S` with respect to `m`, as a `Finset ℕ`
(`main.tex` line 60). -/
noncomputable def aperyFinset (S : AddSubmonoid ℕ) (m : ℕ) : Finset ℕ :=
  @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
    (fun hS ↦ (hS.finite_aperySet (n := m)).toFinset) (fun _ ↦ ∅)

theorem aperyFinset_def (S : AddSubmonoid ℕ) (m : ℕ) :
    aperyFinset S m =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun hS ↦ (hS.finite_aperySet (n := m)).toFinset) (fun _ ↦ ∅) := by rfl

theorem aperyFinset_of_isNumericalSemigroup {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (m : ℕ) :
    aperyFinset S m = (hS.finite_aperySet (n := m)).toFinset := by
  simp [aperyFinset, hS]

@[simp]
theorem mem_aperyFinset_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m s : ℕ} :
    s ∈ aperyFinset S m ↔ s ∈ S.aperySet m := by
  simp [aperyFinset, hS]

@[simp]
theorem card_aperyFinset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) :
    (aperyFinset S m).card = m := by
  rw [aperyFinset_of_isNumericalSemigroup hS, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
    hS.ncard_aperySet hm]

/-- The standard residue system `I_m = {0, 1, …, m - 1}` (`main.tex` line 58). -/
def residueRange (m : ℕ) : Finset ℕ :=
  Finset.range m

theorem residueRange_def (m : ℕ) : residueRange m = Finset.range m := by rfl

@[simp]
theorem mem_residueRange_iff {m i : ℕ} : i ∈ residueRange m ↔ i < m :=
  Finset.mem_range

@[simp]
theorem card_residueRange (m : ℕ) : (residueRange m).card = m :=
  Finset.card_range m

/-- For `S = ⊤` (`ℤ_{≥ 0}`), the Apéry set `(ℤ_{≥ 0})^{(m)}` equals `I_m = {0, …, m - 1}`
(`main.tex` line 70). -/
@[simp]
theorem aperyFinset_top (m : ℕ) :
    aperyFinset (⊤ : AddSubmonoid ℕ) m = residueRange m := by
  ext x
  simp [AddSubmonoid.isNumericalSemigroup_top, AddSubmonoid.aperySet_top]

/-- The number `A_i` of elements of `C(S)` congruent to `i` modulo `m` (`main.tex` line 58). -/
noncomputable def gapCountMod (S : AddSubmonoid ℕ) (m i : ℕ) : ℕ :=
  ((gapFinset S).filter (fun c ↦ c ≡ i [MOD m])).card

theorem gapCountMod_def (S : AddSubmonoid ℕ) (m i : ℕ) :
    gapCountMod S m i = ((gapFinset S).filter (fun c ↦ c ≡ i [MOD m])).card := by rfl

/-- The gaps of `S` in the residue class of `i ∈ I_m` modulo `m` are precisely
`{i, i + m, …, i + m (A_i - 1)}` (`main.tex` Equation (1), line 64). -/
theorem gapFinset_filter_modEq_eq_image {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) {i : ℕ} (hi : i < m) :
    (gapFinset S).filter (fun c ↦ c ≡ i [MOD m]) =
      (Finset.range (aperyMin S m i / m)).image (fun q ↦ i + m * q) := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hi
  have hap := div_mul_add_eq_aperyMin hS hi
  ext c
  simp only [Finset.mem_filter, mem_gapFinset_iff hS, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hc_not, hc_mod⟩
    have hc_rem : c % m = i := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hi] using hc_mod
    have hc_eq : i + m * (c / m) = c := by have := Nat.div_add_mod c m; omega
    refine ⟨c / m, ?_, hc_eq⟩
    by_contra hle
    rw [not_lt] at hle
    have hmul : m * (c / m) = m * (aperyMin S m i / m) + m * (c / m - aperyMin S m i / m) := by
      rw [← mul_add, Nat.add_sub_cancel' hle]
    have hc_mem : c ∈ S := by
      rw [← hc_eq, hmul, ← add_assoc, add_comm i (m * (aperyMin S m i / m)), hap]
      exact S.add_mem (aperyMin_mem hS hm_pos i)
        (by simpa [mul_comm] using S.nsmul_mem hm (c / m - aperyMin S m i / m))
    exact hc_not hc_mem
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · have hmod : i + m * q ≡ i [MOD m] := by simp [Nat.ModEq]
      have hle := aperyMin_le_of_mem_of_modEq hmem hmod
      have hlt : i + m * q < i + m * (aperyMin S m i / m) := by
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hq hm_pos) i
      omega
    · simp [Nat.ModEq]

/-- Equation (1) (`main.tex` line 64): for every `i ∈ I_m`,
`{i, i + m, …, i + m (A_i - 1)} ⊆ C(S)`. -/
theorem image_add_mul_subset_gapFinset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) {i : ℕ} (hi : i < m) :
    (Finset.range (aperyMin S m i / m)).image (fun q ↦ i + m * q) ⊆ gapFinset S := by
  rw [← gapFinset_filter_modEq_eq_image hS hm hi]
  exact Finset.filter_subset _ _

/-- The residue-class gap count `A_i` equals `aperyMin S m i / m` (`main.tex` lines 58, 74). -/
theorem gapCountMod_eq_aperyMin_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) {i : ℕ} (hi : i < m) :
    gapCountMod S m i = aperyMin S m i / m := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hi
  rw [gapCountMod_def, gapFinset_filter_modEq_eq_image hS hm hi, Finset.card_image_of_injective,
    Finset.card_range]
  intro q₁ q₂ hq
  exact Nat.eq_of_mul_eq_mul_left hm_pos (Nat.add_left_cancel hq)

/-- The relation `a_i = m A_i + i` for `i ∈ I_m`, where `a_i = aperyMin S m i` is the unique
element of `S^{(m)}` congruent to `i` modulo `m` (`main.tex` lines 72–74). -/
theorem aperyMin_eq_mul_gapCountMod_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) {i : ℕ} (hi : i < m) :
    aperyMin S m i = m * gapCountMod S m i + i := by
  rw [gapCountMod_eq_aperyMin_div hS hm hi, div_mul_add_eq_aperyMin hS hi]

/-- Equation (2) (`main.tex` line 68): `S = S^{(m)} + m ℤ_{≥ 0}`. -/
theorem semigroup_eq_aperySet_add_multiples {S : AddSubmonoid ℕ} {m : ℕ} (hm : m ∈ S)
    (hm_pos : 0 < m) :
    (S : Set ℕ) = {s : ℕ | ∃ a ∈ S.aperySet m, ∃ k : ℕ, s = a + m * k} := by
  ext s
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hs
    obtain ⟨⟨k, a⟩, ⟨ha, hka⟩, -⟩ :=
      AddSubmonoid.existsUnique_mem_aperySet_mul_add_eq hm hm_pos.ne' hs
    dsimp at ha hka
    exact ⟨a, ha, k, by linarith⟩
  · rintro ⟨a, ha, k, rfl⟩
    exact S.add_mem (AddSubmonoid.mem_aperySet.mp ha).1
      (by simpa [mul_comm] using S.nsmul_mem hm k)

/-- The Apéry set `S^{(m)}` as a `Finset ℕ` is the image of `I_m` under `i ↦ a_i = aperyMin S m i`
(`main.tex` line 72). -/
theorem aperyFinset_eq_image_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    aperyFinset S m = (residueRange m).image (aperyMin S m) := by
  rw [aperyFinset_of_isNumericalSemigroup hS, residueRange_def]
  ext x
  simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hx
    refine ⟨x % m, Nat.mod_lt x hm_pos, ?_⟩
    have hmem_ap : aperyMin S m (x % m) ∈ S := aperyMin_mem hS hm_pos (x % m)
    have hmod : x ≡ aperyMin S m (x % m) [MOD m] :=
      (Nat.mod_modEq x m).symm.trans (aperyMin_modEq hS hm_pos (x % m)).symm
    have hle₁ : x ≤ aperyMin S m (x % m) :=
      AddSubmonoid.le_of_mem_aperySet_of_modEq hm hx hmem_ap hmod
    have hle₂ : aperyMin S m (x % m) ≤ x :=
      aperyMin_le_of_mem_of_modEq (AddSubmonoid.mem_aperySet.mp hx).1 (Nat.mod_modEq x m).symm
    exact le_antisymm hle₂ hle₁
  · rintro ⟨i, hi, rfl⟩
    rw [AddSubmonoid.mem_aperySet_iff_forall_modEq_le hm hm_pos.ne']
    refine ⟨aperyMin_mem hS hm_pos i, fun s hs hmod ↦ ?_⟩
    exact aperyMin_le_of_mem_of_modEq hs (hmod.symm.trans (aperyMin_modEq hS hm_pos i))

/-- Fiberwise gap decomposition: summing any `f` over `C(S)` splits over residue classes modulo
`m` as `∑ i ∈ I_m, ∑ q < aperyMin S m i / m, f (i + m * q)`. -/
theorem sum_gapFinset_eq_sum_aperyMin {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ c ∈ gapFinset S, f c =
      ∑ i ∈ residueRange m, ∑ q ∈ Finset.range (aperyMin S m i / m), f (i + m * q) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c ↦ c % m) (s := gapFinset S)
    (t := residueRange m) (fun c _ ↦ mem_residueRange_iff.mpr (Nat.mod_lt c hm_pos))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_residueRange_iff] at hi
  have hfilt : (gapFinset S).filter (fun c ↦ c % m = i) =
      (Finset.range (aperyMin S m i / m)).image (fun q ↦ i + m * q) := by
    rw [← gapFinset_filter_modEq_eq_image hS hm hi]
    ext c
    simp [Nat.ModEq, Nat.mod_eq_of_lt hi]
  rw [hfilt, Finset.sum_image]
  intro q₁ _ q₂ _ hq
  exact Nat.eq_of_mul_eq_mul_left hm_pos (Nat.add_left_cancel hq)

/-- Residue-class telescoping identity (`main.tex` lines 81–85): for each `i ∈ I_m`, summing
`f (c + m) - f c` over the gaps `c = i + q m` (`0 ≤ q < A_i`) telescopes to `f (a_i) - f i`. -/
theorem sum_residue_gaps_sub {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) {i : ℕ} (hi : i < m) {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    ∑ q ∈ Finset.range (gapCountMod S m i), (f (i + m * (q + 1)) - f (i + m * q)) =
      f (aperyMin S m i) - f i := by
  rw [Finset.sum_range_sub (fun q ↦ f (i + m * q))]
  simp [aperyMin_eq_mul_gapCountMod_add hS hm hi, add_comm]

/-- **The Gassert–Shor formula** (`main.tex` Equation (3), line 78): for any numerical semigroup
`S`, positive `m ∈ S`, and function `f : ℕ → G` into an additive commutative group,
`∑_{c ∈ C(S)} (f (c + m) - f c) = ∑_{i = 0}^{m - 1} (f (a_i) - f i)`. -/
theorem gassert_shor_formula {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    ∑ c ∈ gapFinset S, (f (c + m) - f c) =
      ∑ i ∈ residueRange m, (f (aperyMin S m i) - f i) := by
  rw [sum_gapFinset_eq_sum_aperyMin hS hm hm_pos]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_residueRange_iff] at hi
  have hrew :
      ∑ q ∈ Finset.range (aperyMin S m i / m), (f (i + m * q + m) - f (i + m * q)) =
        ∑ q ∈ Finset.range (gapCountMod S m i), (f (i + m * (q + 1)) - f (i + m * q)) := by
    rw [gapCountMod_eq_aperyMin_div hS hm hi]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 : i + m * q + m = i + m * (q + 1) := by ring
    rw [h1]
  rw [hrew, sum_residue_gaps_sub hS hm hi f]

/-- **The Gassert–Shor formula in Apéry-set form** (`main.tex` Equation (3), line 78):
`∑_{c ∈ C(S)} (f (c + m) - f c) = ∑_{a ∈ S^{(m)}} f a - ∑_{i ∈ I_m} f i`. -/
theorem gassert_shor_formula_aperyFinset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    ∑ c ∈ gapFinset S, (f (c + m) - f c) =
      (∑ a ∈ aperyFinset S m, f a) - ∑ i ∈ residueRange m, f i := by
  rw [gassert_shor_formula hS hm hm_pos f, Finset.sum_sub_distrib,
    aperyFinset_eq_image_aperyMin hS hm hm_pos, residueRange_def,
    Finset.sum_image (fun x hx y hy hxy ↦ injOn_aperyMin_range hS hm_pos hx hy hxy)]

/-! ## Section 2: The Tree of Numerical Semigroups and Apéry Sets -/

/-- For a proper numerical semigroup `S ≠ ⊤` and positive `m`, `F(S) + m ∈ S^{(m)}`
(`main.tex` line 101). -/
theorem frobenius_add_mem_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {m : ℕ} (hm_pos : 0 < m) :
    S.numericalFrobenius.toNat + m ∈ S.aperySet m := by
  have hF_nonneg := AddSubmonoid.numericalFrobenius_nonneg hS hne
  have hF_notMem := AddSubmonoid.numericalFrobenius_toNat_notMem hS hne
  rw [AddSubmonoid.mem_aperySet_iff_sub_notMem]
  refine ⟨AddSubmonoid.mem_of_numericalFrobenius_lt hS (by omega), fun _ ↦ ?_⟩
  simpa using hF_notMem

/-- For a proper numerical semigroup `S ≠ ⊤` and `m : ℕ`, `F(S) ∉ S^{(m)}`. -/
theorem frobenius_notMem_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) (m : ℕ) :
    S.numericalFrobenius.toNat ∉ S.aperySet m := fun h ↦
  AddSubmonoid.numericalFrobenius_toNat_notMem hS hne (AddSubmonoid.mem_aperySet.mp h).1

/-- For a proper numerical semigroup `S ≠ ⊤` and positive `m ∈ S`, `F(S) ∈ S̄^{(m)}`, where
`S̄ = insertFrobenius S` (`main.tex` line 101). -/
theorem frobenius_mem_aperySet_insertFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    S.numericalFrobenius.toNat ∈ (insertFrobenius S).aperySet m := by
  rw [AddSubmonoid.mem_aperySet_iff_sub_notMem]
  refine ⟨(mem_insertFrobenius_iff hS hne).mpr (Or.inl rfl), fun hle hsub ↦ ?_⟩
  rw [mem_insertFrobenius_iff hS hne] at hsub
  rcases hsub with hEq | hmemS
  · omega
  · have hadd : S.numericalFrobenius.toNat - m + m ∈ S := S.add_mem hmemS hm
    rw [Nat.sub_add_cancel hle] at hadd
    exact AddSubmonoid.numericalFrobenius_toNat_notMem hS hne hadd

/-- For a proper numerical semigroup `S ≠ ⊤` and `m : ℕ`, `F(S) + m ∉ S̄^{(m)}`. -/
theorem frobenius_add_notMem_aperySet_insertFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) (m : ℕ) :
    S.numericalFrobenius.toNat + m ∉ (insertFrobenius S).aperySet m := by
  rw [AddSubmonoid.mem_aperySet]
  rintro ⟨_, hforall⟩
  exact hforall S.numericalFrobenius.toNat
    ((mem_insertFrobenius_iff hS hne).mpr (Or.inl rfl)) rfl

/-- For a proper numerical semigroup `S ≠ ⊤` and positive `m ∈ S`, the Apéry set of
`S̄ = insertFrobenius S` is obtained from `S^{(m)}` by replacing `F(S) + m` with `F(S)`
(`main.tex` lines 99–101). -/
theorem aperySet_insertFrobenius_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    (insertFrobenius S).aperySet m =
      insert S.numericalFrobenius.toNat (S.aperySet m \ {S.numericalFrobenius.toNat + m}) := by
  let F := S.numericalFrobenius.toNat
  have hFm_ap : F + m ∈ S.aperySet m := frobenius_add_mem_aperySet hS hne hm_pos
  have hF_ap' : F ∈ (insertFrobenius S).aperySet m :=
    frobenius_mem_aperySet_insertFrobenius hS hne hm hm_pos
  have hF_not : F ∉ S := AddSubmonoid.numericalFrobenius_toNat_notMem hS hne
  ext x
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    AddSubmonoid.mem_aperySet_iff_sub_notMem]
  constructor
  · rintro ⟨hx_mem, hx_sub⟩
    rw [mem_insertFrobenius_iff hS hne] at hx_mem
    rcases hx_mem with rfl | hxS
    · exact Or.inl rfl
    · refine Or.inr ⟨⟨hxS, fun hle hsubS ↦ hx_sub hle ?_⟩, ?_⟩
      · exact (mem_insertFrobenius_iff hS hne).mpr (Or.inr hsubS)
      · rintro rfl
        exact hx_sub (Nat.le_add_left m F)
          ((mem_insertFrobenius_iff hS hne).mpr (Or.inl (by omega)))
  · rintro (rfl | ⟨⟨hxS, hx_sub⟩, hne_Fm⟩)
    · exact (AddSubmonoid.mem_aperySet_iff_sub_notMem).mp hF_ap'
    · refine ⟨(mem_insertFrobenius_iff hS hne).mpr (Or.inr hxS), fun hle hsub ↦ ?_⟩
      rw [mem_insertFrobenius_iff hS hne] at hsub
      rcases hsub with hEq | hsubS
      · exact hne_Fm (by omega)
      · exact hx_sub hle hsubS

/-- Key Apéry-set identity of Section 2 (`main.tex` line 99):
`S̄^{(m)} \ {F(S)} = S^{(m)} \ {F(S) + m}`. -/
theorem aperySet_insertFrobenius_sdiff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    (insertFrobenius S).aperySet m \ {S.numericalFrobenius.toNat} =
      S.aperySet m \ {S.numericalFrobenius.toNat + m} := by
  rw [aperySet_insertFrobenius_eq hS hne hm hm_pos, Set.insert_sdiff_self_of_notMem]
  simp [frobenius_notMem_aperySet hS hne m]

/-- `Finset` version of `S̄^{(m)} \ {F(S)} = S^{(m)} \ {F(S) + m}` (`main.tex` line 99). -/
theorem aperyFinset_insertFrobenius_erase {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    (aperyFinset (insertFrobenius S) m).erase S.numericalFrobenius.toNat =
      (aperyFinset S m).erase (S.numericalFrobenius.toNat + m) := by
  have hS' := isNumericalSemigroup_insertFrobenius hS
  ext x
  simp only [Finset.mem_erase, mem_aperyFinset_iff hS, mem_aperyFinset_iff hS']
  have hset := Set.ext_iff.mp (aperySet_insertFrobenius_sdiff hS hne hm hm_pos) x
  simpa [Set.mem_sdiff, Set.mem_singleton_iff, and_comm] using hset

/-! ### Path Difference Identities (Section 2, lines 103–121) -/

/-- Determinant difference relation along a path `V_0 - V_1 - … - V_l` (`main.tex` lines 109–112):
for a `p × p` matrix `M` whose rows other than `r₀` are fixed, summing the determinants with row
`r₀` equal to `(H(V_{i+1}) - H(V_i), …, H(V_{i+p}) - H(V_{i+p-1}))` over `i = 0, …, l - p` yields
the determinant with row `r₀` equal to `(H(V_{l-p+1}) - H(V_0), …, H(V_l) - H(V_{p-1}))`. -/
theorem sum_det_updateRow_path_diff {α R : Type*} [CommRing R] (V : ℕ → α) (H : α → R)
    (p l : ℕ) (M : Matrix (Fin p) (Fin p) R) (r₀ : Fin p) :
    ∑ i ∈ Finset.range (l - p + 1),
        (M.updateRow r₀ (fun j : Fin p ↦ H (V (i + j.1 + 1)) - H (V (i + j.1)))).det =
      (M.updateRow r₀ (fun j : Fin p ↦ H (V (l - p + 1 + j.1)) - H (V j.1))).det := by
  generalize l - p = k
  induction k with
  | zero =>
    simp [Nat.add_comm]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← Matrix.det_updateRow_add]
    congr 2
    ext j
    dsimp
    have h1 : k + 1 + j.1 + 1 = k + 1 + 1 + j.1 := by omega
    rw [h1]
    ring

/-- Formal linear-combination variant of the path determinant relation (`main.tex` line 113):
treating the determinant with variable first row as a formal linear combination allows `H` to take
values in any additive commutative group `G`. -/
theorem sum_linearComb_path_diff {α R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    (V : ℕ → α) (H : α → G) (c : ℕ → R) (p l : ℕ) :
    ∑ i ∈ Finset.range (l - p + 1),
        (∑ j ∈ Finset.range p, c j • (H (V (i + j + 1)) - H (V (i + j)))) =
      ∑ j ∈ Finset.range p, c j • (H (V (l - p + 1 + j)) - H (V j)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.smul_sum]
  congr 1
  generalize l - p = k
  induction k with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + j + 1 = k + 1 + 1 + j := by omega
    rw [h1, sub_add_sub_cancel']

/-- Equation (4) (`main.tex` line 115): additive path difference relation
`∑_{i=0}^{l-1} (H(V_{i+1}) - H(V_i)) = H(V_l) - H(V_0)`. -/
theorem sum_path_diff {α G : Type*} [AddCommGroup G] (V : ℕ → α) (H : α → G) (l : ℕ) :
    ∑ i ∈ Finset.range l, (H (V (i + 1)) - H (V i)) = H (V l) - H (V 0) :=
  Finset.sum_range_sub (fun i ↦ H (V i)) l

/-- Multiplicative variant of Equation (4) (`main.tex` line 119):
`∏_{i=0}^{l-1} (H(V_{i+1}) / H(V_i)) = H(V_l) / H(V_0)` whenever `H(V_i) ≠ 0` for `i ≤ l`. -/
theorem prod_path_div {α K : Type*} [Field K] (V : ℕ → α) (H : α → K) (l : ℕ)
    (hH : ∀ i ≤ l, H (V i) ≠ 0) :
    ∏ i ∈ Finset.range l, (H (V (i + 1)) / H (V i)) = H (V l) / H (V 0) := by
  induction l with
  | zero =>
    simp [div_self (hH 0 le_rfl)]
  | succ l ih =>
    rw [Finset.prod_range_succ, ih (fun i hi ↦ hH i (Nat.le_succ_of_le hi)), mul_comm,
      div_mul_div_cancel₀ (hH l (Nat.le_succ l))]

/-! ### The Canonical Path in the Tree of Numerical Semigroups (Section 2, lines 123–136) -/

/-- The `i`-th vertex `S_i` along the canonical path `S = S_n - S_{n-1} - … - S_0 = ℤ_{≥ 0}` of a
numerical semigroup `S` of genus `n = S.numericalGenus` (`main.tex` lines 125–127), obtained by
iterating Frobenius insertion `n - i` times from `S`. -/
noncomputable def canonicalPath (S : AddSubmonoid ℕ) (i : ℕ) : AddSubmonoid ℕ :=
  (insertFrobenius^[S.numericalGenus - i]) S

theorem canonicalPath_def (S : AddSubmonoid ℕ) (i : ℕ) :
    canonicalPath S i = (insertFrobenius^[S.numericalGenus - i]) S := by rfl

@[simp]
theorem canonicalPath_genus (S : AddSubmonoid ℕ) :
    canonicalPath S S.numericalGenus = S := by
  simp [canonicalPath]

theorem isNumericalSemigroup_canonicalPath {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (i : ℕ) :
    (canonicalPath S i).IsNumericalSemigroup := by
  rw [canonicalPath_def]
  generalize S.numericalGenus - i = k
  induction k generalizing S with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (isNumericalSemigroup_insertFrobenius hS)

private lemma numericalGenus_iterate_insertFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ∀ k ≤ S.numericalGenus,
      ((insertFrobenius^[k]) S).numericalGenus = S.numericalGenus - k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Function.iterate_succ_apply']
    have hSk : ((insertFrobenius^[k]) S).IsNumericalSemigroup := by
      clear hk
      induction k generalizing S with
      | zero => exact hS
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        exact ih (isNumericalSemigroup_insertFrobenius hS)
    have hgen_k := numericalGenus_iterate_insertFrobenius hS k (Nat.le_of_succ_le hk)
    have hne : (insertFrobenius^[k]) S ≠ ⊤ := by
      intro htop
      have h0 : ((insertFrobenius^[k]) S).numericalGenus = 0 :=
        (AddSubmonoid.numericalGenus_eq_zero_iff hSk).mpr htop
      omega
    have hstep := numericalGenus_insertFrobenius hSk hne
    omega

/-- For `i ≤ S.numericalGenus`, `(canonicalPath S i).numericalGenus = i` (`main.tex` line 127). -/
@[simp]
theorem numericalGenus_canonicalPath {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi : i ≤ S.numericalGenus) :
    (canonicalPath S i).numericalGenus = i := by
  rw [canonicalPath_def, numericalGenus_iterate_insertFrobenius hS (S.numericalGenus - i)
    (Nat.sub_le _ _)]
  omega

/-- At the root of the canonical path (`i = 0`), `S_0 = ⊤` (`ℤ_{≥ 0}`) (`main.tex` line 125). -/
@[simp]
theorem canonicalPath_zero {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    canonicalPath S 0 = ⊤ := by
  have hgen : (canonicalPath S 0).numericalGenus = 0 :=
    numericalGenus_canonicalPath hS (Nat.zero_le _)
  exact (AddSubmonoid.numericalGenus_eq_zero_iff (isNumericalSemigroup_canonicalPath hS 0)).mp hgen

/-- For `1 ≤ i ≤ S.numericalGenus`, `S_i ≠ ⊤`. -/
theorem canonicalPath_ne_top {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalPath S i ≠ ⊤ := by
  intro htop
  have h0 : (canonicalPath S i).numericalGenus = 0 :=
    (AddSubmonoid.numericalGenus_eq_zero_iff (isNumericalSemigroup_canonicalPath hS i)).mpr htop
  rw [numericalGenus_canonicalPath hS hi] at h0
  omega

/-- Along the canonical path, `S̄_i = S_{i-1}` for every `1 ≤ i ≤ n` (`main.tex` line 127). -/
theorem insertFrobenius_canonicalPath {S : AddSubmonoid ℕ} {i : ℕ} (hi_pos : 1 ≤ i)
    (hi : i ≤ S.numericalGenus) :
    insertFrobenius (canonicalPath S i) = canonicalPath S (i - 1) := by
  rw [canonicalPath_def, canonicalPath_def]
  have hsub : S.numericalGenus - (i - 1) = (S.numericalGenus - i) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply']

/-- Monotonicity of the canonical path: `S ≤ S_i` for every `i`. -/
theorem le_canonicalPath (S : AddSubmonoid ℕ) (i : ℕ) :
    S ≤ canonicalPath S i := by
  rw [canonicalPath_def]
  generalize S.numericalGenus - i = k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ih ?_
    intro x hx
    rw [← SetLike.mem_coe, insertFrobenius_def]
    split_ifs
    · exact Set.mem_insert_of_mem _ hx
    · exact hx

/-- If `m ∈ S`, then `m ∈ S_i` for every vertex `S_i` on the canonical path. -/
theorem mem_canonicalPath_of_mem {S : AddSubmonoid ℕ} {m : ℕ} (hm : m ∈ S) (i : ℕ) :
    m ∈ canonicalPath S i :=
  le_canonicalPath S i hm

/-- The `i`-th gap `c_i = F(S_i)` along the canonical path (`1 ≤ i ≤ n`, `main.tex` line 127). -/
noncomputable def canonicalGap (S : AddSubmonoid ℕ) (i : ℕ) : ℕ :=
  (canonicalPath S i).numericalFrobenius.toNat

theorem canonicalGap_def (S : AddSubmonoid ℕ) (i : ℕ) :
    canonicalGap S i = (canonicalPath S i).numericalFrobenius.toNat := by rfl

/-- The sequence `c_1 < c_2 < … < c_n` is strictly increasing on `{1, …, n}` (`main.tex` line 56).
-/
theorem canonicalGap_strictMonoOn {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    StrictMonoOn (canonicalGap S) (Set.Icc 1 S.numericalGenus) := by
  have hstep : ∀ i, 1 ≤ i → i < S.numericalGenus → canonicalGap S i < canonicalGap S (i + 1) := by
    intro i hi1 hilt
    have hi_le : i + 1 ≤ S.numericalGenus := hilt
    have hSi1 := isNumericalSemigroup_canonicalPath hS (i + 1)
    have hne1 := canonicalPath_ne_top hS (by omega) hi_le
    have hSi := isNumericalSemigroup_canonicalPath hS i
    have hne := canonicalPath_ne_top hS hi1 (le_of_lt hilt)
    have hlt := numericalFrobenius_insertFrobenius_lt hSi1 hne1
    rw [insertFrobenius_canonicalPath (by omega) hi_le, Nat.add_sub_cancel] at hlt
    have hnonneg1 := AddSubmonoid.numericalFrobenius_nonneg hSi1 hne1
    have hnonneg := AddSubmonoid.numericalFrobenius_nonneg hSi hne
    rw [canonicalGap_def, canonicalGap_def]
    omega
  intro a ha b hb hab
  rcases ha with ⟨ha1, _⟩
  rcases hb with ⟨_, hbn⟩
  revert hbn
  refine Nat.le_induction ?_ ?_ b hab
  · intro hbn
    exact hstep a ha1 hbn
  · intro k hak ih hkn
    exact lt_trans (ih (Nat.le_of_succ_le hkn)) (hstep k (by omega) hkn)

/-- At each step `1 ≤ i ≤ n`, `C(S_i) = insert c_i C(S_{i-1})` with `c_i ∉ C(S_{i-1})`
(`main.tex` line 127). -/
theorem gapFinset_canonicalPath_eq_insert {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    gapFinset (canonicalPath S i) =
      insert (canonicalGap S i) (gapFinset (canonicalPath S (i - 1))) := by
  have hSi := isNumericalSemigroup_canonicalPath hS i
  have hSi' := isNumericalSemigroup_canonicalPath hS (i - 1)
  have hne := canonicalPath_ne_top hS hi_pos hi
  have hins := insertFrobenius_canonicalPath hi_pos hi
  have hF_not : canonicalGap S i ∉ canonicalPath S i :=
    AddSubmonoid.numericalFrobenius_toNat_notMem hSi hne
  ext x
  simp only [mem_gapFinset_iff hSi, mem_gapFinset_iff hSi', Finset.mem_insert]
  rw [← hins, mem_insertFrobenius_iff hSi hne, not_or, ← canonicalGap_def]
  constructor
  · intro hx
    by_cases h : x = canonicalGap S i
    · exact Or.inl h
    · exact Or.inr ⟨h, hx⟩
  · rintro (rfl | ⟨_, hx⟩)
    · exact hF_not
    · exact hx

theorem canonicalGap_notMem_gapFinset_sub_one {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalGap S i ∉ gapFinset (canonicalPath S (i - 1)) := by
  have hSi := isNumericalSemigroup_canonicalPath hS i
  have hSi' := isNumericalSemigroup_canonicalPath hS (i - 1)
  have hne := canonicalPath_ne_top hS hi_pos hi
  rw [mem_gapFinset_iff hSi', ← insertFrobenius_canonicalPath hi_pos hi, not_not,
    mem_insertFrobenius_iff hSi hne, canonicalGap_def]
  exact Or.inl rfl

/-- For `i ≤ n`, `C(S_i) = {c_1, …, c_i}` (`main.tex` line 127). -/
theorem gapFinset_canonicalPath_eq_image_Icc {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi : i ≤ S.numericalGenus) :
    gapFinset (canonicalPath S i) = (Finset.Icc 1 i).image (canonicalGap S) := by
  induction i with
  | zero =>
    simp [canonicalPath_zero hS]
  | succ i ih =>
    rw [gapFinset_canonicalPath_eq_insert hS (by omega) hi, Nat.add_sub_cancel,
      ih (Nat.le_of_succ_le hi)]
    have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.image_insert]

/-- Explicit characterization of `S_i`: `S_i = ℤ_{≥ 0} \ {c_1, …, c_i}` (`main.tex` line 127). -/
theorem mem_canonicalPath_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {i : ℕ} (hi : i ≤ S.numericalGenus) (x : ℕ) :
    x ∈ canonicalPath S i ↔ x ∉ (Finset.Icc 1 i).image (canonicalGap S) := by
  rw [← gapFinset_canonicalPath_eq_image_Icc hS hi,
    mem_gapFinset_iff (isNumericalSemigroup_canonicalPath hS i), not_not]

/-- The gap set `C(S)` is the injective image of `{1, …, n}` under `i ↦ c_i` (`main.tex` line 56).
-/
theorem gapFinset_eq_image_Icc {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    gapFinset S = (Finset.Icc 1 S.numericalGenus).image (canonicalGap S) := by
  simpa using gapFinset_canonicalPath_eq_image_Icc hS le_rfl

theorem injOn_canonicalGap_Icc {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    Set.InjOn (canonicalGap S) (Finset.Icc 1 S.numericalGenus) := by
  rw [Finset.coe_Icc]
  exact (canonicalGap_strictMonoOn hS).injOn

/-- The shared Apéry subset `T_i := S_i^{(m)} \ {c_i + m} = S_{i-1}^{(m)} \ {c_i}` for
`1 ≤ i ≤ n` (`main.tex` line 129). -/
noncomputable def canonicalSharedApery (S : AddSubmonoid ℕ) (m i : ℕ) : Finset ℕ :=
  (aperyFinset (canonicalPath S i) m).erase (canonicalGap S i + m)

theorem canonicalSharedApery_def (S : AddSubmonoid ℕ) (m i : ℕ) :
    canonicalSharedApery S m i =
      (aperyFinset (canonicalPath S i) m).erase (canonicalGap S i + m) := by rfl

/-- Key identity `T_i = S_i^{(m)} \ {c_i + m} = S_{i-1}^{(m)} \ {c_i}` (`main.tex` line 129). -/
theorem canonicalSharedApery_eq_erase_prev {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalSharedApery S m i =
      (aperyFinset (canonicalPath S (i - 1)) m).erase (canonicalGap S i) := by
  rw [canonicalSharedApery_def, canonicalGap_def, ← insertFrobenius_canonicalPath hi_pos hi,
    aperyFinset_insertFrobenius_erase (isNumericalSemigroup_canonicalPath hS i)
      (canonicalPath_ne_top hS hi_pos hi) (mem_canonicalPath_of_mem hm i) hm_pos]

/-- `c_i + m ∈ S_i^{(m)}` and `S_i^{(m)} = insert (c_i + m) T_i` with `c_i + m ∉ T_i`. -/
theorem aperyFinset_canonicalPath_eq_insert {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm_pos : 0 < m) {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    aperyFinset (canonicalPath S i) m =
      insert (canonicalGap S i + m) (canonicalSharedApery S m i) := by
  rw [canonicalSharedApery_def, Finset.insert_erase]
  rw [mem_aperyFinset_iff (isNumericalSemigroup_canonicalPath hS i), canonicalGap_def]
  exact frobenius_add_mem_aperySet (isNumericalSemigroup_canonicalPath hS i)
    (canonicalPath_ne_top hS hi_pos hi) hm_pos

theorem canonicalGap_add_notMem_canonicalSharedApery (S : AddSubmonoid ℕ) (m i : ℕ) :
    canonicalGap S i + m ∉ canonicalSharedApery S m i :=
  Finset.notMem_erase _ _

/-- `c_i ∈ S_{i-1}^{(m)}` and `S_{i-1}^{(m)} = insert c_i T_i` with `c_i ∉ T_i`. -/
theorem aperyFinset_canonicalPath_sub_one_eq_insert {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {i : ℕ} (hi_pos : 1 ≤ i)
    (hi : i ≤ S.numericalGenus) :
    aperyFinset (canonicalPath S (i - 1)) m =
      insert (canonicalGap S i) (canonicalSharedApery S m i) := by
  rw [canonicalSharedApery_eq_erase_prev hS hm hm_pos hi_pos hi, Finset.insert_erase]
  rw [← insertFrobenius_canonicalPath hi_pos hi,
    mem_aperyFinset_iff (isNumericalSemigroup_insertFrobenius
      (isNumericalSemigroup_canonicalPath hS i)), canonicalGap_def]
  exact frobenius_mem_aperySet_insertFrobenius (isNumericalSemigroup_canonicalPath hS i)
    (canonicalPath_ne_top hS hi_pos hi) (mem_canonicalPath_of_mem hm i) hm_pos

theorem canonicalGap_notMem_canonicalSharedApery {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalGap S i ∉ canonicalSharedApery S m i := by
  rw [canonicalSharedApery_eq_erase_prev hS hm hm_pos hi_pos hi]
  exact Finset.notMem_erase _ _

/-- Cardinality of `T_i`: `|T_i| = m - 1` for `1 ≤ i ≤ n`. -/
@[simp]
theorem card_canonicalSharedApery {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    (canonicalSharedApery S m i).card = m - 1 := by
  have hcard : (aperyFinset (canonicalPath S i) m).card = m :=
    card_aperyFinset (isNumericalSemigroup_canonicalPath hS i) (mem_canonicalPath_of_mem hm i)
  rw [aperyFinset_canonicalPath_eq_insert hS hm_pos hi_pos hi,
    Finset.card_insert_of_notMem (canonicalGap_add_notMem_canonicalSharedApery S m i)] at hcard
  omega

/-- Equation (5) (`main.tex` line 134): for the canonical path `S = S_n - … - S_0 = ℤ_{≥ 0}`,
`∑_{i=0}^{n-1} (H(S_{i+1}) - H(S_i)) = H(S) - H(ℤ_{≥ 0})`. -/
theorem sum_canonicalPath_diff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {G : Type*} [AddCommGroup G] (H : AddSubmonoid ℕ → G) :
    ∑ i ∈ Finset.range S.numericalGenus,
        (H (canonicalPath S (i + 1)) - H (canonicalPath S i)) =
      H S - H ⊤ := by
  rw [sum_path_diff (canonicalPath S) H S.numericalGenus, canonicalPath_genus,
    canonicalPath_zero hS]

/-- Equation (5) indexed over `i ∈ {1, …, n}`:
`∑_{i=1}^n (H(S_i) - H(S_{i-1})) = H(S) - H(ℤ_{≥ 0})`. -/
theorem sum_Icc_canonicalPath_diff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {G : Type*} [AddCommGroup G] (H : AddSubmonoid ℕ → G) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (H (canonicalPath S i) - H (canonicalPath S (i - 1))) =
      H S - H ⊤ := by
  rw [← sum_canonicalPath_diff hS H]
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Nat.sub_add_cancel hi.1]

/-- Second proof of the Gassert–Shor formula (3) via Equation (5) along the canonical path,
setting `H(S_i) = ∑_{a ∈ S_i^{(m)}} f(a)` (`main.tex` line 136). -/
theorem gassert_shor_via_canonicalPath {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (f (canonicalGap S i + m) - f (canonicalGap S i)) =
      (∑ a ∈ aperyFinset S m, f a) - ∑ i ∈ residueRange m, f i := by
  let H : AddSubmonoid ℕ → G := fun V ↦ ∑ a ∈ aperyFinset V m, f a
  have h5 := sum_Icc_canonicalPath_diff hS H
  dsimp only [H] at h5
  rw [aperyFinset_top] at h5
  rw [← h5]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [aperyFinset_canonicalPath_eq_insert hS hm_pos hi.1 hi.2,
    aperyFinset_canonicalPath_sub_one_eq_insert hS hm hm_pos hi.1 hi.2,
    Finset.sum_insert (canonicalGap_add_notMem_canonicalSharedApery S m i),
    Finset.sum_insert (canonicalGap_notMem_canonicalSharedApery hS hm hm_pos hi.1 hi.2),
    add_sub_add_right_eq_sub]

/-- Summing any function `g` over the ordered gaps `c_1 < … < c_n` along the canonical path equals
summing `g` over `C(S) = gapFinset S`. -/
theorem sum_Icc_canonicalGap_eq_sum_gapFinset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, g (canonicalGap S i) = ∑ c ∈ gapFinset S, g c := by
  rw [gapFinset_eq_image_Icc hS, Finset.sum_image]
  intro i hi j hj hij
  exact injOn_canonicalGap_Icc hS hi hj hij

/-- Standing-hypothesis non-vacuity witness for the paper: the numerical semigroup `S = ⟨3, 5⟩`
with `m = 3` and `p = 2` satisfies `S.IsNumericalSemigroup`, `S ≠ ⊤`, `m ∈ S`, `0 < m`, `1 ≤ p`,
and `p < m`. -/
theorem nonvacuity_numericalSemigroup_apery :
    ∃ (S : AddSubmonoid ℕ) (m p : ℕ),
      S.IsNumericalSemigroup ∧ S ≠ ⊤ ∧ m ∈ S ∧ 0 < m ∧ 1 ≤ p ∧ p < m := by
  let S : AddSubmonoid ℕ := AddSubmonoid.closure {3, 5}
  have hS : S.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have h3 : 3 ∈ S := AddSubmonoid.subset_closure (by simp)
  have h1_not : 1 ∉ S := by
    have hmem : ∀ x ∈ S, x = 0 ∨ 3 ≤ x := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        omega
      | zero => exact Or.inl rfl
      | add x y _ _ hx hy => omega
    intro h1
    rcases hmem 1 h1 with h0 | h3le <;> omega
  have hne : S ≠ ⊤ := fun htop ↦ h1_not (htop ▸ trivial)
  exact ⟨S, 3, 2, hS, hne, h3, by omega, by omega, by omega⟩

end Papers.arxiv_2012_11505
