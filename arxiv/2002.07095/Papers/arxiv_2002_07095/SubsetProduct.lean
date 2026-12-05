module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Draziotis, V. Martidis, S.
   Tiganourias, "Product Subset Problem : Applications to number theory and cryptography",
   arXiv:2002.07095v3, https://arxiv.org/abs/2002.07095v3. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subset Product Problem, Modular Variants, and Birthday Attacks

Formalizes Sections 1–3 (through Section 3.1) of K. A. Draziotis, V. Martidis, and S. Tiganourias,
*Product Subset Problem : Applications to number theory and cryptography* (`arXiv:2002.07095v3`,
`product_subset_5.tex`):

1. **Subset Product Problem (SPP) and Modular SPP ($\mathrm{MSPP}_G$, $\mathrm{MSPP}_\Lambda$)**:
   integer sublist and indexed-subset formulations (`HasSubsetProduct`, `IsSubsetProductSolution`),
   binary-exponent and subset formulations in an arbitrary commutative group `G`
   (`IsBinaryVec`, `IsGroupMsppVec`, `IsGroupMsppSubset`, `chiEquiv`), modular congruence
   formulations modulo $\Lambda$ (`IsMsppModEq`, `msppUnitsOfNat`), and group/modular density
   (`msppDensity`, `zmodUnitsDensity`).
2. **Solution Sets, Hamming Weights, and Deterministic Birthday Attack (Algorithm 1)**:
   `groupMsppSol`, `groupMsppSolTuple`, `localHammingWeight`, `minHammingWeight`, the
   split sets `leftHalfSet` ($U_1$) and `rightHalfSet` ($U_2$), the birthday equation
   (`birthday_equation_iff`), deterministic soundness and completeness
   (`mem_inter_leftHalfSet_rightHalfSet_iff`), and storage cardinality bounds
   (`card_leftHalfSet_le`, `card_rightHalfSet_le`) for the canonical midpoint partition
   `alg1LeftIndexSet` / `alg1RightIndexSet`.
3. **Fixed-Weight Half-Sets and Algorithm 2 ($\mathrm{BA\_MSPP}_\Lambda$)**:
   `weightLeftSet` ($U_{h_1}$), `weightRightSet` ($U_{h_2}$), union decompositions of $U_1, U_2$
   (`leftHalfSet_eq_biUnion_weightLeftSet`, `rightHalfSet_eq_biUnion_weightRightSet`), sharp
   cardinality bounds (`card_weightLeftSet_le`, `card_weightLeftSet_eq_of_injOn`), exact
   soundness and completeness for disjoint $I_1, I_2$ (`baMspp_iff_exists_split`), deterministic
   full-partition sweep, hash-truncated collision recovery (`hashedWeightLeftSet`,
   `hashedWeightRightSet`), storage-bit bound (`baMsppStorageBits_le`), and Example 3.4's concrete
   11-element witness modulo $\Lambda = 10000019$.

## Main declarations

- `Papers.arxiv_2002_07095.HasSubsetProduct`,
  `Papers.arxiv_2002_07095.IsSubsetProductSolution`,
  `Papers.arxiv_2002_07095.hasSubsetProduct_iff_exists_finset`.
- `Papers.arxiv_2002_07095.IsBinaryVec`, `Papers.arxiv_2002_07095.chiEquiv`,
  `Papers.arxiv_2002_07095.IsGroupMsppVec`, `Papers.arxiv_2002_07095.IsGroupMsppSubset`,
  `Papers.arxiv_2002_07095.isGroupMsppVec_iff_subset`,
  `Papers.arxiv_2002_07095.IsMsppModEq`, `Papers.arxiv_2002_07095.msppDensity`,
  `Papers.arxiv_2002_07095.zmodUnitsDensity`, `Papers.arxiv_2002_07095.groupMsppSol`,
  `Papers.arxiv_2002_07095.minHammingWeight`.
- `Papers.arxiv_2002_07095.leftHalfSet`, `Papers.arxiv_2002_07095.rightHalfSet`,
  `Papers.arxiv_2002_07095.birthday_equation_iff`,
  `Papers.arxiv_2002_07095.mem_inter_leftHalfSet_rightHalfSet_iff`,
  `Papers.arxiv_2002_07095.weightLeftSet`, `Papers.arxiv_2002_07095.weightRightSet`,
  `Papers.arxiv_2002_07095.leftHalfSet_eq_biUnion_weightLeftSet`,
  `Papers.arxiv_2002_07095.card_weightLeftSet_le`,
  `Papers.arxiv_2002_07095.baMspp_iff_exists_split`,
  `Papers.arxiv_2002_07095.baMsppStorageBits`,
  `Papers.arxiv_2002_07095.example3_4_mspp_witness`.

## Source correspondence

- `product_subset_5.tex` (`arXiv:2002.07095v3`):
  - Section 1 (Definitions 1.1–1.3, Eqs. (1.1)–(1.2), lines 71–97): `HasSubsetProduct`,
    `IsGroupMsppVec`, `IsGroupMsppSubset`, `IsMsppModEq`.
  - Section 2 (Algorithm 1, Eq. (2.1), lines 104–136): `msppDensity`, `zmodUnitsDensity`,
    `alg1LeftIndexSet`, `alg1RightIndexSet`, `birthday_equation_iff`, `leftHalfSet`,
    `rightHalfSet`, `mem_inter_leftHalfSet_rightHalfSet_iff`, `card_leftHalfSet_le`,
    `card_rightHalfSet_le`.
  - Section 3 (Definitions 3.1–3.3, Example 3.4, Remark 3.1, Algorithm 2, Remark 3.2,
    lines 139–228): `groupMsppSol`, `groupMsppSolTuple`, `chiEquiv`, `localHammingWeight`,
    `minHammingWeight`, `example3_4_mspp_witness`, `weightLeftSet`, `weightRightSet`,
    `card_weightLeftSet_le`, `leftHalfSet_eq_biUnion_weightLeftSet`, `baMspp_iff_exists_split`,
    `hashedWeightLeftSet`, `hashedWeightRightSet`.
  - Section 3.1 (Eq. (3.1), lines 231–248): `baMsppStorageBits`, `baMsppStorageBits_le`.

## Formalization notes

- See `README.md` (`## Formalization Notes`) for details on (1) the sharp `≤` cardinality bounds
  for `U_{h₁}(I₁)` and `U_{h₂}(I₂, c)` (Section 3, line 183; Section 3.1, line 237), (2) starting
  the `U₁` union at `h₁ = 0` in Remark 3.1 (lines 185–191), and (3) relaxing `<` to sharp `≤` in
  Eq. (3.1) (lines 244–246).
-/

@[expose] public section

namespace Papers.arxiv_2002_07095

open Finset

/-! ### 1. Subset Product Problem and Modular Variants -/

/-- A list of integers `L` has a subset product equal to `c` when some sublist `S` of `L` has
product `c`. -/
def HasSubsetProduct (L : List ℤ) (c : ℤ) : Prop :=
  ∃ S : List ℤ, List.Sublist S L ∧ S.prod = c

theorem hasSubsetProduct_def (L : List ℤ) (c : ℤ) :
    HasSubsetProduct L c = (∃ S : List ℤ, List.Sublist S L ∧ S.prod = c) :=
  rfl

/-- An index subset `I` of `Fin L.length` solves the Subset Product Problem for `(L, c)` if the
product of its selected entries equals `c`. -/
def IsSubsetProductSolution (L : List ℤ) (c : ℤ) (I : Finset (Fin L.length)) : Prop :=
  ∏ i ∈ I, L[i] = c

theorem isSubsetProductSolution_def (L : List ℤ) (c : ℤ) (I : Finset (Fin L.length)) :
    IsSubsetProductSolution L c I = (∏ i ∈ I, L[i] = c) :=
  rfl

private lemma prod_map_getElem_of_finset {α : Type*} [CommMonoid α] (L : List α)
    (I : Finset (Fin L.length)) :
    ∃ S : List α, List.Sublist S L ∧ S.prod = ∏ i ∈ I, L[i] := by
  induction L with
  | nil =>
    have hI : I = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
    subst hI
    exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons a L ih =>
    let I' : Finset (Fin L.length) :=
      Finset.univ.filter (fun j : Fin L.length ↦ j.succ ∈ I)
    have hI' : (Finset.image Fin.succ I') = I.filter (fun i ↦ i ≠ 0) := by
      ext i
      simp only [mem_image, mem_filter, I']
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj.2, Fin.succ_ne_zero j⟩
      · rintro ⟨hi, hi0⟩
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        exact ⟨j, ⟨mem_univ j, hi⟩, rfl⟩
    obtain ⟨S, hSL, hSprod⟩ := ih I'
    by_cases h0 : (0 : Fin (L.length + 1)) ∈ I
    · refine ⟨a :: S, hSL.cons_cons a, ?_⟩
      rw [List.prod_cons, hSprod]
      have hsplit : I = insert (0 : Fin (L.length + 1)) (I.filter (fun i ↦ i ≠ 0)) := by
        ext i
        simp only [mem_insert, mem_filter]
        constructor
        · intro hi
          by_cases hi0 : i = 0
          · exact Or.inl hi0
          · exact Or.inr ⟨hi, hi0⟩
        · rintro (rfl | ⟨hi, _⟩)
          · exact h0
          · exact hi
      have hprod_eq : ∏ i ∈ image Fin.succ I', (a :: L)[i] = ∏ j ∈ I', L[j] := by
        let f : Fin (a :: L).length → α := fun i ↦ (a :: L)[i]
        calc
          ∏ i ∈ image Fin.succ I', (a :: L)[i] = ∏ i ∈ image Fin.succ I', f i := rfl
          _ = ∏ j ∈ I', f j.succ :=
            Finset.prod_image (fun x _ y _ hxy ↦ Fin.succ_injective _ hxy)
          _ = ∏ j ∈ I', L[j] := rfl
      have hprod_split :
          ∏ i ∈ I, (a :: L)[i] =
            (a :: L)[0] * ∏ i ∈ image Fin.succ I', (a :: L)[i] := by
        rw [hsplit, Finset.prod_insert (by simp), ← hI']
        rfl
      rw [hprod_split, hprod_eq]
      rfl
    · refine ⟨S, hSL.cons a, ?_⟩
      rw [hSprod]
      have hsplit : I = I.filter (fun i ↦ i ≠ 0) := by
        ext i
        simp only [mem_filter]
        refine ⟨fun hi ↦ ⟨hi, fun h ↦ h0 (h ▸ hi)⟩, And.left⟩
      have hprod_eq : ∏ i ∈ image Fin.succ I', (a :: L)[i] = ∏ j ∈ I', L[j] := by
        let f : Fin (a :: L).length → α := fun i ↦ (a :: L)[i]
        calc
          ∏ i ∈ image Fin.succ I', (a :: L)[i] = ∏ i ∈ image Fin.succ I', f i := rfl
          _ = ∏ j ∈ I', f j.succ :=
            Finset.prod_image (fun x _ y _ hxy ↦ Fin.succ_injective _ hxy)
          _ = ∏ j ∈ I', L[j] := rfl
      have hprod_split :
          ∏ i ∈ I, (a :: L)[i] = ∏ i ∈ image Fin.succ I', (a :: L)[i] := by
        rw [hsplit, ← hI']
        rfl
      rw [hprod_split, hprod_eq]

private lemma exists_finset_of_sublist {α : Type*} [CommMonoid α] {S L : List α}
    (h : List.Sublist S L) : ∃ I : Finset (Fin L.length), (∏ i ∈ I, L[i]) = S.prod := by
  induction h with
  | slnil => exact ⟨∅, rfl⟩
  | @cons l₁ l₂ a h ih =>
    obtain ⟨I, hI⟩ := ih
    refine ⟨I.image Fin.succ, ?_⟩
    let f : Fin (a :: l₂).length → α := fun i ↦ (a :: l₂)[i]
    calc
      ∏ i ∈ image Fin.succ I, (a :: l₂)[i] = ∏ i ∈ image Fin.succ I, f i := rfl
      _ = ∏ j ∈ I, f j.succ := Finset.prod_image (fun x _ y _ hxy ↦ Fin.succ_injective _ hxy)
      _ = l₁.prod := hI
  | @cons_cons l₁ l₂ a h ih =>
    obtain ⟨I, hI⟩ := ih
    refine ⟨insert 0 (I.image Fin.succ), ?_⟩
    let f : Fin (a :: l₂).length → α := fun i ↦ (a :: l₂)[i]
    rw [Finset.prod_insert (by simp)]
    calc
      (a :: l₂)[0] * ∏ i ∈ image Fin.succ I, (a :: l₂)[i]
          = a * ∏ i ∈ image Fin.succ I, f i := rfl
      _ = a * ∏ j ∈ I, f j.succ := by
          rw [Finset.prod_image (fun x _ y _ hxy ↦ Fin.succ_injective _ hxy)]
      _ = (a :: l₁).prod := by rw [List.prod_cons]; exact congrArg (a * ·) hI

/-- A list of integers `L` admits a sublist with product `c` if and only if some index finset
`I ⊆ Fin L.length` satisfies `IsSubsetProductSolution L c I`. -/
theorem hasSubsetProduct_iff_exists_finset (L : List ℤ) (c : ℤ) :
    HasSubsetProduct L c ↔ ∃ I : Finset (Fin L.length), IsSubsetProductSolution L c I := by
  constructor
  · rintro ⟨S, hSL, rfl⟩
    exact exists_finset_of_sublist hSL
  · rintro ⟨I, hI⟩
    obtain ⟨S, hSL, hSprod⟩ := prod_map_getElem_of_finset L I
    exact ⟨S, hSL, hSprod.trans hI⟩

/-- Predicate stating that `m : ι → ℕ` is a binary `{0, 1}`-valued exponent vector. -/
def IsBinaryVec {ι : Type*} (m : ι → ℕ) : Prop :=
  ∀ i, m i ≤ 1

theorem isBinaryVec_def {ι : Type*} (m : ι → ℕ) :
    IsBinaryVec m = ∀ i, m i ≤ 1 :=
  rfl

@[simp, grind =]
theorem isBinaryVec_iff {ι : Type*} (m : ι → ℕ) :
    IsBinaryVec m ↔ ∀ i, m i = 0 ∨ m i = 1 := by
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    rcases h i with h0 | h1 <;> omega

/-- Characteristic map `χ` sending an index subset `I ⊆ Fin (n + 1)` to its binary `{0, 1}`
exponent vector `(ε_0, ..., ε_n)`, and conversely filtering indices where `m i = 1`. -/
def chiEquiv (n : ℕ) :
    Finset (Fin (n + 1)) ≃ {m : Fin (n + 1) → ℕ // IsBinaryVec m} where
  toFun I := ⟨fun i ↦ if i ∈ I then 1 else 0, fun i ↦ by dsimp only; split_ifs <;> omega⟩
  invFun m := Finset.univ.filter (fun i ↦ m.1 i = 1)
  left_inv I := by
    ext i
    simp
  right_inv m := by
    apply Subtype.ext
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rcases (isBinaryVec_iff m.1).1 m.2 i with h0 | h1
    · simp [h0]
    · simp [h1]

@[simp, grind =]
theorem chiEquiv_apply (n : ℕ) (I : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    (chiEquiv n I).1 i = if i ∈ I then 1 else 0 :=
  rfl

@[simp, grind =]
theorem mem_chiEquiv_symm_iff (n : ℕ) (m : {m : Fin (n + 1) → ℕ // IsBinaryVec m})
    (i : Fin (n + 1)) :
    i ∈ (chiEquiv n).symm m ↔ m.1 i = 1 := by
  simp [chiEquiv]

/-- Product of `u i ^ m i` over `Fin (n + 1)` equals the product over the support `I` of a
binary exponent vector `m`. -/
theorem prod_pow_chiEquiv {G : Type*} [CommGroup G] {n : ℕ} (u : Fin (n + 1) → G)
    (I : Finset (Fin (n + 1))) :
    (∏ i : Fin (n + 1), u i ^ (chiEquiv n I).1 i) = ∏ i ∈ I, u i := by
  calc
    ∏ i : Fin (n + 1), u i ^ (chiEquiv n I).1 i
        = ∏ i : Fin (n + 1), if i ∈ I then u i else 1 := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [chiEquiv_apply]
          split_ifs <;> simp
    _ = ∏ i ∈ I, u i := by
          rw [← Finset.prod_filter]
          simp

/-- Binary-vector solution predicate for $\mathrm{MSPP}_G$: `m` is `{0, 1}`-valued and
`∏ i, u i ^ m i = c`. -/
def IsGroupMsppVec {G : Type*} [CommGroup G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (m : Fin (n + 1) → ℕ) : Prop :=
  IsBinaryVec m ∧ ∏ i, u i ^ m i = c

theorem isGroupMsppVec_def {G : Type*} [CommGroup G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (m : Fin (n + 1) → ℕ) :
    IsGroupMsppVec u c m = (IsBinaryVec m ∧ ∏ i, u i ^ m i = c) :=
  rfl

/-- Subset solution predicate for $\mathrm{MSPP}_G$: `∏ i ∈ I, u i = c`. -/
def IsGroupMsppSubset {G : Type*} [CommGroup G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I : Finset (Fin (n + 1))) : Prop :=
  ∏ i ∈ I, u i = c

theorem isGroupMsppSubset_def {G : Type*} [CommGroup G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I : Finset (Fin (n + 1))) :
    IsGroupMsppSubset u c I = (∏ i ∈ I, u i = c) :=
  rfl

/-- Equivalence between subset solutions and binary-vector solutions to $\mathrm{MSPP}_G$. -/
theorem isGroupMsppVec_iff_subset {G : Type*} [CommGroup G] {n : ℕ} (u : Fin (n + 1) → G)
    (c : G) (I : Finset (Fin (n + 1))) :
    IsGroupMsppVec u c (chiEquiv n I).1 ↔ IsGroupMsppSubset u c I := by
  rw [isGroupMsppVec_def, isGroupMsppSubset_def, prod_pow_chiEquiv]
  exact and_iff_right (chiEquiv n I).2

/-- Natural-number modular congruence formulation of $\mathrm{MSPP}_\Lambda$ for `Λ > 0` and
residues `u`, `c` coprime to `Λ`. -/
def IsMsppModEq (Λ : ℕ) {n : ℕ} (u : Fin (n + 1) → ℕ) (c : ℕ)
    (I : Finset (Fin (n + 1))) : Prop :=
  (∏ i ∈ I, u i) ≡ c [MOD Λ]

theorem isMsppModEq_def (Λ : ℕ) {n : ℕ} (u : Fin (n + 1) → ℕ) (c : ℕ)
    (I : Finset (Fin (n + 1))) :
    IsMsppModEq Λ u c I = ((∏ i ∈ I, u i) ≡ c [MOD Λ]) :=
  rfl

/-- Lifts a coprime vector `u : Fin (n + 1) → ℕ` modulo `Λ` into `(ZMod Λ)ˣ`. -/
def msppUnitsOfNat {Λ n : ℕ} (u : Fin (n + 1) → ℕ)
    (hu : ∀ i, Nat.Coprime (u i) Λ) (i : Fin (n + 1)) : (ZMod Λ)ˣ :=
  ZMod.unitOfCoprime (u i) (hu i)

@[simp, grind =]
theorem msppUnitsOfNat_val {Λ n : ℕ} (u : Fin (n + 1) → ℕ) (hu : ∀ i, Nat.Coprime (u i) Λ)
    (i : Fin (n + 1)) :
    ((msppUnitsOfNat u hu i : (ZMod Λ)ˣ) : ZMod Λ) = (u i : ZMod Λ) :=
  rfl

/-- Modular congruence $\prod_{i \in I} u_i \equiv c \pmod{\Lambda}$ is equivalent to the
unit-group identity $\mathrm{MSPP}_{(Z/\Lambda Z)^\times}$ for every modulus `Λ : ℕ`. -/
theorem isMsppModEq_iff_isGroupMsppSubset {Λ n : ℕ} (u : Fin (n + 1) → ℕ)
    (hu : ∀ i, Nat.Coprime (u i) Λ) (c : ℕ) (hc : Nat.Coprime c Λ)
    (I : Finset (Fin (n + 1))) :
    IsMsppModEq Λ u c I ↔
      IsGroupMsppSubset (msppUnitsOfNat u hu) (ZMod.unitOfCoprime c hc) I := by
  rw [isMsppModEq_def, isGroupMsppSubset_def, Units.ext_iff, Units.coe_prod]
  simp only [msppUnitsOfNat_val, ZMod.coe_unitOfCoprime]
  rw [← Nat.cast_prod, ZMod.natCast_eq_natCast_iff]

/-- Density $d = (n + 1) / \log_2 |G|$ of a $(n + 1)$-element $\mathrm{MSPP}_G$ instance. -/
noncomputable def msppDensity (G : Type*) [Fintype G] (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) / Real.logb 2 (Fintype.card G : ℝ)

theorem msppDensity_def (G : Type*) [Fintype G] (n : ℕ) :
    msppDensity G n = ((n + 1 : ℕ) : ℝ) / Real.logb 2 (Fintype.card G : ℝ) :=
  rfl

/-- Density $d = (n + 1) / \log_2 \varphi(\Lambda)$ for $\mathrm{MSPP}_\Lambda$. -/
noncomputable def zmodUnitsDensity (Λ n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) / Real.logb 2 (Λ.totient : ℝ)

theorem zmodUnitsDensity_def (Λ n : ℕ) :
    zmodUnitsDensity Λ n = ((n + 1 : ℕ) : ℝ) / Real.logb 2 (Λ.totient : ℝ) :=
  rfl

/-- For every nonzero modulus `Λ`, the group density of `(ZMod Λ)ˣ` equals `zmodUnitsDensity Λ n`.
-/
theorem msppDensity_zmodUnits_eq (Λ n : ℕ) [NeZero Λ] :
    msppDensity (ZMod Λ)ˣ n = zmodUnitsDensity Λ n := by
  rw [msppDensity_def, zmodUnitsDensity_def, ZMod.card_units_eq_totient]

/-- Positivity of `zmodUnitsDensity Λ n` when `2 < Λ` (so `1 < φ(Λ)` and `0 < log₂ φ(Λ)`). -/
theorem zmodUnitsDensity_pos {Λ : ℕ} (hΛ : 2 < Λ) (n : ℕ) :
    0 < zmodUnitsDensity Λ n := by
  rw [zmodUnitsDensity_def]
  have heven : Even Λ.totient := Nat.totient_even hΛ
  have hpos : 0 < Λ.totient := Nat.totient_pos.mpr (by omega)
  rcases heven with ⟨k, hk⟩
  have hphi : 1 < Λ.totient := by omega
  have hlog : 0 < Real.logb 2 (Λ.totient : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hphi)
  exact div_pos (by positivity) hlog

/-! ### 2. Solution Sets, Hamming Weights, and Algorithm 1 -/

section GroupMspp

variable {G : Type*} [CommGroup G]

/-- Solution set $\mathrm{sol}(c; u, G) = \{I \subseteq \mathrm{Fin}(n+1) :
\prod_{i \in I} u_i = c\}$. -/
def groupMsppSol [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G) :
    Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter (fun I ↦ ∏ i ∈ I, u i = c)

theorem groupMsppSol_def [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G) :
    groupMsppSol u c = Finset.univ.filter (fun I ↦ ∏ i ∈ I, u i = c) :=
  rfl

@[simp, grind =]
theorem mem_groupMsppSol_iff [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I : Finset (Fin (n + 1))} :
    I ∈ groupMsppSol u c ↔ ∏ i ∈ I, u i = c := by
  simp [groupMsppSol_def]

/-- Tuple representation $\mathrm{Sol}(c; u, G)$ of solutions `(u_0^{ε_0}, ..., u_n^{ε_n})`. -/
def groupMsppSolTuple [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G) :
    Finset (Fin (n + 1) → G) :=
  (groupMsppSol u c).image (fun I i ↦ u i ^ (chiEquiv n I).1 i)

theorem groupMsppSolTuple_def [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G) :
    groupMsppSolTuple u c =
      (groupMsppSol u c).image (fun I i ↦ u i ^ (chiEquiv n I).1 i) :=
  rfl

/-- Local Hamming weight $H_I(c) = |I|$ of a solution index set `I`. -/
def localHammingWeight {n : ℕ} (I : Finset (Fin (n + 1))) : ℕ :=
  I.card

theorem localHammingWeight_def {n : ℕ} (I : Finset (Fin (n + 1))) :
    localHammingWeight I = I.card :=
  rfl

/-- Sum of binary entries `∑ i, (chiEquiv n I).1 i` equals `localHammingWeight I`. -/
theorem sum_chiEquiv_eq_localHammingWeight {n : ℕ} (I : Finset (Fin (n + 1))) :
    ∑ i : Fin (n + 1), (chiEquiv n I).1 i = localHammingWeight I := by
  rw [localHammingWeight_def]
  calc
    ∑ i : Fin (n + 1), (chiEquiv n I).1 i
        = ∑ i : Fin (n + 1), if i ∈ I then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [chiEquiv_apply]
    _ = I.card := by simp

/-- Minimum Hamming weight $H(c) = \min \{|I| : I \in \mathrm{sol}(c; u, G)\}$, returning `0` when
no solution exists. -/
def minHammingWeight [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G) : ℕ :=
  if h : (groupMsppSol u c).Nonempty then
    ((groupMsppSol u c).image Finset.card).min' (h.image _)
  else 0

theorem minHammingWeight_def [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G) :
    minHammingWeight u c =
      if h : (groupMsppSol u c).Nonempty then
        ((groupMsppSol u c).image Finset.card).min' (h.image _)
      else 0 :=
  rfl

/-- Every solution `I ∈ groupMsppSol u c` has cardinality at least `minHammingWeight u c`. -/
theorem minHammingWeight_le [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I : Finset (Fin (n + 1))} (hI : I ∈ groupMsppSol u c) :
    minHammingWeight u c ≤ I.card := by
  have hne : (groupMsppSol u c).Nonempty := ⟨I, hI⟩
  rw [minHammingWeight_def]
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hI)

/-- Whenever `groupMsppSol u c` is nonempty, there exists a solution realizing
`minHammingWeight u c`. -/
theorem exists_card_eq_minHammingWeight [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    (hne : (groupMsppSol u c).Nonempty) :
    ∃ I ∈ groupMsppSol u c, I.card = minHammingWeight u c := by
  have hmem := Finset.min'_mem ((groupMsppSol u c).image Finset.card) (hne.image _)
  obtain ⟨I, hI, hcard⟩ := Finset.mem_image.mp hmem
  refine ⟨I, hI, ?_⟩
  rw [minHammingWeight_def]
  split_ifs
  exact hcard

/-- Left half-set $U_1(I_1) = \{ \prod_{i \in J} u_i : J \subseteq I_1 \}$ in Algorithm 1. -/
def leftHalfSet [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) : Finset G :=
  I₁.powerset.image (fun J ↦ ∏ i ∈ J, u i)

theorem leftHalfSet_def [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) :
    leftHalfSet u I₁ = I₁.powerset.image (fun J ↦ ∏ i ∈ J, u i) :=
  rfl

@[simp, grind =]
theorem mem_leftHalfSet_iff [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G}
    {I₁ : Finset (Fin (n + 1))} {y : G} :
    y ∈ leftHalfSet u I₁ ↔ ∃ J ⊆ I₁, ∏ i ∈ J, u i = y := by
  simp [leftHalfSet_def]

/-- Right half-set $U_2(I_2, c) = \{ c \prod_{i \in J} u_i^{-1} : J \subseteq I_2 \}$ in
Algorithm 1. -/
def rightHalfSet [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) : Finset G :=
  I₂.powerset.image (fun J ↦ c * (∏ i ∈ J, u i)⁻¹)

theorem rightHalfSet_def [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) :
    rightHalfSet u c I₂ = I₂.powerset.image (fun J ↦ c * (∏ i ∈ J, u i)⁻¹) :=
  rfl

@[simp, grind =]
theorem mem_rightHalfSet_iff [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I₂ : Finset (Fin (n + 1))} {y : G} :
    y ∈ rightHalfSet u c I₂ ↔ ∃ J ⊆ I₂, c * (∏ i ∈ J, u i)⁻¹ = y := by
  simp [rightHalfSet_def]

/-- Canonical Algorithm 1 index sets $I_1 = \{0, \dots, \lceil n / 2 \rceil\}$ and
$I_2 = \{\lceil n / 2 \rceil + 1, \dots, n\}$, using `(n + 1) / 2 = ⌈n / 2⌉` on `ℕ`. -/
def alg1LeftIndexSet (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 ≤ (n + 1) / 2)

/-- Right half index set $I_2 = \{\lceil n / 2 \rceil + 1, \dots, n\}$ for Algorithm 1. -/
def alg1RightIndexSet (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) ↦ (n + 1) / 2 < i.1)

theorem alg1LeftIndexSet_def (n : ℕ) :
    alg1LeftIndexSet n = Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 ≤ (n + 1) / 2) :=
  rfl

theorem alg1RightIndexSet_def (n : ℕ) :
    alg1RightIndexSet n = Finset.univ.filter (fun i : Fin (n + 1) ↦ (n + 1) / 2 < i.1) :=
  rfl

/-- `alg1LeftIndexSet n` and `alg1RightIndexSet n` are disjoint and cover `Finset.univ`. -/
theorem alg1IndexSets_partition (n : ℕ) :
    Disjoint (alg1LeftIndexSet n) (alg1RightIndexSet n) ∧
      alg1LeftIndexSet n ∪ alg1RightIndexSet n = Finset.univ := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [alg1LeftIndexSet_def, mem_filter] at hi1
    rw [alg1RightIndexSet_def, mem_filter] at hi2
    exact Nat.not_lt.mpr hi1.2 hi2.2
  · ext i
    simp only [alg1LeftIndexSet_def, alg1RightIndexSet_def, mem_union, mem_filter, mem_univ,
      true_and]
    simp [le_or_gt i.1 ((n + 1) / 2)]

/-- Exact cardinality of `alg1LeftIndexSet n`: `⌈n / 2⌉ + 1 = (n + 1) / 2 + 1`. -/
theorem card_alg1LeftIndexSet (n : ℕ) :
    (alg1LeftIndexSet n).card = (n + 1) / 2 + 1 := by
  have hmem : ∀ i : Fin (n + 1),
      i ∈ alg1LeftIndexSet n ↔ i.1 < (n + 1) / 2 + 1 := by
    intro i
    simp [alg1LeftIndexSet_def]
  have hbound : (n + 1) / 2 + 1 ≤ n + 1 := by omega
  have hset : alg1LeftIndexSet n =
      (Finset.range ((n + 1) / 2 + 1)).attach.map
        ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) hbound⟩,
          fun a b h ↦ by
            apply Subtype.ext
            exact Fin.val_eq_of_eq h⟩ := by
    ext i
    simp only [hmem, mem_map, mem_attach, true_and, Subtype.exists, mem_range, Fin.ext_iff]
    constructor
    · intro hi
      exact ⟨i.1, hi, rfl⟩
    · rintro ⟨k, hk, hki⟩
      rw [← hki]
      exact hk
  rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Exact cardinality of `alg1RightIndexSet n`: `(n + 1) - ((n + 1) / 2 + 1) = n / 2`. -/
theorem card_alg1RightIndexSet (n : ℕ) :
    (alg1RightIndexSet n).card = n / 2 := by
  have hpart := alg1IndexSets_partition n
  have hsum : (alg1LeftIndexSet n).card + (alg1RightIndexSet n).card = n + 1 := by
    rw [← Finset.card_union_of_disjoint hpart.1, hpart.2, Finset.card_univ, Fintype.card_fin]
  rw [card_alg1LeftIndexSet] at hsum
  omega

/-- Birthday split equation: for disjoint `I₁, I₂` with `I₁ ∪ I₂ = univ`, a subset `I` solves
$\mathrm{MSPP}_G$ iff `∏ i ∈ I ∩ I₁, u i = c * (∏ i ∈ I ∩ I₂, u i)⁻¹`. -/
theorem birthday_equation_iff {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂) (huniv : I₁ ∪ I₂ = Finset.univ)
    (I : Finset (Fin (n + 1))) :
    ∏ i ∈ I, u i = c ↔ ∏ i ∈ I ∩ I₁, u i = c * (∏ i ∈ I ∩ I₂, u i)⁻¹ := by
  have hsplit : I = (I ∩ I₁) ∪ (I ∩ I₂) := by
    rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
  have hdisjI : Disjoint (I ∩ I₁) (I ∩ I₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hprod : ∏ i ∈ I, u i = (∏ i ∈ I ∩ I₁, u i) * (∏ i ∈ I ∩ I₂, u i) := by
    conv_lhs => rw [hsplit]
    exact Finset.prod_union hdisjI
  rw [hprod, ← eq_mul_inv_iff_mul_eq]

/-- Algorithm 1 soundness and completeness: for any partition `(I₁, I₂)` of `Fin (n + 1)`,
`U₁ ∩ U₂` is nonempty iff `groupMsppSol u c` is nonempty. -/
theorem mem_inter_leftHalfSet_rightHalfSet_iff [DecidableEq G] {n : ℕ}
    {u : Fin (n + 1) → G} {c : G} {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂)
    (huniv : I₁ ∪ I₂ = Finset.univ) :
    (leftHalfSet u I₁ ∩ rightHalfSet u c I₂).Nonempty ↔ (groupMsppSol u c).Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_inter, mem_leftHalfSet_iff, mem_rightHalfSet_iff] at hy
    rcases hy with ⟨⟨J₁, hJ₁, hy₁⟩, ⟨J₂, hJ₂, hy₂⟩⟩
    have hdisjJ : Disjoint J₁ J₂ := hdisj.mono hJ₁ hJ₂
    refine ⟨J₁ ∪ J₂, mem_groupMsppSol_iff.mpr ?_⟩
    rw [Finset.prod_union hdisjJ, hy₁, ← hy₂]
    exact inv_mul_cancel_right c (∏ i ∈ J₂, u i)
  · rintro ⟨I, hI⟩
    rw [mem_groupMsppSol_iff, birthday_equation_iff hdisj huniv] at hI
    refine ⟨∏ i ∈ I ∩ I₁, u i, mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_leftHalfSet_iff.mpr ⟨I ∩ I₁, Finset.inter_subset_right, rfl⟩
    · exact mem_rightHalfSet_iff.mpr ⟨I ∩ I₂, Finset.inter_subset_right, hI.symm⟩

/-- Storage cardinality bound for `leftHalfSet u I₁`: at most `2 ^ #I₁`. -/
theorem card_leftHalfSet_le [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) :
    (leftHalfSet u I₁).card ≤ 2 ^ I₁.card := by
  rw [leftHalfSet_def]
  exact Finset.card_image_le.trans (by rw [Finset.card_powerset])

/-- Storage cardinality bound for `rightHalfSet u c I₂`: at most `2 ^ #I₂`. -/
theorem card_rightHalfSet_le [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) :
    (rightHalfSet u c I₂).card ≤ 2 ^ I₂.card := by
  rw [rightHalfSet_def]
  exact Finset.card_image_le.trans (by rw [Finset.card_powerset])

/-! ### 3. Fixed-Weight Half-Sets and Algorithm 2 ($\mathrm{BA\_MSPP}$) -/

/-- Fixed-weight left half-set
$U_{h_1}(I_1) = \{ \prod_{i \in J} u_i : J \subseteq I_1,\ |J| = h_1 \}$. -/
def weightLeftSet [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) (h₁ : ℕ) : Finset G :=
  (I₁.powersetCard h₁).image (fun J ↦ ∏ i ∈ J, u i)

theorem weightLeftSet_def [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) (h₁ : ℕ) :
    weightLeftSet u I₁ h₁ = (I₁.powersetCard h₁).image (fun J ↦ ∏ i ∈ J, u i) :=
  rfl

@[simp, grind =]
theorem mem_weightLeftSet_iff [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G}
    {I₁ : Finset (Fin (n + 1))} {h₁ : ℕ} {y : G} :
    y ∈ weightLeftSet u I₁ h₁ ↔ ∃ J ⊆ I₁, J.card = h₁ ∧ ∏ i ∈ J, u i = y := by
  simp [weightLeftSet_def, mem_powersetCard, and_assoc]

/-- Fixed-weight right half-set
$U_{h_2}(I_2, c) = \{ c \prod_{i \in J} u_i^{-1} : J \subseteq I_2,\ |J| = h_2 \}$. -/
def weightRightSet [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) (h₂ : ℕ) : Finset G :=
  (I₂.powersetCard h₂).image (fun J ↦ c * (∏ i ∈ J, u i)⁻¹)

theorem weightRightSet_def [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) (h₂ : ℕ) :
    weightRightSet u c I₂ h₂ =
      (I₂.powersetCard h₂).image (fun J ↦ c * (∏ i ∈ J, u i)⁻¹) :=
  rfl

@[simp, grind =]
theorem mem_weightRightSet_iff [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I₂ : Finset (Fin (n + 1))} {h₂ : ℕ} {y : G} :
    y ∈ weightRightSet u c I₂ h₂ ↔
      ∃ J ⊆ I₂, J.card = h₂ ∧ c * (∏ i ∈ J, u i)⁻¹ = y := by
  simp [weightRightSet_def, mem_powersetCard, and_assoc]

/-- Binary-vector formulation of `weightLeftSet` matching Section 3 (line 178) of the paper. -/
theorem mem_weightLeftSet_iff_binary [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G}
    {I₁ : Finset (Fin (n + 1))} {h₁ : ℕ} {y : G} :
    y ∈ weightLeftSet u I₁ h₁ ↔
      ∃ ε : Fin (n + 1) → ℕ, IsBinaryVec ε ∧ (∑ i ∈ I₁, ε i = h₁) ∧
        ∏ i ∈ I₁, u i ^ ε i = y := by
  rw [mem_weightLeftSet_iff]
  constructor
  · rintro ⟨J, hJI, hcard, hy⟩
    refine ⟨(chiEquiv n J).1, (chiEquiv n J).2, ?_, ?_⟩
    · calc
        ∑ i ∈ I₁, (chiEquiv n J).1 i = ∑ i ∈ I₁, (if i ∈ J then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [chiEquiv_apply]
        _ = (I₁ ∩ J).card := by rw [Finset.sum_boole, Nat.cast_id]; congr 1
        _ = J.card := by rw [Finset.inter_eq_right.mpr hJI]
        _ = h₁ := hcard
    · calc
        ∏ i ∈ I₁, u i ^ (chiEquiv n J).1 i = ∏ i ∈ I₁, (if i ∈ J then u i else 1) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [chiEquiv_apply]; split_ifs <;> simp
        _ = ∏ i ∈ I₁.filter (· ∈ J), u i := (Finset.prod_filter (· ∈ J) u).symm
        _ = ∏ i ∈ J, u i := by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hJI]
        _ = y := hy
  · rintro ⟨ε, hbin, hsum, hy⟩
    let J : Finset (Fin (n + 1)) := I₁.filter (fun i ↦ ε i = 1)
    have hJsub : J ⊆ I₁ := Finset.filter_subset _ _
    have hJcard : J.card = h₁ := by
      rw [← hsum]
      calc
        J.card = ∑ i ∈ I₁, (if ε i = 1 then 1 else 0) := by simp [J]
        _ = ∑ i ∈ I₁, ε i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases (isBinaryVec_iff ε).1 hbin i with h0 | h1
          · simp [h0]
          · simp [h1]
    have hJprod : ∏ i ∈ J, u i = y := by
      rw [← hy]
      calc
        ∏ i ∈ J, u i = ∏ i ∈ I₁, (if ε i = 1 then u i else 1) := by
          simp [J, Finset.prod_filter]
        _ = ∏ i ∈ I₁, u i ^ ε i := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rcases (isBinaryVec_iff ε).1 hbin i with h0 | h1
          · simp [h0]
          · simp [h1]
    exact ⟨J, hJsub, hJcard, hJprod⟩

/-- Decomposition of `leftHalfSet u I₁` into the union of `weightLeftSet u I₁ h₁` over
`h₁ ∈ {0, ..., #I₁}` (Remark 3.1, lines 185–191, including `h₁ = 0`). -/
theorem leftHalfSet_eq_biUnion_weightLeftSet [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) :
    leftHalfSet u I₁ = (Finset.range (I₁.card + 1)).biUnion (weightLeftSet u I₁) := by
  ext y
  simp only [mem_leftHalfSet_iff, mem_biUnion, mem_range, Nat.lt_succ_iff, mem_weightLeftSet_iff]
  constructor
  · rintro ⟨J, hJI, rfl⟩
    exact ⟨J.card, Finset.card_le_card hJI, J, hJI, rfl, rfl⟩
  · rintro ⟨_, _, J, hJI, _, rfl⟩
    exact ⟨J, hJI, rfl⟩

/-- Decomposition of `rightHalfSet u c I₂` into the union of `weightRightSet u c I₂ h₂` over
`h₂ ∈ {0, ..., #I₂}` (Remark 3.1, lines 185–191). -/
theorem rightHalfSet_eq_biUnion_weightRightSet [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (c : G) (I₂ : Finset (Fin (n + 1))) :
    rightHalfSet u c I₂ = (Finset.range (I₂.card + 1)).biUnion (weightRightSet u c I₂) := by
  ext y
  simp only [mem_rightHalfSet_iff, mem_biUnion, mem_range, Nat.lt_succ_iff,
    mem_weightRightSet_iff]
  constructor
  · rintro ⟨J, hJI, rfl⟩
    exact ⟨J.card, Finset.card_le_card hJI, J, hJI, rfl, rfl⟩
  · rintro ⟨_, _, J, hJI, _, rfl⟩
    exact ⟨J, hJI, rfl⟩

/-- Upper bound `|U_{h₁}(I₁)| ≤ C(|I₁|, h₁)` on the cardinality of `weightLeftSet`. -/
theorem card_weightLeftSet_le [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) (h₁ : ℕ) :
    (weightLeftSet u I₁ h₁).card ≤ I₁.card.choose h₁ := by
  rw [weightLeftSet_def]
  exact Finset.card_image_le.trans (by rw [Finset.card_powersetCard])

/-- Exact cardinality `|U_{h₁}(I₁)| = C(|I₁|, h₁)` when subset products of weight `h₁` in `I₁`
are pairwise distinct. -/
theorem card_weightLeftSet_eq_of_injOn [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G)
    (I₁ : Finset (Fin (n + 1))) (h₁ : ℕ)
    (hinj : Set.InjOn (fun J ↦ ∏ i ∈ J, u i) (I₁.powersetCard h₁ : Set (Finset (Fin (n + 1))))) :
    (weightLeftSet u I₁ h₁).card = I₁.card.choose h₁ := by
  rw [weightLeftSet_def, Finset.card_image_of_injOn hinj, Finset.card_powersetCard]

/-- Upper bound `|U_{h₂}(I₂, c)| ≤ C(|I₂|, h₂)` on the cardinality of `weightRightSet`. -/
theorem card_weightRightSet_le [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) (h₂ : ℕ) :
    (weightRightSet u c I₂ h₂).card ≤ I₂.card.choose h₂ := by
  rw [weightRightSet_def]
  exact Finset.card_image_le.trans (by rw [Finset.card_powersetCard])

/-- Exact cardinality `|U_{h₂}(I₂, c)| = C(|I₂|, h₂)` when subset products of weight `h₂` in `I₂`
are pairwise distinct. -/
theorem card_weightRightSet_eq_of_injOn [DecidableEq G] {n : ℕ} (u : Fin (n + 1) → G) (c : G)
    (I₂ : Finset (Fin (n + 1))) (h₂ : ℕ)
    (hinj : Set.InjOn (fun J ↦ ∏ i ∈ J, u i) (I₂.powersetCard h₂ : Set (Finset (Fin (n + 1))))) :
    (weightRightSet u c I₂ h₂).card = I₂.card.choose h₂ := by
  rw [weightRightSet_def, Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro J₁ hJ₁ J₂ hJ₂ heq
  apply hinj hJ₁ hJ₂
  exact inv_injective (mul_left_cancel heq)

/-- Exact equivalence for Algorithm 2 ($\mathrm{BA\_MSPP}$) without hash collision: for
disjoint `I₁, I₂`, `U_{h₁}(I₁) ∩ U_{h₂}(I₂, c)` is nonempty if and only if there exists a solution
`I ∈ groupMsppSol u c` contained in `I₁ ∪ I₂` with `#(I ∩ I₁) = h₁` and `#(I ∩ I₂) = h₂`. -/
theorem baMspp_iff_exists_split [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂) (h₁ h₂ : ℕ) :
    (weightLeftSet u I₁ h₁ ∩ weightRightSet u c I₂ h₂).Nonempty ↔
      ∃ I ∈ groupMsppSol u c, I ⊆ I₁ ∪ I₂ ∧ (I ∩ I₁).card = h₁ ∧ (I ∩ I₂).card = h₂ := by
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_inter, mem_weightLeftSet_iff, mem_weightRightSet_iff] at hy
    rcases hy with ⟨⟨J₁, hJ₁, hcard₁, hy₁⟩, ⟨J₂, hJ₂, hcard₂, hy₂⟩⟩
    have hdisjJ : Disjoint J₁ J₂ := hdisj.mono hJ₁ hJ₂
    refine ⟨J₁ ∪ J₂, mem_groupMsppSol_iff.mpr ?_, Finset.union_subset_union hJ₁ hJ₂, ?_, ?_⟩
    · rw [Finset.prod_union hdisjJ, hy₁, ← hy₂]
      exact inv_mul_cancel_right c (∏ i ∈ J₂, u i)
    · have hJ₂I₁ : J₂ ∩ I₁ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hJ₂)
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hJ₁, hJ₂I₁,
        Finset.union_empty, hcard₁]
    · have hJ₁I₂ : J₁ ∩ I₂ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hJ₁)
      rw [Finset.union_inter_distrib_right, hJ₁I₂, Finset.empty_union,
        Finset.inter_eq_left.mpr hJ₂, hcard₂]
  · rintro ⟨I, hI, hsub, hc₁, hc₂⟩
    have hsub₁ : I ∩ I₁ ⊆ I₁ := Finset.inter_subset_right
    have hsub₂ : I ∩ I₂ ⊆ I₂ := Finset.inter_subset_right
    have hIeq : I = (I ∩ I₁) ∪ (I ∩ I₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
    have hdisjI : Disjoint (I ∩ I₁) (I ∩ I₂) :=
      hdisj.mono hsub₁ hsub₂
    have hprod : ∏ i ∈ I, u i = (∏ i ∈ I ∩ I₁, u i) * (∏ i ∈ I ∩ I₂, u i) := by
      conv_lhs => rw [hIeq]
      exact Finset.prod_union hdisjI
    have hsol : (∏ i ∈ I ∩ I₁, u i) * (∏ i ∈ I ∩ I₂, u i) = c :=
      hprod.symm.trans (mem_groupMsppSol_iff.mp hI)
    refine ⟨∏ i ∈ I ∩ I₁, u i, mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact mem_weightLeftSet_iff.mpr ⟨I ∩ I₁, hsub₁, hc₁, rfl⟩
    · exact mem_weightRightSet_iff.mpr
        ⟨I ∩ I₂, hsub₂, hc₂, (eq_mul_inv_iff_mul_eq.mpr hsol).symm⟩

/-- Every element in `weightLeftSet u I₁ h₁ ∩ weightRightSet u c I₂ h₂` yields a solution in
`groupMsppSol u c` of Hamming weight `h₁ + h₂` (for disjoint `I₁, I₂`). -/
theorem baMspp_solution_card [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂) {h₁ h₂ : ℕ}
    (hne : (weightLeftSet u I₁ h₁ ∩ weightRightSet u c I₂ h₂).Nonempty) :
    ∃ I ∈ groupMsppSol u c, I ⊆ I₁ ∪ I₂ ∧ I.card = h₁ + h₂ := by
  obtain ⟨I, hI, hsub, hc₁, hc₂⟩ := (baMspp_iff_exists_split hdisj h₁ h₂).mp hne
  have hIeq : I = (I ∩ I₁) ∪ (I ∩ I₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  have hdisjI : Disjoint (I ∩ I₁) (I ∩ I₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  refine ⟨I, hI, hsub, ?_⟩
  conv_lhs => rw [hIeq]
  rw [Finset.card_union_of_disjoint hdisjI, hc₁, hc₂]

/-- Deterministic sweep variant of Algorithm 2 (line 218): if `I₁, I₂` partition
`Fin (n + 1)` and `I ∈ groupMsppSol u c` has weight `l`, then searching all `(h₁, h₂)` with
`h₁ + h₂ = l` finds a collision. -/
theorem baMspp_deterministic_of_partition [DecidableEq G] {n : ℕ} {u : Fin (n + 1) → G} {c : G}
    {I₁ I₂ : Finset (Fin (n + 1))} (hdisj : Disjoint I₁ I₂) (huniv : I₁ ∪ I₂ = Finset.univ)
    {I : Finset (Fin (n + 1))} (hI : I ∈ groupMsppSol u c) {l : ℕ} (hl : I.card = l) :
    ∃ h₁ h₂, h₁ + h₂ = l ∧
      (weightLeftSet u I₁ h₁ ∩ weightRightSet u c I₂ h₂).Nonempty := by
  have hsplit : I = (I ∩ I₁) ∪ (I ∩ I₂) := by
    rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
  have hdisjI : Disjoint (I ∩ I₁) (I ∩ I₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  refine ⟨(I ∩ I₁).card, (I ∩ I₂).card, ?_, ?_⟩
  · rw [← Finset.card_union_of_disjoint hdisjI, ← hsplit, hl]
  · exact (baMspp_iff_exists_split hdisj _ _).mpr
      ⟨I, hI, huniv ▸ Finset.subset_univ I, rfl, rfl⟩

/-- Hash-truncated left set $U_{h_1}^*(I_1)$ under hash function `H_Q : G → α`. -/
def hashedWeightLeftSet [DecidableEq G] {α : Type*} [DecidableEq α] {n : ℕ} (H_Q : G → α)
    (u : Fin (n + 1) → G) (I₁ : Finset (Fin (n + 1))) (h₁ : ℕ) : Finset α :=
  (weightLeftSet u I₁ h₁).image H_Q

/-- Hash-truncated right set $U_{h_2}^*(I_2, c)$ under hash function `H_Q : G → α`. -/
def hashedWeightRightSet [DecidableEq G] {α : Type*} [DecidableEq α] {n : ℕ} (H_Q : G → α)
    (u : Fin (n + 1) → G) (c : G) (I₂ : Finset (Fin (n + 1))) (h₂ : ℕ) : Finset α :=
  (weightRightSet u c I₂ h₂).image H_Q

/-- Any genuine collision in `U_{h₁} ∩ U_{h₂}` survives hash truncation `H_Q`. -/
theorem hashedWeight_nonempty_of_nonempty [DecidableEq G] {α : Type*} [DecidableEq α] {n : ℕ}
    (H_Q : G → α) {u : Fin (n + 1) → G} {c : G} {I₁ I₂ : Finset (Fin (n + 1))} {h₁ h₂ : ℕ}
    (hne : (weightLeftSet u I₁ h₁ ∩ weightRightSet u c I₂ h₂).Nonempty) :
    (hashedWeightLeftSet H_Q u I₁ h₁ ∩ hashedWeightRightSet H_Q u c I₂ h₂).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  rw [Finset.mem_inter] at hy
  exact ⟨H_Q y, Finset.mem_inter.mpr
    ⟨Finset.mem_image_of_mem H_Q hy.1, Finset.mem_image_of_mem H_Q hy.2⟩⟩

/-- When `H_Q` is injective on `U_{h₁}(I₁) ∪ U_{h₂}(I₂, c)` (no hash collision), any collision
in the hash-truncated sets lifts back to a genuine MSPP solution. -/
theorem baMspp_of_hashed_of_injOn [DecidableEq G] {α : Type*} [DecidableEq α] {n : ℕ}
    (H_Q : G → α) {u : Fin (n + 1) → G} {c : G} {I₁ I₂ : Finset (Fin (n + 1))}
    (hdisj : Disjoint I₁ I₂) {h₁ h₂ : ℕ}
    (hinj : Set.InjOn H_Q
      ((weightLeftSet u I₁ h₁ ∪ weightRightSet u c I₂ h₂ : Finset G) : Set G))
    (hne : (hashedWeightLeftSet H_Q u I₁ h₁ ∩ hashedWeightRightSet H_Q u c I₂ h₂).Nonempty) :
    ∃ I ∈ groupMsppSol u c, I ⊆ I₁ ∪ I₂ ∧ I.card = h₁ + h₂ := by
  obtain ⟨z, hz⟩ := hne
  rw [Finset.mem_inter, hashedWeightLeftSet, hashedWeightRightSet,
    Finset.mem_image, Finset.mem_image] at hz
  rcases hz with ⟨⟨y₁, hy₁, hzy₁⟩, ⟨y₂, hy₂, hzy₂⟩⟩
  have hy_eq : y₁ = y₂ := hinj (Finset.mem_coe.mpr (Finset.mem_union_left _ hy₁))
    (Finset.mem_coe.mpr (Finset.mem_union_right _ hy₂)) (hzy₁.trans hzy₂.symm)
  subst hy_eq
  exact baMspp_solution_card hdisj ⟨y₁, Finset.mem_inter.mpr ⟨hy₁, hy₂⟩⟩

/-- Bit-storage bound $\mathbb{M}$ (Eq. (3.1), lines 244–246): storing at most
`#U_{h₁}^*(I₁)` records of `4 * Q + b` bits alongside `n + 1` elements of `B` bits uses at most
`(4 * Q + b) * C(b, h₁) + (n + 1) * B` bits whenever `#I₁ = b`. -/
def baMsppStorageBits (Q b h₁ n B : ℕ) : ℕ :=
  (4 * Q + b) * b.choose h₁ + (n + 1) * B

theorem baMsppStorageBits_le [DecidableEq G] {α : Type*} [DecidableEq α] {n : ℕ} (H_Q : G → α)
    (u : Fin (n + 1) → G) {I₁ : Finset (Fin (n + 1))} {b h₁ Q B : ℕ} (hb : I₁.card = b) :
    (4 * Q + b) * (hashedWeightLeftSet H_Q u I₁ h₁).card + (n + 1) * B ≤
      baMsppStorageBits Q b h₁ n B := by
  rw [baMsppStorageBits]
  have hcard : (hashedWeightLeftSet H_Q u I₁ h₁).card ≤ b.choose h₁ :=
    Finset.card_image_le.trans (hb ▸ card_weightLeftSet_le u I₁ h₁)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) _

end GroupMspp

/-! ### 4. Concrete Numerical MSPP Witness from Example 3.4 -/

/-- Concrete $\mathrm{MSPP}_\Lambda$ witness from Example 3.4 (Section 3, lines 161–173): for
$\Lambda = 10000019$ and $c = 190238$, the 11-element subset
`A = {9851537, 303860, 4680021, 9647209, 2006838, 9984877, 2512434, 2126904, 1942182,
8985302, 2193757}` consists of pairwise distinct units modulo $\Lambda$ whose product is
congruent to $c$ modulo $\Lambda$. -/
theorem example3_4_mspp_witness :
    let Λ : ℕ := 10000019
    let c : ℕ := 190238
    let A : List ℕ :=
      [9851537, 303860, 4680021, 9647209, 2006838, 9984877, 2512434, 2126904, 1942182,
        8985302, 2193757]
    A.length = 11 ∧ A.Nodup ∧ (∀ x ∈ A, Nat.Coprime x Λ) ∧
      IsMsppModEq Λ (fun i : Fin A.length ↦ A[i]) c Finset.univ := by
  dsimp only
  rw [isMsppModEq_def]
  decide

end Papers.arxiv_2002_07095
