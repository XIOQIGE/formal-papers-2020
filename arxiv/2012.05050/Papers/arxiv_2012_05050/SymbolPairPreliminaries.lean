module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Ma, Jinquan Luo, "MDS Symbol-Pair
   Codes from Repeated-Root Cyclic Codes", arXiv:2012.05050 (v1),
   https://arxiv.org/abs/2012.05050. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.BSymbolSingleton
public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.CyclicSymbolPair
public import PaperLib.InformationTheory.Coding.RadixWeight
public import PaperLib.InformationTheory.Coding.RepeatedRootCyclic
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.StridePolynomial
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Symbol-Pair Coding Preliminaries and Repeated-Root Constacyclic Code Lemmas

This module formalizes Section 2 of Ma and Luo (`arXiv:2012.05050v1`), delegating the core
$b$-symbol metric, Singleton bound, MDS/AMDS characterizations, radix-$p$ weight factors, reduced
generator polynomials, and repeated-root cyclic distance theorems to shared `PaperLib` modules
and proving the specialized symbol-pair identities under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2012.05050».symbolPairRead`, `Papers.«arxiv-2012.05050».symbolPairWeight`,
  `Papers.«arxiv-2012.05050».symbolPairDist`, `Papers.«arxiv-2012.05050».symbolPairMinDist`,
  `Papers.«arxiv-2012.05050».hammingMinDist_bounds_symbolPairMinDist`.
* `Papers.«arxiv-2012.05050».singleton_bound`,
  `Papers.«arxiv-2012.05050».finrank_add_symbolPairMinDist_le_add_two`,
  `Papers.«arxiv-2012.05050».IsMDSSymbolPairCode`,
  `Papers.«arxiv-2012.05050».IsAMDSSymbolPairCode`.
* `Papers.«arxiv-2012.05050».IsSimpleRootConstacyclicCode`,
  `Papers.«arxiv-2012.05050».IsRepeatedRootConstacyclicCode`,
  `Papers.«arxiv-2012.05050».radixWeightFactor`, `Papers.«arxiv-2012.05050».stridePoly`,
  `Papers.«arxiv-2012.05050».reducedGenPoly`, `Papers.«arxiv-2012.05050».reducedCyclicCode`,
  `Papers.«arxiv-2012.05050».reducedCodeDist`.
* `Papers.«arxiv-2012.05050».repeatedRootCyclicCode_hammingMinDist`,
  `Papers.«arxiv-2012.05050».repeatedRootCyclicCode_minWeight_factorization`,
  `Papers.«arxiv-2012.05050».constacyclic_symbolPairMinDist_ge_add_two_iff_not_isMDS`,
  `Papers.«arxiv-2012.05050».constacyclic_symbolPairMinDist_ge_add_two_iff_finrank_lt`,
  `Papers.«arxiv-2012.05050».repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three`.

## Source correspondence

* Section 2.1 (`main.tex`, lines 142–191): `symbolPairRead`,
  `symbolPairWeight`, `symbolPairDist`, `symbolPairMinDist`, Eq. (1),
  Lemma 1, `IsMDSSymbolPairCode`, `IsAMDSSymbolPairCode`.
* Section 2.2 (`main.tex`, lines 193–295): simple-root and
  repeated-root constacyclic codes, Eq. (3), Lemma 2 and Eq. (2), Lemma 3, Lemma 4,
  and Lemma 5.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2012_05050

/-! ### Section 2.1: Symbol-pair read vector, weight, distance, and minimum distance -/

section SymbolPairReadWeightDist

/-- The symbol-pair read vector `\pi(x)` assigning `(x_i, x_{i+1 mod n})` to `i : Fin n`. -/
def symbolPairRead (n : ℕ) {α : Type*} (x : Fin n → α) : Fin n → α × α :=
  fun i ↦ (x i, x (TauCeti.cyclicShiftPerm n i))

/-- Definitional expansion of `symbolPairRead`. -/
theorem symbolPairRead_def (n : ℕ) {α : Type*} (x : Fin n → α) :
    symbolPairRead n x = fun i ↦ (x i, x (TauCeti.cyclicShiftPerm n i)) := by rfl

/-- Coordinate evaluation of `symbolPairRead`. -/
@[simp, grind =] theorem symbolPairRead_apply (n : ℕ) {α : Type*} (x : Fin n → α) (i : Fin n) :
    symbolPairRead n x i = (x i, x (TauCeti.cyclicShiftPerm n i)) := by rfl

/-- Every word `x : Fin n → α` has a unique symbol-pair representation `symbolPairRead n x`. -/
theorem symbolPairRead_injective (n : ℕ) (α : Type*) :
    Function.Injective (symbolPairRead n (α := α)) := fun _ _ hxy ↦
  funext fun i ↦ congrArg Prod.fst (congrFun hxy i)

/-- Two words have the same symbol-pair read at `i` iff their `2`-symbol reads agree at `i`. -/
theorem symbolPairRead_eq_iff_bSymbolRead_eq {n : ℕ} {α : Type*} (x y : Fin n → α) (i : Fin n) :
    symbolPairRead n x i = symbolPairRead n y i ↔
      TauCeti.bSymbolRead 2 n x i = TauCeti.bSymbolRead 2 n y i := by
  rw [symbolPairRead_apply, symbolPairRead_apply, Prod.mk.injEq]
  refine ⟨fun ⟨h0, h1⟩ ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
  · fin_cases j <;> simp [TauCeti.bSymbolRead_apply, h0, h1]
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [TauCeti.bSymbolRead_apply, Fin.val_zero, pow_zero, Equiv.Perm.one_apply,
      Fin.val_one, pow_one] at h0 h1
    exact ⟨h0, h1⟩

/-- `symbolPairRead n x i = (0, 0)` iff `TauCeti.bSymbolRead 2 n x i = 0`. -/
theorem symbolPairRead_eq_zero_iff_bSymbolRead_eq_zero {n : ℕ} {α : Type*} [Zero α]
    (x : Fin n → α) (i : Fin n) :
    symbolPairRead n x i = (0, 0) ↔ TauCeti.bSymbolRead 2 n x i = 0 :=
  symbolPairRead_eq_iff_bSymbolRead_eq x 0 i

/-- The symbol-pair weight `w_p(x)` of `x : Fin n → α`, defined as `TauCeti.bSymbolWeight 2 x`. -/
public abbrev symbolPairWeight {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) :
    ℕ := TauCeti.bSymbolWeight 2 x

/-- Definitional expansion of `symbolPairWeight`. -/
theorem symbolPairWeight_def {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) :
    symbolPairWeight x = TauCeti.bSymbolWeight 2 x := by rfl

/-- The symbol-pair weight of `x` equals the Hamming weight of `symbolPairRead n x`. -/
theorem symbolPairWeight_eq_hammingNorm_symbolPairRead {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) : symbolPairWeight x = hammingNorm (symbolPairRead n x) := by
  rw [symbolPairWeight_def, TauCeti.bSymbolWeight_def, hammingNorm, hammingNorm]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr (symbolPairRead_eq_zero_iff_bSymbolRead_eq_zero x i).symm

/-- Explicit cardinality formula `w_p(x) = |{i : Fin n | (x_i, x_{i+1}) ≠ (0, 0)}|`. -/
theorem symbolPairWeight_eq_card_filter {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) :
    symbolPairWeight x =
      (Finset.univ.filter fun i : Fin n ↦
        (x i, x (TauCeti.cyclicShiftPerm n i)) ≠ (0, 0)).card := by
  rw [symbolPairWeight_eq_hammingNorm_symbolPairRead, hammingNorm]; rfl

/-- The zero word has symbol-pair weight `0`. -/
theorem symbolPairWeight_zero (n : ℕ) {α : Type*} [Zero α] [DecidableEq α] :
    symbolPairWeight (0 : Fin n → α) = 0 := TauCeti.bSymbolWeight_zero 2 n

/-- A word has symbol-pair weight `0` iff it is the zero word. -/
theorem symbolPairWeight_eq_zero_iff {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin n → α} : symbolPairWeight x = 0 ↔ x = 0 :=
  TauCeti.bSymbolWeight_eq_zero_iff (by decide)

/-- A word has positive symbol-pair weight iff it is nonzero. -/
theorem symbolPairWeight_pos_iff {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin n → α} : 0 < symbolPairWeight x ↔ x ≠ 0 :=
  TauCeti.bSymbolWeight_pos_iff (by decide)

/-- The symbol-pair weight of a length-`n` word is at most `n`. -/
theorem symbolPairWeight_le {n : ℕ} {α : Type*} [Zero α] [DecidableEq α] (x : Fin n → α) :
    symbolPairWeight x ≤ n := TauCeti.bSymbolWeight_le 2 x

/-- The symbol-pair distance `d_p(x, y)` between `x, y : Fin n → α`. -/
public abbrev symbolPairDist {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) : ℕ :=
  TauCeti.bSymbolDist 2 x y

/-- Definitional expansion of `symbolPairDist`. -/
theorem symbolPairDist_def {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    symbolPairDist x y = TauCeti.bSymbolDist 2 x y := by rfl

/-- `symbolPairDist x y` equals `hammingDist (symbolPairRead n x) (symbolPairRead n y)`. -/
theorem symbolPairDist_eq_hammingDist_symbolPairRead {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) :
    symbolPairDist x y = hammingDist (symbolPairRead n x) (symbolPairRead n y) := by
  rw [symbolPairDist_def, TauCeti.bSymbolDist_def, hammingDist, hammingDist]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr (symbolPairRead_eq_iff_bSymbolRead_eq x y i).symm

/-- Explicit cardinality formula `d_p(x, y) = |{i : Fin n | (x_i, x_{i+1}) ≠ (y_i, y_{i+1})}|`. -/
theorem symbolPairDist_eq_card_filter {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    symbolPairDist x y =
      (Finset.univ.filter fun i : Fin n ↦
        (x i, x (TauCeti.cyclicShiftPerm n i)) ≠
          (y i, y (TauCeti.cyclicShiftPerm n i))).card := by
  rw [symbolPairDist_eq_hammingDist_symbolPairRead, hammingDist]; rfl

/-- Over an additive group, `symbolPairDist x y = symbolPairWeight (x - y)`. -/
theorem symbolPairDist_eq_symbolPairWeight_sub {n : ℕ} {α : Type*} [AddGroup α] [DecidableEq α]
    (x y : Fin n → α) : symbolPairDist x y = symbolPairWeight (x - y) :=
  TauCeti.bSymbolDist_eq_bSymbolWeight_sub 2 x y

/-- Every word has symbol-pair distance `0` to itself. -/
theorem symbolPairDist_self {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    symbolPairDist x x = 0 := TauCeti.bSymbolDist_self 2 x

/-- Symmetry of symbol-pair distance. -/
theorem symbolPairDist_comm {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    symbolPairDist x y = symbolPairDist y x := TauCeti.bSymbolDist_comm 2 x y

/-- Two words have symbol-pair distance `0` iff they are equal. -/
theorem symbolPairDist_eq_zero_iff {n : ℕ} {α : Type*} [DecidableEq α] {x y : Fin n → α} :
    symbolPairDist x y = 0 ↔ x = y := TauCeti.bSymbolDist_eq_zero_iff (by decide)

/-- Two words have positive symbol-pair distance iff they are distinct. -/
theorem symbolPairDist_pos_iff {n : ℕ} {α : Type*} [DecidableEq α] {x y : Fin n → α} :
    0 < symbolPairDist x y ↔ x ≠ y := TauCeti.bSymbolDist_pos_iff (by decide)

/-- Distance from `0` equals symbol-pair weight. -/
theorem symbolPairDist_zero_left {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) : symbolPairDist 0 x = symbolPairWeight x :=
  TauCeti.bSymbolDist_zero_left 2 x

/-- Distance to `0` equals symbol-pair weight. -/
theorem symbolPairDist_zero_right {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) : symbolPairDist x 0 = symbolPairWeight x :=
  TauCeti.bSymbolDist_zero_right 2 x

/-- The minimum symbol-pair distance `d_p(C)` of `C : Set (Fin n → α)`. -/
public noncomputable abbrev symbolPairMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → α)) : ℕ := TauCeti.bSymbolMinDist 2 C

/-- Definitional expansion of `symbolPairMinDist`. -/
theorem symbolPairMinDist_def {n : ℕ} {α : Type*} [DecidableEq α] (C : Set (Fin n → α)) :
    symbolPairMinDist C = TauCeti.bSymbolMinDist 2 C := by rfl

/-- `symbolPairMinDist C` bounds the symbol-pair distance between distinct codewords in `C`. -/
theorem symbolPairMinDist_le {n : ℕ} {α : Type*} [DecidableEq α] {C : Set (Fin n → α)}
    {x y : Fin n → α} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    symbolPairMinDist C ≤ symbolPairDist x y := TauCeti.bSymbolMinDist_le hx hy hxy

/-- Lower-bound characterization for `symbolPairMinDist C` on a nontrivial code `C`. -/
theorem le_symbolPairMinDist_iff {n : ℕ} {α : Type*} [DecidableEq α] {C : Set (Fin n → α)}
    (hC : C.Nontrivial) {d : ℕ} :
    d ≤ symbolPairMinDist C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ symbolPairDist x y :=
  TauCeti.le_bSymbolMinDist_iff hC

/-- Every code with at least two distinct codewords attains its minimum symbol-pair distance. -/
theorem exists_symbolPairDist_eq_symbolPairMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin n → α)} (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ symbolPairDist x y = symbolPairMinDist C :=
  TauCeti.exists_bSymbolDist_eq_bSymbolMinDist hC

/-- `0 < symbolPairMinDist C` iff `C` contains at least two distinct words. -/
theorem symbolPairMinDist_pos_iff {n : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin n → α)} : 0 < symbolPairMinDist C ↔ C.Nontrivial :=
  TauCeti.bSymbolMinDist_pos_iff (by decide)

/-- The minimum symbol-pair distance of a length-`n` code never exceeds `n`. -/
theorem symbolPairMinDist_le_card {n : ℕ} {α : Type*} [DecidableEq α] (C : Set (Fin n → α)) :
    symbolPairMinDist C ≤ n := TauCeti.bSymbolMinDist_le_card 2 C

/-- For a linear code `C`, `symbolPairMinDist C` is the infimum of nonzero codeword symbol-pair
weights. -/
theorem symbolPairMinDist_eq_sInf_symbolPairWeight {n : ℕ} {R α : Type*} [Ring R]
    [AddCommGroup α] [Module R α] [DecidableEq α] (C : Submodule R (Fin n → α)) :
    symbolPairMinDist (C : Set (Fin n → α)) =
      sInf {d | ∃ x ∈ C, x ≠ 0 ∧ symbolPairWeight x = d} := by
  simpa only [symbolPairMinDist_def, symbolPairWeight_def, Submodule.coe_toAddSubgroup,
    Submodule.mem_toAddSubgroup] using
    InformationTheory.bSymbolMinDist_eq_sInf_bSymbolWeight (b := 2) C.toAddSubgroup

/-- For a linear code `C`, `symbolPairMinDist C ≤ symbolPairWeight x` for any nonzero `x ∈ C`. -/
theorem symbolPairMinDist_le_symbolPairWeight {n : ℕ} {R α : Type*} [Ring R]
    [AddCommGroup α] [Module R α] [DecidableEq α] {C : Submodule R (Fin n → α)}
    {x : Fin n → α} (hx : x ∈ C) (hx0 : x ≠ 0) :
    symbolPairMinDist (C : Set (Fin n → α)) ≤ symbolPairWeight x :=
  InformationTheory.bSymbolMinDist_le_bSymbolWeight C.zero_mem hx hx0

/-- Every nonzero linear code `C ≠ ⊥` attains `symbolPairMinDist C` at a nonzero codeword. -/
theorem exists_symbolPairWeight_eq_symbolPairMinDist {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ symbolPairWeight x = symbolPairMinDist (C : Set (Fin n → F)) :=
  InformationTheory.exists_bSymbolWeight_eq_bSymbolMinDist hC

/-- For a nonzero linear code `C ≠ ⊥`, `d ≤ symbolPairMinDist C` iff every nonzero codeword in `C`
has symbol-pair weight at least `d`. -/
theorem le_symbolPairMinDist_iff_symbolPairWeight {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ symbolPairMinDist (C : Set (Fin n → F)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ symbolPairWeight x :=
  InformationTheory.le_bSymbolMinDist_iff_bSymbolWeight hC

end SymbolPairReadWeightDist

/-! ### Section 2.1: Hamming vs. symbol-pair weight and distance bounds (Equation (1)) -/

section HammingSymbolPairBounds

/-- The symbol-pair weight of any word is at most twice its Hamming weight. -/
theorem symbolPairWeight_le_two_mul_hammingNorm {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (x : Fin n → α) : symbolPairWeight x ≤ 2 * hammingNorm x :=
  TauCeti.bSymbolWeight_le_mul_hammingNorm 2 x

/-- For any word `x : Fin n → α` with `0 < hammingNorm x < n`,
`hammingNorm x + 1 ≤ symbolPairWeight x`. -/
theorem hammingNorm_add_one_le_symbolPairWeight {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin n → α} (hpos : 0 < hammingNorm x) (hlt : hammingNorm x < n) :
    hammingNorm x + 1 ≤ symbolPairWeight x :=
  TauCeti.hammingNorm_add_sub_one_le_bSymbolWeight (b := 2) (n := n) (y := x)
    (by omega) (by omega) hpos (by omega)

/-- If `hammingNorm x = n`, then `symbolPairWeight x = n`. -/
theorem symbolPairWeight_eq_self_of_hammingNorm_eq {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    {x : Fin n → α} (h : hammingNorm x = n) : symbolPairWeight x = n := by
  have hall : ∀ i : Fin n, x i ≠ 0 := by
    have hcard : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card =
        (Finset.univ : Finset (Fin n)).card := by simpa [hammingNorm] using h
    have hfilt := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard.ge
    intro i; exact (Finset.mem_filter.mp (hfilt.ge (Finset.mem_univ i))).2
  rw [symbolPairWeight_eq_card_filter]
  have hpair_univ :
      (Finset.univ.filter fun i : Fin n ↦
        (x i, x (TauCeti.cyclicShiftPerm n i)) ≠ (0, 0)) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq, iff_true]
    intro h0; exact hall i h0.1
  rw [hpair_univ, Finset.card_univ, Fintype.card_fin]

private def diffIndicator {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    Fin n → Fin 2 := fun i ↦ if x i = y i then 0 else 1

private lemma hammingNorm_diffIndicator {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    hammingNorm (diffIndicator x y) = hammingDist x y := by
  rw [hammingNorm, hammingDist]; congr 1; ext i; simp [diffIndicator]

private lemma symbolPairWeight_diffIndicator {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) : symbolPairWeight (diffIndicator x y) = symbolPairDist x y := by
  rw [symbolPairWeight_eq_card_filter, symbolPairDist_eq_card_filter]
  congr 1; ext i; simp [diffIndicator, Prod.mk.injEq]

/-- For any two words `x, y : Fin n → α`, `symbolPairDist x y ≤ 2 * hammingDist x y`. -/
theorem symbolPairDist_le_two_mul_hammingDist {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) : symbolPairDist x y ≤ 2 * hammingDist x y := by
  rw [← symbolPairWeight_diffIndicator, ← hammingNorm_diffIndicator]
  exact symbolPairWeight_le_two_mul_hammingNorm (diffIndicator x y)

/-- For any two words `x, y : Fin n → α` with `0 < hammingDist x y < n`,
`hammingDist x y + 1 ≤ symbolPairDist x y`. -/
theorem hammingDist_add_one_le_symbolPairDist {n : ℕ} {α : Type*} [DecidableEq α]
    {x y : Fin n → α} (hpos : 0 < hammingDist x y) (hlt : hammingDist x y < n) :
    hammingDist x y + 1 ≤ symbolPairDist x y := by
  rw [← symbolPairWeight_diffIndicator, ← hammingNorm_diffIndicator]
  exact hammingNorm_add_one_le_symbolPairWeight
    (by rwa [hammingNorm_diffIndicator]) (by rwa [hammingNorm_diffIndicator])

/-- If `hammingDist x y = n`, then `symbolPairDist x y = n`. -/
theorem symbolPairDist_eq_self_of_hammingDist_eq {n : ℕ} {α : Type*} [DecidableEq α]
    {x y : Fin n → α} (h : hammingDist x y = n) : symbolPairDist x y = n := by
  rw [← symbolPairWeight_diffIndicator]
  exact symbolPairWeight_eq_self_of_hammingNorm_eq (by rwa [hammingNorm_diffIndicator])

/-- Lower bound in Eq. (1): for any code `C : Set (Fin n → α)` with
`0 < C.hammingMinDist < n`, `C.hammingMinDist + 1 ≤ symbolPairMinDist C`. -/
theorem hammingMinDist_add_one_le_symbolPairMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin n → α)} (hpos : 0 < C.hammingMinDist) (hlt : C.hammingMinDist < n) :
    C.hammingMinDist + 1 ≤ symbolPairMinDist C := by
  rw [le_symbolPairMinDist_iff (Set.hammingMinDist_pos_iff.mp hpos)]
  intro x hx y hy hxy
  have hle : C.hammingMinDist ≤ hammingDist x y := Set.hammingMinDist_le hx hy hxy
  have hdist_le : hammingDist x y ≤ n := by
    simpa only [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
  by_cases hlt_xy : hammingDist x y < n
  · exact (Nat.add_le_add_right hle 1).trans
      (hammingDist_add_one_le_symbolPairDist (hpos.trans_le hle) hlt_xy)
  · rw [symbolPairDist_eq_self_of_hammingDist_eq (by omega)]; omega

/-- Upper bound in Eq. (1): `symbolPairMinDist C ≤ 2 * C.hammingMinDist`. -/
theorem symbolPairMinDist_le_two_mul_hammingMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → α)) : symbolPairMinDist C ≤ 2 * C.hammingMinDist := by
  rcases C.subsingleton_or_nontrivial with hs | hC
  · rw [symbolPairMinDist_def, TauCeti.bSymbolMinDist_eq_zero_of_subsingleton hs]
    exact Nat.zero_le _
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
    exact (symbolPairMinDist_le hx hy hxy).trans
      (hdist ▸ symbolPairDist_le_two_mul_hammingDist x y)

/-- Eq. (1): for `0 < C.hammingMinDist < n`,
`C.hammingMinDist + 1 ≤ symbolPairMinDist C ∧ symbolPairMinDist C ≤ 2 * C.hammingMinDist`. -/
theorem hammingMinDist_bounds_symbolPairMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin n → α)} (hpos : 0 < C.hammingMinDist) (hlt : C.hammingMinDist < n) :
    C.hammingMinDist + 1 ≤ symbolPairMinDist C ∧ symbolPairMinDist C ≤ 2 * C.hammingMinDist :=
  ⟨hammingMinDist_add_one_le_symbolPairMinDist hpos hlt,
    symbolPairMinDist_le_two_mul_hammingMinDist C⟩

end HammingSymbolPairBounds

/-! ### Section 2.1: Singleton bound (Lemma 1) and MDS / AMDS symbol-pair codes -/

section SymbolPairSingletonAndMDS

/-- Nonlinear symbol-pair Singleton bound for any threshold `2 ≤ d_p ≤ n` with
`d_p ≤ symbolPairMinDist C`. -/
theorem singleton_bound_of_le_symbolPairMinDist {n d_p : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} (hd2 : 2 ≤ d_p) (hdn : d_p ≤ n) (hd : d_p ≤ symbolPairMinDist C) :
    Nat.card C ≤ Fintype.card α ^ (n - d_p + 2) := by
  have hC : C.Nontrivial := symbolPairMinDist_pos_iff.mp (by omega)
  have hcard := InformationTheory.natCard_le_pow_card_sub_bSymbolMinDist_add_of_nontrivial
    (b := 2) (by decide) hC
  have hq : 0 < Fintype.card α := by
    obtain ⟨x, _, _, _, _⟩ := hC
    exact Fintype.card_pos_iff.mpr ⟨x ⟨0, by omega⟩⟩
  exact hcard.trans (Nat.pow_le_pow_right hq (by rw [symbolPairMinDist_def] at hd; omega))

/-- **Lemma 1** (symbol-pair Singleton bound): for `2 ≤ Fintype.card α` and
`2 ≤ d_p ≤ n`, if `symbolPairMinDist C = d_p`, then
`Nat.card C ≤ Fintype.card α ^ (n - d_p + 2)`. -/
theorem singleton_bound {n d_p : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} (hq : 2 ≤ Fintype.card α) (hd2 : 2 ≤ d_p) (hdn : d_p ≤ n)
    (hd : symbolPairMinDist C = d_p) :
    Nat.card C ≤ Fintype.card α ^ (n - d_p + 2) := by
  have hqpos : 0 < Fintype.card α := by omega
  have hbd := singleton_bound_of_le_symbolPairMinDist hd2 hdn hd.ge
  exact hbd.trans (Nat.pow_le_pow_right hqpos le_rfl)

/-- **Linear symbol-pair Singleton bound**: over any field `F`, every linear code
`C : TauCeti.LinearCode F (Fin n)` satisfies `Module.finrank F C + symbolPairMinDist C ≤ n + 2`. -/
theorem finrank_add_symbolPairMinDist_le_add_two {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    Module.finrank F C + symbolPairMinDist (C : Set (Fin n → F)) ≤ n + 2 :=
  InformationTheory.finrank_add_bSymbolMinDist_le_add (b := 2) (by decide) C

/-- A code `C : Set (Fin n → α)` is an **MDS symbol-pair code** if `2 ≤ symbolPairMinDist C ≤ n`
and `Nat.card C = Fintype.card α ^ (n - symbolPairMinDist C + 2)`. -/
def IsMDSSymbolPairCode {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) : Prop :=
  2 ≤ symbolPairMinDist C ∧ symbolPairMinDist C ≤ n ∧
    Nat.card C = Fintype.card α ^ (n - symbolPairMinDist C + 2)

/-- Definitional expansion of `IsMDSSymbolPairCode`. -/
theorem isMDSSymbolPairCode_def {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) :
    IsMDSSymbolPairCode C =
      (2 ≤ symbolPairMinDist C ∧ symbolPairMinDist C ≤ n ∧
        Nat.card C = Fintype.card α ^ (n - symbolPairMinDist C + 2)) := by rfl

/-- Unfolding `IsMDSSymbolPairCode`. -/
@[simp, grind =] theorem isMDSSymbolPairCode_iff {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} :
    IsMDSSymbolPairCode C ↔
      2 ≤ symbolPairMinDist C ∧ symbolPairMinDist C ≤ n ∧
        Nat.card C = Fintype.card α ^ (n - symbolPairMinDist C + 2) := Iff.rfl

/-- Over a finite field `F` with `2 ≤ n` and `C ≠ ⊥`, `IsMDSSymbolPairCode (C : Set _)` agrees with
`InformationTheory.IsBSymbolMDS 2 C`. -/
theorem isMDSSymbolPairCode_iff_isBSymbolMDS {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {C : TauCeti.LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    IsMDSSymbolPairCode (C : Set (Fin n → F)) ↔ InformationTheory.IsBSymbolMDS 2 C := by
  have hd2 := InformationTheory.two_le_bSymbolMinDist_of_ne_bot hn hC
  have hdn : symbolPairMinDist (C : Set (Fin n → F)) ≤ n := symbolPairMinDist_le_card _
  rw [isMDSSymbolPairCode_iff, InformationTheory.isBSymbolMDS_two_iff_natCard hn hC]
  exact ⟨fun ⟨_, _, hcard⟩ ↦ hcard, fun hcard ↦ ⟨hd2, hdn, hcard⟩⟩

/-- For a linear code `C : TauCeti.LinearCode F (Fin n)` over a finite field `F`, `C` is an MDS
symbol-pair code iff `2 ≤ d_p(C) ≤ n` and `d_p(C) = n - dim_F(C) + 2`. -/
theorem isMDSSymbolPairCode_linear_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsMDSSymbolPairCode (C : Set (Fin n → F)) ↔
      2 ≤ symbolPairMinDist (C : Set (Fin n → F)) ∧
        symbolPairMinDist (C : Set (Fin n → F)) ≤ n ∧
          symbolPairMinDist (C : Set (Fin n → F)) = n - Module.finrank F C + 2 := by
  by_cases hn : 2 ≤ n
  · by_cases hC : C = ⊥
    · subst hC
      have h0 : symbolPairMinDist ((⊥ : TauCeti.LinearCode F (Fin n)) : Set (Fin n → F)) = 0 := by
        rw [Submodule.bot_coe, symbolPairMinDist_def,
          TauCeti.bSymbolMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton]
      rw [isMDSSymbolPairCode_iff, h0]
      constructor <;> rintro ⟨h2, _⟩ <;> omega
    · rw [isMDSSymbolPairCode_iff_isBSymbolMDS hn hC,
        InformationTheory.isBSymbolMDS_iff_of_ne_bot hC]
      have hd2 : 2 ≤ symbolPairMinDist (C : Set (Fin n → F)) :=
        InformationTheory.two_le_bSymbolMinDist_of_ne_bot hn hC
      have hdn : symbolPairMinDist (C : Set (Fin n → F)) ≤ n := symbolPairMinDist_le_card _
      have hle_n : Module.finrank F C ≤ n := by
        simpa only [Module.finrank_fin_fun] using Submodule.finrank_le C
      rw [symbolPairMinDist_def] at hd2 hdn ⊢
      constructor
      · intro hsum; exact ⟨hd2, hdn, by omega⟩
      · rintro ⟨_, _, hdp⟩; omega
  · have hdn : symbolPairMinDist (C : Set (Fin n → F)) ≤ n := symbolPairMinDist_le_card _
    constructor <;> rintro ⟨hd2, _⟩ <;> omega

/-- A nonzero linear code `C : TauCeti.LinearCode F (Fin n)` is an **AMDS symbol-pair code** if
`symbolPairMinDist C = n - Module.finrank F C + 1`. -/
def IsAMDSSymbolPairCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : Prop :=
  C ≠ ⊥ ∧ symbolPairMinDist (C : Set (Fin n → F)) = n - Module.finrank F C + 1

/-- Definitional expansion of `IsAMDSSymbolPairCode`. -/
theorem isAMDSSymbolPairCode_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsAMDSSymbolPairCode C =
      (C ≠ ⊥ ∧ symbolPairMinDist (C : Set (Fin n → F)) = n - Module.finrank F C + 1) := by rfl

/-- Unfolding `IsAMDSSymbolPairCode`. -/
@[simp, grind =] theorem isAMDSSymbolPairCode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} :
    IsAMDSSymbolPairCode C ↔
      C ≠ ⊥ ∧ symbolPairMinDist (C : Set (Fin n → F)) = n - Module.finrank F C + 1 := Iff.rfl

/-- `IsAMDSSymbolPairCode C` coincides with `InformationTheory.IsBSymbolAMDS 2 C`. -/
theorem isAMDSSymbolPairCode_iff_isBSymbolAMDS {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    IsAMDSSymbolPairCode C ↔ InformationTheory.IsBSymbolAMDS 2 C := by
  rw [isAMDSSymbolPairCode_iff, InformationTheory.isBSymbolAMDS_def]
  have hle_n : Module.finrank F C ≤ n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_le C
  constructor
  · rintro ⟨hC, hdp⟩; exact ⟨hC, by rw [symbolPairMinDist_def] at hdp; omega⟩
  · rintro ⟨hC, hsum⟩; exact ⟨hC, by rw [symbolPairMinDist_def]; omega⟩

end SymbolPairSingletonAndMDS

/-! ### Section 2.2: Repeated-root cyclic codes and minimum-distance bounds (Lemmas 2–5) -/

section RepeatedRootAndConstacyclicBounds

/-- An `η`-constacyclic code of length `n` in prime characteristic `p` is **simple-root** if
`gcd(n, p) = 1`. -/
public abbrev IsSimpleRootConstacyclicCode (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  InformationTheory.IsSimpleRootConstacyclicCode p η C

/-- Definitional expansion of `IsSimpleRootConstacyclicCode`. -/
theorem isSimpleRootConstacyclicCode_def (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) :
    IsSimpleRootConstacyclicCode p η C =
      (CharP R p ∧ p.Prime ∧ TauCeti.IsConstacyclicCode η C ∧ Nat.Coprime n p) :=
  InformationTheory.isSimpleRootConstacyclicCode_def p η C

/-- Characterization of `IsSimpleRootConstacyclicCode` under `[CharP R p]` and `[Fact p.Prime]`. -/
theorem isSimpleRootConstacyclicCode_iff {p : ℕ} {R : Type*} [Semiring R]
    [CharP R p] [Fact p.Prime] {n : ℕ} {η : Rˣ} {C : TauCeti.LinearCode R (Fin n)} :
    IsSimpleRootConstacyclicCode p η C ↔ TauCeti.IsConstacyclicCode η C ∧ Nat.Coprime n p :=
  InformationTheory.isSimpleRootConstacyclicCode_iff

/-- An `η`-constacyclic code of length `n` in prime characteristic `p` is **repeated-root** if
`p ∣ n`. -/
public abbrev IsRepeatedRootConstacyclicCode (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  InformationTheory.IsRepeatedRootConstacyclicCode p η C

/-- Definitional expansion of `IsRepeatedRootConstacyclicCode`. -/
theorem isRepeatedRootConstacyclicCode_def (p : ℕ) {R : Type*} [Semiring R] {n : ℕ} (η : Rˣ)
    (C : TauCeti.LinearCode R (Fin n)) :
    IsRepeatedRootConstacyclicCode p η C =
      (CharP R p ∧ p.Prime ∧ TauCeti.IsConstacyclicCode η C ∧ p ∣ n) :=
  InformationTheory.isRepeatedRootConstacyclicCode_def p η C

/-- Characterization of `IsRepeatedRootConstacyclicCode` under `[CharP R p]` and `[Fact p.Prime]`.
-/
theorem isRepeatedRootConstacyclicCode_iff {p : ℕ} {R : Type*} [Semiring R]
    [CharP R p] [Fact p.Prime] {n : ℕ} {η : Rˣ} {C : TauCeti.LinearCode R (Fin n)} :
    IsRepeatedRootConstacyclicCode p η C ↔ TauCeti.IsConstacyclicCode η C ∧ p ∣ n :=
  InformationTheory.isRepeatedRootConstacyclicCode_iff

/-- No constacyclic code in prime characteristic `p` is simultaneously simple-root and
repeated-root. -/
theorem not_isSimpleRoot_and_isRepeatedRootConstacyclicCode {p : ℕ} {R : Type*} [Semiring R]
    {n : ℕ} {η : Rˣ} {C : TauCeti.LinearCode R (Fin n)} :
    ¬ (IsSimpleRootConstacyclicCode p η C ∧ IsRepeatedRootConstacyclicCode p η C) :=
  InformationTheory.not_isSimpleRoot_and_isRepeatedRootConstacyclicCode

/-- The radix-`p` weight factor `P_t = \prod_i (t_i + 1)` (Eq. (3)). -/
public abbrev radixWeightFactor (p t : ℕ) : ℕ := InformationTheory.radixWeightFactor p t

/-- Definitional expansion of `radixWeightFactor`. -/
theorem radixWeightFactor_def (p t : ℕ) :
    radixWeightFactor p t = ((Nat.digits p t).map (· + 1)).prod :=
  InformationTheory.radixWeightFactor_def p t

/-- The `j`-th stride-`l` component of `f`, with `k`-th coefficient `f.coeff (k * l + j)`. -/
public noncomputable abbrev stridePoly {R : Type*} [Semiring R] (l j : ℕ) (f : R[X]) : R[X] :=
  InformationTheory.stridePoly l j f

/-- Definitional expansion of `stridePoly`. -/
theorem stridePoly_def {R : Type*} [Semiring R] (l j : ℕ) (f : R[X]) :
    stridePoly l j f =
      ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.monomial k (f.coeff (k * l + j)) :=
  InformationTheory.stridePoly_def l j f

/-- The `t`-th reduced generator polynomial `\overline{g}_t`. -/
public noncomputable abbrev reducedGenPoly {F : Type*} [Field F] [DecidableEq F] (l : ℕ)
    (g : F[X]) (t : ℕ) : F[X] := InformationTheory.reducedGenPoly l g t

/-- Definitional expansion of `reducedGenPoly`. -/
theorem reducedGenPoly_def {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X]) (t : ℕ) :
    reducedGenPoly l g t =
      normalize (EuclideanDomain.gcd g ((X ^ l - 1) ^ (t + 1))) /ₘ
        normalize (EuclideanDomain.gcd g ((X ^ l - 1) ^ t)) :=
  InformationTheory.reducedGenPoly_def l g t

/-- The `t`-th reduced cyclic code `\overline{\mathcal{C}}_t` of length `l`. -/
public noncomputable abbrev reducedCyclicCode {F : Type*} [Field F] [DecidableEq F] (l : ℕ)
    (g : F[X]) (t : ℕ) : TauCeti.LinearCode F (Fin l) :=
  InformationTheory.reducedCyclicCode l g t

/-- Definitional expansion of `reducedCyclicCode`. -/
theorem reducedCyclicCode_def {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X]) (t : ℕ) :
    reducedCyclicCode l g t = TauCeti.cyclicCodeOfGenPoly l (reducedGenPoly l g t) :=
  InformationTheory.reducedCyclicCode_def l g t

/-- Extended minimum Hamming distance `d_H(\overline{\mathcal{C}}_t) : WithTop ℕ`. -/
public noncomputable abbrev reducedCodeDist {F : Type*} [Field F] [DecidableEq F] (l : ℕ)
    (g : F[X]) (t : ℕ) : WithTop ℕ := InformationTheory.reducedCodeDist l g t

/-- Definitional expansion of `reducedCodeDist`. -/
theorem reducedCodeDist_def {F : Type*} [Field F] [DecidableEq F] (l : ℕ) (g : F[X]) (t : ℕ) :
    reducedCodeDist l g t =
      if reducedGenPoly l g t = X ^ l - 1 then ⊤
      else ((reducedCyclicCode l g t : Set (Fin l → F)).hammingMinDist : WithTop ℕ) :=
  InformationTheory.reducedCodeDist_def l g t

/-- **Lemma 2** (Eq. (2)): minimum Hamming distance of a repeated-root
cyclic code of length `l * p^e` (`gcd(l, p) = 1`; generalized to all `e : ℕ`). -/
theorem repeatedRootCyclicCode_hammingMinDist {F : Type*} [Field F] [DecidableEq F] (p : ℕ)
    [CharP F p] [hp : Fact p.Prime] {l e : ℕ} (hl : 0 < l) (hcop : Nat.Coprime l p)
    {g : F[X]} (hg : g ∣ X ^ (l * p ^ e) - 1)
    (hC : TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g ≠ ⊥) :
    ((TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist : WithTop ℕ) =
      (Finset.range (p ^ e)).inf' (Finset.nonempty_range_iff.mpr (pow_ne_zero e hp.1.ne_zero))
        (fun t ↦ (radixWeightFactor p t : WithTop ℕ) * reducedCodeDist l g t) :=
  InformationTheory.repeatedRootCyclicCode_hammingMinDist p hl hcop hg hC

/-- **Lemma 3**: minimum-weight codeword factorization
`w_H(c) = P_t * w_H(v %ₘ (X^l - 1))` (generalized to all `e : ℕ`). -/
theorem repeatedRootCyclicCode_minWeight_factorization {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] [Fact p.Prime] {l e t : ℕ} (hl : 0 < l)
    (hcop : Nat.Coprime l p) {g : F[X]} (hg : g ∣ X ^ (l * p ^ e) - 1) {c : Fin (l * p ^ e) → F}
    (hc_mem : c ∈ TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g)
    (hc_min : hammingNorm c =
      (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g : Set (Fin (l * p ^ e) → F)).hammingMinDist)
    (ht : t < p ^ e) {v : F[X]} (hfac : TauCeti.codewordToPoly c = (X ^ l - 1) ^ t * v)
    (hndvd : ¬ (X ^ l - 1 ∣ v)) :
    hammingNorm c =
        radixWeightFactor p t * hammingNorm (TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))) ∧
      (hammingNorm (TauCeti.polyToCodeword l (v %ₘ (X ^ l - 1))) = 1 →
        ∃ j₀ < l, ∀ i : Fin (l * p ^ e), c i ≠ 0 → i.1 % l = j₀) :=
  InformationTheory.repeatedRootCyclicCode_minWeight_factorization p hl hcop hg hc_mem hc_min
    ht hfac hndvd

/-- **Lemma 4**: for any `η`-constacyclic code `C : TauCeti.LinearCode F (Fin n)`
with `2 ≤ d_H(C) < n`, we have `d_H(C) + 2 ≤ d_p(C)` iff `C` is not a Hamming MDS code. -/
theorem constacyclic_symbolPairMinDist_ge_add_two_iff_not_isMDS
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {η : Fˣ}
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsConstacyclicCode η C)
    (hd2 : 2 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdn : (C : Set (Fin n → F)).hammingMinDist < n) :
    (C : Set (Fin n → F)).hammingMinDist + 2 ≤ symbolPairMinDist (C : Set (Fin n → F)) ↔
      ¬ TauCeti.IsMDS C := by
  rw [symbolPairMinDist_def]
  exact InformationTheory.hammingMinDist_add_two_le_bSymbolMinDist_iff hC hd2 hdn.le

/-- Dimension formulation of **Lemma 4**: for any `η`-constacyclic code `C`
with `2 ≤ d_H(C) < n`, `d_H(C) + 2 ≤ d_p(C)` iff `Module.finrank F C < n - d_H(C) + 1`. -/
theorem constacyclic_symbolPairMinDist_ge_add_two_iff_finrank_lt
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {η : Fˣ}
    {C : TauCeti.LinearCode F (Fin n)} (hC : TauCeti.IsConstacyclicCode η C)
    (hd2 : 2 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdn : (C : Set (Fin n → F)).hammingMinDist < n) :
    (C : Set (Fin n → F)).hammingMinDist + 2 ≤ symbolPairMinDist (C : Set (Fin n → F)) ↔
      Module.finrank F C < n - (C : Set (Fin n → F)).hammingMinDist + 1 := by
  rw [constacyclic_symbolPairMinDist_ge_add_two_iff_not_isMDS hC hd2 hdn]
  have hC_nt : (C : Set (Fin n → F)).Nontrivial := Set.hammingMinDist_pos_iff.mp (by omega)
  have hC_ne_bot : C ≠ ⊥ := fun hbot ↦ by
    rcases hC_nt with ⟨x, hx, y, hy, hxy⟩; rw [hbot] at hx hy; exact hxy (hx.trans hy.symm)
  rw [TauCeti.isMDS_iff_of_ne_bot hC_ne_bot, Fintype.card_fin]
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC_ne_bot
  rw [Fintype.card_fin] at hsing; omega

/-- **Lemma 5**: for `C = cyclicCodeOfGenPoly (l * p^e) g` with
`gcd(l, p) = 1`, `l > 1`, `d_H(C)` prime, and `2 < d_H(C) < l * p^e - k` with
`l < d_H(C) ∨ X^l - 1 ∣ g`, we have `d_H(C) + 3 ≤ symbolPairMinDist C` (generalized to all
`e : ℕ`, including `e = 1` used in Section 3). -/
theorem repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three
    {F : Type*} [Field F] [DecidableEq F] (p : ℕ) [CharP F p] [Fact p.Prime] {l e : ℕ}
    (hl : 1 < l) (hcop : Nat.Coprime l p) {g : F[X]} (hg : g ∣ X ^ (l * p ^ e) - 1)
    (hd_prime :
      ((TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
        Set (Fin (l * p ^ e) → F)).hammingMinDist).Prime)
    (hd : 2 < (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
      Set (Fin (l * p ^ e) → F)).hammingMinDist)
    (hk : (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g : Set (Fin (l * p ^ e) → F)).hammingMinDist <
      l * p ^ e - Module.finrank F (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g))
    (hcond : l < (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g :
      Set (Fin (l * p ^ e) → F)).hammingMinDist ∨ X ^ l - 1 ∣ g) :
    (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g : Set (Fin (l * p ^ e) → F)).hammingMinDist + 3 ≤
      symbolPairMinDist
        (TauCeti.cyclicCodeOfGenPoly (l * p ^ e) g : Set (Fin (l * p ^ e) → F)) :=
  InformationTheory.repeatedRootCyclicCode_bSymbolMinDist_two_ge_add_three p hl hcop hg hd_prime
    hd hk hcond

end RepeatedRootAndConstacyclicBounds

end Papers.arxiv_2012_05050
