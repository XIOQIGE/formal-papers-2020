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

public import Papers.arxiv_2012_11505.Defs
public import Papers.arxiv_2012_11505.BernoulliAndMultiplicative
public import PaperLib.LinearAlgebra.RootSystem.ExponentHeightConjugacy
public import PaperLib.LinearAlgebra.RootSystem.SolomonPoincare
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Partitions

/-!
# Macdonald–Solomon Analogy, $m$-Height Conjugacy, and Combinatorial Stokes Identities

Formalizes Section 5 (`main.tex` lines 357–430) of Gennadiy Ilyuta, *"The generalized
Gassert-Shor formula as combinatorial Stokes theorem"* (`arXiv:2012.11505v1`):

1. **Solomon & Macdonald formulas for `G(q)`**: Weyl Poincaré polynomial & `q`-telescoping.
2. **Root-height / exponent duality & Eq. (10)**: conjugacy, telescoping, Coxeter Stokes diff.
3. **Numerical semigroup `m`-height analogy**: `mHeight`, `gapHeightCount`, partition conjugacy.
4. **Luo's `q`-Apostol–Bernoulli Eq. (10)**: `Summable` and `0 < q < 1` specializations (`n ≥ 1`).
5. **Knuth's Stokes-type identity**: floor-doubling jump, `knuthSet`, `AddCommGroup` & ring sums.
6. **Smirnov's Stokes-type identity**: divisor-step lemma, finite `Icc` and infinite `tsum` sums.
7. **Non-degenerate witnesses**: Knuth (`k = 3`), Smirnov (`k = 6`), `⟨3, 5⟩` (`m = 3`), and `G₂`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2012_11505

/-! ## Section 5.1: Solomon and Macdonald Formulas for the Poincaré Polynomial -/

/-- **Solomon's theorem** (`main.tex` line 359): for any finite reduced crystallographic root
system `(P, b)` of valid Dynkin type `t`, the Poincaré polynomial of its Weyl group equals
`∏ i, [e_i + 1]_X`. -/
theorem solomon_poincarePolynomial
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) :
    let _ := P.finite_weylGroup_of_base b
    TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b) =
      ∏ i : Fin t.rank, QAnalogue.polyQInt ℤ (t.exponent i + 1) :=
  RootPairing.Base.poincarePolynomial_weylCoxeterSystem P b ht hcart

/-- **Cleared-denominator Solomon–Macdonald identity** (`main.tex` lines 359–362):
`(q - 1) ^ r * G(q) = ∏ i, (q ^ (e_i + 1) - 1)` over any commutative ring `R'`. -/
theorem solomon_macdonald_cleared
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {R' : Type*} [CommRing R'] (q : R') :
    let _ := P.finite_weylGroup_of_base b
    (q - 1) ^ t.rank *
        Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
      ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) :=
  RootPairing.Base.macdonald_eq_aeval_poincarePolynomial_cleared P b ht hcart q

/-- **Solomon and Macdonald formulas for `G(q)`** (`main.tex` lines 359–362): over any field `F`
and `q : F` with `q ^ n ≠ 1` for `n ≥ 1`, equates `G(q)` to both exponent `q`-products and
Macdonald's product over positive roots. -/
theorem solomon_macdonald_poincare
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {F : Type*} [Field F] {q : F}
    (hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1) :
    let _ := P.finite_weylGroup_of_base b
    Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ i : Fin t.rank, (1 - q ^ (t.exponent i + 1)) / (1 - q) ∧
      Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ i : Fin t.rank, (q ^ (t.exponent i + 1) - 1) / (q - 1) ∧
      Polynomial.aeval q (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)) =
        ∏ r ∈ TauCeti.posRootsFinset P b,
          (q ^ ((b.height r).toNat + 1) - 1) / (q ^ (b.height r).toNat - 1) :=
  RootPairing.Base.aeval_poincarePolynomial_eq_macdonald P b ht hcart hq

/-- **Macdonald's single-step telescoping identity** (`main.tex` line 366):
`(q ^ (e + 1) - 1) / (q - 1) = ∏_{j = 1}^e (q ^ (j + 1) - 1) / (q ^ j - 1)`. -/
theorem macdonald_q_telescoping {F : Type*} [Field F] {q : F} (e : ℕ)
    (hq1 : q ≠ 1) (hq : ∀ j ∈ Finset.Icc 1 e, q ^ j ≠ 1) :
    (q ^ (e + 1) - 1) / (q - 1) =
      ∏ j ∈ Finset.Icc 1 e, (q ^ (j + 1) - 1) / (q ^ j - 1) := by
  induction e with
  | zero => simp [div_self (sub_ne_zero.mpr hq1)]
  | succ e ih =>
    have hIcc : Finset.Icc 1 (e + 1) = insert (e + 1) (Finset.Icc 1 e) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have he1_ne : q ^ (e + 1) - 1 ≠ 0 :=
      sub_ne_zero.mpr (hq (e + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have ih' := ih fun j hj ↦ hq j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩)
    rw [hIcc, Finset.prod_insert (by simp), ← ih', div_mul_div_cancel₀ he1_ne]

/-! ## Section 5.2: Root-Height Duality, Equation (10), and Combinatorial Stokes Differential -/

/-- The `i`-th fundamental invariant degree `d_i = e_i + 1` of Dynkin type `t`
(`main.tex` line 387). -/
def coxeterDegree (t : TauCeti.DynkinType) (i : Fin t.rank) : ℕ := t.exponent i + 1

theorem coxeterDegree_def (t : TauCeti.DynkinType) (i : Fin t.rank) :
    coxeterDegree t i = t.exponent i + 1 := by rfl

/-- For any valid Dynkin type `t`, each degree `d_i = e_i + 1` satisfies `2 ≤ d_i`. -/
theorem two_le_coxeterDegree {t : TauCeti.DynkinType} (ht : t.Valid) (i : Fin t.rank) :
    2 ≤ coxeterDegree t i := by
  rw [coxeterDegree_def]; exact Nat.succ_le_succ (TauCeti.DynkinType.one_le_exponent ht i)

/-- **Root-height / Coxeter-exponent layer equality** (`main.tex` lines 368–370):
the number of positive roots of height `j ≥ 1` equals the number of Coxeter exponents `e_i ≥ j`. -/
theorem card_posRoots_height_eq
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {j : ℕ} (hj : 1 ≤ j) :
    ((TauCeti.posRootsFinset P b).filter (fun r ↦ b.height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card :=
  RootPairing.Base.card_posRootsFinset_height_eq P b ht hcart hj

/-- **Conjugate partition duality for root heights and Coxeter exponents**
(`main.tex` lines 368–370). -/
theorem rootHeightPartition_conjugate
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) :
    (RootPairing.Base.rootHeightPartition P b).conjugate =
      (RootPairing.Base.card_posRootsFinset_eq_sum_exponents P b ht hcart).symm ▸
        TauCeti.DynkinType.exponentPartition ht :=
  RootPairing.Base.rootHeightPartition_conjugate P b ht hcart

/-- **Equation (10)** (`main.tex` lines 374–375): additive telescoping over positive roots and
Coxeter exponents. -/
theorem sum_rootHeight_diff_eq_sum_exponents
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {A : Type*} [AddCommGroup A] (f : ℕ → A) :
    ∑ r ∈ TauCeti.posRootsFinset P b,
        (f ((b.height r).toNat + 1) - f (b.height r).toNat) =
      ∑ i : Fin t.rank, (f (t.exponent i + 1) - f 1) :=
  RootPairing.Base.sum_posRoots_height_diff_eq_sum_exponents P b ht hcart f

/-- **Multiplicative variant of Equation (10)** (`main.tex` line 379) in a commutative group. -/
theorem prod_rootHeight_div_eq_prod_exponents
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {G : Type*} [CommGroup G] (g : ℕ → G) :
    ∏ r ∈ TauCeti.posRootsFinset P b,
        (g ((b.height r).toNat + 1) / g (b.height r).toNat) =
      ∏ i : Fin t.rank, (g (t.exponent i + 1) / g 1) :=
  RootPairing.Base.prod_posRoots_height_div_eq_prod_exponents P b ht hcart g

/-- **Multiplicative variant of Equation (10)** (`main.tex` line 379) in a field. -/
theorem prod_rootHeight_div_eq_prod_exponents_field
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {F : Type*} [Field F] (g : ℕ → F)
    (hg : ∀ n : ℕ, 1 ≤ n → g n ≠ 0) :
    ∏ r ∈ TauCeti.posRootsFinset P b,
        (g ((b.height r).toNat + 1) / g (b.height r).toNat) =
      ∏ i : Fin t.rank, (g (t.exponent i + 1) / g 1) :=
  RootPairing.Base.prod_posRoots_height_div_eq_prod_exponents_field P b ht hcart g hg

/-- Discrete differential rewrite (`main.tex` line 389):
`f (h + 1) - f h = (f (h + 1) - f 1) - (f h - f 1)`. -/
private lemma rootHeight_diff_eq_sub_one {A : Type*} [AddCommGroup A] (f : ℕ → A) (h : ℕ) :
    f (h + 1) - f h = (f (h + 1) - f 1) - (f h - f 1) := by abel

/-- **Combinatorial Stokes differential decomposition** (`main.tex` lines 387–390):
summing `(f (ht(r) + 1) - f 1) - (f (ht(r)) - f 1)` over positive roots equals
`∑ i, (f (d_i) - f 1)` where `d_i = coxeterDegree t i = e_i + 1`. -/
theorem sum_posRoots_stokes_diff_eq_sum_coxeterDegree
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {A : Type*} [AddCommGroup A] (f : ℕ → A) :
    ∑ r ∈ TauCeti.posRootsFinset P b,
        ((f ((b.height r).toNat + 1) - f 1) - (f (b.height r).toNat - f 1)) =
      ∑ i : Fin t.rank, (f (coxeterDegree t i) - f 1) := by
  have hdiff :
      ∑ r ∈ TauCeti.posRootsFinset P b,
          ((f ((b.height r).toNat + 1) - f 1) - (f (b.height r).toNat - f 1)) =
        ∑ r ∈ TauCeti.posRootsFinset P b,
          (f ((b.height r).toNat + 1) - f (b.height r).toNat) :=
    Finset.sum_congr rfl fun r _ ↦ (rootHeight_diff_eq_sub_one f (b.height r).toNat).symm
  rw [hdiff, sum_rootHeight_diff_eq_sum_exponents P b ht hcart f]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coxeterDegree_def]

/-! ## Section 5.3: Reverse Analogy — `m`-Height and Conjugate Partition for Semigroups -/

/-- The `m`-height `ht_m(x) = ⌊x / m⌋` on `ℕ` (`main.tex` line 381). -/
def mHeight (m x : ℕ) : ℕ := x / m

theorem mHeight_def (m x : ℕ) : mHeight m x = x / m := by rfl

theorem floor_div_eq_mHeight {m : ℕ} (hm : 0 < m) (x : ℕ) :
    ⌊(x : ℝ) / (m : ℝ)⌋ = (mHeight m x : ℤ) := by
  rw [mHeight_def, Int.floor_eq_iff]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv_le : m * (x / m) ≤ x := Nat.mul_div_le x m
  have hlt_div : x < m * (x / m + 1) := by
    have := Nat.mod_lt x hm; have := Nat.div_add_mod x m; rw [mul_add, mul_one]; omega
  exact ⟨by rw [le_div_iff₀ hm_pos]; exact_mod_cast (by linarith : (x / m) * m ≤ x),
    by rw [div_lt_iff₀ hm_pos]; exact_mod_cast (by linarith : x < (x / m + 1) * m)⟩

/-- The gap height count `b_k(S) = |{x ∈ C(S) : ht_m(x) = k}|` (`main.tex` line 383). -/
noncomputable def gapHeightCount (S : AddSubmonoid ℕ) (m k : ℕ) : ℕ :=
  ((gapFinset S).filter (fun x ↦ mHeight m x = k)).card

theorem gapHeightCount_def (S : AddSubmonoid ℕ) (m k : ℕ) :
    gapHeightCount S m k = ((gapFinset S).filter (fun x ↦ mHeight m x = k)).card := by rfl

/-- Set-cardinality characterization of `gapHeightCount` in terms of `S.numericalGaps`. -/
theorem gapHeightCount_eq_ncard {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (m k : ℕ) :
    gapHeightCount S m k = {x ∈ S.numericalGaps | mHeight m x = k}.ncard := by
  rw [gapHeightCount_def, gapFinset_of_isNumericalSemigroup hS, ← Set.ncard_coe_finset]
  congr 1; ext x; simp

/-- **Dual layer count** (`main.tex` lines 381–385): `b_k(S)` equals the number of residue
classes `i : Fin m` with `k + 1 ≤ aperyMin S m i / m`. -/
theorem gapHeightCount_eq_card_filter_aperyQuotient
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : 0 < m) (hmS : m ∈ S)
    (k : ℕ) :
    gapHeightCount S m k =
      (Finset.univ.filter (fun i : Fin m ↦ k + 1 ≤ aperyMin S m i.1 / m)).card := by
  rw [gapHeightCount_def]
  refine Finset.card_bij (fun x _ ↦ ⟨x % m, Nat.mod_lt x hm⟩) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_gap, hx_ht⟩
    rw [mHeight_def] at hx_ht; set i := x % m; have hi : i < m := Nat.mod_lt x hm
    have hx_mod : x ∈ (gapFinset S).filter (fun c ↦ c ≡ i [MOD m]) :=
      Finset.mem_filter.mpr ⟨hx_gap, by simp [Nat.ModEq, i]⟩
    rw [gapFinset_filter_modEq_eq_image hS hmS hi, Finset.mem_image] at hx_mod
    rcases hx_mod with ⟨q, hq, hxq⟩; rw [Finset.mem_range] at hq
    have hq_eq : q = x / m := by
      rw [← hxq, add_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k + 1 ≤ aperyMin S m i / m; omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter] at hx₁ hx₂; rw [mHeight_def] at hx₁ hx₂
    rw [← Nat.div_add_mod x₁ m, ← Nat.div_add_mod x₂ m, hx₁.2.trans hx₂.2.symm, Fin.mk.inj heq]
  · intro i hi
    have hlt : k < aperyMin S m i.1 / m := (Finset.mem_filter.mp hi).2
    refine ⟨i.1 + m * k, Finset.mem_filter.mpr ⟨image_add_mul_subset_gapFinset hS hmS i.isLt
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)), ?_⟩, Fin.ext ?_⟩
    · rw [mHeight_def, add_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, add_zero]
    · dsimp; rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

/-- Residue-range `gapCountMod` form: `b_k(S) = #{i ∈ I_m | k + 1 ≤ A_i}`. -/
theorem gapHeightCount_eq_card_filter_gapCountMod
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : 0 < m) (hmS : m ∈ S)
    (k : ℕ) :
    gapHeightCount S m k =
      ((residueRange m).filter (fun i ↦ k + 1 ≤ gapCountMod S m i)).card := by
  rw [gapHeightCount_eq_card_filter_aperyQuotient hS hm hmS k]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
  · rw [Finset.mem_filter, mem_residueRange_iff, gapCountMod_eq_aperyMin_div hS hmS i.isLt]
    exact ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩
  · rw [Finset.mem_filter, mem_residueRange_iff] at hi
    refine ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simpa only [gapCountMod_eq_aperyMin_div hS hmS hi.1] using hi.2

/-- **Total Apéry quotient equals genus**: `∑ i : Fin m, aperyMin S m i / m = S.numericalGenus`. -/
theorem sum_aperyQuotient_eq_numericalGenus
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : 0 < m) (hmS : m ∈ S) :
    ∑ i : Fin m, aperyMin S m i.1 / m = S.numericalGenus := by
  have h1 := sum_gapFinset_eq_sum_aperyMin hS hmS hm (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h1
  rw [card_gapFinset hS, residueRange_def] at h1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ aperyMin S m i / m), ← h1]

/-- Total residue-class gap counts equal genus: `∑ i ∈ I_m, A_i = S.numericalGenus`. -/
theorem sum_gapCountMod_eq_numericalGenus
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : 0 < m) (hmS : m ∈ S) :
    ∑ i ∈ residueRange m, gapCountMod S m i = S.numericalGenus := by
  rw [← sum_aperyQuotient_eq_numericalGenus hS hm hmS,
    Fin.sum_univ_eq_sum_range (fun i ↦ aperyMin S m i / m), residueRange_def]
  exact Finset.sum_congr rfl fun i hi ↦ gapCountMod_eq_aperyMin_div hS hmS (Finset.mem_range.mp hi)

/-- Partition of `S.numericalGenus` from nonzero Apéry quotients `A_i = aperyMin S m i / m`. -/
noncomputable def aperyQuotientPartition (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (m : ℕ) (hm : 0 < m) (hmS : m ∈ S) : Nat.Partition S.numericalGenus :=
  Nat.Partition.ofSums S.numericalGenus
    (Finset.univ.val.map (fun i : Fin m ↦ aperyMin S m i.1 / m))
    (sum_aperyQuotient_eq_numericalGenus hS hm hmS)

theorem aperyQuotientPartition_parts (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (m : ℕ) (hm : 0 < m) (hmS : m ∈ S) :
    (aperyQuotientPartition S hS m hm hmS).parts =
      (Finset.univ.val.map (fun i : Fin m ↦ aperyMin S m i.1 / m)).filter (· ≠ 0) := by rfl

/-- Alternative expression of `(aperyQuotientPartition ...).parts` in terms of `gapCountMod`. -/
theorem aperyQuotientPartition_parts_eq_gapCountMod (S : AddSubmonoid ℕ)
    (hS : S.IsNumericalSemigroup) (m : ℕ) (hm : 0 < m) (hmS : m ∈ S) :
    (aperyQuotientPartition S hS m hm hmS).parts =
      ((residueRange m).val.map (gapCountMod S m)).filter (· ≠ 0) := by
  rw [aperyQuotientPartition_parts]
  have hfin : (Finset.univ : Finset (Fin m)).val.map Fin.val = (residueRange m).val := by
    have hcard : (Finset.univ : Finset (Fin m)).image Fin.val = residueRange m := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_residueRange_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    rw [← hcard, Finset.image_val, Multiset.dedup_eq_self.mpr]
    exact Finset.univ.nodup.map Fin.val_injective
  have hmap : Finset.univ.val.map (fun i : Fin m ↦ aperyMin S m i.1 / m) =
      (residueRange m).val.map (gapCountMod S m) := by
    rw [← hfin, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ (gapCountMod_eq_aperyMin_div hS hmS i.isLt).symm
  rw [hmap]

/-- Partition of `S.numericalGenus` from nonzero gap `m`-height counts `b_k(S)`. -/
noncomputable def gapHeightPartition (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (m : ℕ) : Nat.Partition S.numericalGenus where
  parts := ((gapFinset S).image (mHeight m)).val.map (gapHeightCount S m)
  parts_pos := by
    intro c hc; obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hk)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  parts_sum := by
    change ∑ k ∈ (gapFinset S).image (mHeight m),
        ((gapFinset S).filter (fun x ↦ mHeight m x = k)).card = S.numericalGenus
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ hx ↦ Finset.mem_image_of_mem _ hx),
      card_gapFinset hS]

theorem gapHeightPartition_parts (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup) (m : ℕ) :
    (gapHeightPartition S hS m).parts =
      ((gapFinset S).image (mHeight m)).val.map (gapHeightCount S m) := by rfl

private lemma multiset_count_map_finset {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℕ) :
    (s.val.map f).count c = (s.filter (fun x ↦ f x = c)).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 2; funext x; exact propext eq_comm

/-- **Conjugate partition duality for numerical semigroups** (`main.tex` lines 381–385):
the partition formed by the Apéry quotients `A_i = aperyMin S m i / m` is conjugate to the
partition formed by the `m`-height gap counts `b_k(S)`. -/
theorem aperyQuotientPartition_conjugate (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (m : ℕ) (hm : 0 < m) (hmS : m ∈ S) :
    (aperyQuotientPartition S hS m hm hmS).conjugate = gapHeightPartition S hS m := by
  classical
  let μ := YoungDiagram.ofPartition (aperyQuotientPartition S hS m hm hmS)
  have hcol_k : ∀ k : ℕ, μ.colLen k = gapHeightCount S m k := fun k ↦ by
    rw [YoungDiagram.colLen_ofPartition, aperyQuotientPartition_parts,
      Multiset.filter_filter, Multiset.filter_map, Multiset.card_map]
    have hfilt : Finset.univ.val.filter
          ((fun a ↦ k < a ∧ a ≠ 0) ∘ fun i : Fin m ↦ aperyMin S m i.1 / m) =
        Finset.univ.val.filter (fun i : Fin m ↦ k + 1 ≤ aperyMin S m i.1 / m) := by
      congr 1; funext i; dsimp only [Function.comp_apply]
      exact propext ⟨fun ⟨h1, _⟩ ↦ h1, fun h ↦ ⟨h, by omega⟩⟩
    rw [hfilt, ← Finset.filter_val, ← Finset.card_def,
      gapHeightCount_eq_card_filter_aperyQuotient hS hm hmS k]
  have hconj : (aperyQuotientPartition S hS m hm hmS).conjugate.parts =
      (Finset.range (μ.rowLen 0)).val.map μ.colLen := by
    rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens, YoungDiagram.colLen_transpose]
    simp only [μ, YoungDiagram.rowLen_transpose]
  refine Nat.Partition.ext ?_; rw [hconj, gapHeightPartition_parts]; ext c
  by_cases hc0 : c = 0
  · subst hc0
    have h1 : (0 : ℕ) ∉ (Finset.range (μ.rowLen 0)).val.map μ.colLen := hconj ▸ fun h ↦
      Nat.lt_irrefl 0 ((aperyQuotientPartition S hS m hm hmS).conjugate.parts_pos h)
    have h2 : (0 : ℕ) ∉ ((gapFinset S).image (mHeight m)).val.map (gapHeightCount S m) :=
      fun h ↦ Nat.lt_irrefl 0 ((gapHeightPartition S hS m).parts_pos h)
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
    rw [multiset_count_map_finset (Finset.range (μ.rowLen 0)) μ.colLen c,
      multiset_count_map_finset ((gapFinset S).image (mHeight m)) (gapHeightCount S m) c]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hcol_k]
    refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun ⟨_, hk⟩ ↦ ⟨YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [hcol_k, hk]; exact hc_pos)), hk⟩⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hk.symm ▸ hc_pos)
    rw [Finset.mem_filter] at hx; exact ⟨⟨x, hx.1, hx.2⟩, hk⟩

/-- Symmetric conjugate duality:
`(gapHeightPartition S hS m).conjugate = aperyQuotientPartition S hS m hm hmS`. -/
theorem gapHeightPartition_conjugate (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (m : ℕ) (hm : 0 < m) (hmS : m ∈ S) :
    (gapHeightPartition S hS m).conjugate = aperyQuotientPartition S hS m hm hmS := by
  rw [← aperyQuotientPartition_conjugate S hS m hm hmS, Nat.Partition.conjugate_conjugate]

/-! ## Section 5.4: Luo's `q`-Apostol–Bernoulli Specialization of Equation (10) -/

/-- **Luo's `q`-Apostol–Bernoulli specialization of Equation (10)** (`main.tex` lines 392–402)
under sharp `Summable` hypotheses. -/
theorem sum_posRoots_luoBernoulli
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq_pos : 0 < q)
    (hq : q ≠ 1) {l : ℕ} (hl : 1 ≤ l) (y : ℝ) {α : ℕ} (hα : 1 ≤ α) (lam : ℝ)
    (hsum1 : ∀ r ∈ TauCeti.posRootsFinset P b, ∀ k ≤ n,
      Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α ((b.height r).toNat : ℝ) lam))
    (hsum0 : ∀ r ∈ TauCeti.posRootsFinset P b, ∀ k ≤ n,
      Summable (luoBernoulliTerm k (q ^ (l : ℝ)) α (((b.height r).toNat : ℝ) - 1) lam)) :
    (n : ℝ) * QCalculus.qBracket q l *
        ∑ r ∈ TauCeti.posRootsFinset P b,
          (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) ^ (b.height r).toNat *
            luoBernoulli (n - 1) q l y (α - 1) ((b.height r).toNat : ℝ) lam =
      ∑ i : Fin t.rank,
        ((lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) ^ coxeterDegree t i *
            luoBernoulli n q l y α (coxeterDegree t i : ℝ) lam -
          lam * q ^ ((l : ℝ) * ((α : ℝ) - 1)) * luoBernoulli n q l y α 1 lam) := by
  let c : ℝ := lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))
  let f : ℕ → ℝ := fun i ↦ c ^ i * luoBernoulli n q l y α (i : ℝ) lam
  have h10 := sum_rootHeight_diff_eq_sum_exponents P b ht hcart f
  have hLHS : ∑ r ∈ TauCeti.posRootsFinset P b,
        (f ((b.height r).toNat + 1) - f (b.height r).toNat) =
      (n : ℝ) * QCalculus.qBracket q l * ∑ r ∈ TauCeti.posRootsFinset P b,
        c ^ (b.height r).toNat *
          luoBernoulli (n - 1) q l y (α - 1) ((b.height r).toNat : ℝ) lam := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hdiff := luoBernoulli_diff_eq hn hq_pos hq hl y hα ((b.height r).toNat : ℝ) lam
      (hsum1 r hr) (hsum0 r hr)
    dsimp only [f]; push_cast; rw [pow_succ' c (b.height r).toNat]
    linear_combination c ^ (b.height r).toNat * hdiff
  have hRHS : ∑ i : Fin t.rank, (f (t.exponent i + 1) - f 1) = ∑ i : Fin t.rank,
      (c ^ coxeterDegree t i * luoBernoulli n q l y α (coxeterDegree t i : ℝ) lam -
        c * luoBernoulli n q l y α 1 lam) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [f, coxeterDegree_def, Nat.cast_one, pow_one]
  exact hLHS.symm.trans (h10.trans hRHS)

/-- **Luo's `q`-Apostol–Bernoulli specialization of Equation (10)** (`main.tex` lines 392–402)
in the convergent regime `0 < q < 1`, `|lam * q ^ l| < 1`. -/
theorem sum_posRoots_luoBernoulli_of_lt_one
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hcart : TauCeti.HasCartanType P b t) {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq_pos : 0 < q)
    (hq_lt : q < 1) {l : ℕ} (hl : 1 ≤ l) (y : ℝ) {α : ℕ} (hα : 1 ≤ α) (lam : ℝ)
    (hlam : |lam * q ^ l| < 1) :
    (n : ℝ) * QCalculus.qBracket q l *
        ∑ r ∈ TauCeti.posRootsFinset P b,
          (lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) ^ (b.height r).toNat *
            luoBernoulli (n - 1) q l y (α - 1) ((b.height r).toNat : ℝ) lam =
      ∑ i : Fin t.rank,
        ((lam * q ^ ((l : ℝ) * ((α : ℝ) - 1))) ^ coxeterDegree t i *
            luoBernoulli n q l y α (coxeterDegree t i : ℝ) lam -
          lam * q ^ ((l : ℝ) * ((α : ℝ) - 1)) * luoBernoulli n q l y α 1 lam) := by
  have hQ_pos : 0 < q ^ (l : ℝ) := Real.rpow_pos_of_pos hq_pos (l : ℝ)
  have hQ_lt : q ^ (l : ℝ) < 1 := Real.rpow_lt_one hq_pos.le hq_lt (Nat.cast_pos.mpr (by omega))
  have hlamQ : |lam * q ^ (l : ℝ)| < 1 := by rwa [Real.rpow_natCast]
  exact sum_posRoots_luoBernoulli P b ht hcart hn hq_pos hq_lt.ne hl y hα lam
    (fun r _ k _ ↦ summable_luoBernoulliTerm k hQ_pos hQ_lt α ((b.height r).toNat : ℝ) lam hlamQ)
    (fun r _ k _ ↦ summable_luoBernoulliTerm k hQ_pos hQ_lt α
      (((b.height r).toNat : ℝ) - 1) lam hlamQ)

/-! ## Section 5.5: Knuth's Stokes-Type Identity -/

/-- Knuth's floor-doubling jump identity (`main.tex` lines 413–418):
`⌊2 x⌋ - 2 ⌊x⌋ = if x - ⌊x⌋ < 1 / 2 then 0 else 1`. -/
theorem floor_two_mul_sub_two_mul_floor (x : ℝ) :
    ⌊2 * x⌋ - 2 * ⌊x⌋ = if x - (⌊x⌋ : ℝ) < 1 / 2 then 0 else 1 := by
  have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  split_ifs with hfrac
  · have hfl : ⌊2 * x⌋ = 2 * ⌊x⌋ := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,
      by push_cast; linarith⟩; rw [hfl, sub_self]
  · push Not at hfrac
    have hfl : ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith,
      by push_cast; linarith⟩; rw [hfl]; omega

/-- The Knuth index set `M(k) = {i ∈ [1, 2k] | 1 / 2 ≤ k / i - ⌊k / i⌋}` (`main.tex` line 406). -/
noncomputable def knuthSet (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * k)).filter
    (fun i : ℕ ↦ (1 / 2 : ℝ) ≤ (k : ℝ) / (i : ℝ) - (⌊(k : ℝ) / (i : ℝ)⌋ : ℝ))

theorem knuthSet_def (k : ℕ) :
    knuthSet k = (Finset.Icc 1 (2 * k)).filter
      (fun i : ℕ ↦ (1 / 2 : ℝ) ≤ (k : ℝ) / (i : ℝ) - (⌊(k : ℝ) / (i : ℝ)⌋ : ℝ)) := by rfl

/-- Membership characterization of `knuthSet k` (`main.tex` line 406): no `i > 2k` satisfies
`1 / 2 ≤ k / i - ⌊k / i⌋`. -/
theorem mem_knuthSet_iff {k i : ℕ} :
    i ∈ knuthSet k ↔ 1 ≤ i ∧ (1 / 2 : ℝ) ≤ (k : ℝ) / (i : ℝ) - (⌊(k : ℝ) / (i : ℝ)⌋ : ℝ) := by
  rw [knuthSet_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hi1, _⟩, hfrac⟩ ↦ ⟨hi1, hfrac⟩, fun ⟨hi1, hfrac⟩ ↦ ⟨⟨hi1, ?_⟩, hfrac⟩⟩
  by_contra! hgt
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_half : (k : ℝ) / (i : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hi_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [show (2 * k : ℝ) < (i : ℝ) by exact_mod_cast hgt]
  have hfl0 : ⌊(k : ℝ) / (i : ℝ)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg (Nat.cast_nonneg k) hi_pos.le, by linarith⟩
  rw [hfl0, Int.cast_zero, sub_zero] at hfrac; linarith

/-- **Knuth's Stokes-type identity** (`main.tex` line 410) for any `f : ℕ → A`. -/
theorem knuth_floor_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k),
        (⌊(2 * k : ℝ) / (i : ℝ)⌋ • f i - (2 * ⌊(k : ℝ) / (i : ℝ)⌋) • f i) =
      ∑ i ∈ knuthSet k, f i := by
  have hterm : ∀ i : ℕ, ⌊(2 * k : ℝ) / (i : ℝ)⌋ • f i - (2 * ⌊(k : ℝ) / (i : ℝ)⌋) • f i =
      if (1 / 2 : ℝ) ≤ (k : ℝ) / (i : ℝ) - (⌊(k : ℝ) / (i : ℝ)⌋ : ℝ) then f i else 0 := by
    intro i
    rw [sub_eq_add_neg, ← sub_zsmul, show (2 * k : ℝ) / (i : ℝ) = 2 * ((k : ℝ) / (i : ℝ)) by ring,
      floor_two_mul_sub_two_mul_floor]
    by_cases hlt : (k : ℝ) / (i : ℝ) - (⌊(k : ℝ) / (i : ℝ)⌋ : ℝ) < 1 / 2
    · have hnot : ¬ (1 / 2 : ℝ) ≤ (k : ℝ) / (i : ℝ) - (⌊(k : ℝ) / (i : ℝ)⌋ : ℝ) := by linarith
      simp only [hlt, hnot, ↓reduceIte, zero_smul]
    · have hge : (1 / 2 : ℝ) ≤ (k : ℝ) / (i : ℝ) - (⌊(k : ℝ) / (i : ℝ)⌋ : ℝ) := by linarith
      simp only [hlt, hge, ↓reduceIte, one_smul]
  simp_rw [hterm]; rw [knuthSet_def, Finset.sum_filter]

/-- **Knuth's Stokes-type identity** (`main.tex` line 410) in ring multiplication form. -/
theorem knuth_floor_sum_ring {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k),
        (f i * (⌊(2 * k : ℝ) / (i : ℝ)⌋ : R) - 2 * f i * (⌊(k : ℝ) / (i : ℝ)⌋ : R)) =
      ∑ i ∈ knuthSet k, f i := by
  have heq : ∑ i ∈ Finset.Icc 1 (2 * k),
        (f i * (⌊(2 * k : ℝ) / (i : ℝ)⌋ : R) - 2 * f i * (⌊(k : ℝ) / (i : ℝ)⌋ : R)) =
      ∑ i ∈ Finset.Icc 1 (2 * k),
        (⌊(2 * k : ℝ) / (i : ℝ)⌋ • f i - (2 * ⌊(k : ℝ) / (i : ℝ)⌋) • f i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]; ring
  rw [heq, knuth_floor_sum]

/-! ## Section 5.6: Smirnov's Stokes-Type Identity -/

/-- Natural-number step difference detecting divisibility (`main.tex` lines 425–429). -/
theorem nat_div_sub_pred_div {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    k / i - (k - 1) / i = if i ∣ k then 1 else 0 := by
  by_cases hdvd : i ∣ k
  · rcases hdvd with ⟨q, rfl⟩
    have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    have h2 : (i * q - 1) / i = q - 1 := by
      have hrew : i * q - 1 = i * (q - 1) + (i - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; have := Nat.le_mul_of_pos_right i hq; omega
      rw [hrew, Nat.mul_add_div hi, Nat.div_eq_of_lt (by omega : i - 1 < i), add_zero]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨q, rfl⟩ h), Nat.mul_div_right q hi, h2]; omega
  · have hmod_pos : 0 < k % i := by
      by_contra! h0; exact hdvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hmod_lt : k % i < i := Nat.mod_lt k hi
    have hdiv : (k - 1) / i = k / i := by
      have hrew : k - 1 = i * (k / i) + (k % i - 1) := by have := Nat.div_add_mod k i; omega
      rw [hrew, Nat.mul_add_div hi, Nat.div_eq_of_lt (by omega : k % i - 1 < i), add_zero]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), hdiv, Nat.sub_self]

/-- Real-floor step difference detecting divisibility (`main.tex` lines 425–429). -/
theorem floor_div_sub_floor_pred_div {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    ⌊(k : ℝ) / (i : ℝ)⌋ - ⌊((k - 1 : ℕ) : ℝ) / (i : ℝ)⌋ = if i ∣ k then 1 else 0 := by
  rw [floor_div_eq_mHeight hi k, floor_div_eq_mHeight hi (k - 1), mHeight_def, mHeight_def]
  have hle : (k - 1) / i ≤ k / i := Nat.div_le_div_right (Nat.sub_le k 1)
  rw [← Int.ofNat_sub hle, nat_div_sub_pred_div hk hi]; split_ifs <;> rfl

private lemma divisors_eq_Icc_filter {k : ℕ} (hk : 1 ≤ k) :
    k.divisors = (Finset.Icc 1 k).filter (fun i ↦ i ∣ k) := by
  ext i; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hk, Nat.le_of_dvd hk hd⟩, hd⟩,
    fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩

/-- **Smirnov's Stokes-type identity** (`main.tex` line 421), finite `ℕ`-division form. -/
theorem smirnov_nat_div_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, ((k / i : ℕ) • f i - ((k - 1) / i : ℕ) • f i) =
      ∑ i ∈ k.divisors, f i := by
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      ((k / i : ℕ) • f i - ((k - 1) / i : ℕ) • f i) = if i ∣ k then f i else 0 := by
    intro i hi; have hle : (k - 1) / i ≤ k / i := Nat.div_le_div_right (Nat.sub_le k 1)
    rw [sub_eq_add_neg, ← natCast_zsmul, ← natCast_zsmul, ← sub_zsmul, ← Int.ofNat_sub hle,
      nat_div_sub_pred_div hk (Finset.mem_Icc.mp hi).1]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← divisors_eq_Icc_filter hk]

/-- **Smirnov's Stokes-type identity** (`main.tex` line 421), finite real-floor form. -/
theorem smirnov_floor_sum {A : Type*} [AddCommGroup A] (f : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k,
        (⌊(k : ℝ) / (i : ℝ)⌋ • f i - ⌊((k - 1 : ℕ) : ℝ) / (i : ℝ)⌋ • f i) =
      ∑ i ∈ k.divisors, f i := by
  have heq : ∑ i ∈ Finset.Icc 1 k,
        (⌊(k : ℝ) / (i : ℝ)⌋ • f i - ⌊((k - 1 : ℕ) : ℝ) / (i : ℝ)⌋ • f i) =
      ∑ i ∈ Finset.Icc 1 k, ((k / i : ℕ) • f i - ((k - 1) / i : ℕ) • f i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [floor_div_eq_mHeight hi1 k, floor_div_eq_mHeight hi1 (k - 1), mHeight_def, mHeight_def,
      natCast_zsmul, natCast_zsmul]
  rw [heq, smirnov_nat_div_sum f hk]

/-- **Smirnov's Stokes-type identity** (`main.tex` line 421), finite ring multiplication form. -/
theorem smirnov_floor_sum_ring {R : Type*} [CommRing R] (f : ℕ → R) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k,
        (f i * (⌊(k : ℝ) / (i : ℝ)⌋ : R) - f i * (⌊((k - 1 : ℕ) : ℝ) / (i : ℝ)⌋ : R)) =
      ∑ i ∈ k.divisors, f i := by
  have heq : ∑ i ∈ Finset.Icc 1 k,
        (f i * (⌊(k : ℝ) / (i : ℝ)⌋ : R) - f i * (⌊((k - 1 : ℕ) : ℝ) / (i : ℝ)⌋ : R)) =
      ∑ i ∈ Finset.Icc 1 k, (⌊(k : ℝ) / (i : ℝ)⌋ • f i - ⌊((k - 1 : ℕ) : ℝ) / (i : ℝ)⌋ • f i) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [zsmul_eq_mul]; ring
  rw [heq, smirnov_floor_sum f hk]

/-- **Smirnov's Stokes-type identity** (`main.tex` line 421), infinite `tsum` `ℕ`-division form. -/
theorem smirnov_nat_div_tsum {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (f : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    (∑' i : {i : ℕ // 1 ≤ i}, ((k / i.1 : ℕ) • f i.1 - ((k - 1) / i.1 : ℕ) • f i.1)) =
      ∑ i ∈ k.divisors, f i := by
  let s : Finset {i : ℕ // 1 ≤ i} := (Finset.Icc 1 k).subtype (fun i ↦ 1 ≤ i)
  have hsupp : ∀ i : {i : ℕ // 1 ≤ i}, i ∉ s →
      ((k / i.1 : ℕ) • f i.1 - ((k - 1) / i.1 : ℕ) • f i.1) = 0 := by
    intro i hi; rw [Finset.mem_subtype, Finset.mem_Icc, not_and] at hi
    have hgt : k < i.1 := Nat.lt_of_not_le (hi i.2)
    rw [Nat.div_eq_of_lt hgt, Nat.div_eq_of_lt (by omega : k - 1 < i.1), zero_smul, sub_self]
  rw [tsum_eq_sum hsupp, ← smirnov_nat_div_sum f hk]
  exact Finset.sum_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_subtype.mp hi)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_Icc.mp hj).1⟩, Finset.mem_subtype.mpr hj, rfl⟩) (fun _ _ ↦ rfl)

/-- **Smirnov's Stokes-type identity** (`main.tex` line 421), infinite `tsum` real-floor form. -/
theorem smirnov_floor_tsum {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (f : ℕ → A) {k : ℕ} (hk : 1 ≤ k) :
    (∑' i : {i : ℕ // 1 ≤ i},
        (⌊(k : ℝ) / (i.1 : ℝ)⌋ • f i.1 - ⌊((k - 1 : ℕ) : ℝ) / (i.1 : ℝ)⌋ • f i.1)) =
      ∑ i ∈ k.divisors, f i := by
  have heq : (fun i : {i : ℕ // 1 ≤ i} ↦
        ⌊(k : ℝ) / (i.1 : ℝ)⌋ • f i.1 - ⌊((k - 1 : ℕ) : ℝ) / (i.1 : ℝ)⌋ • f i.1) =
      fun i : {i : ℕ // 1 ≤ i} ↦ ((k / i.1 : ℕ) • f i.1 - ((k - 1) / i.1 : ℕ) • f i.1) :=
    funext fun i ↦ by rw [floor_div_eq_mHeight i.2 k, floor_div_eq_mHeight i.2 (k - 1), mHeight_def,
      mHeight_def, natCast_zsmul, natCast_zsmul]
  rw [heq, smirnov_nat_div_tsum f hk]

/-- **Smirnov's Stokes-type identity** (`main.tex` line 421), infinite `tsum` ring form. -/
theorem smirnov_floor_tsum_ring {R : Type*} [CommRing R] [TopologicalSpace R]
    (f : ℕ → R) {k : ℕ} (hk : 1 ≤ k) :
    (∑' i : {i : ℕ // 1 ≤ i},
        (f i.1 * (⌊(k : ℝ) / (i.1 : ℝ)⌋ : R) -
          f i.1 * (⌊((k - 1 : ℕ) : ℝ) / (i.1 : ℝ)⌋ : R))) =
      ∑ i ∈ k.divisors, f i := by
  have heq : (fun i : {i : ℕ // 1 ≤ i} ↦
        f i.1 * (⌊(k : ℝ) / (i.1 : ℝ)⌋ : R) - f i.1 * (⌊((k - 1 : ℕ) : ℝ) / (i.1 : ℝ)⌋ : R)) =
      fun i : {i : ℕ // 1 ≤ i} ↦
        (⌊(k : ℝ) / (i.1 : ℝ)⌋ • f i.1 - ⌊((k - 1 : ℕ) : ℝ) / (i.1 : ℝ)⌋ • f i.1) :=
    funext fun i ↦ by simp only [zsmul_eq_mul]; ring
  rw [heq, smirnov_floor_tsum f hk]

/-! ## Section 5.7: Non-Degenerate Positive Witnesses -/

/-- Positive witness for Knuth's identity at `k = 3`: `M(3) = {2, 4, 5, 6}` and sum `17`. -/
theorem witness_knuth_three :
    knuthSet 3 = {2, 4, 5, 6} ∧
      ∑ i ∈ Finset.Icc (1 : ℕ) 6,
          ((i : ℤ) * (⌊(6 : ℝ) / (i : ℝ)⌋ : ℤ) -
            2 * (i : ℤ) * (⌊(3 : ℝ) / (i : ℝ)⌋ : ℤ)) = 17 := by
  have hset : knuthSet 3 = {2, 4, 5, 6} := by
    ext i; rw [mem_knuthSet_iff]
    constructor
    · rintro ⟨hi1, hfrac⟩
      have hi_le : i ≤ 6 := by
        by_contra! hgt
        have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlt : ((3 : ℕ) : ℝ) / (i : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hi_pos (by norm_num : (0 : ℝ) < 2)]
          have : (6 : ℝ) < (i : ℝ) := by exact_mod_cast hgt
          norm_num; linarith
        have hfl : ⌊((3 : ℕ) : ℝ) / (i : ℝ)⌋ = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by norm_num) hi_pos.le, by linarith⟩
        rw [hfl, Int.cast_zero, sub_zero] at hfrac; linarith
      interval_cases i <;> simp
      · have hf1 : ⌊((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
        rw [hf1] at hfrac; norm_num at hfrac
      · have hf3 : ⌊((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
        rw [hf3] at hfrac; norm_num at hfrac
    · intro hi
      have hz : ∀ n : ℕ, 4 ≤ n → ⌊((3 : ℕ) : ℝ) / (n : ℝ)⌋ = 0 := fun n hn ↦
        Int.floor_eq_zero_iff.mpr ⟨by positivity,
          by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 3 < n)⟩
      rcases (by simpa using hi : i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl <;>
        refine ⟨by omega, ?_⟩
      · rw [show ⌊((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)⌋ = 1 by rw [Int.floor_eq_iff]; norm_num]; norm_num
      · rw [hz 4 (by omega)]; norm_num
      · rw [hz 5 (by omega)]; norm_num
      · rw [hz 6 (by omega)]; norm_num
  have hsum := knuth_floor_sum_ring (R := ℤ) (fun i ↦ (i : ℤ)) 3
  rw [hset] at hsum
  have hrhs : ∑ i ∈ ({2, 4, 5, 6} : Finset ℕ), (i : ℤ) = 17 := by decide
  refine ⟨hset, ?_⟩
  simpa [show (2 * 3 : ℕ) = 6 by rfl, show (2 : ℝ) * 3 = 6 by norm_num] using hsum.trans hrhs

/-- Positive witness for Smirnov's identity at `k = 6` in finite and `tsum` forms. -/
theorem witness_smirnov_six :
    (6 : ℕ).divisors = {1, 2, 3, 6} ∧
      ∑ i ∈ Finset.Icc (1 : ℕ) 6,
          ((i : ℤ) * (⌊(6 : ℝ) / (i : ℝ)⌋ : ℤ) - (i : ℤ) * (⌊(5 : ℝ) / (i : ℝ)⌋ : ℤ)) = 12 ∧
      (∑' i : {i : ℕ // 1 ≤ i},
          ((i.1 : ℤ) * (⌊(6 : ℝ) / (i.1 : ℝ)⌋ : ℤ) -
            (i.1 : ℤ) * (⌊(5 : ℝ) / (i.1 : ℝ)⌋ : ℤ))) = 12 := by
  let _ : TopologicalSpace ℤ := ⊥
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have hfin := smirnov_floor_sum_ring (R := ℤ) (fun i ↦ (i : ℤ)) (k := 6) (by omega)
  have htsum := smirnov_floor_tsum_ring (R := ℤ) (fun i ↦ (i : ℤ)) (k := 6) (by omega)
  rw [hdiv] at hfin htsum
  exact ⟨hdiv, by simpa using hfin.trans (by decide), by simpa using htsum.trans (by decide)⟩

/-- Positive witness for the numerical semigroup `m`-height conjugate partition theorem on
`S = ⟨3, 5⟩` with `m = 3`. -/
theorem witness_mHeight_conjugate_three_five :
    let S : AddSubmonoid ℕ := AddSubmonoid.closure ({3, 5} : Set ℕ)
    ∃ (hS : S.IsNumericalSemigroup) (h3 : (3 : ℕ) ∈ S),
      S.numericalGenus = 4 ∧
        (aperyQuotientPartition S hS 3 (by omega) h3).parts = {3, 1} ∧
        (gapHeightPartition S hS 3).parts = {2, 1, 1} ∧
        (aperyQuotientPartition S hS 3 (by omega) h3).conjugate = gapHeightPartition S hS 3 := by
  let S : AddSubmonoid ℕ := AddSubmonoid.closure ({3, 5} : Set ℕ)
  have hS : S.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have h3 : (3 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
  have hge8 : ∀ n : ℕ, 8 ≤ n → n ∈ S := fun n hn ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases (by omega : n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n) with rfl | rfl | rfl | h11
      · exact S.add_mem h3 h5
      · exact S.add_mem (S.add_mem h3 h3) h3
      · exact S.add_mem h5 h5
      · simpa [Nat.sub_add_cancel (by omega : 3 ≤ n)] using
          S.add_mem (ih (n - 3) (by omega) (by omega)) h3
  have hnot_gap : ∀ x : ℕ, x ∈ S ↔ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4 ∧ x ≠ 7 := fun x ↦ ⟨fun hx ↦ by
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy; omega
    | zero => omega
    | add a b _ _ ha hb => omega, fun hx ↦ by
    rcases (by omega : x = 0 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ 8 ≤ x) with rfl | rfl | rfl | rfl | h8x
    · exact S.zero_mem
    · exact h3
    · exact h5
    · exact S.add_mem h3 h3
    · exact hge8 x h8x⟩
  have hgap : gapFinset S = {1, 2, 4, 7} := by
    ext x; rw [mem_gapFinset_iff hS, hnot_gap]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hgen : S.numericalGenus = 4 := by rw [← card_gapFinset hS, hgap]; decide
  have hap0 : aperyMin S 3 0 = 0 := aperyMin_zero_right S 3
  have hap1 : aperyMin S 3 1 = 10 := by
    refine (aperyMin_eq_iff hS (by omega) 1 10).mpr
      ⟨⟨S.add_mem h5 h5, by decide⟩, fun s ⟨hs, hmod⟩ ↦ ?_⟩
    rw [hnot_gap] at hs; have : s % 3 = 1 := hmod; omega
  have hap2 : aperyMin S 3 2 = 5 := by
    refine (aperyMin_eq_iff hS (by omega) 2 5).mpr
      ⟨⟨h5, by decide⟩, fun s ⟨hs, hmod⟩ ↦ ?_⟩
    rw [hnot_gap] at hs; have : s % 3 = 2 := hmod; omega
  have hap_parts : (aperyQuotientPartition S hS 3 (by omega) h3).parts = {3, 1} := by
    rw [aperyQuotientPartition_parts, show (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} by decide]
    simp [hap0, hap1, hap2]
  have hht_parts : (gapHeightPartition S hS 3).parts = {2, 1, 1} := by
    rw [gapHeightPartition_parts, hgap]
    have himg : ({1, 2, 4, 7} : Finset ℕ).image (mHeight 3) = {0, 1, 2} := by
      ext k; simp [mHeight_def]
    have hc0 : gapHeightCount S 3 0 = 2 := by rw [gapHeightCount_def, hgap]; decide
    have hc1 : gapHeightCount S 3 1 = 1 := by rw [gapHeightCount_def, hgap]; decide
    have hc2 : gapHeightCount S 3 2 = 1 := by rw [gapHeightCount_def, hgap]; decide
    rw [himg, show ({0, 1, 2} : Finset ℕ).val = {0, 1, 2} by decide]; simp [hc0, hc1, hc2]
  exact ⟨hS, h3, hgen, hap_parts, hht_parts,
    aperyQuotientPartition_conjugate S hS 3 (by omega) h3⟩

/-- Positive witness for Solomon–Macdonald and root-height conjugacy on `G₂` (`rank = 2`,
degrees `2, 6`, Weyl group order `12`). -/
theorem witness_solomon_macdonald_G2 :
    let P := TauCeti.DynkinType.G2.rationalRootSystem TauCeti.DynkinType.valid_G2
    let b := TauCeti.DynkinType.G2.rationalBase TauCeti.DynkinType.valid_G2
    let _ := P.finite_weylGroup_of_base b
    (TauCeti.poincarePolynomial (TauCeti.weylCoxeterSystem P b)).eval 1 = 12 ∧
      (∏ i : Fin TauCeti.DynkinType.G2.rank, coxeterDegree TauCeti.DynkinType.G2 i) = 12 ∧
      (RootPairing.Base.rootHeightPartition P b).conjugate =
        (RootPairing.Base.card_posRootsFinset_eq_sum_exponents P b TauCeti.DynkinType.valid_G2
          (TauCeti.DynkinType.hasCartanType_rationalRootSystem
            TauCeti.DynkinType.G2 TauCeti.DynkinType.valid_G2)).symm ▸
          TauCeti.DynkinType.exponentPartition TauCeti.DynkinType.valid_G2 := by
  intro P b _
  refine ⟨TauCeti.DynkinType.witness_solomonPoincare_G2, ?_,
    rootHeightPartition_conjugate P b TauCeti.DynkinType.valid_G2
      (TauCeti.DynkinType.hasCartanType_rationalRootSystem
        TauCeti.DynkinType.G2 TauCeti.DynkinType.valid_G2)⟩
  simp only [coxeterDegree_def]; decide

end Papers.arxiv_2012_11505
