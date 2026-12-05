module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "A new class of
   minimal asymptotic bases", arXiv:2006.14562 (v1), https://arxiv.org/abs/2006.14562v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import PaperLib.NumberTheory.Additive.GAdic.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# $\mathcal{G}$-adic Digit-Support Sets and Additive Basis Preliminaries

This module formalizes the foundational definitions, quotient identities, unique finite-support
$\mathcal{G}$-adic representations, and block bounds from Section 1 of Melvyn B. Nathanson,
*A new class of minimal asymptotic bases* (`arXiv:2006.14562v1`).

It builds directly on `Nat.GAdic` (`PaperLib.NumberTheory.GAdic.Basic`) and
`Set.IsAsymptoticAddBasisOfOrder` (`PaperLib.NumberTheory.AsymptoticBasis.Basic`).

## Main declarations

- `IsAddBasisOfOrder`, `isAddBasisOfOrder_def`, `isAddBasisOfOrder_iff`,
  `IsAddBasisOfOrder.isAsymptoticAddBasisOfOrder`, `IsAddBasisOfOrder.mono`: exact additive
  bases of order `h` (`h • A = Set.univ`).
- `gAdic_div_add_eq_prod`, `gAdic_mul_two_pow_le_add`: quotient-product factorization and
  exponential shift inequality for $\mathcal{G}$-adic sequences.
- `sum_pred_quotBase_mul`, `sum_finset_lt_of_lt`, `sum_finset_lt_of_le`,
  `gAdic_le_and_lt_succ_iff_max'_eq`: telescoping upper bounds and the equivalence
  `g M ≤ n < g (M + 1) ↔ F.max' hF = M`.
- `IsGAdicFinsetRep`, `isGAdicFinsetRep_def`, `isGAdicFinsetRep_iff`,
  `exists_gAdicFinsetRep`, `gAdicFinsetRep_eq_digit`, `gAdicFinsetRep_unique`,
  `gAdicFinsetRep_mem_iff_digit_ne_zero`: unique nonempty finite-support $\mathcal{G}$-adic
  representation of positive integers.
- `gAdicSet`, `gAdicSet_def`, `mem_gAdicSet_iff`, `mem_gAdicSet_iff_digit`,
  `zero_notMem_gAdicSet`, `pos_of_mem_gAdicSet`, `g_mem_gAdicSet`, `mul_g_mem_gAdicSet`,
  `disjoint_gAdicSet_of_disjoint`: $\mathcal{G}$-adic digit-support sets $A_{\mathcal{G}}(W)$.
- `IsPartition`, `isPartition_def`, `isPartition_iff`, `IsPartition.nonempty`,
  `IsPartition.pairwise_disjoint`, `IsPartition.disjoint`, `IsPartition.iUnion_eq`,
  `IsPartition.existsUnique_mem`, `gAdicPartitionBasis`, `gAdicPartitionBasis_def`,
  `mem_gAdicPartitionBasis_iff`, `one_mem_gAdicPartitionBasis`: partitions
  $\mathcal{W} = (W_i)_{i=0}^{h-1}$ of `ℕ` and partition bases $A_{\mathcal{G}}(\mathcal{W})$.

## Source correspondence

- `main.tex` (`arXiv:2006.14562v1`, Section 1):
  - Additive basis of order `h` (lines 95–96): `IsAddBasisOfOrder`.
  - Equations `\eqref{MinBasis:g1}`–`\eqref{MinBasis:g3}`: `Nat.GAdic.IsSeq.two_le_quotBase`,
    `Nat.GAdic.IsSeq.eq_prod_quotBase`, `gAdic_div_add_eq_prod`.
  - Unique $\mathcal{G}$-adic representation `\eqref{MinBasis:g-adic}`:
    `IsGAdicFinsetRep`, `exists_gAdicFinsetRep`, `gAdicFinsetRep_unique`.
  - Lemma : `gAdic_le_and_lt_succ_iff_max'_eq`.
  - Definitions of $A_{\mathcal{G}}(W)$, $\mathcal{W}$, and $A_{\mathcal{G}}(\mathcal{W})$
    (lines 209–234): `gAdicSet`, `IsPartition`, `gAdicPartitionBasis`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_14562

open PaperLib
open scoped Pointwise

/-! ### 1. Exact Additive Bases of Order `h` -/

section AddBasis

/-- A subset `A : Set ℕ` is an *additive basis of order `h`* if every nonnegative integer lies in
the `h`-fold sumset `h • A`. -/
def IsAddBasisOfOrder (A : Set ℕ) (h : ℕ) : Prop :=
  h • A = Set.univ

/-- Definitional unfolding of `IsAddBasisOfOrder`. -/
theorem isAddBasisOfOrder_def (A : Set ℕ) (h : ℕ) :
    IsAddBasisOfOrder A h ↔ h • A = Set.univ :=
  Iff.rfl

/-- Elementwise characterization of `IsAddBasisOfOrder`. -/
theorem isAddBasisOfOrder_iff {A : Set ℕ} {h : ℕ} :
    IsAddBasisOfOrder A h ↔ ∀ n : ℕ, n ∈ h • A := by
  rw [IsAddBasisOfOrder, Set.eq_univ_iff_forall]

/-- Every additive basis of order `h` is an asymptotic additive basis of order `h`. -/
theorem IsAddBasisOfOrder.isAsymptoticAddBasisOfOrder {A : Set ℕ} {h : ℕ}
    (hA : IsAddBasisOfOrder A h) : A.IsAsymptoticAddBasisOfOrder h := by
  rw [Set.isAsymptoticAddBasisOfOrder_def, hA, Set.sdiff_self]
  exact Set.finite_empty

/-- Any superset `B ⊇ A` of an additive basis of order `h` is also an additive basis of order
`h`. -/
theorem IsAddBasisOfOrder.mono {A B : Set ℕ} {h : ℕ} (hA : IsAddBasisOfOrder A h)
    (hAB : A ⊆ B) : IsAddBasisOfOrder B h := by
  rw [IsAddBasisOfOrder]
  exact Set.eq_univ_of_univ_subset (hA ▸ Set.nsmul_subset_nsmul_left hAB)

end AddBasis

/-! ### 2. Quotient Products, Telescoping Sums, and Block Bounds -/

section GAdicBounds

/-- Quotient factorization `g (i + j) / g i = ∏ k ∈ Finset.Ico i (i + j), quotBase g k` for a
$\mathcal{G}$-adic sequence `g`. -/
theorem gAdic_div_add_eq_prod {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) (i j : ℕ) :
    g (i + j) / g i = ∏ k ∈ Finset.Ico i (i + j), Nat.GAdic.quotBase g k :=
  hg.div_eq_prod_quotBase (Nat.le_add_right i j)

/-- Exponential step lower bound `2 ^ j * g i ≤ g (i + j)` for a $\mathcal{G}$-adic sequence
`g`. -/
theorem gAdic_mul_two_pow_le_add {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) (i j : ℕ) :
    2 ^ j * g i ≤ g (i + j) := by
  have hdvd : g i ∣ g (i + j) := hg.dvd_of_le (Nat.le_add_right i j)
  have hdiv : g (i + j) / g i = ∏ k ∈ Finset.Ico i (i + j), Nat.GAdic.quotBase g k :=
    gAdic_div_add_eq_prod hg i j
  have hpow : 2 ^ j ≤ g (i + j) / g i := by
    rw [hdiv]
    calc
      2 ^ j = ∏ _k ∈ Finset.Ico i (i + j), 2 := by
            rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
      _ ≤ ∏ k ∈ Finset.Ico i (i + j), Nat.GAdic.quotBase g k :=
            Finset.prod_le_prod fun k _ ↦ hg.two_le_quotBase k
  calc
    2 ^ j * g i ≤ (g (i + j) / g i) * g i := Nat.mul_le_mul_right (g i) hpow
    _ = g (i + j) := Nat.div_mul_cancel hdvd

/-- Telescoping sum of maximal digits:
`∑ j ∈ Finset.range M, (quotBase g j - 1) * g j = g M - 1`. -/
theorem sum_pred_quotBase_mul {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) (M : ℕ) :
    ∑ j ∈ Finset.range M, (Nat.GAdic.quotBase g j - 1) * g j = g M - 1 := by
  induction M with
  | zero => simp [hg.2.1]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have hq : 1 ≤ Nat.GAdic.quotBase g M := le_trans (by decide : 1 ≤ 2) (hg.two_le_quotBase M)
    have hmul : (Nat.GAdic.quotBase g M - 1) * g M = g (M + 1) - g M := by
      rw [Nat.sub_mul, one_mul, mul_comm (Nat.GAdic.quotBase g M), hg.mul_quotBase M]
    have h1 : 1 ≤ g M := hg.one_le M
    have hlt : g M < g (M + 1) := hg.lt_succ M
    rw [hmul]
    omega

/-- Any finite $\mathcal{G}$-adic linear combination supported strictly below `M` with digits below
`quotBase g j` is strictly less than `g M`. -/
theorem sum_finset_lt_of_lt {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {F : Finset ℕ} {x : ℕ → ℕ}
    {M : ℕ} (hFM : ∀ j ∈ F, j < M) (hx : ∀ j ∈ F, x j < Nat.GAdic.quotBase g j) :
    ∑ j ∈ F, x j * g j < g M := by
  have hsub : F ⊆ Finset.range M := fun j hj ↦ Finset.mem_range.mpr (hFM j hj)
  have hle_max : ∑ j ∈ F, x j * g j ≤ ∑ j ∈ F, (Nat.GAdic.quotBase g j - 1) * g j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    exact Nat.mul_le_mul_right (g j) (Nat.le_sub_one_of_lt (hx j hj))
  have hle_range :
      ∑ j ∈ F, (Nat.GAdic.quotBase g j - 1) * g j ≤
        ∑ j ∈ Finset.range M, (Nat.GAdic.quotBase g j - 1) * g j :=
    Finset.sum_le_sum_of_subset hsub
  have htele : ∑ j ∈ Finset.range M, (Nat.GAdic.quotBase g j - 1) * g j = g M - 1 :=
    sum_pred_quotBase_mul hg M
  have hpos : 1 ≤ g M := hg.one_le M
  omega

/-- Any finite $\mathcal{G}$-adic linear combination supported at or below `M` with digits below
`quotBase g j` is strictly less than `g (M + 1)`. -/
theorem sum_finset_lt_of_le {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {F : Finset ℕ} {x : ℕ → ℕ}
    {M : ℕ} (hFM : ∀ j ∈ F, j ≤ M) (hx : ∀ j ∈ F, x j < Nat.GAdic.quotBase g j) :
    ∑ j ∈ F, x j * g j < g (M + 1) :=
  sum_finset_lt_of_lt hg (fun j hj ↦ Nat.lt_succ_of_le (hFM j hj)) hx

/-- For a nonempty finite $\mathcal{G}$-adic sum `n = ∑ j ∈ F, x j * g j` with digits
`1 ≤ x j ≤ quotBase g j - 1`, `g M ≤ n < g (M + 1)` holds if and only if `max F = M`. -/
theorem gAdic_le_and_lt_succ_iff_max'_eq {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g)
    {F : Finset ℕ} (hF : F.Nonempty) {x : ℕ → ℕ}
    (hx : ∀ j ∈ F, 1 ≤ x j ∧ x j ≤ Nat.GAdic.quotBase g j - 1) (M : ℕ) :
    (g M ≤ ∑ j ∈ F, x j * g j ∧ ∑ j ∈ F, x j * g j < g (M + 1)) ↔ F.max' hF = M := by
  have hx_lt : ∀ j ∈ F, x j < Nat.GAdic.quotBase g j := fun j hj ↦ by
    have hq : 2 ≤ Nat.GAdic.quotBase g j := hg.two_le_quotBase j
    have hle := (hx j hj).2
    omega
  have hbounds : ∀ M', F.max' hF = M' →
      g M' ≤ ∑ j ∈ F, x j * g j ∧ ∑ j ∈ F, x j * g j < g (M' + 1) := by
    intro M' hM'
    have hmem : M' ∈ F := hM' ▸ Finset.max'_mem F hF
    have hlo : g M' ≤ ∑ j ∈ F, x j * g j := by
      have h1 : 1 ≤ x M' := (hx M' hmem).1
      have hterm : g M' ≤ x M' * g M' := Nat.le_mul_of_pos_left (g M') h1
      exact hterm.trans (Finset.single_le_sum (f := fun j ↦ x j * g j)
        (fun _ _ ↦ Nat.zero_le _) hmem)
    have hhi : ∑ j ∈ F, x j * g j < g (M' + 1) :=
      sum_finset_lt_of_le hg (fun j hj ↦ hM' ▸ Finset.le_max' F j hj) hx_lt
    exact ⟨hlo, hhi⟩
  constructor
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hlo', hhi'⟩ := hbounds (F.max' hF) rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : g (F.max' hF + 1) ≤ g M := hg.1.monotone hlt
      omega
    · have hle : g (M + 1) ≤ g (F.max' hF) := hg.1.monotone hgt
      omega
  · exact hbounds M

end GAdicBounds

/-! ### 3. Unique Finite-Support $\mathcal{G}$-adic Representation -/

section UniqueFinsetRep

/-- Predicate asserting that `(F, x)` is a nonempty finite-support $\mathcal{G}$-adic
representation of `n`: `F` is nonempty, `1 ≤ x j ≤ quotBase g j - 1` on `F`, and
`∑ j ∈ F, x j * g j = n`. -/
def IsGAdicFinsetRep (g : ℕ → ℕ) (n : ℕ) (F : Finset ℕ) (x : ℕ → ℕ) : Prop :=
  F.Nonempty ∧ (∀ j ∈ F, 1 ≤ x j ∧ x j ≤ Nat.GAdic.quotBase g j - 1) ∧ ∑ j ∈ F, x j * g j = n

/-- Definitional unfolding of `IsGAdicFinsetRep`. -/
theorem isGAdicFinsetRep_def (g : ℕ → ℕ) (n : ℕ) (F : Finset ℕ) (x : ℕ → ℕ) :
    IsGAdicFinsetRep g n F x ↔
      F.Nonempty ∧ (∀ j ∈ F, 1 ≤ x j ∧ x j ≤ Nat.GAdic.quotBase g j - 1) ∧
        ∑ j ∈ F, x j * g j = n :=
  Iff.rfl

/-- Characterization of `IsGAdicFinsetRep`. -/
theorem isGAdicFinsetRep_iff {g : ℕ → ℕ} {n : ℕ} {F : Finset ℕ} {x : ℕ → ℕ} :
    IsGAdicFinsetRep g n F x ↔
      F.Nonempty ∧ (∀ j ∈ F, 1 ≤ x j ∧ x j ≤ Nat.GAdic.quotBase g j - 1) ∧
        ∑ j ∈ F, x j * g j = n :=
  Iff.rfl

/-- Any finite-support $\mathcal{G}$-adic representation represents a positive integer. -/
theorem IsGAdicFinsetRep.pos {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {n : ℕ} {F : Finset ℕ}
    {x : ℕ → ℕ} (hrep : IsGAdicFinsetRep g n F x) : 0 < n := by
  obtain ⟨j₀, hj₀⟩ := hrep.1
  have hj_pos : 0 < x j₀ * g j₀ := Nat.mul_pos (hrep.2.1 j₀ hj₀).1 (hg.pos j₀)
  have hle : x j₀ * g j₀ ≤ ∑ j ∈ F, x j * g j :=
    Finset.single_le_sum (f := fun j ↦ x j * g j) (fun _ _ ↦ Nat.zero_le _) hj₀
  exact hrep.2.2 ▸ lt_of_lt_of_le hj_pos hle

/-- Every positive integer `n` has a canonical nonempty finite-support $\mathcal{G}$-adic
representation given by its nonzero `Nat.GAdic.digit` positions. -/
theorem exists_gAdicFinsetRep {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {n : ℕ} (hn : 0 < n) :
    ∃ F : Finset ℕ, IsGAdicFinsetRep g n F (Nat.GAdic.digit g n) := by
  classical
  let m : ℕ := Nat.GAdic.len g n
  let F : Finset ℕ := (Finset.range m).filter fun j ↦ Nat.GAdic.digit g n j ≠ 0
  have hm_pos : 0 < m := hg.len_pos_iff.mpr hn
  have htop_mem : m - 1 ∈ F := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.sub_lt hm_pos Nat.one_pos, hg.digit_len_sub_one_ne_zero hn⟩
  have hF_ne : F.Nonempty := ⟨m - 1, htop_mem⟩
  have hbd : ∀ j ∈ F, 1 ≤ Nat.GAdic.digit g n j ∧
      Nat.GAdic.digit g n j ≤ Nat.GAdic.quotBase g j - 1 := by
    intro j hj
    have hne : Nat.GAdic.digit g n j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hlt : Nat.GAdic.digit g n j < Nat.GAdic.quotBase g j := hg.digit_lt n j
    omega
  have hsum : ∑ j ∈ F, Nat.GAdic.digit g n j * g j = n := by
    calc
      ∑ j ∈ F, Nat.GAdic.digit g n j * g j
          = ∑ j ∈ Finset.range m, Nat.GAdic.digit g n j * g j := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
            have hz : Nat.GAdic.digit g n j = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
            rw [hz, zero_mul]
      _ = Nat.GAdic.evalPrefix g m (Nat.GAdic.digit g n) := rfl
      _ = n := hg.evalPrefix_digit_len_eq_self n
  exact ⟨F, hF_ne, hbd, hsum⟩

/-- Every nonempty finite-support $\mathcal{G}$-adic representation `(F, x)` of `n` recovers the
nonzero `Nat.GAdic.digit` support and digits of `n`. -/
theorem gAdicFinsetRep_eq_digit {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {n : ℕ} {F : Finset ℕ}
    {x : ℕ → ℕ} (hrep : IsGAdicFinsetRep g n F x) :
    F = (Finset.range (Nat.GAdic.len g n)).filter (fun j ↦ Nat.GAdic.digit g n j ≠ 0) ∧
      ∀ j ∈ F, x j = Nat.GAdic.digit g n j := by
  classical
  have hn : 0 < n := hrep.pos hg
  let M : ℕ := F.max' hrep.1
  let c : ℕ → ℕ := fun j ↦ if j ∈ F then x j else 0
  have hM_mem : M ∈ F := Finset.max'_mem F hrep.1
  have hlt : ∀ i < M + 1, c i < Nat.GAdic.quotBase g i := by
    intro i _
    dsimp [c]
    split_ifs with hi
    · have hq : 2 ≤ Nat.GAdic.quotBase g i := hg.two_le_quotBase i
      have hle := (hrep.2.1 i hi).2
      omega
    · exact hg.quotBase_pos i
  have htop : c M ≠ 0 := by
    dsimp [c]
    rw [ite_eq_left hM_mem]
    exact Nat.ne_of_gt (hrep.2.1 M hM_mem).1
  have hzero : ∀ i, M + 1 ≤ i → c i = 0 := by
    intro i hi
    dsimp [c]
    have hnot : i ∉ F := fun hiF ↦ by
      have hle : i ≤ M := Finset.le_max' F i hiF
      omega
    rw [ite_eq_right hnot]
  have heval : Nat.GAdic.evalPrefix g (M + 1) c = n := by
    rw [Nat.GAdic.evalPrefix_def]
    have hsub : F ⊆ Finset.range (M + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F j hj))
    calc
      ∑ i ∈ Finset.range (M + 1), c i * g i
          = ∑ i ∈ F, c i * g i := by
            symm
            refine Finset.sum_subset hsub fun i _ hiF ↦ ?_
            simp [c, hiF]
      _ = ∑ i ∈ F, x i * g i := Finset.sum_congr rfl fun i hiF ↦ by simp [c, hiF]
      _ = n := hrep.2.2
  obtain ⟨p, _, hp_uniq⟩ := hg.existsUnique_pos_representation hn
  have hc_eq : (M + 1, c) = p :=
    hp_uniq (M + 1, c) ⟨Nat.succ_pos M, hlt, htop, hzero, heval⟩
  have hdig_eq : (Nat.GAdic.len g n, Nat.GAdic.digit g n) = p :=
    hp_uniq (Nat.GAdic.len g n, Nat.GAdic.digit g n)
      ⟨hg.len_pos_iff.mpr hn, fun i _ ↦ hg.digit_lt n i, hg.digit_len_sub_one_ne_zero hn,
        fun _ hi ↦ hg.digit_eq_zero_of_len_le hi, hg.evalPrefix_digit_len_eq_self n⟩
  have hpair : (M + 1, c) = (Nat.GAdic.len g n, Nat.GAdic.digit g n) := hc_eq.trans hdig_eq.symm
  have hm_eq : M + 1 = Nat.GAdic.len g n := congrArg Prod.fst hpair
  have hfun_eq : c = Nat.GAdic.digit g n := congrArg Prod.snd hpair
  refine ⟨?_, fun j hj ↦ ?_⟩
  · ext j
    rw [Finset.mem_filter, Finset.mem_range, ← hfun_eq, ← hm_eq]
    dsimp [c]
    constructor
    · intro hjF
      refine ⟨Nat.lt_succ_of_le (Finset.le_max' F j hjF), ?_⟩
      rw [ite_eq_left hjF]
      exact Nat.ne_of_gt (hrep.2.1 j hjF).1
    · rintro ⟨_, hjne⟩
      by_contra hjnot
      rw [ite_eq_right hjnot] at hjne
      exact hjne rfl
  · rw [← hfun_eq]
    dsimp [c]
    rw [ite_eq_left hj]

/-- Membership in the support `F` of a finite-support $\mathcal{G}$-adic representation of `n`
is equivalent to nonvanishing of `Nat.GAdic.digit g n j`. -/
theorem gAdicFinsetRep_mem_iff_digit_ne_zero {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {n : ℕ}
    {F : Finset ℕ} {x : ℕ → ℕ} (hrep : IsGAdicFinsetRep g n F x) (j : ℕ) :
    j ∈ F ↔ Nat.GAdic.digit g n j ≠ 0 := by
  obtain ⟨hF_eq, _⟩ := gAdicFinsetRep_eq_digit hg hrep
  conv_lhs => rw [hF_eq]
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun hne ↦ ⟨by
    by_contra hle
    exact hne (hg.digit_eq_zero_of_len_le (Nat.le_of_not_lt hle)), hne⟩⟩

/-- Uniqueness of finite-support $\mathcal{G}$-adic representations: any two representations of `n`
share the same support `F` and identical coefficients on `F`. -/
theorem gAdicFinsetRep_unique {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {n : ℕ} {F₁ F₂ : Finset ℕ}
    {x₁ x₂ : ℕ → ℕ} (h₁ : IsGAdicFinsetRep g n F₁ x₁) (h₂ : IsGAdicFinsetRep g n F₂ x₂) :
    F₁ = F₂ ∧ ∀ j ∈ F₁, x₁ j = x₂ j := by
  obtain ⟨hF₁, hx₁⟩ := gAdicFinsetRep_eq_digit hg h₁
  obtain ⟨hF₂, hx₂⟩ := gAdicFinsetRep_eq_digit hg h₂
  have hFeq : F₁ = F₂ := hF₁.trans hF₂.symm
  refine ⟨hFeq, fun j hj ↦ ?_⟩
  exact (hx₁ j hj).trans (hx₂ j (hFeq ▸ hj)).symm

end UniqueFinsetRep

/-! ### 4. $\mathcal{G}$-adic Digit-Support Sets and Partitions -/

section GAdicSetsAndPartitions

/-- The $\mathcal{G}$-adic digit-support set $A_{\mathcal{G}}(W)$ of positive integers whose
$\mathcal{G}$-adic representation uses a nonempty finite subset `F ⊆ W`. -/
def gAdicSet (g : ℕ → ℕ) (W : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ F : Finset ℕ, (F : Set ℕ) ⊆ W ∧
    ∃ x : ℕ → ℕ, IsGAdicFinsetRep g n F x}

/-- Definitional unfolding of `gAdicSet`. -/
theorem gAdicSet_def (g : ℕ → ℕ) (W : Set ℕ) :
    gAdicSet g W =
      {n : ℕ | ∃ F : Finset ℕ, (F : Set ℕ) ⊆ W ∧ ∃ x : ℕ → ℕ, IsGAdicFinsetRep g n F x} :=
  rfl

/-- Membership characterization of `gAdicSet`. -/
@[simp, grind =]
theorem mem_gAdicSet_iff {g : ℕ → ℕ} {W : Set ℕ} {n : ℕ} :
    n ∈ gAdicSet g W ↔
      ∃ F : Finset ℕ, F.Nonempty ∧ (F : Set ℕ) ⊆ W ∧ ∃ x : ℕ → ℕ,
        (∀ j ∈ F, 1 ≤ x j ∧ x j ≤ Nat.GAdic.quotBase g j - 1) ∧ ∑ j ∈ F, x j * g j = n := by
  simp only [gAdicSet, Set.mem_ofPred, isGAdicFinsetRep_iff]
  constructor
  · rintro ⟨F, hFW, x, hF, hx, hsum⟩
    exact ⟨F, hF, hFW, x, hx, hsum⟩
  · rintro ⟨F, hF, hFW, x, hx, hsum⟩
    exact ⟨F, hFW, x, hF, hx, hsum⟩

/-- Every element of `gAdicSet g W` is strictly positive when `g` is $\mathcal{G}$-adic. -/
theorem pos_of_mem_gAdicSet {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {W : Set ℕ} {n : ℕ}
    (hn : n ∈ gAdicSet g W) : 0 < n := by
  obtain ⟨_, _, _, hrep⟩ := hn
  exact hrep.pos hg

/-- Zero never belongs to `gAdicSet g W` for a $\mathcal{G}$-adic sequence `g`. -/
theorem zero_notMem_gAdicSet {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) (W : Set ℕ) :
    0 ∉ gAdicSet g W :=
  fun h0 ↦ (pos_of_mem_gAdicSet hg h0).ne' rfl

/-- The $\mathcal{G}$-adic set of the empty set is empty. -/
@[simp, grind =]
theorem gAdicSet_empty (g : ℕ → ℕ) : gAdicSet g ∅ = ∅ := by
  ext n
  simp only [mem_gAdicSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨F, ⟨j, hj⟩, hFW, _⟩
  exact hFW hj

/-- Monotonicity of `gAdicSet g` under subset inclusion. -/
theorem gAdicSet_mono {g : ℕ → ℕ} {W₁ W₂ : Set ℕ} (hW : W₁ ⊆ W₂) :
    gAdicSet g W₁ ⊆ gAdicSet g W₂ := by
  rintro n ⟨F, hFW, x, hrep⟩
  exact ⟨F, hFW.trans hW, x, hrep⟩

/-- For a $\mathcal{G}$-adic sequence `g`, `x * g j ∈ gAdicSet g W` whenever `j ∈ W` and
`1 ≤ x ≤ quotBase g j - 1`. -/
theorem mul_g_mem_gAdicSet {g : ℕ → ℕ} {W : Set ℕ} {j x : ℕ} (hj : j ∈ W) (hx1 : 1 ≤ x)
    (hxq : x ≤ Nat.GAdic.quotBase g j - 1) : x * g j ∈ gAdicSet g W := by
  rw [mem_gAdicSet_iff]
  refine ⟨{j}, Finset.singleton_nonempty j, ?_, fun _ ↦ x, ?_, by simp⟩
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_singleton] at hk
    rwa [hk]
  · intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    exact ⟨hx1, hxq⟩

/-- For a $\mathcal{G}$-adic sequence `g` and `j ∈ W`, `g j ∈ gAdicSet g W`. -/
theorem g_mem_gAdicSet {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {W : Set ℕ} {j : ℕ} (hj : j ∈ W) :
    g j ∈ gAdicSet g W := by
  have hq : 2 ≤ Nat.GAdic.quotBase g j := hg.two_le_quotBase j
  simpa only [one_mul] using mul_g_mem_gAdicSet (x := 1) hj le_rfl (by omega)

/-- Digit characterization of `gAdicSet g W` for a $\mathcal{G}$-adic sequence `g`:
`n ∈ gAdicSet g W ↔ 0 < n ∧ ∀ j, Nat.GAdic.digit g n j ≠ 0 → j ∈ W`. -/
theorem mem_gAdicSet_iff_digit {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {W : Set ℕ} {n : ℕ} :
    n ∈ gAdicSet g W ↔ 0 < n ∧ ∀ j, Nat.GAdic.digit g n j ≠ 0 → j ∈ W := by
  constructor
  · rintro ⟨F, hFW, x, hrep⟩
    refine ⟨hrep.pos hg, fun j hj ↦ ?_⟩
    exact hFW ((gAdicFinsetRep_mem_iff_digit_ne_zero hg hrep j).mpr hj)
  · rintro ⟨hn, hsupp⟩
    obtain ⟨F, hrep⟩ := exists_gAdicFinsetRep hg hn
    refine ⟨F, fun j hj ↦ hsupp j ?_, Nat.GAdic.digit g n, hrep⟩
    exact (gAdicFinsetRep_mem_iff_digit_ne_zero hg hrep j).mp hj

/-- Disjoint digit-position sets induce disjoint $\mathcal{G}$-adic sets. -/
theorem disjoint_gAdicSet_of_disjoint {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {W₁ W₂ : Set ℕ}
    (hdisj : Disjoint W₁ W₂) : Disjoint (gAdicSet g W₁) (gAdicSet g W₂) := by
  rw [Set.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨_, h₁⟩ := (mem_gAdicSet_iff_digit hg).mp hn₁
  obtain ⟨F₂, hFW₂, x₂, hrep₂⟩ := hn₂
  obtain ⟨j₀, hj₀⟩ := hrep₂.1
  have hne : Nat.GAdic.digit g n j₀ ≠ 0 :=
    (gAdicFinsetRep_mem_iff_digit_ne_zero hg hrep₂ j₀).mp hj₀
  exact Set.disjoint_left.mp hdisj (h₁ j₀ hne) (hFW₂ hj₀)

/-- A partition $\mathcal{W} = (W_i)_{i=0}^{h-1}$ of `ℕ` is a sequence of nonempty pairwise
disjoint sets covering `ℕ`. -/
def IsPartition (h : ℕ) (W : Fin h → Set ℕ) : Prop :=
  (∀ i, (W i).Nonempty) ∧ Pairwise (Function.onFun Disjoint W) ∧ (⋃ i, W i) = Set.univ

/-- Definitional unfolding of `IsPartition`. -/
theorem isPartition_def (h : ℕ) (W : Fin h → Set ℕ) :
    IsPartition h W ↔
      (∀ i, (W i).Nonempty) ∧ Pairwise (Function.onFun Disjoint W) ∧ (⋃ i, W i) = Set.univ :=
  Iff.rfl

/-- Characterization of `IsPartition`. -/
theorem isPartition_iff {h : ℕ} {W : Fin h → Set ℕ} :
    IsPartition h W ↔
      (∀ i, (W i).Nonempty) ∧ Pairwise (Function.onFun Disjoint W) ∧ (⋃ i, W i) = Set.univ :=
  Iff.rfl

/-- Each part `W i` of a partition `IsPartition h W` is nonempty. -/
theorem IsPartition.nonempty {h : ℕ} {W : Fin h → Set ℕ} (hW : IsPartition h W) (i : Fin h) :
    (W i).Nonempty :=
  hW.1 i

/-- Distinct parts of a partition `IsPartition h W` are pairwise disjoint. -/
theorem IsPartition.pairwise_disjoint {h : ℕ} {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    Pairwise (Function.onFun Disjoint W) :=
  hW.2.1

/-- Any two distinct parts `W i`, `W j` (`i ≠ j`) of a partition are disjoint. -/
theorem IsPartition.disjoint {h : ℕ} {W : Fin h → Set ℕ} (hW : IsPartition h W)
    {i j : Fin h} (hij : i ≠ j) : Disjoint (W i) (W j) :=
  hW.2.1 hij

/-- The parts of a partition `IsPartition h W` cover `Set.univ`. -/
theorem IsPartition.iUnion_eq {h : ℕ} {W : Fin h → Set ℕ} (hW : IsPartition h W) :
    (⋃ i, W i) = Set.univ :=
  hW.2.2

/-- Every `j : ℕ` lies in a unique part `W i` of a partition `IsPartition h W`. -/
theorem IsPartition.existsUnique_mem {h : ℕ} {W : Fin h → Set ℕ} (hW : IsPartition h W) (j : ℕ) :
    ∃! i : Fin h, j ∈ W i := by
  have hj : j ∈ ⋃ i, W i := hW.iUnion_eq.symm ▸ Set.mem_univ j
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hj
  refine ⟨i, hi, fun i' hi' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hW.disjoint hne) hi' hi

/-- The $\mathcal{G}$-adic partition basis $A_{\mathcal{G}}(\mathcal{W}) =
\bigcup_{i=0}^{h-1} A_{\mathcal{G}}(W_i)$. -/
def gAdicPartitionBasis (g : ℕ → ℕ) {h : ℕ} (W : Fin h → Set ℕ) : Set ℕ :=
  ⋃ i, gAdicSet g (W i)

/-- Definitional unfolding of `gAdicPartitionBasis`. -/
theorem gAdicPartitionBasis_def (g : ℕ → ℕ) {h : ℕ} (W : Fin h → Set ℕ) :
    gAdicPartitionBasis g W = ⋃ i, gAdicSet g (W i) :=
  rfl

/-- Membership characterization of `gAdicPartitionBasis`. -/
@[simp, grind =]
theorem mem_gAdicPartitionBasis_iff {g : ℕ → ℕ} {h : ℕ} {W : Fin h → Set ℕ} {n : ℕ} :
    n ∈ gAdicPartitionBasis g W ↔ ∃ i : Fin h, n ∈ gAdicSet g (W i) :=
  Set.mem_iUnion

/-- Every element of `gAdicPartitionBasis g W` is strictly positive when `g` is
$\mathcal{G}$-adic. -/
theorem pos_of_mem_gAdicPartitionBasis {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h : ℕ}
    {W : Fin h → Set ℕ} {n : ℕ} (hn : n ∈ gAdicPartitionBasis g W) : 0 < n := by
  obtain ⟨_, hi⟩ := mem_gAdicPartitionBasis_iff.mp hn
  exact pos_of_mem_gAdicSet hg hi

/-- Zero never belongs to `gAdicPartitionBasis g W` for a $\mathcal{G}$-adic sequence `g`. -/
theorem zero_notMem_gAdicPartitionBasis {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h : ℕ}
    (W : Fin h → Set ℕ) : 0 ∉ gAdicPartitionBasis g W := by
  simp [zero_notMem_gAdicSet hg]

/-- `1 = 1 * g 0` belongs to `gAdicPartitionBasis g W` whenever `⋃ i, W i = Set.univ`. -/
theorem one_mem_gAdicPartitionBasis {g : ℕ → ℕ} (hg : Nat.GAdic.IsSeq g) {h : ℕ}
    {W : Fin h → Set ℕ} (hcov : (⋃ i, W i) = Set.univ) : 1 ∈ gAdicPartitionBasis g W := by
  have h0 : (0 : ℕ) ∈ ⋃ i, W i := hcov.symm ▸ Set.mem_univ 0
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h0
  refine mem_gAdicPartitionBasis_iff.mpr ⟨i, ?_⟩
  simpa only [hg.2.1] using g_mem_gAdicSet hg hi

end GAdicSetsAndPartitions

end Papers.arxiv_2006_14562
