module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Wu, Jingming Zhu, Taras Radul, "On
   metric spaces with given transfinite asymptotic dimensions", arXiv:2007.07416v4,
   https://arxiv.org/abs/2007.07416. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.BorstOrdinal
public import PaperLib.Topology.Coarse.TransfiniteDimension
public import Mathlib.Data.Finset.Sort

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Family

/-!
# Countable-Rank Borst Families `S_ξ` and `S_ξ[L]`

This module formalizes Section 3.1 (definitions and basic structural properties) and the shifted
family `S_ξ[L]` of Section 3.2 of Wu--Zhu--Radul (`arXiv:2007.07416v4`), constructing for every
countable ordinal `ξ < ω₁` an inclusive family `familyS ξ : Set (Finset ℕ+)` of nonempty finite
subsets of `ℕ+` and its shifted image `shiftedFamilyS ξ : Set (Finset ℕ)` under `n ↦ (n : ℕ) + 2`.

## Main declarations

- `Papers.arxiv_2007_07416.fundamentalSeq`: canonical fundamental sequence `ζ_i(α)` (`i : ℕ+`)
  for countable limit ordinals `α < ω₁` such that `ζ_i(α)` is `0` or a limit ordinal,
  `i ↦ ζ_i(α) + i` is strictly increasing with supremum `α`, and `ζ_i(β + ω) = β` whenever
  `β < ω₁` is `0` or a limit ordinal.
- `Papers.arxiv_2007_07416.nthOrMax`, `Papers.arxiv_2007_07416.tailDrop`,
  `Papers.arxiv_2007_07416.FinsetPointwiseLE`: sorted-index threshold `i(τ, n)`, tail family
  `K(τ, n)`, and pointwise cardinality-preserving order `σ ≤ τ` on finsets.
- `Papers.arxiv_2007_07416.familyS`, `Papers.arxiv_2007_07416.shiftedFamilyS`: inductive
  families `S_ξ` (`⊆ Fin ℕ+`) and `S_ξ[L]` (`⊆ Fin ℕ`).
- `Papers.arxiv_2007_07416.remarkadd_finite`, `Papers.arxiv_2007_07416.remarkadd_infinite`,
  `Papers.arxiv_2007_07416.not_mem_familyS_one_one_two`,
  `Papers.arxiv_2007_07416.remarkadd_cons`: finite and infinite cardinality bounds (including
  the finite `n = 1` boundary witness `({1, 2} : Finset ℕ+) ∉ familyS 1`) and prepending
  closure (Remark 3.2).

## Source correspondence

- `main.tex` (`arXiv:2007.07416v4`), Section 3.1 (`280–311`) and Section 3.2 (`540–541`).
- Remark 3.2: `Papers.arxiv_2007_07416.remarkadd_infinite`,
  `Papers.arxiv_2007_07416.remarkadd_finite`, `Papers.arxiv_2007_07416.remarkadd_cons`,
  `Papers.arxiv_2007_07416.not_mem_familyS_one_one_two`.

## Formalization notes

- In Remark 3.2 (first bullet), the claim `σ ∈ S_ξ` whenever `|σ| ≤ n(ξ) + 1` holds for all
  infinite ordinals `ξ ≥ ω`, whereas for finite `ξ = n` the definition gives
  `S_n = {σ ∈ Fin ℕ+ | |σ| ≤ n}` (witnessed by `not_mem_familyS_one_one_two`).
-/

@[expose] public section

open Ordinal Cardinal Order Set

namespace Papers.arxiv_2007_07416

/-! ### 1. Countable Ordinal Arithmetic & Fundamental Sequences -/

/-- Sum of two countable ordinals is countable. -/
theorem add_lt_omega_one {a b : Ordinal.{0}} (ha : a < ω₁) (hb : b < ω₁) :
    a + b < ω₁ := by
  rw [← (isInitial_omega 1).ord_card, Cardinal.lt_ord, Ordinal.card_add]
  rw [← (isInitial_omega 1).ord_card, Cardinal.lt_ord] at ha hb
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) ha hb

/-- Adding a natural number to a countable ordinal stays below `ω₁`. -/
theorem add_natCast_lt_omega_one {a : Ordinal.{0}} (ha : a < ω₁) (n : ℕ) :
    a + (n : Ordinal.{0}) < ω₁ :=
  add_lt_omega_one ha ((Ordinal.natCast_lt_omega0 n).trans Ordinal.omega0_lt_omega_one)

private lemma div_omega0_le (α : Ordinal.{0}) : α / ω ≤ α :=
  (Ordinal.le_mul_right (α / ω) Ordinal.omega0_pos).trans (Ordinal.mul_div_le α ω)

private lemma div_omega0_pos_of_isSuccLimit {α : Ordinal.{0}} (hlim : IsSuccLimit α) :
    0 < α / ω := by
  obtain ⟨q, hq⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 hlim.isSuccPrelimit
  have hqpos : 0 < q := by
    by_contra hle
    have hq0 : q = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
    rw [hq0, mul_zero] at hq
    exact hlim.ne_bot hq
  rw [hq, Ordinal.mul_div_cancel _ Ordinal.omega0_ne_zero]
  exact hqpos

private noncomputable def cofEnum (α : Ordinal.{0}) (hlim : IsSuccLimit α) (hα : α < ω₁) :
    ℕ → Ordinal.{0} :=
  let hdiv_lt : α / ω < ω₁ := (div_omega0_le α).trans_lt hα
  let hcount : (Set.Iio (α / ω)).Countable := Cardinal.countable_Iio_of_lt_omega_one hdiv_lt
  let hne : (Set.Iio (α / ω)).Nonempty :=
    ⟨0, Set.mem_Iio.2 (div_omega0_pos_of_isSuccLimit hlim)⟩
  Classical.choose (hcount.exists_eq_range hne)

private lemma range_cofEnum {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁) :
    Set.Iio (α / ω) = Set.range (cofEnum α hlim hα) := by
  let hdiv_lt : α / ω < ω₁ := (div_omega0_le α).trans_lt hα
  let hcount : (Set.Iio (α / ω)).Countable := Cardinal.countable_Iio_of_lt_omega_one hdiv_lt
  let hne : (Set.Iio (α / ω)).Nonempty :=
    ⟨0, Set.mem_Iio.2 (div_omega0_pos_of_isSuccLimit hlim)⟩
  exact Classical.choose_spec (hcount.exists_eq_range hne)

private lemma cofEnum_lt {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁) (n : ℕ) :
    cofEnum α hlim hα n < α / ω := by
  have hmem : cofEnum α hlim hα n ∈ Set.range (cofEnum α hlim hα) := Set.mem_range_self n
  rw [← range_cofEnum hlim hα, Set.mem_Iio] at hmem; exact hmem

private noncomputable def cofSeq (α : Ordinal.{0}) (hlim : IsSuccLimit α) (hα : α < ω₁) :
    ℕ → Ordinal.{0}
  | 0 => cofEnum α hlim hα 0
  | n + 1 => max (cofSeq α hlim hα n + 1) (cofEnum α hlim hα (n + 1))

private lemma cofSeq_strictMono {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁) :
    StrictMono (cofSeq α hlim hα) :=
  strictMono_nat_of_lt_succ fun n ↦
    (Order.lt_succ (cofSeq α hlim hα n)).trans_le (le_max_left _ _)

private lemma cofEnum_le_cofSeq {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁) :
    ∀ n : ℕ, cofEnum α hlim hα n ≤ cofSeq α hlim hα n
  | 0 => le_rfl
  | n + 1 => le_max_right _ (cofEnum α hlim hα (n + 1))

private lemma cofSeq_lt {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁)
    (hq : IsSuccLimit (α / ω)) (n : ℕ) : cofSeq α hlim hα n < α / ω := by
  induction n with
  | zero => exact cofEnum_lt hlim hα 0
  | succ k ih => exact max_lt (hq.succ_lt ih) (cofEnum_lt hlim hα (k + 1))

/-- Canonical fundamental sequence `ζ_i(α)` (`i : ℕ+`) for countable limit ordinals `α < ω₁`:
returns `β` when `α = β + ω` with `IsSuccPrelimit β`, and returns `ω * q_i` with `q_i` strictly
increasing and cofinal in `α / ω` when `IsSuccLimit (α / ω)`. Defaults to `0` off countable
limit ordinals. -/
@[no_expose]
noncomputable def fundamentalSeq (α : Ordinal.{0}) (i : ℕ+) : Ordinal.{0} :=
  @dite _ (IsSuccLimit α ∧ α < ω₁) (Classical.propDecidable _)
    (fun h ↦
      @ite _ (IsSuccLimit (α / ω)) (Classical.propDecidable _)
        (ω * cofSeq α h.1 h.2 i.natPred)
        (ω * (α / ω).pred))
    (fun _ ↦ 0)

/-- Every value `fundamentalSeq α i` is a prelimit ordinal (zero or a limit ordinal). -/
theorem isSuccPrelimit_fundamentalSeq (α : Ordinal.{0}) (i : ℕ+) :
    IsSuccPrelimit (fundamentalSeq α i) := by
  classical
  rw [fundamentalSeq]
  split_ifs
  · exact Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0
  · exact Ordinal.isSuccPrelimit_mul_left Ordinal.isSuccLimit_omega0
  · exact isSuccPrelimit_zero

/-- Every value `fundamentalSeq α i` is either `0` or a limit ordinal. -/
theorem fundamentalSeq_eq_zero_or_isSuccLimit (α : Ordinal.{0}) (i : ℕ+) :
    fundamentalSeq α i = 0 ∨ IsSuccLimit (fundamentalSeq α i) := by
  rw [or_iff_not_imp_left]; intro hne
  exact isSuccLimit_iff_of_orderBot.2 ⟨hne, isSuccPrelimit_fundamentalSeq α i⟩

/-- `fundamentalSeq α` is monotone in `i : ℕ+`. -/
theorem fundamentalSeq_mono (α : Ordinal.{0}) : Monotone (fundamentalSeq α) := by
  classical
  intro i j hij
  simp only [fundamentalSeq]
  split_ifs with h hq
  · exact mul_le_mul_right ((cofSeq_strictMono h.1 h.2).monotone (PNat.natPred_le_natPred.2 hij)) ω
  · exact le_rfl
  · exact le_rfl

/-- For every ordinal `α`, `i ↦ fundamentalSeq α i + i` is strictly increasing on `ℕ+`. -/
theorem fundamentalSeq_add_strictMono (α : Ordinal.{0}) :
    StrictMono (fun i : ℕ+ ↦ fundamentalSeq α i + (i : Ordinal.{0})) := by
  intro i j hij
  calc
    fundamentalSeq α i + (i : Ordinal.{0})
        ≤ fundamentalSeq α j + (i : Ordinal.{0}) :=
      add_le_add_left (fundamentalSeq_mono α hij.le) _
    _ < fundamentalSeq α j + (j : Ordinal.{0}) :=
      add_lt_add_right (Nat.cast_lt.2 ((PNat.coe_lt_coe i j).2 hij)) _

/-- For any countable limit ordinal `α < ω₁` and `i : ℕ+`, `fundamentalSeq α i + i < α`. -/
theorem fundamentalSeq_add_lt {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁)
    (i : ℕ+) : fundamentalSeq α i + (i : Ordinal.{0}) < α := by
  classical
  have hdvd : ω ∣ α := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 hlim.isSuccPrelimit
  have hmul : ω * (α / ω) = α := Ordinal.div_mul_cancel Ordinal.omega0_ne_zero hdvd
  rw [fundamentalSeq, dite_eq_left ⟨hlim, hα⟩]
  split_ifs with hq
  · have hstep : cofSeq α hlim hα i.natPred + 1 ≤ α / ω :=
      Order.succ_le_of_lt (cofSeq_lt hlim hα hq i.natPred)
    calc
      ω * cofSeq α hlim hα i.natPred + (i : Ordinal.{0})
          < ω * cofSeq α hlim hα i.natPred + ω :=
        add_lt_add_right (Ordinal.natCast_lt_omega0 (i : ℕ)) _
      _ = ω * (cofSeq α hlim hα i.natPred + 1) := by rw [mul_add, mul_one]
      _ ≤ ω * (α / ω) := mul_le_mul_right hstep ω
      _ = α := hmul
  · have hnotpre : ¬ IsSuccPrelimit (α / ω) := fun hpre ↦
      hq (isSuccLimit_iff_of_orderBot.2 ⟨(div_omega0_pos_of_isSuccLimit hlim).ne', hpre⟩)
    have hsp : (α / ω).pred + 1 = α / ω := by
      simpa [Order.succ_eq_add_one] using Ordinal.succ_pred_eq_iff_not_isSuccPrelimit.2 hnotpre
    calc
      ω * (α / ω).pred + (i : Ordinal.{0})
          < ω * (α / ω).pred + ω :=
        add_lt_add_right (Ordinal.natCast_lt_omega0 (i : ℕ)) _
      _ = ω * ((α / ω).pred + 1) := by rw [mul_add, mul_one]
      _ = ω * (α / ω) := by rw [hsp]
      _ = α := hmul

/-- For any countable limit ordinal `α < ω₁` and `i : ℕ+`, `fundamentalSeq α i < α`. -/
theorem fundamentalSeq_lt {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁) (i : ℕ+) :
    fundamentalSeq α i < α := le_self_add.trans_lt (fundamentalSeq_add_lt hlim hα i)

/-- If `α < ω₁`, then `fundamentalSeq α i < ω₁` for every `i : ℕ+`. -/
theorem fundamentalSeq_lt_omega_one {α : Ordinal.{0}} (hα : α < ω₁) (i : ℕ+) :
    fundamentalSeq α i < ω₁ := by
  by_cases hlim : IsSuccLimit α
  · exact (fundamentalSeq_lt hlim hα i).trans hα
  · rw [fundamentalSeq, dite_eq_right (fun h ↦ hlim h.1)]; exact Ordinal.omega_pos 1

/-- For any countable limit ordinal `α < ω₁`, `⨆ i : ℕ+, (fundamentalSeq α i + i) = α`. -/
theorem iSup_fundamentalSeq_add {α : Ordinal.{0}} (hlim : IsSuccLimit α) (hα : α < ω₁) :
    ⨆ i : ℕ+, (fundamentalSeq α i + (i : Ordinal.{0})) = α := by
  classical
  apply le_antisymm (Ordinal.iSup_le fun i ↦ (fundamentalSeq_add_lt hlim hα i).le)
  refine le_of_forall_lt fun η hη ↦ ?_
  rw [Ordinal.lt_iSup_iff]
  have hdvd : ω ∣ α := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 hlim.isSuccPrelimit
  have hmul : ω * (α / ω) = α := Ordinal.div_mul_cancel Ordinal.omega0_ne_zero hdvd
  by_cases hq : IsSuccLimit (α / ω)
  · have hη_div : η / ω < α / ω := by
      rw [← Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero, hmul]; exact hη
    have hmem : η / ω + 1 ∈ Set.range (cofEnum α hlim hα) := by
      rw [← range_cofEnum hlim hα, Set.mem_Iio]; exact hq.succ_lt hη_div
    obtain ⟨n, hn⟩ := hmem
    refine ⟨(n + 1).succPNat, ?_⟩
    dsimp only [fundamentalSeq]; rw [dite_eq_left ⟨hlim, hα⟩, ite_eq_left hq]
    have hnatPred : (n + 1).succPNat.natPred = n + 1 := rfl; rw [hnatPred]
    have hle : η / ω + 1 < cofSeq α hlim hα (n + 1) :=
      (hn.symm.trans_le (cofEnum_le_cofSeq hlim hα n)).trans_lt
        (cofSeq_strictMono hlim hα (Nat.lt_succ_self n))
    have hη_lt : η < ω * (η / ω + 1) := by
      rw [mul_add, mul_one]; exact Ordinal.lt_mul_div_add η Ordinal.omega0_ne_zero
    exact (hη_lt.trans (mul_lt_mul_of_pos_left hle Ordinal.omega0_pos)).trans_le le_self_add
  · have hnotpre : ¬ IsSuccPrelimit (α / ω) := fun hpre ↦
      hq (isSuccLimit_iff_of_orderBot.2 ⟨(div_omega0_pos_of_isSuccLimit hlim).ne', hpre⟩)
    have hsp : succ (α / ω).pred = α / ω :=
      Ordinal.succ_pred_eq_iff_not_isSuccPrelimit.2 hnotpre
    have hα_eq : ω * (α / ω).pred + ω = α := by rw [← Ordinal.mul_succ, hsp, hmul]
    rw [← hα_eq, Ordinal.lt_add_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0] at hη
    obtain ⟨d, hd, hηd⟩ := hη; obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hd
    refine ⟨m.succPNat, ?_⟩
    dsimp only [fundamentalSeq]; rw [dite_eq_left ⟨hlim, hα⟩, ite_eq_right hq]
    exact hηd.trans (add_lt_add_right (Nat.cast_lt.2 (Nat.lt_succ_self m)) _)

/-- When `α = β + ω` with `β < ω₁` zero or a limit ordinal, `fundamentalSeq (β + ω) i = β`
for every `i : ℕ+`. -/
@[simp]
theorem fundamentalSeq_add_omega0 {β : Ordinal.{0}} (hβ : IsSuccPrelimit β) (hβlt : β < ω₁)
    (i : ℕ+) : fundamentalSeq (β + ω) i = β := by
  classical
  obtain ⟨q, rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 hβ
  have hlim : IsSuccLimit (ω * q + ω) := Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0
  have hlt : ω * q + ω < ω₁ := add_lt_omega_one hβlt Ordinal.omega0_lt_omega_one
  have hdiv : (ω * q + ω) / ω = q + 1 := by
    rw [Ordinal.mul_add_div q Ordinal.omega0_ne_zero ω, Ordinal.div_self Ordinal.omega0_ne_zero]
  have hnotlim : ¬ IsSuccLimit ((ω * q + ω) / ω) := by rw [hdiv]; simp
  rw [fundamentalSeq, dite_eq_left ⟨hlim, hlt⟩, ite_eq_right hnotlim, hdiv, Ordinal.pred_add_one]

/-- On `ω`, `fundamentalSeq ω i = 0` for every `i : ℕ+`. -/
@[simp]
theorem fundamentalSeq_omega0 (i : ℕ+) : fundamentalSeq ω i = 0 := by
  simpa using fundamentalSeq_add_omega0 isSuccPrelimit_zero (Ordinal.omega_pos 1) i

/-! ### 2. Sorted Finset Indexing `nthOrMax`, `tailDrop`, and `FinsetPointwiseLE` -/

/-- The `n`-th smallest element `i(τ, n) = k_{\min(n, s)}` of a nonempty finset
`τ = {k_0 < ⋯ < k_s}`, defaulting to `⊥` when `τ = ∅`. -/
def nthOrMax {α : Type*} [LinearOrder α] [OrderBot α] (τ : Finset α) (n : ℕ) : α :=
  if h : τ.Nonempty then
    τ.orderEmbOfFin rfl ⟨min n (τ.card - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩
  else
    ⊥

/-- Definitional unfolding of `nthOrMax`. -/
theorem nthOrMax_def {α : Type*} [LinearOrder α] [OrderBot α] (τ : Finset α) (n : ℕ) :
    nthOrMax τ n =
      if h : τ.Nonempty then
        τ.orderEmbOfFin rfl ⟨min n (τ.card - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩
      else
        ⊥ := rfl

/-- The tail finset `K(τ, n) = {k_{n+1}, ..., k_s}` obtained by dropping the smallest `n + 1`
elements of `τ` (empty when `τ.card ≤ n + 1`). -/
def tailDrop {α : Type*} [LinearOrder α] (τ : Finset α) (n : ℕ) : Finset α :=
  if h : τ.Nonempty then
    let i0 : α := τ.orderEmbOfFin rfl ⟨min n (τ.card - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩
    τ.filter (i0 < ·)
  else
    ∅

/-- Definitional unfolding of `tailDrop`. -/
theorem tailDrop_def {α : Type*} [LinearOrder α] (τ : Finset α) (n : ℕ) :
    tailDrop τ n =
      if h : τ.Nonempty then
        let i0 : α := τ.orderEmbOfFin rfl ⟨min n (τ.card - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩
        τ.filter (i0 < ·)
      else
        ∅ := rfl

@[simp]
theorem nthOrMax_empty {α : Type*} [LinearOrder α] [OrderBot α] (n : ℕ) :
    nthOrMax (∅ : Finset α) n = ⊥ := by simp [nthOrMax]

@[simp]
theorem tailDrop_empty {α : Type*} [LinearOrder α] (n : ℕ) :
    tailDrop (∅ : Finset α) n = ∅ := by simp [tailDrop]

/-- When `n < τ.card`, `nthOrMax τ n` equals the `n`-th order-embedded element of `τ`. -/
theorem nthOrMax_eq_orderEmbOfFin {α : Type*} [LinearOrder α] [OrderBot α] {τ : Finset α}
    (h : τ.Nonempty) (n : ℕ) (hn : n < τ.card) :
    nthOrMax τ n = τ.orderEmbOfFin rfl ⟨n, hn⟩ := by
  rw [nthOrMax, dite_eq_left h]
  congr 1; exact Fin.ext (min_eq_left (Nat.le_sub_one_of_lt hn))

/-- When `τ.card - 1 ≤ n`, `nthOrMax τ n` equals `τ.max' h`. -/
theorem nthOrMax_eq_max' {α : Type*} [LinearOrder α] [OrderBot α] {τ : Finset α}
    (h : τ.Nonempty) (n : ℕ) (hn : τ.card - 1 ≤ n) :
    nthOrMax τ n = τ.max' h := by
  rw [nthOrMax, dite_eq_left h]
  have heq : (⟨min n (τ.card - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩ :
      Fin τ.card) = ⟨τ.card - 1, Nat.sub_lt h.card_pos Nat.one_pos⟩ :=
    Fin.ext (min_eq_right hn)
  rw [heq, Finset.orderEmbOfFin_last rfl h.card_pos]

/-- `nthOrMax τ n` belongs to `τ` whenever `τ` is nonempty. -/
theorem nthOrMax_mem {α : Type*} [LinearOrder α] [OrderBot α] {τ : Finset α}
    (h : τ.Nonempty) (n : ℕ) : nthOrMax τ n ∈ τ := by
  rw [nthOrMax, dite_eq_left h]; exact Finset.orderEmbOfFin_mem τ rfl _

/-- Membership characterization of `tailDrop τ n` for nonempty `τ`. -/
theorem mem_tailDrop_iff {α : Type*} [LinearOrder α] [OrderBot α] {τ : Finset α}
    (h : τ.Nonempty) (n : ℕ) (x : α) :
    x ∈ tailDrop τ n ↔ x ∈ τ ∧ nthOrMax τ n < x := by
  rw [tailDrop, dite_eq_left h, Finset.mem_filter, nthOrMax, dite_eq_left h]

/-- Every element of `tailDrop τ n` belongs to `τ`. -/
theorem tailDrop_subset {α : Type*} [LinearOrder α] (τ : Finset α) (n : ℕ) :
    tailDrop τ n ⊆ τ := by
  rw [tailDrop]; split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

/-- `tailDrop τ n` is empty if and only if `τ.card ≤ n + 1`. -/
@[simp]
theorem tailDrop_eq_empty_iff {α : Type*} [LinearOrder α] (τ : Finset α) (n : ℕ) :
    tailDrop τ n = ∅ ↔ τ.card ≤ n + 1 := by
  rw [tailDrop]
  split_ifs with h
  · constructor
    · intro hempty; by_contra hlt; push Not at hlt
      have hn : n < τ.card := Nat.lt_of_succ_lt hlt
      have hlt_emb : τ.orderEmbOfFin rfl ⟨min n (τ.card - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩ <
          τ.orderEmbOfFin rfl ⟨n + 1, hlt⟩ := by
        apply (τ.orderEmbOfFin rfl).strictMono
        rw [Fin.mk_lt_mk, min_eq_left (Nat.le_sub_one_of_lt hn)]; exact Nat.lt_succ_self n
      have hmem : τ.orderEmbOfFin rfl ⟨n + 1, hlt⟩ ∈
          τ.filter (τ.orderEmbOfFin rfl ⟨min n (τ.card - 1),
            Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩ < ·) :=
        Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem τ rfl _, hlt_emb⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    · intro hle
      have heq : (⟨min n (τ.card - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h.card_pos Nat.one_pos)⟩ :
          Fin τ.card) = ⟨τ.card - 1, Nat.sub_lt h.card_pos Nat.one_pos⟩ :=
        Fin.ext (min_eq_right (Nat.sub_le_of_le_add hle))
      rw [Finset.filter_eq_empty_iff]
      intro x hx; rw [heq, Finset.orderEmbOfFin_last rfl h.card_pos, not_lt]
      exact Finset.le_max' τ x hx
  · rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp

/-- `tailDrop τ n` is nonempty if and only if `n + 1 < τ.card`. -/
theorem tailDrop_nonempty_iff {α : Type*} [LinearOrder α] (τ : Finset α) (n : ℕ) :
    (tailDrop τ n).Nonempty ↔ n + 1 < τ.card := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, tailDrop_eq_empty_iff, not_le]

/-- `nthOrMax τ` is monotone in `n`. -/
theorem nthOrMax_mono_nat {α : Type*} [LinearOrder α] [OrderBot α] (τ : Finset α) {n m : ℕ}
    (hnm : n ≤ m) : nthOrMax τ n ≤ nthOrMax τ m := by
  rw [nthOrMax, nthOrMax]
  split_ifs with h
  · exact (τ.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (min_le_min hnm le_rfl))
  · exact le_rfl

/-- `tailDrop τ` is antitone in `n`. -/
theorem tailDrop_anti_nat {α : Type*} [LinearOrder α] [OrderBot α] (τ : Finset α) {n m : ℕ}
    (hnm : n ≤ m) : tailDrop τ m ⊆ tailDrop τ n := by
  by_cases hτ : τ.Nonempty
  · intro x hx; rw [mem_tailDrop_iff hτ] at hx ⊢
    exact ⟨hx.1, (nthOrMax_mono_nat τ hnm).trans_lt hx.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hτ; subst hτ; simp

private lemma orderEmbOfFin_le_of_subset {α : Type*} [LinearOrder α] {τ σ : Finset α}
    (hsub : τ ⊆ σ) (i : ℕ) (hiτ : i < τ.card) (hiσ : i < σ.card) :
    σ.orderEmbOfFin rfl ⟨i, hiσ⟩ ≤ τ.orderEmbOfFin rfl ⟨i, hiτ⟩ := by
  classical
  let f : Fin (i + 1) → σ := fun j ↦
    ⟨τ.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hiτ⟩, hsub (Finset.orderEmbOfFin_mem τ rfl _)⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have := congrArg Subtype.val hab
    simp only [f, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff] at this; exact Fin.ext this
  let x : α := τ.orderEmbOfFin rfl ⟨i, hiτ⟩
  have hcard : i + 1 ≤ (σ.filter (· ≤ x)).card := by
    have hmap : (Finset.univ : Finset (Fin (i + 1))).image (fun j ↦ (f j).1) ⊆
        σ.filter (· ≤ x) := by
      intro y hy; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_filter.2 ⟨(f j).2, ?_⟩
      exact (τ.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (Nat.le_of_lt_succ j.2))
    calc
      i + 1 = (Finset.univ : Finset (Fin (i + 1))).card := (Finset.card_fin _).symm
      _ = ((Finset.univ : Finset (Fin (i + 1))).image (fun j ↦ (f j).1)).card :=
        (Finset.card_image_of_injective _ (fun a b h ↦ hf_inj (Subtype.ext h))).symm
      _ ≤ (σ.filter (· ≤ x)).card := Finset.card_le_card hmap
  by_contra hlt; push Not at hlt
  have hsub_lt : σ.filter (· ≤ x) ⊆
      (Finset.univ : Finset (Fin i)).image (fun j ↦ σ.orderEmbOfFin rfl ⟨j.1, j.2.trans hiσ⟩) := by
    intro y hy; rw [Finset.mem_filter] at hy
    have hy_mem : y ∈ Set.range (σ.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hy.1
    obtain ⟨j, rfl⟩ := hy_mem
    have hj_lt : (j : ℕ) < i := by
      by_contra hge
      have hmono := (σ.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 (not_lt.1 hge) : ⟨i, hiσ⟩ ≤ j)
      exact (hlt.trans_le hmono).not_ge hy.2
    exact Finset.mem_image.2 ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, rfl⟩
  have hle_i : (σ.filter (· ≤ x)).card ≤ i :=
    (Finset.card_le_card hsub_lt).trans (Finset.card_image_le.trans (by simp))
  exact Nat.not_succ_le_self i (hcard.trans hle_i)

/-- If `τ ⊆ σ` and `n < τ.card`, then `nthOrMax σ n ≤ nthOrMax τ n`. -/
theorem nthOrMax_antitone_subset {α : Type*} [LinearOrder α] [OrderBot α] {τ σ : Finset α}
    (hsub : τ ⊆ σ) (n : ℕ) (hn : n < τ.card) : nthOrMax σ n ≤ nthOrMax τ n := by
  have hτ : τ.Nonempty := Finset.card_pos.1 (Nat.zero_lt_of_lt hn)
  have hσ : σ.Nonempty := hτ.mono hsub
  have hnσ : n < σ.card := hn.trans_le (Finset.card_le_card hsub)
  rw [nthOrMax_eq_orderEmbOfFin hσ n hnσ, nthOrMax_eq_orderEmbOfFin hτ n hn]
  exact orderEmbOfFin_le_of_subset hsub n hn hnσ

/-- `tailDrop · n` is monotone under finset inclusion `τ ⊆ σ`. -/
theorem tailDrop_mono_subset {α : Type*} [LinearOrder α] [OrderBot α] {τ σ : Finset α}
    (hsub : τ ⊆ σ) (n : ℕ) : tailDrop τ n ⊆ tailDrop σ n := by
  by_cases hcard : τ.card ≤ n + 1
  · rw [(tailDrop_eq_empty_iff τ n).2 hcard]; exact Finset.empty_subset _
  · have hlt : n + 1 < τ.card := not_le.1 hcard
    have hn : n < τ.card := Nat.lt_of_succ_lt hlt
    have hτ : τ.Nonempty := Finset.card_pos.1 (Nat.zero_lt_of_lt hn)
    have hσ : σ.Nonempty := hτ.mono hsub
    intro x hx; rw [mem_tailDrop_iff hτ] at hx; rw [mem_tailDrop_iff hσ]
    exact ⟨hsub hx.1, (nthOrMax_antitone_subset hsub n hn).trans_lt hx.2⟩

private lemma orderEmbOfFin_insert_lt_min' {α : Type*} [LinearOrder α] {τ σ : Finset α}
    (hτ : τ.Nonempty) {l : α} (hl : l < τ.min' hτ)
    (hmem : ∀ x, x ∈ σ ↔ x = l ∨ x ∈ τ) (hcard : σ.card = τ.card + 1) :
    (σ.orderEmbOfFin hcard : Fin (τ.card + 1) → α) = Fin.cons l (τ.orderEmbOfFin rfl) := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun i ↦ ?_) ?_
  · refine Fin.cases (by simp [(hmem l).2 (Or.inl rfl)])
      (fun j ↦ by simp [(hmem _).2 (Or.inr (Finset.orderEmbOfFin_mem τ rfl j))]) i
  · intro i j hij
    refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
    · refine Fin.cases (fun h0 ↦ (lt_irrefl _ h0).elim) (fun j' _ ↦ ?_) j hij
      simpa using hl.trans_le (Finset.min'_le _ _ (Finset.orderEmbOfFin_mem τ rfl j'))
    · refine Fin.cases (fun h0 ↦ (Nat.not_lt_zero _ (Fin.mk_lt_mk.1 h0)).elim)
        (fun j' hij' ↦ ?_) j hij
      simp only [Fin.cons_succ]
      exact (τ.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.1 hij')

/-- Inserting a new strict minimum `l < τ.min' hτ` sets `nthOrMax (insert l τ) 0 = l`. -/
theorem nthOrMax_insert_lt_min'_zero {τ : Finset ℕ+} (hτ : τ.Nonempty)
    {l : ℕ+} (hl : l < τ.min' hτ) : nthOrMax (insert l τ) 0 = l := by
  have hins : (insert l τ).Nonempty := ⟨l, Finset.mem_insert_self l τ⟩
  rw [nthOrMax_eq_orderEmbOfFin hins 0 hins.card_pos,
    Finset.orderEmbOfFin_zero rfl hins.card_pos]
  apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self l τ))
  refine (Finset.le_min'_iff (insert l τ) hins).2 fun y hy ↦ ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact le_rfl
  · exact hl.le.trans (Finset.min'_le _ _ hy)

/-- Inserting a new strict minimum `l < τ.min' hτ` gives `tailDrop (insert l τ) 0 = τ`. -/
theorem tailDrop_insert_lt_min'_zero {τ : Finset ℕ+} (hτ : τ.Nonempty)
    {l : ℕ+} (hl : l < τ.min' hτ) : tailDrop (insert l τ) 0 = τ := by
  have hins : (insert l τ).Nonempty := ⟨l, Finset.mem_insert_self l τ⟩
  ext x
  rw [mem_tailDrop_iff hins, nthOrMax_insert_lt_min'_zero hτ hl, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · exact (lt_irrefl _ hlt).elim
    · exact hx
  · intro hx; exact ⟨Or.inr hx, hl.trans_le (Finset.min'_le _ _ hx)⟩

/-- Inserting a new strict minimum `l < τ.min' hτ` shifts `nthOrMax` by one index. -/
theorem nthOrMax_insert_lt_min'_succ {τ : Finset ℕ+} (hτ : τ.Nonempty) {l : ℕ+}
    (hl : l < τ.min' hτ) (n : ℕ) : nthOrMax (insert l τ) (n + 1) = nthOrMax τ n := by
  have hl_not : l ∉ τ := fun hmem ↦ hl.not_ge (Finset.min'_le _ _ hmem)
  have hcard : (insert l τ).card = τ.card + 1 := Finset.card_insert_of_notMem hl_not
  have hins : (insert l τ).Nonempty := ⟨l, Finset.mem_insert_self l τ⟩
  rw [nthOrMax, dite_eq_left hins, nthOrMax, dite_eq_left hτ]
  have hmin : min (n + 1) ((insert l τ).card - 1) = min n (τ.card - 1) + 1 := by
    have hpos : 1 ≤ τ.card := hτ.card_pos; rw [hcard]; omega
  have hi_lt : min n (τ.card - 1) < τ.card :=
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hτ.card_pos Nat.one_pos)
  have heq_idx : (⟨min (n + 1) ((insert l τ).card - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hins.card_pos Nat.one_pos)⟩ :
      Fin (insert l τ).card) = Fin.cast hcard.symm (Fin.succ ⟨min n (τ.card - 1), hi_lt⟩) := by
    ext; exact hmin
  have h_emb : ((insert l τ).orderEmbOfFin rfl)
      ⟨min (n + 1) ((insert l τ).card - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hins.card_pos Nat.one_pos)⟩ =
      ((insert l τ).orderEmbOfFin hcard) (Fin.succ ⟨min n (τ.card - 1), hi_lt⟩) := by
    rw [heq_idx]; simp [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
  rw [h_emb]
  have hfun := congrFun
    (orderEmbOfFin_insert_lt_min' hτ hl (fun x ↦ Finset.mem_insert) hcard)
    (Fin.succ ⟨min n (τ.card - 1), hi_lt⟩)
  rw [Fin.cons_succ] at hfun; exact hfun

/-- Inserting a new strict minimum `l < τ.min' hτ` shifts `tailDrop` by one index. -/
theorem tailDrop_insert_lt_min'_succ {τ : Finset ℕ+} (hτ : τ.Nonempty) {l : ℕ+}
    (hl : l < τ.min' hτ) (n : ℕ) : tailDrop (insert l τ) (n + 1) = tailDrop τ n := by
  have hins : (insert l τ).Nonempty := ⟨l, Finset.mem_insert_self l τ⟩
  ext x
  rw [mem_tailDrop_iff hins, mem_tailDrop_iff hτ, nthOrMax_insert_lt_min'_succ hτ hl n,
    Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hlt⟩
    · have hle : τ.min' hτ ≤ nthOrMax τ n := by
        rw [nthOrMax, dite_eq_left hτ]
        exact Finset.min'_le _ _ (Finset.orderEmbOfFin_mem τ rfl _)
      exact (hl.trans_le hle).not_gt hlt |>.elim
    · exact ⟨hx, hlt⟩
  · rintro ⟨hx, hlt⟩; exact ⟨Or.inr hx, hlt⟩

private lemma orderEmbOfFin_erase {α : Type*} [LinearOrder α] {τ σ : Finset α}
    {a : α} (ha : a ∈ τ) (hmem : ∀ x, x ∈ σ ↔ x ∈ τ ∧ x ≠ a)
    (hcard : τ.card = σ.card + 1) :
    let i0 : Fin (σ.card + 1) := Fin.cast hcard ((τ.orderIsoOfFin rfl).symm ⟨a, ha⟩)
    (σ.orderEmbOfFin rfl : Fin σ.card → α) =
      fun j ↦ τ.orderEmbOfFin hcard (i0.succAbove j) := by
  intro i0; symm
  refine Finset.orderEmbOfFin_unique rfl (fun j ↦ ?_) ?_
  · rw [hmem]
    refine ⟨Finset.orderEmbOfFin_mem τ hcard _, fun heq ↦ ?_⟩
    have hi0 : τ.orderEmbOfFin hcard i0 = a := by
      have h1 : τ.orderEmbOfFin hcard i0 =
          τ.orderEmbOfFin rfl ((τ.orderIsoOfFin rfl).symm ⟨a, ha⟩) := by
        rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
      rw [h1, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rw [← hi0, (τ.orderEmbOfFin hcard).eq_iff_eq] at heq
    exact i0.succAbove_ne j heq
  · exact (τ.orderEmbOfFin hcard).strictMono.comp (Fin.strictMono_succAbove i0)

/-- When `a < nthOrMax (insert a σ) n` and `0 < n`, removing `a` shifts `nthOrMax` down by one. -/
theorem nthOrMax_erase_of_lt {σ : Finset ℕ+} (hσ : σ.Nonempty) {a : ℕ+} (ha : a ∉ σ)
    {n : ℕ} (hn : 0 < n) (hlt : a < nthOrMax (insert a σ) n) :
    nthOrMax σ (n - 1) = nthOrMax (insert a σ) n := by
  have hins : (insert a σ).Nonempty := ⟨a, Finset.mem_insert_self a σ⟩
  have hcard : (insert a σ).card = σ.card + 1 := Finset.card_insert_of_notMem ha
  have hmem : ∀ x, x ∈ σ ↔ x ∈ insert a σ ∧ x ≠ a := fun x ↦ by rw [Finset.mem_insert]; aesop
  have hemb := orderEmbOfFin_erase (Finset.mem_insert_self a σ) hmem hcard
  dsimp only at hemb
  set i0 : Fin (σ.card + 1) := Fin.cast hcard
    (((insert a σ).orderIsoOfFin rfl).symm ⟨a, Finset.mem_insert_self a σ⟩)
  let idx_ins : Fin (insert a σ).card := ⟨min n ((insert a σ).card - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hins.card_pos Nat.one_pos)⟩
  let idx_σ : Fin σ.card := ⟨min (n - 1) (σ.card - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hσ.card_pos Nat.one_pos)⟩
  have hrhs :
      nthOrMax (insert a σ) n = (insert a σ).orderEmbOfFin hcard (Fin.cast hcard idx_ins) := by
    rw [nthOrMax, dite_eq_left hins, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
  have hlhs : nthOrMax σ (n - 1) = (insert a σ).orderEmbOfFin hcard (i0.succAbove idx_σ) := by
    rw [nthOrMax, dite_eq_left hσ]; exact congrFun hemb idx_σ
  rw [hlhs, hrhs]; congr 1
  have hi0_lt : (i0 : ℕ) < (Fin.cast hcard idx_ins : ℕ) := by
    by_contra hge
    have hmono := ((insert a σ).orderEmbOfFin hcard).monotone
      (Fin.mk_le_mk.2 (not_lt.1 hge) : Fin.cast hcard idx_ins ≤ i0)
    have hi0_val : (insert a σ).orderEmbOfFin hcard i0 = a := by
      have h1 : (insert a σ).orderEmbOfFin hcard i0 =
          (insert a σ).orderEmbOfFin rfl
            (((insert a σ).orderIsoOfFin rfl).symm ⟨a, Finset.mem_insert_self a σ⟩) := by
        rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
      rw [h1, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    have hmono' : (insert a σ).orderEmbOfFin hcard (Fin.cast hcard idx_ins) ≤ a :=
      hmono.trans_eq hi0_val
    rw [← hrhs] at hmono'
    exact hlt.not_ge hmono'
  have hpos : 1 ≤ σ.card := hσ.card_pos
  have hval_ins : (Fin.cast hcard idx_ins : ℕ) = min n σ.card := by
    change min n ((insert a σ).card - 1) = min n σ.card; rw [hcard]; simp
  have hval_σ : (idx_σ : ℕ) = min (n - 1) (σ.card - 1) := rfl
  have hmin_eq : min n σ.card = min (n - 1) (σ.card - 1) + 1 := by omega
  have hi0_le : (i0 : ℕ) ≤ (idx_σ : ℕ) := by omega
  have hsuccAbove : (i0.succAbove idx_σ : ℕ) = (idx_σ : ℕ) + 1 := by
    rw [Fin.succAbove_of_le_castSucc]; · simp
    · exact Fin.mk_le_mk.2 hi0_le
  ext; omega

/-- When `a < nthOrMax (insert a σ) n` and `0 < n`, `tailDrop σ (n - 1) = tailDrop (insert a σ) n`.
-/
theorem tailDrop_erase_of_lt {σ : Finset ℕ+} (hσ : σ.Nonempty) {a : ℕ+} (ha : a ∉ σ)
    {n : ℕ} (hn : 0 < n) (hlt : a < nthOrMax (insert a σ) n) :
    tailDrop σ (n - 1) = tailDrop (insert a σ) n := by
  have hins : (insert a σ).Nonempty := ⟨a, Finset.mem_insert_self a σ⟩; ext x
  rw [mem_tailDrop_iff hσ, mem_tailDrop_iff hins, nthOrMax_erase_of_lt hσ ha hn hlt,
    Finset.mem_insert]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨Or.inr hx, h⟩,
    fun ⟨hx, h⟩ ↦ hx.elim (fun heq ↦ (hlt.not_gt (heq ▸ h)).elim) (fun hx' ↦ ⟨hx', h⟩)⟩

/-- For any `a : ℕ+`, `tailDrop σ n ⊆ tailDrop (insert a σ) n`. -/
theorem tailDrop_erase_subset (σ : Finset ℕ+) (a : ℕ+) (n : ℕ) :
    tailDrop σ n ⊆ tailDrop (insert a σ) n := tailDrop_mono_subset (Finset.subset_insert a σ) n

/-- Pointwise order `σ ≤ τ` (`|σ| = |τ|` and `k_i ≤ p_i` for all `i`) on `Finset α`. -/
def FinsetPointwiseLE {α : Type*} [LinearOrder α] (σ τ : Finset α) : Prop :=
  ∃ h : σ.card = τ.card, ∀ i : Fin σ.card, σ.orderEmbOfFin rfl i ≤ τ.orderEmbOfFin h.symm i

/-- Definitional unfolding of `FinsetPointwiseLE`. -/
theorem finsetPointwiseLE_def {α : Type*} [LinearOrder α] (σ τ : Finset α) :
    FinsetPointwiseLE σ τ ↔
      ∃ h : σ.card = τ.card,
        ∀ i : Fin σ.card, σ.orderEmbOfFin rfl i ≤ τ.orderEmbOfFin h.symm i := Iff.rfl

/-- Reflexivity of `FinsetPointwiseLE`. -/
@[simp]
theorem finsetPointwiseLE_rfl {α : Type*} [LinearOrder α] (σ : Finset α) :
    FinsetPointwiseLE σ σ := ⟨rfl, fun _ ↦ le_rfl⟩

/-- `FinsetPointwiseLE` preserves `nthOrMax`. -/
theorem nthOrMax_le_of_pointwiseLE {α : Type*} [LinearOrder α] [OrderBot α] {σ τ : Finset α}
    (hle : FinsetPointwiseLE σ τ) (n : ℕ) : nthOrMax σ n ≤ nthOrMax τ n := by
  obtain ⟨hcard, hpt⟩ := hle
  by_cases hσ : σ.Nonempty
  · have hτ : τ.Nonempty := Finset.card_pos.1 (hcard ▸ hσ.card_pos)
    rw [nthOrMax, dite_eq_left hσ, nthOrMax, dite_eq_left hτ]
    let iσ : Fin σ.card := ⟨min n (σ.card - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hσ.card_pos Nat.one_pos)⟩
    have hi_eq : (τ.orderEmbOfFin rfl) ⟨min n (τ.card - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hτ.card_pos Nat.one_pos)⟩ =
        (τ.orderEmbOfFin hcard.symm) iσ := by
      rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; simp [iσ, hcard]
    rw [hi_eq]; exact hpt iσ
  · rw [Finset.not_nonempty_iff_eq_empty] at hσ
    have hτ : τ = ∅ := Finset.card_eq_zero.1 (by simp [← hcard, hσ]); subst hσ hτ; simp

private lemma tailDrop_card_aux {α : Type*} [LinearOrder α] [OrderBot α] {σ : Finset α}
    (hσ : σ.Nonempty) {n : ℕ} (hlt : n + 1 < σ.card) {m : ℕ} (hcm : σ.card = m) :
    let k := m - (n + 1)
    let f : Fin k → α := fun j ↦ σ.orderEmbOfFin hcm ⟨n + 1 + j.1, by omega⟩
    (∀ j, f j ∈ tailDrop σ n) ∧ (tailDrop σ n).card = k ∧ StrictMono f := by
  intro k f
  have hmem : ∀ j, f j ∈ tailDrop σ n := fun j ↦ by
    rw [mem_tailDrop_iff hσ]; refine ⟨Finset.orderEmbOfFin_mem σ hcm _, ?_⟩
    rw [nthOrMax_eq_orderEmbOfFin hσ n (Nat.lt_of_succ_lt hlt)]
    have h_eq : (σ.orderEmbOfFin rfl) ⟨n, Nat.lt_of_succ_lt hlt⟩ =
        (σ.orderEmbOfFin hcm) ⟨n, by omega⟩ := by
      rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
    rw [h_eq]; exact (σ.orderEmbOfFin hcm).strictMono (Fin.mk_lt_mk.2 (by omega))
  have hmono : StrictMono f := fun a b hab ↦
    (σ.orderEmbOfFin hcm).strictMono (Fin.mk_lt_mk.2 (by have := Fin.mk_lt_mk.1 hab; omega))
  refine ⟨hmem, le_antisymm ?_ ?_, hmono⟩
  · have hsub : tailDrop σ n ⊆ (Finset.univ : Finset (Fin k)).image f := by
      intro x hx
      rw [mem_tailDrop_iff hσ, nthOrMax_eq_orderEmbOfFin hσ n (Nat.lt_of_succ_lt hlt)] at hx
      have hx_range : x ∈ Set.range (σ.orderEmbOfFin hcm) := by
        rw [Finset.range_orderEmbOfFin]; exact hx.1
      obtain ⟨j, rfl⟩ := hx_range
      have h_eq : (σ.orderEmbOfFin rfl) ⟨n, Nat.lt_of_succ_lt hlt⟩ =
          (σ.orderEmbOfFin hcm) ⟨n, by omega⟩ := by
        rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]
      rw [h_eq] at hx
      have hj_gt : n < (j : ℕ) := Fin.mk_lt_mk.1 ((σ.orderEmbOfFin hcm).lt_iff_lt.1 hx.2)
      exact Finset.mem_image.2 ⟨⟨j.1 - (n + 1), by omega⟩, Finset.mem_univ _, by
        simp only [f]; congr 1; ext; dsimp; omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ = ((Finset.univ : Finset (Fin k)).image f).card :=
        (Finset.card_image_of_injective _ hmono.injective).symm
      _ ≤ (tailDrop σ n).card := Finset.card_le_card fun x hx ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact hmem j

/-- `FinsetPointwiseLE` descends to `tailDrop · n`. -/
theorem tailDrop_pointwiseLE {α : Type*} [LinearOrder α] [OrderBot α] {σ τ : Finset α}
    (hle : FinsetPointwiseLE σ τ) (n : ℕ) :
    FinsetPointwiseLE (tailDrop σ n) (tailDrop τ n) := by
  obtain ⟨hcard, hpt⟩ := hle
  by_cases hle_n : σ.card ≤ n + 1
  · have hτle_n : τ.card ≤ n + 1 := hcard ▸ hle_n
    rw [(tailDrop_eq_empty_iff σ n).2 hle_n, (tailDrop_eq_empty_iff τ n).2 hτle_n]
    exact ⟨rfl, fun i ↦ Fin.elim0 i⟩
  · have hlt : n + 1 < σ.card := not_le.1 hle_n
    have hlt_τ : n + 1 < τ.card := hcard ▸ hlt
    have hσ : σ.Nonempty := Finset.card_pos.1 (Nat.lt_trans (Nat.zero_lt_succ n) hlt)
    have hτ : τ.Nonempty := Finset.card_pos.1 (hcard ▸ hσ.card_pos)
    obtain ⟨hfσ_mem, hcard_σ, hfσ_mono⟩ := tailDrop_card_aux hσ hlt rfl
    obtain ⟨hfτ_mem, hcard_τ, hfτ_mono⟩ := tailDrop_card_aux hτ hlt_τ hcard.symm
    let k := σ.card - (n + 1)
    let fσ : Fin k → α := fun j ↦ σ.orderEmbOfFin rfl ⟨n + 1 + j.1, by omega⟩
    let fτ : Fin k → α := fun j ↦ τ.orderEmbOfFin hcard.symm ⟨n + 1 + j.1, by omega⟩
    have hcard_eq : (tailDrop σ n).card = (tailDrop τ n).card := hcard_σ.trans hcard_τ.symm
    refine ⟨hcard_eq, fun i ↦ ?_⟩
    have hfσ_eq : fσ = (tailDrop σ n).orderEmbOfFin hcard_σ :=
      Finset.orderEmbOfFin_unique hcard_σ hfσ_mem hfσ_mono
    have hfτ_eq : fτ = (tailDrop τ n).orderEmbOfFin hcard_τ :=
      Finset.orderEmbOfFin_unique hcard_τ hfτ_mem hfτ_mono
    let j : Fin k := Fin.cast hcard_σ i
    have h1 : (tailDrop σ n).orderEmbOfFin rfl i = fσ j := by
      rw [hfσ_eq, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
    have h2 : (tailDrop τ n).orderEmbOfFin hcard_eq.symm i = fτ j := by
      rw [hfτ_eq, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
    rw [h1, h2]; exact hpt ⟨n + 1 + j.1, by omega⟩

/-- Pushing a finset `σ` forward along a strictly monotone inflating map `φ` yields
`FinsetPointwiseLE σ (σ.image φ)` (with explicit `[DecidableEq α]` instance matching `σ.image`).
-/
theorem finsetPointwiseLE_image_of_strictMono {α : Type*} [LinearOrder α] [DecidableEq α]
    {φ : α → α} (hmono : StrictMono φ) (hle : ∀ a : α, a ≤ φ a) (σ : Finset α) :
    FinsetPointwiseLE σ (σ.image φ) := by
  have hcard : σ.card = (σ.image φ).card :=
    (Finset.card_image_of_injective σ hmono.injective).symm
  refine ⟨hcard, fun i ↦ ?_⟩
  have h_emb : (fun j : Fin σ.card ↦ φ (σ.orderEmbOfFin rfl j)) =
      (σ.image φ).orderEmbOfFin hcard.symm :=
    Finset.orderEmbOfFin_unique hcard.symm
      (fun j ↦ Finset.mem_image_of_mem φ (Finset.orderEmbOfFin_mem σ rfl j))
      (hmono.comp (σ.orderEmbOfFin rfl).strictMono)
  rw [← h_emb]; exact hle _

/-- Pushing a nonempty finset along a strictly monotone map `φ : ℕ+ → ℕ` commutes with
`nthOrMax`. -/
theorem nthOrMax_image_pnat_nat {φ : ℕ+ → ℕ} (hmono : StrictMono φ) {σ : Finset ℕ+}
    (hσ : σ.Nonempty) (n : ℕ) : nthOrMax (σ.image φ) n = φ (nthOrMax σ n) := by
  classical
  have himg : (σ.image φ).Nonempty := hσ.image φ
  have hcard : (σ.image φ).card = σ.card := Finset.card_image_of_injective σ hmono.injective
  have h_emb : (fun j : Fin σ.card ↦ φ (σ.orderEmbOfFin rfl j)) =
      (σ.image φ).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard
      (fun j ↦ Finset.mem_image_of_mem φ (Finset.orderEmbOfFin_mem σ rfl j))
      (hmono.comp (σ.orderEmbOfFin rfl).strictMono)
  rw [nthOrMax, dite_eq_left himg, nthOrMax, dite_eq_left hσ]
  let i0 : Fin σ.card := ⟨min n (σ.card - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hσ.card_pos Nat.one_pos)⟩
  have hi_eq : (σ.image φ).orderEmbOfFin rfl ⟨min n ((σ.image φ).card - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt himg.card_pos Nat.one_pos)⟩ =
      (σ.image φ).orderEmbOfFin hcard i0 := by
    rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; simp [i0, hcard]
  rw [hi_eq, ← h_emb]

/-! ### 3. The Countable-Rank Families `familyS` (`S_ξ`) and `shiftedFamilyS` (`S_ξ[L]`) -/

private noncomputable def familySStep (ξ : Ordinal.{0})
    (rec : ∀ η < ξ, Set (Finset ℕ+)) : Set (Finset ℕ+) :=
  @dite _ (ξ < ω) (Classical.propDecidable _)
    (fun _ ↦ {σ : Finset ℕ+ | σ.Nonempty ∧ σ.card ≤ Ordinal.natPart ξ})
    (fun _ ↦ @dite _ (ξ < ω₁) (Classical.propDecidable _)
      (fun _ ↦ {σ : Finset ℕ+ | σ.Nonempty ∧
        (tailDrop σ (Ordinal.natPart ξ) = ∅ ∨
          ∃ l : ℕ+, l ≤ nthOrMax σ (Ordinal.natPart ξ) ∧
            ∃ hlt : fundamentalSeq (Ordinal.limitPart ξ) l + (l : Ordinal.{0}) < ξ,
              tailDrop σ (Ordinal.natPart ξ) ∈
                rec (fundamentalSeq (Ordinal.limitPart ξ) l + (l : Ordinal.{0})) hlt)})
      (fun _ ↦ ∅))

/-- The countable-rank Borst family `S_ξ ⊆ Fin ℕ+` of Wu--Zhu--Radul (`arXiv:2007.07416v4`,
§3.1). For finite `ξ = n`, `S_n = {σ ∈ Fin ℕ+ | |σ| ≤ n}` (`Borst.cardLeFamily ℕ+ n`); for
infinite countable `ξ = γ + n < ω₁`, `σ ∈ S_ξ` iff `σ` is nonempty and `tailDrop σ n` is either
empty or belongs to `S_{ζ_l(γ) + l}` for some `1 ≤ l ≤ nthOrMax σ n`. Defaults to `∅` for
`ω₁ ≤ ξ`. -/
@[no_expose]
noncomputable def familyS (ξ : Ordinal.{0}) : Set (Finset ℕ+) :=
  WellFoundedLT.fix familySStep ξ

private lemma familyS_eq (ξ : Ordinal.{0}) :
    familyS ξ = familySStep ξ (fun η _ ↦ familyS η) := by
  unfold familyS; exact WellFoundedLT.fix_eq familySStep ξ

/-- Unfolding of `familyS` at finite ordinals `(n : Ordinal.{0})`:
`familyS n = Borst.cardLeFamily ℕ+ n`. -/
@[simp]
theorem familyS_natCast (n : ℕ) : familyS (n : Ordinal.{0}) = Borst.cardLeFamily ℕ+ n := by
  rw [familyS_eq, familySStep, dite_eq_left (Ordinal.natCast_lt_omega0 n)]
  simp only [Ordinal.natPart_natCast, Borst.cardLeFamily_def]

/-- Membership characterization of `familyS (n : Ordinal.{0})` for `n : ℕ`. -/
theorem mem_familyS_natCast_iff (n : ℕ) (σ : Finset ℕ+) :
    σ ∈ familyS (n : Ordinal.{0}) ↔ σ.Nonempty ∧ σ.card ≤ n := by
  rw [familyS_natCast, Borst.mem_cardLeFamily]

/-- Unfolding of `familyS` at infinite countable ordinals `γ + n < ω₁` with `IsSuccLimit γ`. -/
theorem familyS_of_omega0_le {γ : Ordinal.{0}} (hγ : IsSuccLimit γ) {n : ℕ} (hξ : γ + n < ω₁) :
    familyS (γ + n) =
      {σ : Finset ℕ+ | σ.Nonempty ∧
        (tailDrop σ n = ∅ ∨
          ∃ l : ℕ+, l ≤ nthOrMax σ n ∧
            tailDrop σ n ∈ familyS (fundamentalSeq γ l + (l : Ordinal.{0})))} := by
  have hω : ¬ γ + n < ω := by
    rw [not_lt]; exact (Ordinal.omega0_le_of_isSuccLimit hγ).trans le_self_add
  rw [familyS_eq, familySStep, dite_eq_right hω, dite_eq_left hξ]
  have hnatγ : Ordinal.natPart γ = 0 := (Ordinal.natPart_eq_zero_iff γ).mpr (Or.inr hγ)
  have hlimγ : Ordinal.limitPart γ = γ := by
    have h := Ordinal.limitPart_add_natPart γ; rwa [hnatγ, Nat.cast_zero, add_zero] at h
  rw [Ordinal.limitPart_add_natCast γ n, Ordinal.natPart_add_natCast γ n, hlimγ, hnatγ, zero_add]
  ext σ; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ or_congr_right ⟨fun ⟨l, hl, _, hmem⟩ ↦ ⟨l, hl, hmem⟩, ?_⟩
  rintro ⟨l, hl, hmem⟩
  exact ⟨l, hl, (fundamentalSeq_add_lt hγ (le_self_add.trans_lt hξ) l).trans_le le_self_add, hmem⟩

/-- Membership characterization of `familyS (γ + n)` for `IsSuccLimit γ`, `γ + n < ω₁`. -/
theorem mem_familyS_of_omega0_le_iff {γ : Ordinal.{0}} (hγ : IsSuccLimit γ) {n : ℕ}
    (hξ : γ + n < ω₁) (σ : Finset ℕ+) :
    σ ∈ familyS (γ + n) ↔
      σ.Nonempty ∧
        (tailDrop σ n = ∅ ∨
          ∃ l : ℕ+, l ≤ nthOrMax σ n ∧
            tailDrop σ n ∈ familyS (fundamentalSeq γ l + (l : Ordinal.{0}))) := by
  rw [familyS_of_omega0_le hγ hξ, Set.mem_ofPred_eq]

/-- Every member of `familyS ξ` is nonempty. -/
theorem familyS_nonempty {ξ : Ordinal.{0}} {σ : Finset ℕ+} (hσ : σ ∈ familyS ξ) : σ.Nonempty := by
  rw [familyS_eq, familySStep] at hσ
  split_ifs at hσ
  · exact hσ.1
  · exact hσ.1
  · exact False.elim hσ

/-- For `ω₁ ≤ ξ`, `familyS ξ = ∅`. -/
@[simp]
theorem familyS_eq_empty_of_omega_one_le {ξ : Ordinal.{0}} (hξ : ω₁ ≤ ξ) :
    familyS ξ = ∅ := by
  have hω : ¬ ξ < ω := (Ordinal.omega0_lt_omega_one.trans_le hξ).not_gt
  rw [familyS_eq, familySStep, dite_eq_right hω, dite_eq_right hξ.not_gt]

/-- The shifted family `S_ξ[L] ⊆ Fin ℕ` (`L = {n + 2 | n ∈ ℕ+}`) of `arXiv:2007.07416v4`, §3.2.
-/
noncomputable def shiftedFamilyS (ξ : Ordinal.{0}) : Set (Finset ℕ) :=
  Finset.image (fun n : ℕ+ ↦ (n : ℕ) + 2) '' familyS ξ

/-- Definitional unfolding of `shiftedFamilyS`. -/
theorem shiftedFamilyS_def (ξ : Ordinal.{0}) :
    shiftedFamilyS ξ = Finset.image (fun n : ℕ+ ↦ (n : ℕ) + 2) '' familyS ξ := rfl

/-- Membership characterization of `shiftedFamilyS`. -/
theorem mem_shiftedFamilyS_iff (ξ : Ordinal.{0}) (τ : Finset ℕ) :
    τ ∈ shiftedFamilyS ξ ↔ ∃ σ ∈ familyS ξ, σ.image (fun n : ℕ+ ↦ (n : ℕ) + 2) = τ := Iff.rfl

/-- Every member of `shiftedFamilyS ξ` is nonempty. -/
theorem shiftedFamilyS_nonempty {ξ : Ordinal.{0}} {τ : Finset ℕ} (hτ : τ ∈ shiftedFamilyS ξ) :
    τ.Nonempty := by
  obtain ⟨σ, hσ, rfl⟩ := hτ; exact (familyS_nonempty hσ).image _

/-! ### 4. Basic Cardinality and Prepending Lemmas (Remark 3.2) -/

/-- Remark 3.2 (finite case): `σ ∈ familyS n` iff `σ` is nonempty and `σ.card ≤ n`. -/
theorem remarkadd_finite {n : ℕ} {σ : Finset ℕ+} (hσ : σ.Nonempty) (hle : σ.card ≤ n) :
    σ ∈ familyS (n : Ordinal.{0}) :=
  (mem_familyS_natCast_iff n σ).2 ⟨hσ, hle⟩

/-- Remark 3.2 (infinite case): if `IsSuccLimit γ`, `γ + n < ω₁`, `σ.Nonempty`, and
`σ.card ≤ n + 1`, then `σ ∈ familyS (γ + n)`. -/
theorem remarkadd_infinite {γ : Ordinal.{0}} (hγ : IsSuccLimit γ) {n : ℕ} (hξ : γ + n < ω₁)
    {σ : Finset ℕ+} (hσ : σ.Nonempty) (hle : σ.card ≤ n + 1) :
    σ ∈ familyS (γ + n) := by
  rw [mem_familyS_of_omega0_le_iff hγ hξ]
  exact ⟨hσ, Or.inl ((tailDrop_eq_empty_iff σ n).2 hle)⟩

/-- Uniform prelimit bound: if `α < ω₁` is `0` or a limit ordinal and `σ.card ≤ m` with
`σ.Nonempty`, then `σ ∈ familyS (α + m)`. -/
theorem remarkadd_prelimit {α : Ordinal.{0}} (hα_pre : IsSuccPrelimit α) (hα : α < ω₁)
    {m : ℕ} {σ : Finset ℕ+} (hσ : σ.Nonempty) (hle : σ.card ≤ m) :
    σ ∈ familyS (α + (m : Ordinal.{0})) := by
  rcases eq_or_ne α 0 with rfl | hne
  · rw [zero_add]; exact remarkadd_finite hσ hle
  · have hlim : IsSuccLimit α := isSuccLimit_iff_of_orderBot.2 ⟨hne, hα_pre⟩
    exact remarkadd_infinite hlim (add_natCast_lt_omega_one hα m) hσ (hle.trans (Nat.le_succ m))

/-- Boundary witness showing that Remark 3.2 (`|σ| ≤ n + 1 → σ ∈ S_{γ+n}`) does not hold at
the finite ordinal `ξ = 1 = 0 + 1`: `{1, 2}` has cardinality `2 = n(1) + 1`, yet
`{1, 2} ∉ familyS 1`. -/
theorem not_mem_familyS_one_one_two : ({1, 2} : Finset ℕ+) ∉ familyS (1 : Ordinal.{0}) := by
  have h1 : (1 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) := by simp
  rw [h1, mem_familyS_natCast_iff]; rintro ⟨_, hle⟩
  have hcard : ({1, 2} : Finset ℕ+).card = 2 := by decide
  omega

/-- Remark 3.2 (prepending closure): if `σ ∈ familyS ξ`, `ξ < ω₁`, and `l < σ.min'`, then
`insert l σ ∈ familyS (ξ + 1)`. -/
theorem remarkadd_cons {ξ : Ordinal.{0}} (hξ : ξ < ω₁) {σ : Finset ℕ+} (hσ : σ ∈ familyS ξ)
    {l : ℕ+} (hl : l < σ.min' (familyS_nonempty hσ)) :
    insert l σ ∈ familyS (ξ + 1) := by
  have hins : (insert l σ).Nonempty := ⟨l, Finset.mem_insert_self l σ⟩
  rcases lt_or_ge ξ ω with hfin | hinf
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hfin
    rw [← Nat.cast_add_one, mem_familyS_natCast_iff]
    rw [mem_familyS_natCast_iff] at hσ
    rw [Finset.card_insert_of_notMem fun hmem ↦ hl.not_ge (Finset.min'_le _ _ hmem)]
    exact ⟨hins, Nat.add_le_add_right hσ.2 1⟩
  · have hlim : IsSuccLimit (Ordinal.limitPart ξ) :=
      (Ordinal.omega0_le_iff_isSuccLimit_limitPart ξ).1 hinf
    have hsucc_lt : ξ + 1 < ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt hξ
    have hdecomp : Ordinal.limitPart ξ + Ordinal.natPart ξ = ξ := Ordinal.limitPart_add_natPart ξ
    have hξ' : Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0}) < ω₁ := by
      simpa [hdecomp] using hξ
    have hsucc' : Ordinal.limitPart ξ + ((Ordinal.natPart ξ + 1 : ℕ) : Ordinal.{0}) < ω₁ := by
      simpa [← add_assoc, hdecomp, Nat.cast_add_one] using hsucc_lt
    have hσ' : σ ∈ familyS (Ordinal.limitPart ξ + (Ordinal.natPart ξ : Ordinal.{0})) := by
      simpa [hdecomp] using hσ
    have hgoal : insert l σ ∈
        familyS (Ordinal.limitPart ξ + ((Ordinal.natPart ξ + 1 : ℕ) : Ordinal.{0})) := by
      rw [mem_familyS_of_omega0_le_iff hlim hsucc']
      rw [mem_familyS_of_omega0_le_iff hlim hξ'] at hσ'
      refine ⟨hins, ?_⟩
      rw [tailDrop_insert_lt_min'_succ (familyS_nonempty hσ) hl,
        nthOrMax_insert_lt_min'_succ (familyS_nonempty hσ) hl]; exact hσ'.2
    simpa [← add_assoc, hdecomp, Nat.cast_add_one] using hgoal

end Papers.arxiv_2007_07416
