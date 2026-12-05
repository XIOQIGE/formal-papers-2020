module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, published in SciPost Phys. 14, 017 (2023),
https://doi.org/10.21468/SciPostPhys.14.2.017. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2011_09467.Defs

/-!
# Auxiliary Rational Rotations, Residue Representation, and Period Lower Bounds

This module formalizes Section 6 of Hwang, Marx, Seaward, Jitomirskaya, and Olshanii
(`arXiv:2011.09467v4`), establishing the residue decomposition of auxiliary rational rotational
trajectories, the period-sign computation over a full denominator period, the sign recurrence for
counter increments, and the lower bound `2 ≤ |S_q^{(p/q, p/q)}|` when `p` and `q` are coprime
odd integers with `1 ≤ p ≤ q`.

## Main declarations

- `ratFracMod`, `ratResInit`, `ratResSeq`, `rotTraj_eq_ratFracMod_add_ratResSeq`,
  `bijective_ratResSeq`, `rotObs_rat_eq_one_iff`, `rotObs_rat_eq_neg_one_iff`: residue
  decomposition `x_j^{(p/q)} = x_{0,n} + k_{j,n} / q` on `[0, 1)`, bijection on `Fin q` for
  coprime `p, q`, and observable sign characterization.
- `card_range_filter_rotObs_eq_one`, `card_range_filter_rotObs_eq_neg_one`,
  `periodSign_rat_eq_neg_one_pow`, `periodSign_rat_eq_one_of_even_sub`,
  `periodSign_convergent_eq_one_of_even_sub`: period counts of `+1`/`-1` observables and exact
  period-sign formulas for rational rotations and irrational convergents.
- `counterInc_rat_eq_of_lt`, `counterInc_rat_eq_of_le`, `two_le_natAbs_counterSum_rat`,
  `two_le_natAbs_counterSum_convergent`: increment sign recurrence and period-sum lower bound
  `2 ≤ |S_q|` for odd coprime `p ≤ q` and convergents with odd numerator and denominator.

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`), Section 6 (lines 695–779):
  - Eq. (19) (line 714): `ratFracMod`, `ratResInit`, `eq_ratFracMod_add_ratResInit`.
  - Eq. (20) (line 718): `rotTraj_eq_ratFracMod_add_ratResSeq`.
  - Eq. (21) (line 722): `ratResSeq`, `ratResSeq_add_period`, `bijective_ratResSeq`.
  - Eq. (22) (lines 726–736): `rotObs_rat_eq_one_iff`, `rotObs_rat_eq_neg_one_iff`.
  - Lemma 6.2 (lines 739–743): `card_range_filter_rotObs_eq_one`,
    `card_range_filter_rotObs_eq_neg_one`, `periodSign_rat_eq_neg_one_pow`,
    `periodSign_rat_eq_one_of_even_sub`, `periodSign_convergent_eq_one_of_even_sub`.
  - Eq. (23) (lines 757–769): `counterInc_rat_eq_of_lt`, `counterInc_rat_eq_of_le`.
  - Proposition 6.1 (Eq. (16), lines 697–701): `two_le_natAbs_counterSum_rat`,
    `two_le_natAbs_counterSum_convergent`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

open Dynamics PaperLib.Dynamics

/-! ### Residue Representation of Auxiliary Rational Trajectories -/

/-- Fractional remainder `x_{0,n} = Int.fract (x₀ * q) / q`, representing `x₀ mod (1 / q)`. -/
noncomputable def ratFracMod (q : ℕ) (x₀ : ℝ) : ℝ :=
  Int.fract (x₀ * (q : ℝ)) / (q : ℝ)

/-- Definitional formula for `ratFracMod q x₀`. -/
theorem ratFracMod_def (q : ℕ) (x₀ : ℝ) :
    ratFracMod q x₀ = Int.fract (x₀ * (q : ℝ)) / (q : ℝ) := rfl

/-- Nonnegativity of `ratFracMod q x₀`. -/
theorem ratFracMod_nonneg (q : ℕ) (x₀ : ℝ) : 0 ≤ ratFracMod q x₀ := by
  rw [ratFracMod_def]
  exact div_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg q)

/-- Strict upper bound `ratFracMod q x₀ < 1 / q` when `1 ≤ q`. -/
theorem ratFracMod_lt_inv {q : ℕ} (hq : 1 ≤ q) (x₀ : ℝ) :
    ratFracMod q x₀ < 1 / (q : ℝ) := by
  rw [ratFracMod_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact div_lt_div_of_pos_right (Int.fract_lt_one _) hq_pos

/-- Initial residue `k_{0,n} = ⌊x₀ * q⌋₊` in the decomposition `x₀ = x_{0,n} + k_{0,n} / q`. -/
noncomputable def ratResInit (q : ℕ) (x₀ : ℝ) : ℕ :=
  ⌊x₀ * (q : ℝ)⌋₊

/-- Definitional formula for `ratResInit q x₀`. -/
theorem ratResInit_def (q : ℕ) (x₀ : ℝ) : ratResInit q x₀ = ⌊x₀ * (q : ℝ)⌋₊ := rfl

/-- Strict upper bound `ratResInit q x₀ < q` for `1 ≤ q` and `x₀ ∈ [0, 1)`. -/
theorem ratResInit_lt {q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) :
    ratResInit q x₀ < q := by
  rw [ratResInit_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ x₀ * (q : ℝ) := mul_nonneg hx₀.1 hq_pos.le
  have hlt : x₀ * (q : ℝ) < (q : ℝ) := by nlinarith [hx₀.2]
  exact (Nat.floor_lt hnonneg).mpr hlt

/-- Exact decomposition `x₀ = ratFracMod q x₀ + ratResInit q x₀ / q` for `1 ≤ q` and `0 ≤ x₀`. -/
theorem eq_ratFracMod_add_ratResInit {q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    x₀ = ratFracMod q x₀ + (ratResInit q x₀ : ℝ) / (q : ℝ) := by
  rw [ratFracMod_def, ratResInit_def]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hnonneg : 0 ≤ x₀ * (q : ℝ) := mul_nonneg hx₀ hq_pos.le
  have hfloor : ((⌊x₀ * (q : ℝ)⌋₊ : ℕ) : ℝ) = (⌊x₀ * (q : ℝ)⌋ : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_floor_eq_floor hnonneg]
  rw [← add_div, hfloor, Int.fract_add_floor, mul_div_cancel_right₀ _ hq_pos.ne']

/-- Modular residue sequence `k_{j,n} = (ratResInit q x₀ + j * p) % q`. -/
noncomputable def ratResSeq (p q : ℕ) (x₀ : ℝ) (j : ℕ) : ℕ :=
  (ratResInit q x₀ + j * p) % q

/-- Definitional formula for `ratResSeq p q x₀ j`. -/
theorem ratResSeq_def (p q : ℕ) (x₀ : ℝ) (j : ℕ) :
    ratResSeq p q x₀ j = (ratResInit q x₀ + j * p) % q := rfl

/-- Strict upper bound `ratResSeq p q x₀ j < q` when `1 ≤ q`. -/
theorem ratResSeq_lt {p q : ℕ} (hq : 1 ≤ q) (x₀ : ℝ) (j : ℕ) :
    ratResSeq p q x₀ j < q := by
  rw [ratResSeq_def]
  exact Nat.mod_lt _ hq

/-- Periodicity `ratResSeq p q x₀ (j + q) = ratResSeq p q x₀ j`. -/
theorem ratResSeq_add_period (p q : ℕ) (x₀ : ℝ) (j : ℕ) :
    ratResSeq p q x₀ (j + q) = ratResSeq p q x₀ j := by
  rw [ratResSeq_def, ratResSeq_def, add_mul, ← add_assoc, mul_comm q p,
    Nat.add_mul_mod_self_right]

/-- Residue representation `rotTraj (p / q) x₀ j = ratFracMod q x₀ + ratResSeq p q x₀ j / q` for
`1 ≤ q` and `x₀ ∈ [0, 1)`. -/
theorem rotTraj_eq_ratFracMod_add_ratResSeq {p q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (j : ℕ) :
    rotTraj ((p : ℝ) / q) x₀ j = ratFracMod q x₀ + (ratResSeq p q x₀ j : ℝ) / q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [rotTraj_eq_fract_add hx₀ j]
  have hx₀_eq := eq_ratFracMod_add_ratResInit hq hx₀.1
  set N : ℕ := ratResInit q x₀ + j * p
  have hdiv : N = N / q * q + ratResSeq p q x₀ j := by
    rw [ratResSeq_def, mul_comm (N / q) q, Nat.div_add_mod]
  have hsum : x₀ + (j : ℝ) * ((p : ℝ) / q) =
      (ratFracMod q x₀ + (ratResSeq p q x₀ j : ℝ) / q) + ((N / q : ℕ) : ℝ) := by
    calc x₀ + (j : ℝ) * ((p : ℝ) / q)
        = ratFracMod q x₀ + (ratResInit q x₀ : ℝ) / q + (j : ℝ) * ((p : ℝ) / q) := by
          conv_lhs => rw [hx₀_eq]
      _ = ratFracMod q x₀ + (N : ℝ) / q := by
          rw [add_assoc, mul_div_assoc', ← Nat.cast_mul, ← add_div, ← Nat.cast_add]
      _ = ratFracMod q x₀ + ((N / q * q + ratResSeq p q x₀ j : ℕ) : ℝ) / q := by
          rw [← hdiv]
      _ = (ratFracMod q x₀ + (ratResSeq p q x₀ j : ℝ) / q) + ((N / q : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ hq_pos.ne']
          ring
  rw [hsum, ← Int.cast_natCast (N / q), Int.fract_add_intCast]
  refine Int.fract_eq_self.mpr ⟨?_, ?_⟩
  · exact add_nonneg (ratFracMod_nonneg q x₀) (div_nonneg (Nat.cast_nonneg _) hq_pos.le)
  · have hlt := ratFracMod_lt_inv hq x₀
    have hk_le : (ratResSeq p q x₀ j : ℝ) ≤ (q : ℝ) - 1 := by
      have hk := ratResSeq_lt (p := p) hq x₀ j
      have hk1 : ratResSeq p q x₀ j + 1 ≤ q := hk
      have hk1_real : ((ratResSeq p q x₀ j : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hk1
      linarith
    have hk_div : (ratResSeq p q x₀ j : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) :=
      div_le_div_of_nonneg_right hk_le hq_pos.le
    have hsum_one : 1 / (q : ℝ) + ((q : ℝ) - 1) / (q : ℝ) = 1 := by
      rw [← add_div, add_sub_cancel, div_self hq_pos.ne']
    linarith

/-- For coprime `p, q` with `1 ≤ q`, the map `j ↦ ratResSeq p q x₀ j` defines a bijection on
`Fin q`. -/
theorem bijective_ratResSeq {p q : ℕ} (hcop : Nat.Coprime p q) (hq : 1 ≤ q) (x₀ : ℝ) :
    Function.Bijective
      (fun j : Fin q ↦ (⟨ratResSeq p q x₀ j.1, ratResSeq_lt hq x₀ j.1⟩ : Fin q)) := by
  refine (Finite.injective_iff_bijective).mp fun j₁ j₂ heq ↦ ?_
  have hmod : ratResSeq p q x₀ j₁.1 = ratResSeq p q x₀ j₂.1 := congrArg Fin.val heq
  rw [ratResSeq_def, ratResSeq_def] at hmod
  have hmeq : ratResInit q x₀ + j₁.1 * p ≡ ratResInit q x₀ + j₂.1 * p [MOD q] := hmod
  have hmul : j₁.1 * p ≡ j₂.1 * p [MOD q] := Nat.ModEq.add_left_cancel' (ratResInit q x₀) hmeq
  have hj_meq : j₁.1 ≡ j₂.1 [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmul
  change j₁.1 % q = j₂.1 % q at hj_meq
  rw [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hj_meq
  exact Fin.ext hj_meq

/-- Observable characterization `rotObs (p / q) (p / q) x₀ j = 1 ↔ ratResSeq p q x₀ j < p` for
`1 ≤ q` and `x₀ ∈ [0, 1)`. -/
theorem rotObs_rat_eq_one_iff {p q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (j : ℕ) :
    rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = 1 ↔ ratResSeq p q x₀ j < p := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [rotObs_eq_one_iff, rotTraj_eq_ratFracMod_add_ratResSeq hq hx₀ j]
  constructor
  · intro hlt
    have hnonneg := ratFracMod_nonneg q x₀
    have hdiv : (ratResSeq p q x₀ j : ℝ) / (q : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
    have hreal : (ratResSeq p q x₀ j : ℝ) < (p : ℝ) := (div_lt_div_iff_of_pos_right hq_pos).mp hdiv
    exact_mod_cast hreal
  · intro hlt
    have hle : ((ratResSeq p q x₀ j + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt
    have hfrac := ratFracMod_lt_inv hq x₀
    have hdiv_le : ((ratResSeq p q x₀ j : ℝ) + 1) / (q : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
      have hcast : ((ratResSeq p q x₀ j : ℝ) + 1) ≤ (p : ℝ) := by simpa using hle
      exact div_le_div_of_nonneg_right hcast hq_pos.le
    have hadd : (ratResSeq p q x₀ j : ℝ) / (q : ℝ) + 1 / (q : ℝ) =
        ((ratResSeq p q x₀ j : ℝ) + 1) / (q : ℝ) := by rw [← add_div]
    linarith

/-- Observable characterization `rotObs (p / q) (p / q) x₀ j = -1 ↔ p ≤ ratResSeq p q x₀ j` for
`1 ≤ q` and `x₀ ∈ [0, 1)`. -/
theorem rotObs_rat_eq_neg_one_iff {p q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (j : ℕ) :
    rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = -1 ↔ p ≤ ratResSeq p q x₀ j := by
  have hne : rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = -1 ↔
      rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j ≠ 1 := by
    rcases rotObs_eq_one_or_neg_one ((p : ℝ) / q) ((p : ℝ) / q) x₀ j with h | h <;> simp [h]
  have hiff := rotObs_rat_eq_one_iff (p := p) hq hx₀ j
  rw [hne, ne_eq, hiff, not_lt]

/-! ### Period Counts and Period Sign over a Full Rational Period -/

private lemma prod_range_rotObs_eq_neg_one_pow (α β x₀ : ℝ) (m : ℕ) :
    ∏ j ∈ Finset.range m, rotObs α β x₀ j =
      (-1 : ℤ) ^ ((Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
    have hnot : m ∉ (Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1) := by
      simp
    rcases rotObs_eq_one_or_neg_one α β x₀ m with hm | hm
    · rw [hm, mul_one]
      have hne : (1 : ℤ) ≠ -1 := by decide
      simp only [hne, ↓reduceIte]
    · simp only [hm, ↓reduceIte, Finset.card_insert_of_notMem hnot, pow_succ]

/-- For coprime `p, q` with `1 ≤ q` and `p ≤ q`, and `x₀ ∈ [0, 1)`, the number of indices
`j ∈ Finset.range q` with `rotObs (p / q) (p / q) x₀ j = 1` equals `p`. -/
theorem card_range_filter_rotObs_eq_one {p q : ℕ} (hcop : Nat.Coprime p q) (hq : 1 ≤ q)
    (hpq : p ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) :
    ((Finset.range q).filter (fun j ↦ rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = 1)).card = p := by
  have hcongr : (Finset.range q).filter (fun j ↦ rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = 1) =
      (Finset.range q).filter (fun j ↦ ratResSeq p q x₀ j < p) := by
    refine Finset.filter_congr fun j _ ↦ ?_
    exact rotObs_rat_eq_one_iff hq hx₀ j
  rw [hcongr]
  have hbij : ((Finset.range q).filter (fun j ↦ ratResSeq p q x₀ j < p)).card =
      (Finset.range p).card := by
    refine Finset.card_bij (fun a _ ↦ ratResSeq p q x₀ a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Finset.mem_range.mpr ha.2
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have hinj := (bijective_ratResSeq hcop hq x₀).injective
      have hfin : (⟨a₁, ha₁.1⟩ : Fin q) = ⟨a₂, ha₂.1⟩ := hinj (Fin.ext heq)
      exact congrArg Fin.val hfin
    · intro b hb
      rw [Finset.mem_range] at hb
      have hb_lt_q : b < q := lt_of_lt_of_le hb hpq
      obtain ⟨j, hj⟩ := (bijective_ratResSeq hcop hq x₀).surjective ⟨b, hb_lt_q⟩
      have hval : ratResSeq p q x₀ j.1 = b := congrArg Fin.val hj
      refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, ?_⟩, hval⟩
      rw [hval]
      exact hb
  simpa using hbij

/-- For coprime `p, q` with `1 ≤ q` and `p ≤ q`, and `x₀ ∈ [0, 1)`, the number of indices
`j ∈ Finset.range q` with `rotObs (p / q) (p / q) x₀ j = -1` equals `q - p`. -/
theorem card_range_filter_rotObs_eq_neg_one {p q : ℕ} (hcop : Nat.Coprime p q) (hq : 1 ≤ q)
    (hpq : p ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) :
    ((Finset.range q).filter (fun j ↦ rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = -1)).card =
      q - p := by
  have hcongr :
      (Finset.range q).filter (fun j ↦ rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = -1) =
        (Finset.range q).filter (fun j ↦ ¬ rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = 1) := by
    refine Finset.filter_congr fun j _ ↦ ?_
    rcases rotObs_eq_one_or_neg_one ((p : ℝ) / q) ((p : ℝ) / q) x₀ j with h | h <;> simp [h]
  rw [hcongr]
  have hadd := Finset.card_filter_add_card_filter_not
    (s := Finset.range q) (p := fun j ↦ rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = 1)
  rw [card_range_filter_rotObs_eq_one hcop hq hpq hx₀, Finset.card_range] at hadd
  omega

/-- For coprime `p, q` with `1 ≤ q` and `p ≤ q`, and `x₀ ∈ [0, 1)`, the period sign over `q` steps
equals `(-1 : ℤ) ^ (q - p)`. -/
theorem periodSign_rat_eq_neg_one_pow {p q : ℕ} (hcop : Nat.Coprime p q) (hq : 1 ≤ q)
    (hpq : p ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) :
    periodSign ((p : ℝ) / q) ((p : ℝ) / q) x₀ q = (-1 : ℤ) ^ (q - p) := by
  rw [periodSign_def, prod_range_rotObs_eq_neg_one_pow,
    card_range_filter_rotObs_eq_neg_one hcop hq hpq hx₀]

/-- For coprime `p, q` with `1 ≤ q` and `p ≤ q`, and `x₀ ∈ [0, 1)`, if `q - p` is even then the
period sign over `q` steps equals `1`. -/
theorem periodSign_rat_eq_one_of_even_sub {p q : ℕ} (hcop : Nat.Coprime p q) (hq : 1 ≤ q)
    (hpq : p ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) (heven : Even (q - p)) :
    periodSign ((p : ℝ) / q) ((p : ℝ) / q) x₀ q = 1 := by
  rw [periodSign_rat_eq_neg_one_pow hcop hq hpq hx₀]
  exact Even.neg_one_pow heven

/-- For irrational `σ ∈ (0, 1)`, `1 ≤ n`, `x₀ ∈ [0, 1)`, and even `(convDen σ n : ℤ) - convNum σ n`,
the period sign of the `n`-th convergent over `convDen σ n` steps equals `1`. -/
theorem periodSign_convergent_eq_one_of_even_sub {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    (heven : Even ((convDen σ n : ℤ) - convNum σ n)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) :
    periodSign (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n) = 1 := by
  have hp_pos : 0 < convNum σ n := convNum_pos_of_mem_Ioo hσ hσ01 hn
  have hp_eq : ((convNum σ n).natAbs : ℤ) = convNum σ n := Int.natAbs_of_nonneg hp_pos.le
  have hpq_int : convNum σ n ≤ (convDen σ n : ℤ) := convNum_le_convDen_of_mem_Ioo hσ hσ01 n
  have hpq : (convNum σ n).natAbs ≤ convDen σ n := by omega
  have heven_nat : Even (convDen σ n - (convNum σ n).natAbs) := by
    rw [← Int.even_natCast]
    have hcast : ((convDen σ n - (convNum σ n).natAbs : ℕ) : ℤ) =
        (convDen σ n : ℤ) - convNum σ n := by
      omega
    rwa [hcast]
  have hnum : (convNum σ n : ℝ) = ((convNum σ n).natAbs : ℝ) := by
    conv_rhs => rw [← Int.cast_natCast, hp_eq]
  have hconv : (σ.convergent n : ℝ) = ((convNum σ n).natAbs : ℝ) / (convDen σ n : ℝ) := by
    rw [convergent_eq_convNum_div_convDen hσ n, hnum]
  rw [hconv]
  exact periodSign_rat_eq_one_of_even_sub (coprime_convNum_natAbs_convDen hσ n)
    (one_le_convDen hσ n) hpq hx₀ heven_nat

/-! ### Increment Recurrence and Period Counter Lower Bound -/

/-- Increment recurrence at `1 ≤ j` when `ratResSeq p q x₀ j < p`:
`counterInc (p / q) (p / q) x₀ j = 2 * Int.sign (counterInc (p / q) (p / q) x₀ (j - 1))`. -/
theorem counterInc_rat_eq_of_lt {p q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    {j : ℕ} (hj : 1 ≤ j) (hres : ratResSeq p q x₀ j < p) :
    counterInc ((p : ℝ) / q) ((p : ℝ) / q) x₀ j =
      2 * Int.sign (counterInc ((p : ℝ) / q) ((p : ℝ) / q) x₀ (j - 1)) := by
  have hobs : rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = 1 :=
    (rotObs_rat_eq_one_iff hq hx₀ j).mpr hres
  rw [counterInc_eq_of_eq_one hobs]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj
  have hpred : k = j - 1 := by omega
  rw [hk, rotObsProd_succ, ← hk, hpred, hobs, mul_one, ← sign_counterInc_eq_rotObsProd]

/-- Increment recurrence at `1 ≤ j` when `p ≤ ratResSeq p q x₀ j`:
`counterInc (p / q) (p / q) x₀ j = -Int.sign (counterInc (p / q) (p / q) x₀ (j - 1))`. -/
theorem counterInc_rat_eq_of_le {p q : ℕ} (hq : 1 ≤ q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    {j : ℕ} (hj : 1 ≤ j) (hres : p ≤ ratResSeq p q x₀ j) :
    counterInc ((p : ℝ) / q) ((p : ℝ) / q) x₀ j =
      -Int.sign (counterInc ((p : ℝ) / q) ((p : ℝ) / q) x₀ (j - 1)) := by
  have hobs : rotObs ((p : ℝ) / q) ((p : ℝ) / q) x₀ j = -1 :=
    (rotObs_rat_eq_neg_one_iff hq hx₀ j).mpr hres
  rw [counterInc_eq_of_eq_neg_one hobs]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj
  have hpred : k = j - 1 := by omega
  rw [hk, rotObsProd_succ, ← hk, hpred, hobs, mul_neg_one, ← sign_counterInc_eq_rotObsProd]

private lemma sum_filter_rotObs_eq_neg_one (α β x₀ : ℝ) (m : ℕ) :
    ∑ j ∈ (Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1), counterInc α β x₀ j =
      if Even ((Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1)).card then 0 else -1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : m ∉ (Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1) := by simp
    rcases rotObs_eq_one_or_neg_one α β x₀ m with hm | hm
    · have hne : ¬ (rotObs α β x₀ m = -1) := by omega
      simp only [hne, ↓reduceIte, ih]
    · have hinc : counterInc α β x₀ m =
          (-1 : ℤ) ^ ((Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1)).card * (-1) := by
        rw [counterInc_eq_of_eq_neg_one hm, rotObsProd_def, Finset.prod_range_succ,
          prod_range_rotObs_eq_neg_one_pow, hm]
      simp only [hm, ↓reduceIte, Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, ih,
        hinc]
      by_cases hev : Even ((Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1)).card
      · have hev1 : ¬ Even (((Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1)).card + 1) :=
          by simpa [Nat.even_add_one] using hev
        simp only [hev, ↓reduceIte, hev1, Even.neg_one_pow hev]
        norm_num
      · have hev1 : Even (((Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1)).card + 1) :=
          Nat.even_add_one.mpr hev
        have hodd : Odd ((Finset.range m).filter (fun j ↦ rotObs α β x₀ j = -1)).card :=
          Nat.not_even_iff_odd.mp hev
        simp only [hev, ↓reduceIte, hev1, Odd.neg_one_pow hodd]
        norm_num

private lemma sum_emod_two_of_eq_one_or_neg_one (s : Finset ℕ) (g : ℕ → ℤ)
    (hg : ∀ j ∈ s, g j = 1 ∨ g j = -1) :
    (∑ j ∈ s, g j) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha_val : g a = 1 ∨ g a = -1 := hg a (Finset.mem_insert_self a s)
    have ha_mod : g a % 2 = 1 := by rcases ha_val with h | h <;> simp [h]
    have ih' := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Int.add_emod, ha_mod, ih']
    omega

/-- For coprime odd `p, q` with `1 ≤ p ≤ q` and `x₀ ∈ [0, 1)`, the single-period counter satisfies
`2 ≤ (counterSum (p / q) (p / q) x₀ q).natAbs`. -/
theorem two_le_natAbs_counterSum_rat {p q : ℕ} (hcop : Nat.Coprime p q) (hp : 1 ≤ p)
    (hpq : p ≤ q) (hp_odd : Odd p) (hq_odd : Odd q) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) :
    2 ≤ (counterSum ((p : ℝ) / q) ((p : ℝ) / q) x₀ q).natAbs := by
  have hq : 1 ≤ q := hp.trans hpq
  let α : ℝ := (p : ℝ) / q
  let Jpos : Finset ℕ := (Finset.range q).filter (fun j ↦ rotObs α α x₀ j = 1)
  let Jneg : Finset ℕ := (Finset.range q).filter (fun j ↦ rotObs α α x₀ j = -1)
  have hJneg_eq : Jneg = (Finset.range q).filter (fun j ↦ ¬ rotObs α α x₀ j = 1) := by
    refine Finset.filter_congr fun j _ ↦ ?_
    rcases rotObs_eq_one_or_neg_one α α x₀ j with h | h <;> simp [h]
  have hsplit : counterSum α α x₀ q =
      (∑ j ∈ Jpos, counterInc α α x₀ j) + ∑ j ∈ Jneg, counterInc α α x₀ j := by
    rw [counterSum_def, hJneg_eq]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range q)
      (fun j ↦ rotObs α α x₀ j = 1) (counterInc α α x₀)).symm
  have heven_sub : Even (q - p) := by
    rcases hp_odd with ⟨a, rfl⟩
    rcases hq_odd with ⟨b, rfl⟩
    exact ⟨b - a, by omega⟩
  have hneg_zero : ∑ j ∈ Jneg, counterInc α α x₀ j = 0 := by
    change ∑ j ∈ (Finset.range q).filter (fun j ↦ rotObs α α x₀ j = -1), counterInc α α x₀ j = 0
    rw [sum_filter_rotObs_eq_neg_one, card_range_filter_rotObs_eq_neg_one hcop hq hpq hx₀]
    simp [heven_sub]
  have hpos_sum : ∑ j ∈ Jpos, counterInc α α x₀ j =
      2 * ∑ j ∈ Jpos, rotObsProd α α x₀ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hobs : rotObs α α x₀ j = 1 := (Finset.mem_filter.mp hj).2
    exact counterInc_eq_of_eq_one hobs
  have hsum_eq : counterSum α α x₀ q = 2 * ∑ j ∈ Jpos, rotObsProd α α x₀ j := by
    rw [hsplit, hneg_zero, add_zero, hpos_sum]
  have hmod : (∑ j ∈ Jpos, rotObsProd α α x₀ j) % 2 = (Jpos.card : ℤ) % 2 :=
    sum_emod_two_of_eq_one_or_neg_one Jpos (rotObsProd α α x₀)
      fun j _ ↦ rotObsProd_eq_one_or_neg_one α α x₀ j
  have hJpos_card : Jpos.card = p := card_range_filter_rotObs_eq_one hcop hq hpq hx₀
  have hp_mod : (p : ℤ) % 2 = 1 := by
    rcases hp_odd with ⟨a, rfl⟩
    omega
  have hne : ∑ j ∈ Jpos, rotObsProd α α x₀ j ≠ 0 := by
    intro hzero
    rw [hzero, Int.zero_emod, hJpos_card, hp_mod] at hmod
    omega
  have hnat_pos : 1 ≤ (∑ j ∈ Jpos, rotObsProd α α x₀ j).natAbs := Int.natAbs_pos.mpr hne
  change 2 ≤ (counterSum α α x₀ q).natAbs
  rw [hsum_eq, Int.natAbs_mul]
  change 2 ≤ 2 * (∑ j ∈ Jpos, rotObsProd α α x₀ j).natAbs
  omega

/-- For irrational `σ ∈ (0, 1)` and `1 ≤ n`, if both `(convNum σ n).natAbs` and `convDen σ n` are
odd, then for every `x₀ ∈ [0, 1)`,
`2 ≤ (counterSum (σ.convergent n) (σ.convergent n) x₀ (convDen σ n)).natAbs`. -/
theorem two_le_natAbs_counterSum_convergent {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) (hp_odd : Odd (convNum σ n).natAbs)
    (hq_odd : Odd (convDen σ n)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1) :
    2 ≤ (counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n)).natAbs := by
  have hp_pos : 0 < convNum σ n := convNum_pos_of_mem_Ioo hσ hσ01 hn
  have hp_eq : ((convNum σ n).natAbs : ℤ) = convNum σ n := Int.natAbs_of_nonneg hp_pos.le
  have hp_one : 1 ≤ (convNum σ n).natAbs := by omega
  have hpq_int : convNum σ n ≤ (convDen σ n : ℤ) := convNum_le_convDen_of_mem_Ioo hσ hσ01 n
  have hpq : (convNum σ n).natAbs ≤ convDen σ n := by omega
  have hnum : (convNum σ n : ℝ) = ((convNum σ n).natAbs : ℝ) := by
    conv_rhs => rw [← Int.cast_natCast, hp_eq]
  have hconv : (σ.convergent n : ℝ) = ((convNum σ n).natAbs : ℝ) / (convDen σ n : ℝ) := by
    rw [convergent_eq_convNum_div_convDen hσ n, hnum]
  rw [hconv]
  exact two_le_natAbs_counterSum_rat (coprime_convNum_natAbs_convDen hσ n) hp_one hpq
    hp_odd hq_odd hx₀

end Papers.arxiv_2011_09467
