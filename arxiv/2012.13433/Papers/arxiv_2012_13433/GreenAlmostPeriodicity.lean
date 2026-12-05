module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliaksei Semchankau, Dmitry Shabanov, Ilya
   Shkredov, "Number of $A+B\ne C$ solutions in abelian groups and application to counting
   independent sets in hypergraphs", arXiv:2012.13433, https://arxiv.org/abs/2012.13433.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Combinatorics.Additive.Bohr
public import Papers.arxiv_2012_13433.Defs

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2012_13433.AlmostPeriodicity

/-!
# Green's Bohr-Set Almost-Periodicity in $\mathbb{Z}/p\mathbb{Z}$

Formalization of Theorem 3 (`\label{t:Green_AP}`, lines 275–286) from Section 2 of
`arXiv:2012.13433v1`:

For every prime $p$ (taking $p_0 = 2$) and dense subsets $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$
with $|A| \ge \alpha p$, $|B| \ge \beta p$, $\kappa = \sqrt{\alpha\beta} \ge (\log_2 p)^{-1/4}$,
$|\mathcal{C}(A, B)| = \gamma p$, and $\exp(-(\log_2 p)^{1/4}) \le \omega \le \gamma$, there exist a
shift $x \in \mathbb{Z}/p\mathbb{Z}$ and a character set
$\Gamma \subseteq \widehat{\mathbb{Z}/p\mathbb{Z}}$ of cardinality
$d = |\Gamma| \le 1000\,\kappa^{-2}\log_2(1/\omega)$ such that
$\mathcal{B} = \mathrm{Bohr}(\Gamma, \kappa / (64 d))$ satisfies
\[
  |(A + B) \cap (x + \mathcal{B})| \ge \left(1 - \frac{32\omega}{\kappa}\right) |\mathcal{B}|.
\]

## Main declarations

- `Papers.arxiv_2012_13433.exists_bohrFinset_card_add_inter_ge`: Theorem 3.

## Source correspondence

- `main.tex` (`arXiv:2012.13433v1`):
  - Section 2, Theorem 3 (`\label{t:Green_AP}`, lines 275–286):
    `exists_bohrFinset_card_add_inter_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter
open scoped BigOperators Pointwise

namespace Papers.arxiv_2012_13433

/-! ### Theorem 3: Green's Bohr-Set Almost-Periodicity in `ZMod p` -/

section GreenAlmostPeriodicity

private lemma exists_charSet_rpow_conv_le
    (p : ℕ) [Fact (Nat.Prime p)] (A B : Finset (ZMod p)) {α β κ ω : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β)
    (hA : α * (p : ℝ) ≤ #A) (hB : β * (p : ℝ) ≤ #B)
    (hκ : κ = Real.sqrt (α * β)) (hω_pos : 0 < ω) (h32ω_lt_κ : 32 * ω < κ) :
    let α' : ℝ := (#A : ℝ) / (p : ℝ)
    let β' : ℝ := (#B : ℝ) / (p : ℝ)
    let κ' : ℝ := Real.sqrt (α' * β')
    let m : ℕ := ⌈Real.logb 2 (κ / (32 * ω)) / 2⌉₊
    let q : ℝ := ((2 * m : ℕ) : ℝ)
    1 ≤ m ∧
      ∃ Γ : Finset (AddChar (ZMod p) ℂ),
        1 ≤ #Γ ∧ (#Γ : ℝ) ≤ 1000 * κ⁻¹ ^ 2 * Real.logb 2 (1 / ω) ∧
        let B_set := AddChar.bohrFinset Γ (κ / (64 * (#Γ : ℝ)))
        ∑ x : ZMod p, ∑ t ∈ B_set,
            |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q ≤
          ((κ' / 2) * κ' * (Fintype.card (ZMod p) : ℝ)) ^ q * (#B_set : ℝ) *
            (Fintype.card (ZMod p) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hκ_pos : 0 < κ := hκ ▸ Real.sqrt_pos.mpr (mul_pos hα0 hβ0)
  have hA_ne : A.Nonempty := by
    rw [← Finset.card_pos]
    exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hα0 hp_pos) hA)
  have hB_ne : B.Nonempty := by
    rw [← Finset.card_pos]
    exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hβ0 hp_pos) hB)
  set α' : ℝ := (#A : ℝ) / (p : ℝ)
  set β' : ℝ := (#B : ℝ) / (p : ℝ)
  set κ' : ℝ := Real.sqrt (α' * β')
  have hα'_ge : α ≤ α' := (le_div_iff₀ hp_pos).mpr hA
  have hβ'_ge : β ≤ β' := (le_div_iff₀ hp_pos).mpr hB
  have hα'_le1 : α' ≤ 1 := (div_le_one hp_pos).mpr (by
    exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card p))
  have hβ'_le1 : β' ≤ 1 := (div_le_one hp_pos).mpr (by
    exact_mod_cast (Finset.card_le_univ B).trans_eq (ZMod.card p))
  have hα'_pos : 0 < α' := lt_of_lt_of_le hα0 hα'_ge
  have hβ'_pos : 0 < β' := lt_of_lt_of_le hβ0 hβ'_ge
  have hκ'_ge : κ ≤ κ' := by
    rw [hκ]
    exact Real.sqrt_le_sqrt (mul_le_mul hα'_ge hβ'_ge hβ0.le hα'_pos.le)
  have hκ'_pos : 0 < κ' := lt_of_lt_of_le hκ_pos hκ'_ge
  have hκ'_le1 : κ' ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hκ_le_one : κ ≤ 1 := hκ'_ge.trans hκ'_le1
  set L : ℝ := Real.logb 2 (1 / ω)
  set ratio : ℝ := κ / (32 * ω)
  have hratio_gt1 : 1 < ratio := (one_lt_div (by positivity)).mpr h32ω_lt_κ
  have hratio_le_quarter : ratio ≤ (1 / ω) / 4 := by
    dsimp [ratio]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 4 * κ ≤ 32 := by linarith
    have h2 : 4 * κ * ω ≤ 32 * ω := mul_le_mul_of_nonneg_right h1 hω_pos.le
    linarith [show 1 / ω * (32 * ω) = 32 by field_simp [hω_pos.ne']]
  set m : ℕ := ⌈Real.logb 2 ratio / 2⌉₊
  have hlog_ratio_pos : 0 < Real.logb 2 ratio := Real.logb_pos (by norm_num) hratio_gt1
  have hm_ge : Real.logb 2 ratio / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
    have : (m : ℝ) = 0 := by simp [hm0]
    linarith
  have hm_le_half_L : (m : ℝ) ≤ L / 2 := by
    have hlog_le : Real.logb 2 ratio ≤ Real.logb 2 ((1 / ω) / 4) :=
      (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr hratio_le_quarter
    have hdiv_eq : (1 / ω) / 4 = (1 / ω) * (2 : ℝ) ^ (-2 : ℝ) := by norm_num; ring
    have hlog_sub : Real.logb 2 ((1 / ω) / 4) = L - 2 := by
      rw [hdiv_eq, Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num)]
      dsimp [L]; ring
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 ratio / 2 by positivity)
    dsimp [m]; linarith
  set ε : ℝ := (31 / 64) * κ'
  have hε_pos : 0 < ε := by positivity
  obtain ⟨Γ, hΓ_card_ge1, hΓ_nat, hmom⟩ :=
    exists_charSet_rpow_even_moment_addConvolution_sub_le A B hA_ne hB_ne hm1 hε_pos
  have hΓ_pos : (0 : ℝ) < (#Γ : ℝ) := Nat.cast_pos.mpr hΓ_card_ge1
  have hΓ_card_le : (#Γ : ℝ) ≤ 1000 * κ⁻¹ ^ 2 * L := by
    set k : ℕ := max 1 ⌈192 * (m : ℝ) * ε⁻¹ ^ 2⌉₊
    have hk_le_ceil : (k : ℝ) ≤ 192 * (m : ℝ) * ε⁻¹ ^ 2 + 1 := by
      have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ 192 * (m : ℝ) * ε⁻¹ ^ 2 by positivity)
      dsimp [k]
      rcases le_total 1 ⌈192 * (m : ℝ) * ε⁻¹ ^ 2⌉₊ with h1 | h1
      · rw [max_eq_right h1]; linarith
      · rw [max_eq_left h1]; norm_num; positivity
    have hcoeff : 192 * (m : ℝ) * ε⁻¹ ^ 2 ≤ 410 * κ⁻¹ ^ 2 * L := by
      have hinv_le : κ'⁻¹ ^ 2 ≤ κ⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ hκ_pos hκ'_ge) 2
      have hε_eq : 192 * (m : ℝ) * ε⁻¹ ^ 2 = (786432 / 961) * (m : ℝ) * κ'⁻¹ ^ 2 := by
        dsimp [ε]; field_simp [hκ'_pos.ne']; norm_num
      rw [hε_eq]
      have hstep1 : (786432 / 961 : ℝ) * (m : ℝ) ≤ 820 * (L / 2) := by
        have h1 : (786432 / 961 : ℝ) ≤ 820 := by norm_num
        have h2 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      calc ((786432 / 961) * (m : ℝ)) * κ'⁻¹ ^ 2
          ≤ (820 * (L / 2)) * κ⁻¹ ^ 2 :=
            mul_le_mul hstep1 hinv_le (sq_nonneg _) (by linarith)
        _ = 410 * κ⁻¹ ^ 2 * L := by ring
    have hκ_inv_ge1 : 1 ≤ κ⁻¹ ^ 2 := by
      have h1 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ_pos).mpr hκ_le_one
      nlinarith
    have hL_ge2 : 2 ≤ L := by
      have h1 : 2 ≤ (m : ℝ) * 2 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      linarith
    have h2_le : 2 ≤ κ⁻¹ ^ 2 * L := by
      calc (2 : ℝ) = 1 * 2 := by ring
        _ ≤ κ⁻¹ ^ 2 * L := mul_le_mul hκ_inv_ge1 hL_ge2 (by norm_num) (sq_nonneg _)
    have hΓ_r : (#Γ : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hΓ_nat
    linarith
  set r : ℝ := κ / (64 * (#Γ : ℝ))
  have hr_pos : 0 < r := by positivity
  set B_set := AddChar.bohrFinset Γ r
  set q : ℝ := ((2 * m : ℕ) : ℝ)
  refine ⟨hm1, Γ, hΓ_card_ge1, hΓ_card_le, ?_⟩
  have hstep := hmom hr_pos.le
  dsimp only at hstep ⊢
  have hr_le : r ≤ κ' / 64 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1_le : (1 : ℝ) ≤ (#Γ : ℝ) := by exact_mod_cast hΓ_card_ge1
    nlinarith
  have hsqrt_eq : Real.sqrt ((#A : ℝ) * (#B : ℝ)) = κ' * (p : ℝ) := by
    have hab : (#A : ℝ) * (#B : ℝ) = (α' * β') * (p : ℝ) ^ 2 := by
      dsimp [α', β']; field_simp [hp_pos.ne']
    rw [hab, Real.sqrt_mul (by positivity), Real.sqrt_sq hp_pos.le]
  have hbase_le : (ε + r) * Real.sqrt ((#A : ℝ) * (#B : ℝ)) ≤
      (κ' / 2) * κ' * (Fintype.card (ZMod p) : ℝ) := by
    rw [hsqrt_eq, ZMod.card p]
    calc (ε + r) * (κ' * (p : ℝ))
        ≤ ((31 / 64) * κ' + κ' / 64) * (κ' * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith) (by positivity)
      _ = (κ' / 2) * κ' * (p : ℝ) := by ring
  have hpow_le : ((ε + r) * Real.sqrt ((#A : ℝ) * (#B : ℝ))) ^ (2 * m) ≤
      ((κ' / 2) * κ' * (Fintype.card (ZMod p) : ℝ)) ^ q := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hbase_le (2 * m)
  have hsum_cast :
      (∑ x : ZMod p, ∑ t ∈ B_set,
        |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ q) =
      ∑ x : ZMod p, ∑ t ∈ B_set,
        |(A.addConvolution B (x + t) : ℝ) - (A.addConvolution B x : ℝ)| ^ (2 * m) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    exact Real.rpow_natCast _ (2 * m)
  rw [hsum_cast]
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

private lemma exists_bohrFinset_card_add_inter_ge_of_lt
    (p : ℕ) [Fact (Nat.Prime p)] (A B : Finset (ZMod p)) {α β κ ω : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β)
    (hA : α * (p : ℝ) ≤ #A) (hB : β * (p : ℝ) ≤ #B)
    (hκ : κ = Real.sqrt (α * β)) (hω_pos : 0 < ω) (h32ω_lt_κ : 32 * ω < κ) :
    ∃ (x : ZMod p) (Γ : Finset (AddChar (ZMod p) ℂ)),
      (#Γ : ℝ) ≤ 1000 * κ⁻¹ ^ 2 * Real.logb 2 (1 / ω) ∧
      let B_set := AddChar.bohrFinset Γ (κ / (64 * (#Γ : ℝ)))
      (1 - 32 * ω / κ) * (#B_set : ℝ) ≤ #((A + B) ∩ (x +ᵥ B_set)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hκ_pos : 0 < κ := hκ ▸ Real.sqrt_pos.mpr (mul_pos hα0 hβ0)
  set α' : ℝ := (#A : ℝ) / (p : ℝ)
  set β' : ℝ := (#B : ℝ) / (p : ℝ)
  set κ' : ℝ := Real.sqrt (α' * β')
  have hα'_pos : 0 < α' := lt_of_lt_of_le hα0 ((le_div_iff₀ hp_pos).mpr hA)
  have hβ'_pos : 0 < β' := lt_of_lt_of_le hβ0 ((le_div_iff₀ hp_pos).mpr hB)
  have hκ'_pos : 0 < κ' := Real.sqrt_pos.mpr (mul_pos hα'_pos hβ'_pos)
  have hA_eq : α' * (Fintype.card (ZMod p) : ℝ) ≤ #A := by
    rw [ZMod.card, div_mul_cancel₀ _ hp_pos.ne']
  have hB_eq : β' * (Fintype.card (ZMod p) : ℝ) ≤ #B := by
    rw [ZMod.card, div_mul_cancel₀ _ hp_pos.ne']
  set ratio : ℝ := κ / (32 * ω)
  have hratio_gt1 : 1 < ratio := (one_lt_div (by positivity)).mpr h32ω_lt_κ
  set m : ℕ := ⌈Real.logb 2 ratio / 2⌉₊
  set q : ℝ := ((2 * m : ℕ) : ℝ)
  obtain ⟨hm1, Γ, hΓ1, hΓ_card_le, hconv⟩ :=
    exists_charSet_rpow_conv_le p A B hα0 hβ0 hA hB hκ hω_pos h32ω_lt_κ
  have hq1 : 1 ≤ q := by
    have hnat : 1 ≤ 2 * m := by dsimp [m, ratio] at hm1 ⊢; omega
    dsimp [q]; exact_mod_cast hnat
  have hΓ_pos : (0 : ℝ) < (#Γ : ℝ) := Nat.cast_pos.mpr hΓ1
  set r : ℝ := κ / (64 * (#Γ : ℝ))
  have hr_pos : 0 < r := by positivity
  set B_set := AddChar.bohrFinset Γ r
  have hB_ne_set : B_set.Nonempty := ⟨0, AddChar.zero_mem_bohrFinset hr_pos.le⟩
  obtain ⟨x, hx⟩ := exists_vadd_bohrFinset_inter_ge_of_rpow_sum_le
    A B B_set hB_ne_set hα'_pos hβ'_pos hA_eq hB_eq rfl
    (half_pos hκ'_pos).le hq1 hconv
  have hpow_le : ((κ' / 2) / κ') ^ q ≤ 32 * ω / κ := by
    have hhalf : (κ' / 2) / κ' = (2 : ℝ)⁻¹ := by field_simp [hκ'_pos.ne']
    rw [hhalf, Real.inv_rpow zero_le_two]
    have hlog_le_q : Real.logb 2 ratio ≤ q := by
      have hm_ge : Real.logb 2 ratio / 2 ≤ (m : ℝ) := Nat.le_ceil _
      have h1 : Real.logb 2 ratio ≤ 2 * (m : ℝ) := by linarith
      simpa only [q, Nat.cast_mul, Nat.cast_ofNat] using h1
    have h2pow : (2 : ℝ) ^ Real.logb 2 ratio ≤ (2 : ℝ) ^ q :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le_q
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h2pow
    have hinv_le := inv_anti₀ (by positivity) h2pow
    have hinv_eq : ratio⁻¹ = 32 * ω / κ := by
      dsimp [ratio]; field_simp [hκ_pos.ne', hω_pos.ne']
    rwa [hinv_eq] at hinv_le
  refine ⟨x, Γ, hΓ_card_le, ?_⟩
  dsimp only
  have hcoeff_le : 1 - 32 * ω / κ ≤ 1 - ((κ' / 2) / κ') ^ q := sub_le_sub_left hpow_le 1
  exact (mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)).trans hx

/-- **Theorem 3 (`\label{t:Green_AP}`, Green's Bohr-set almost-periodicity in `ZMod p`)**: for every
sufficiently large prime `p`, subsets `A, B ⊆ ZMod p` with `#A ≥ α * p`, `#B ≥ β * p`,
`κ = √(αβ) ≥ (log₂ p)^(-1/4)`, `#(univ \ (A + B)) = γ * p`, and `exp(-(log₂ p)^(1/4)) ≤ ω ≤ γ`,
there exist a shift `x : ZMod p` and a character set `Γ` with `d = #Γ ≤ 1000 * κ⁻² * log₂(1 / ω)`
such that `B_set := AddChar.bohrFinset Γ (κ / (64 * d))` satisfies
`(1 - 32 * ω / κ) * #B_set ≤ #((A + B) ∩ (x +ᵥ B_set))`. -/
theorem exists_bohrFinset_card_add_inter_ge :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact (Nat.Prime p)], p₀ ≤ p →
      ∀ (A B : Finset (ZMod p)) {α β κ γ ω : ℝ},
        0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
        α * (p : ℝ) ≤ #A → β * (p : ℝ) ≤ #B →
        κ = Real.sqrt (α * β) →
        (Real.logb 2 (p : ℝ)) ^ (-(1 : ℝ) / 4) ≤ κ →
        (#(Finset.univ \ (A + B)) : ℝ) = γ * (p : ℝ) →
        Real.exp (-((Real.logb 2 (p : ℝ)) ^ ((1 : ℝ) / 4))) ≤ ω →
        ω ≤ γ →
        ∃ (x : ZMod p) (Γ : Finset (AddChar (ZMod p) ℂ)),
          (#Γ : ℝ) ≤ 1000 * κ⁻¹ ^ 2 * Real.logb 2 (1 / ω) ∧
          let B_set := AddChar.bohrFinset Γ (κ / (64 * (#Γ : ℝ)))
          (1 - 32 * ω / κ) * (#B_set : ℝ) ≤ #((A + B) ∩ (x +ᵥ B_set)) := by
  refine ⟨2, fun p hp _ A B α β κ γ ω hα0 _ hβ0 _ hA hB hκ _ hγ hω_lb hωγ ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hω_pos : 0 < ω := lt_of_lt_of_le (Real.exp_pos _) hω_lb
  have hγ_le_one : γ ≤ 1 := by
    have hcard_le : (#(Finset.univ \ (A + B)) : ℝ) ≤ (p : ℝ) := by
      have h1 : #(Finset.univ \ (A + B)) ≤ p :=
        (Finset.card_le_univ _).trans_eq (ZMod.card p)
      exact_mod_cast h1
    rw [hγ] at hcard_le
    nlinarith
  have hω_le_one : ω ≤ 1 := hωγ.trans hγ_le_one
  have hκ_pos : 0 < κ := hκ ▸ Real.sqrt_pos.mpr (mul_pos hα0 hβ0)
  by_cases htriv : 1 ≤ 32 * ω / κ
  · refine ⟨0, ∅, ?_, ?_⟩
    · simp only [Finset.card_empty, CharP.cast_eq_zero]
      have hL_nn : 0 ≤ Real.logb 2 (1 / ω) :=
        Real.logb_nonneg (by norm_num) (one_le_one_div hω_pos hω_le_one)
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hL_nn
    · dsimp only
      have hnonpos : (1 - 32 * ω / κ) * (#(AddChar.bohrFinset (∅ : Finset (AddChar (ZMod p) ℂ))
          (κ / (64 * ((∅ : Finset (AddChar (ZMod p) ℂ)).card : ℝ)))) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htriv) (Nat.cast_nonneg _)
      exact hnonpos.trans (Nat.cast_nonneg _)
  · push Not at htriv
    exact exists_bohrFinset_card_add_inter_ge_of_lt p A B hα0 hβ0 hA hB hκ hω_pos
      ((div_lt_one hκ_pos).mp htriv)

end GreenAlmostPeriodicity

end Papers.arxiv_2012_13433
