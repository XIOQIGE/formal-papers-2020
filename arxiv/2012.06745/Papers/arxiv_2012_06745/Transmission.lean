module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yao Xuan, Robert Balkin, Jiequn Han, Ruimeng Hu, Hector D. Ceniceros,
"Optimal Policies for a Pandemic: A Stochastic Game Approach and a Deep Learning Algorithm",
arXiv:2012.06745 (v1), https://arxiv.org/abs/2012.06745v1. Original paper copyright (c) 2020
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Region SEIR Transmission Rates, Lockdown Coupling, and Travel-Flux Reduction

Formalizes the travel-induced inter-region transmission model, lockdown attenuation factor,
diagonal/off-diagonal remainder bounds from the travel-flux derivation, transmission dominance
thresholds, and the NY-NJ-PA COVID-19 case-study parameters from Xuan–Balkin–Han–Hu–Ceniceros
(arXiv:2012.06745v1).

## Main declarations

- **Core definitions and APIs**:
  `Papers.arxiv_2012_06745.travelFluxRate`, `Papers.arxiv_2012_06745.travelFluxRate_def`,
  `Papers.arxiv_2012_06745.travelFluxRate_apply`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_def`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_apply`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_eq_div`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_def`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_apply`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_self`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_of_ne`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_def`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_apply`.
- **Travel-flux reduction and remainder bounds**:
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_ne`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_ne_eq_effective_two`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_ne_nonneg`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_ne_le`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_eq`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_eq_nonneg`,
  `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_eq_le`.
- **Positivity, scaling symmetries, and dominance thresholds**:
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_self_pos`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_ne_pos`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_pos`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_pos_of_nonneg`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_mul_sq_comm`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_div_swap`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_ne_div_self`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_mul_lt_self_of_mul_lt`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_mul_lt_self`,
  `Papers.arxiv_2012_06745.effectiveTransmissionRate_lt_self`.
- **Lockdown attenuation properties**:
  `Papers.arxiv_2012_06745.effectiveLockdownRate_theta_zero`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_theta_one`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_nonneg`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_antitoneOn_left`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_antitoneOn_right`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_antitoneOn`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_le`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_antitoneOn_theta`.
- **NY-NJ-PA COVID-19 witness**:
  `Papers.arxiv_2012_06745.nyNjPaBeta0`, `Papers.arxiv_2012_06745.nyNjPaBeta0_def`,
  `Papers.arxiv_2012_06745.nyNjPaBeta0_pos`,
  `Papers.arxiv_2012_06745.nyNjPaPopulations`,
  `Papers.arxiv_2012_06745.nyNjPaPopulations_def`,
  `Papers.arxiv_2012_06745.nyNjPaPopulations_apply`,
  `Papers.arxiv_2012_06745.nyNjPaPopulations_pos`,
  `Papers.arxiv_2012_06745.nyNjPaTravelFraction`,
  `Papers.arxiv_2012_06745.nyNjPaTravelFraction_def`,
  `Papers.arxiv_2012_06745.nyNjPaTravelFraction_apply`,
  `Papers.arxiv_2012_06745.nyNjPaTravelFraction_nonneg`,
  `Papers.arxiv_2012_06745.nyNjPaTravelFraction_pos`,
  `Papers.arxiv_2012_06745.nyNjPaTravelFraction_row_sum`,
  `Papers.arxiv_2012_06745.nyNjPa_effectiveTransmissionRate_pos`,
  `Papers.arxiv_2012_06745.nyNjPa_effectiveTransmissionRate_dominance`.

## Source correspondence

- `main.tex` (arXiv:2012.06745v1):
  - Section 2, `\eqref{def:St}` and item `S` (lines 203–220):
    `Papers.arxiv_2012_06745.effectiveLockdownRate`,
    `Papers.arxiv_2012_06745.effectiveTransmissionRate_pos`,
    `Papers.arxiv_2012_06745.effectiveTransmissionRate_lt_self`,
    `Papers.arxiv_2012_06745.effectiveLockdownRate_antitoneOn`,
    `Papers.arxiv_2012_06745.effectiveLockdownRate_theta_one`.
  - Section 4.1,  and `\eqref{def:Beta}` (lines 417–441):
    `Papers.arxiv_2012_06745.effectiveTransmissionRate`, `Papers.arxiv_2012_06745.nyNjPaBeta0`,
    `Papers.arxiv_2012_06745.effectiveTransmissionRate_mul_lt_self`.
  - Section 4.2,  (lines 443–495):
    `Papers.arxiv_2012_06745.nyNjPaPopulations`, `Papers.arxiv_2012_06745.nyNjPaTravelFraction`,
    `Papers.arxiv_2012_06745.nyNjPaTravelFraction_row_sum`,
    `Papers.arxiv_2012_06745.nyNjPa_effectiveTransmissionRate_pos`,
    `Papers.arxiv_2012_06745.nyNjPa_effectiveTransmissionRate_dominance`,
    `Papers.arxiv_2012_06745.effectiveLockdownRate_theta_zero`.
  - Appendix A.3,  and `\eqref{def:flux}` (lines 618–639):
    `Papers.arxiv_2012_06745.travelFluxRate`, `Papers.arxiv_2012_06745.scaledTravelFluxRate`,
    `Papers.arxiv_2012_06745.scaledTravelFluxRate_ne_eq_effective_two`,
    `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_ne`,
    `Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_eq`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2012_06745

/-! ### Core Definitions -/

/-- Unscaled travel-induced infection flux from infectious individuals in region `k` to
susceptible individuals in region `n`, summing over all host regions `l : Fin N`. -/
def travelFluxRate (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ) (P S I : Fin N → ℝ)
    (n k : Fin N) : ℝ :=
  ∑ l : Fin N, (β * f n l * S n) * (f k l * I k * P k)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.travelFluxRate`. -/
theorem travelFluxRate_def (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ) (P S I : Fin N → ℝ) :
    travelFluxRate N β f P S I = fun n k ↦
      ∑ l : Fin N, (β * f n l * S n) * (f k l * I k * P k) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_06745.travelFluxRate`. -/
@[simp, grind =]
theorem travelFluxRate_apply (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ) (P S I : Fin N → ℝ)
    (n k : Fin N) :
    travelFluxRate N β f P S I n k =
      ∑ l : Fin N, (β * f n l * S n) * (f k l * I k * P k) :=
  rfl

/-- Population-scaled travel-induced infection flux into proportion `E n` from infectious
individuals in region `k`, defined as `travelFluxRate N β f P S I n k / P n`. -/
def scaledTravelFluxRate (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ) (P S I : Fin N → ℝ)
    (n k : Fin N) : ℝ :=
  travelFluxRate N β f P S I n k / P n

/-- Definitional unfolding of `Papers.arxiv_2012_06745.scaledTravelFluxRate`. -/
theorem scaledTravelFluxRate_def (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ)
    (P S I : Fin N → ℝ) :
    scaledTravelFluxRate N β f P S I = fun n k ↦
      travelFluxRate N β f P S I n k / P n :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_06745.scaledTravelFluxRate`. -/
@[simp, grind =]
theorem scaledTravelFluxRate_apply (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ)
    (P S I : Fin N → ℝ) (n k : Fin N) :
    scaledTravelFluxRate N β f P S I n k =
      (∑ l : Fin N, (β * f n l * S n) * (f k l * I k * P k)) / P n :=
  rfl

/-- Expresses `Papers.arxiv_2012_06745.scaledTravelFluxRate` as `travelFluxRate / P n`. -/
theorem scaledTravelFluxRate_eq_div (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ)
    (P S I : Fin N → ℝ) (n k : Fin N) :
    scaledTravelFluxRate N β f P S I n k = travelFluxRate N β f P S I n k / P n :=
  rfl

/-- Effective inter-region transmission coefficient `β^{nk}` obtained by retaining only
home-region interactions (`l = n` and `l = k`) in the travel-flux sum. -/
def effectiveTransmissionRate (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ) (P : Fin N → ℝ)
    (n k : Fin N) : ℝ :=
  if k = n then β * (f n n) ^ 2 else β * (f n k * f k k + f k n * f n n) * (P k / P n)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.effectiveTransmissionRate`. -/
theorem effectiveTransmissionRate_def (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ)
    (P : Fin N → ℝ) :
    effectiveTransmissionRate N β f P = fun n k ↦
      if k = n then β * (f n n) ^ 2
      else β * (f n k * f k k + f k n * f n n) * (P k / P n) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_06745.effectiveTransmissionRate`. -/
@[simp, grind =]
theorem effectiveTransmissionRate_apply (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ)
    (P : Fin N → ℝ) (n k : Fin N) :
    effectiveTransmissionRate N β f P n k =
      if k = n then β * (f n n) ^ 2
      else β * (f n k * f k k + f k n * f n n) * (P k / P n) :=
  rfl

/-- Diagonal evaluation of `Papers.arxiv_2012_06745.effectiveTransmissionRate`. -/
theorem effectiveTransmissionRate_self (N : ℕ) (β : ℝ) (f : Fin N → Fin N → ℝ)
    (P : Fin N → ℝ) (n : Fin N) :
    effectiveTransmissionRate N β f P n n = β * (f n n) ^ 2 := by
  simp [effectiveTransmissionRate_apply]

/-- Off-diagonal evaluation of `Papers.arxiv_2012_06745.effectiveTransmissionRate` when
`k ≠ n`. -/
theorem effectiveTransmissionRate_of_ne {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n k : Fin N} (hkn : k ≠ n) :
    effectiveTransmissionRate N β f P n k =
      β * (f n k * f k k + f k n * f n n) * (P k / P n) := by
  simp [effectiveTransmissionRate_apply, hkn]

/-- Lockdown-attenuated transmission rate `β^{nk} (1 - θ ℓ_n) (1 - θ ℓ_k)` under adherence `θ`
and regional lockdown levels `ℓ_n, ℓ_k`. -/
def effectiveLockdownRate (βnk θ ℓn ℓk : ℝ) : ℝ :=
  βnk * (1 - θ * ℓn) * (1 - θ * ℓk)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.effectiveLockdownRate`. -/
theorem effectiveLockdownRate_def :
    effectiveLockdownRate = fun βnk θ ℓn ℓk ↦ βnk * (1 - θ * ℓn) * (1 - θ * ℓk) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_06745.effectiveLockdownRate`. -/
@[simp, grind =]
theorem effectiveLockdownRate_apply (βnk θ ℓn ℓk : ℝ) :
    effectiveLockdownRate βnk θ ℓn ℓk = βnk * (1 - θ * ℓn) * (1 - θ * ℓk) :=
  rfl

/-! ### Travel-Flux Reduction Identities and Remainder Bounds -/

/-- Exact remainder between the scaled travel flux and the effective transmission model for two
distinct regions `n ≠ k`, isolating third-party transit terms `l ≠ n, k`. -/
theorem scaledTravelFluxRate_sub_effective_ne {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P S I : Fin N → ℝ} {n k : Fin N} (hnk : n ≠ k) (hPn : P n ≠ 0) :
    scaledTravelFluxRate N β f P S I n k - effectiveTransmissionRate N β f P n k * S n * I k =
      ∑ l ∈ (Finset.univ.erase n).erase k, β * f n l * f k l * (P k / P n) * S n * I k := by
  have hk_mem : k ∈ Finset.univ.erase n :=
    Finset.mem_erase.mpr ⟨hnk.symm, Finset.mem_univ k⟩
  have hsum :
      (∑ l : Fin N, (β * f n l * S n) * (f k l * I k * P k)) =
        (β * f n n * S n) * (f k n * I k * P k) +
          ((β * f n k * S n) * (f k k * I k * P k) +
            ∑ l ∈ (Finset.univ.erase n).erase k,
              (β * f n l * S n) * (f k l * I k * P k)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    congr 1
    rw [← Finset.add_sum_erase (Finset.univ.erase n) _ hk_mem]
  rw [scaledTravelFluxRate_apply, effectiveTransmissionRate_of_ne hnk.symm, hsum]
  have hterm :
      (∑ l ∈ (Finset.univ.erase n).erase k, (β * f n l * S n) * (f k l * I k * P k)) / P n =
        ∑ l ∈ (Finset.univ.erase n).erase k, β * f n l * f k l * (P k / P n) * S n * I k := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    field_simp
  rw [add_div, add_div, hterm]
  field_simp
  ring

/-- Exact coincidence between the scaled travel flux and the two-region effective transmission
model for `N = 2` and `n ≠ k`. -/
theorem scaledTravelFluxRate_ne_eq_effective_two {β : ℝ} {f : Fin 2 → Fin 2 → ℝ}
    {P S I : Fin 2 → ℝ} {n k : Fin 2} (hnk : n ≠ k) (hPn : P n ≠ 0) :
    scaledTravelFluxRate 2 β f P S I n k =
      effectiveTransmissionRate 2 β f P n k * S n * I k := by
  have hempty : ((Finset.univ : Finset (Fin 2)).erase n).erase k = ∅ := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
      not_and]
    fin_cases n <;> fin_cases k <;> fin_cases l <;> simp_all
  have hsub := scaledTravelFluxRate_sub_effective_ne (β := β) (f := f) (P := P) (S := S)
    (I := I) hnk hPn
  rw [hempty, Finset.sum_empty] at hsub
  exact sub_eq_zero.mp hsub

/-- Nonnegativity of the third-party off-diagonal remainder in
`Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_ne` under nonnegativity of
parameters and travel fractions. -/
theorem scaledTravelFluxRate_sub_effective_ne_nonneg {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P S I : Fin N → ℝ} {n k : Fin N} (hnk : n ≠ k) (hPn : 0 < P n) (hPk : 0 ≤ P k)
    (hβ : 0 ≤ β) (hSn : 0 ≤ S n) (hIk : 0 ≤ I k)
    (hf : ∀ l, l ≠ n → l ≠ k → 0 ≤ f n l ∧ 0 ≤ f k l) :
    0 ≤ scaledTravelFluxRate N β f P S I n k -
      effectiveTransmissionRate N β f P n k * S n * I k := by
  rw [scaledTravelFluxRate_sub_effective_ne hnk hPn.ne']
  refine Finset.sum_nonneg fun l hl ↦ ?_
  have hl' : l ≠ k ∧ l ≠ n := by simpa [Finset.mem_erase] using hl
  obtain ⟨hfnl, hfkl⟩ := hf l hl'.2 hl'.1
  have hdiv : 0 ≤ P k / P n := div_nonneg hPk hPn.le
  positivity

/-- Quantitative upper bound on the off-diagonal remainder when third-party travel fractions
satisfy `0 ≤ f n l, f k l ≤ δ`. -/
theorem scaledTravelFluxRate_sub_effective_ne_le {N : ℕ} {β δ : ℝ} {f : Fin N → Fin N → ℝ}
    {P S I : Fin N → ℝ} {n k : Fin N} (hnk : n ≠ k) (hPn : 0 < P n) (hPk : 0 ≤ P k)
    (hβ : 0 ≤ β) (hSn : 0 ≤ S n) (hIk : 0 ≤ I k)
    (hf_nonneg : ∀ l, l ≠ n → l ≠ k → 0 ≤ f n l ∧ 0 ≤ f k l)
    (hf_le : ∀ l, l ≠ n → l ≠ k → f n l ≤ δ ∧ f k l ≤ δ) :
    scaledTravelFluxRate N β f P S I n k - effectiveTransmissionRate N β f P n k * S n * I k ≤
      ((N : ℝ) - 2) * β * δ ^ 2 * (P k / P n) * S n * I k := by
  rw [scaledTravelFluxRate_sub_effective_ne hnk hPn.ne']
  have hk_mem : k ∈ (Finset.univ : Finset (Fin N)).erase n :=
    Finset.mem_erase.mpr ⟨hnk.symm, Finset.mem_univ k⟩
  have hcard_le : 2 ≤ N :=
    Finset.one_lt_card.mpr ⟨n, Finset.mem_univ n, k, Finset.mem_univ k, hnk⟩ |>.trans_eq
      (Finset.card_fin N)
  have hcard : (((Finset.univ : Finset (Fin N)).erase n).erase k).card = N - 2 := by
    rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem (Finset.mem_univ n),
      Finset.card_fin, Nat.sub_sub]
  have hdiv : 0 ≤ P k / P n := div_nonneg hPk hPn.le
  calc
    (∑ l ∈ (Finset.univ.erase n).erase k, β * f n l * f k l * (P k / P n) * S n * I k)
        ≤ ∑ _l ∈ (Finset.univ.erase n).erase k, β * δ ^ 2 * (P k / P n) * S n * I k := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl' : l ≠ k ∧ l ≠ n := by simpa [Finset.mem_erase] using hl
          have h0 := hf_nonneg l hl'.2 hl'.1
          have h1 := hf_le l hl'.2 hl'.1
          have hδ : 0 ≤ δ := h0.2.trans h1.2
          have hmul : f n l * f k l ≤ δ ^ 2 := by
            rw [sq]
            exact mul_le_mul h1.1 h1.2 h0.2 hδ
          have hfac : β * (f n l * f k l) * (P k / P n) * S n * I k ≤
              β * δ ^ 2 * (P k / P n) * S n * I k := by
            gcongr
          linarith [show β * f n l * f k l * (P k / P n) * S n * I k =
            β * (f n l * f k l) * (P k / P n) * S n * I k by ring]
    _ = (((Finset.univ.erase n).erase k).card : ℝ) * (β * δ ^ 2 * (P k / P n) * S n * I k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((N : ℝ) - 2) * β * δ ^ 2 * (P k / P n) * S n * I k := by
          rw [hcard, Nat.cast_sub hcard_le, Nat.cast_ofNat]
          ring

/-- Exact remainder between the scaled travel flux and the effective transmission model on the
diagonal `k = n`, isolating away-region infections `l ≠ n`. -/
theorem scaledTravelFluxRate_sub_effective_eq {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P S I : Fin N → ℝ} {n : Fin N} (hPn : P n ≠ 0) :
    scaledTravelFluxRate N β f P S I n n - effectiveTransmissionRate N β f P n n * S n * I n =
      ∑ l ∈ Finset.univ.erase n, β * (f n l) ^ 2 * S n * I n := by
  have hsum :
      (∑ l : Fin N, (β * f n l * S n) * (f n l * I n * P n)) / P n =
        ∑ l : Fin N, β * (f n l) ^ 2 * S n * I n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    field_simp
  rw [scaledTravelFluxRate_apply, effectiveTransmissionRate_self, hsum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  ring

/-- Nonnegativity of the away-region diagonal remainder in
`Papers.arxiv_2012_06745.scaledTravelFluxRate_sub_effective_eq`. -/
theorem scaledTravelFluxRate_sub_effective_eq_nonneg {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P S I : Fin N → ℝ} {n : Fin N} (hPn : P n ≠ 0) (hβ : 0 ≤ β) (hSn : 0 ≤ S n)
    (hIn : 0 ≤ I n) :
    0 ≤ scaledTravelFluxRate N β f P S I n n -
      effectiveTransmissionRate N β f P n n * S n * I n := by
  rw [scaledTravelFluxRate_sub_effective_eq hPn]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  positivity

/-- Quantitative upper bound on the diagonal remainder when away-region travel fractions
satisfy `0 ≤ f n l ≤ δ` for all `l ≠ n`. -/
theorem scaledTravelFluxRate_sub_effective_eq_le {N : ℕ} {β δ : ℝ} {f : Fin N → Fin N → ℝ}
    {P S I : Fin N → ℝ} {n : Fin N} (hPn : P n ≠ 0) (hβ : 0 ≤ β) (hSn : 0 ≤ S n)
    (hIn : 0 ≤ I n) (hf_nonneg : ∀ l, l ≠ n → 0 ≤ f n l)
    (hf_le : ∀ l, l ≠ n → f n l ≤ δ) :
    scaledTravelFluxRate N β f P S I n n - effectiveTransmissionRate N β f P n n * S n * I n ≤
      ((N : ℝ) - 1) * β * δ ^ 2 * S n * I n := by
  rw [scaledTravelFluxRate_sub_effective_eq hPn]
  have hpos : 1 ≤ N := Fin.pos n
  have hcard : ((Finset.univ : Finset (Fin N)).erase n).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_fin]
  calc
    (∑ l ∈ Finset.univ.erase n, β * (f n l) ^ 2 * S n * I n)
        ≤ ∑ _l ∈ Finset.univ.erase n, β * δ ^ 2 * S n * I n := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hln : l ≠ n := Finset.ne_of_mem_erase hl
          have hsq : (f n l) ^ 2 ≤ δ ^ 2 := by
            have h0 := hf_nonneg l hln
            have h1 := hf_le l hln
            rw [sq, sq]
            exact mul_le_mul h1 h1 h0 (h0.trans h1)
          gcongr
    _ = (((Finset.univ : Finset (Fin N)).erase n).card : ℝ) * (β * δ ^ 2 * S n * I n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((N : ℝ) - 1) * β * δ ^ 2 * S n * I n := by
          rw [hcard, Nat.cast_sub hpos, Nat.cast_one]
          ring

/-! ### Positivity, Scaling Symmetries, and Dominance Thresholds -/

/-- Strict positivity of diagonal transmission rates `β^{nn}` when `0 < β` and `0 < f n n`. -/
theorem effectiveTransmissionRate_self_pos {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n : Fin N} (hβ : 0 < β) (hfnn : 0 < f n n) :
    0 < effectiveTransmissionRate N β f P n n := by
  rw [effectiveTransmissionRate_self]
  positivity

/-- Strict positivity of off-diagonal transmission rates `β^{nk}` (`k ≠ n`) under positive
`β`, positive populations, and positive cross-travel interaction `f n k * f k k + f k n * f n n`. -/
theorem effectiveTransmissionRate_ne_pos {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n k : Fin N} (hkn : k ≠ n) (hβ : 0 < β) (hPn : 0 < P n)
    (hPk : 0 < P k) (hf : 0 < f n k * f k k + f k n * f n n) :
    0 < effectiveTransmissionRate N β f P n k := by
  rw [effectiveTransmissionRate_of_ne hkn]
  positivity

/-- Strict positivity of every entry `effectiveTransmissionRate N β f P n k` under positive
`β`, populations, and travel fractions. -/
theorem effectiveTransmissionRate_pos {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} (hβ : 0 < β) (hP : ∀ i, 0 < P i) (hf : ∀ i j, 0 < f i j)
    (n k : Fin N) : 0 < effectiveTransmissionRate N β f P n k := by
  by_cases hkn : k = n
  · rw [hkn]
    exact effectiveTransmissionRate_self_pos hβ (hf n n)
  · exact effectiveTransmissionRate_ne_pos hkn hβ (hP n) (hP k)
      (add_pos (mul_pos (hf n k) (hf k k)) (mul_pos (hf k n) (hf n n)))

/-- Strict positivity of `effectiveTransmissionRate N β f P n k` under positive diagonal
fractions, nonnegative off-diagonal fractions, and at least one positive travel link when
`k ≠ n`. -/
theorem effectiveTransmissionRate_pos_of_nonneg {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n k : Fin N} (hβ : 0 < β) (hPn : 0 < P n) (hPk : 0 < P k)
    (hfnn : 0 < f n n) (hfkk : 0 < f k k) (hfnk : 0 ≤ f n k) (hfkn : 0 ≤ f k n)
    (hne : k ≠ n → 0 < f n k ∨ 0 < f k n) :
    0 < effectiveTransmissionRate N β f P n k := by
  by_cases hkn : k = n
  · subst hkn
    exact effectiveTransmissionRate_self_pos hβ hfnn
  · refine effectiveTransmissionRate_ne_pos hkn hβ hPn hPk ?_
    rcases hne hkn with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h hfkk) (mul_nonneg hfkn hfnn.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hfnk hfkk.le) (mul_pos h hfnn)

/-- Population-squared symmetry `(P n)^2 * β^{nk} = (P k)^2 * β^{kn}` of the effective
transmission matrix. -/
theorem effectiveTransmissionRate_mul_sq_comm {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n k : Fin N} (hPn : P n ≠ 0) (hPk : P k ≠ 0) :
    (P n) ^ 2 * effectiveTransmissionRate N β f P n k =
      (P k) ^ 2 * effectiveTransmissionRate N β f P k n := by
  by_cases hkn : k = n
  · subst hkn
    rfl
  · have hnk : n ≠ k := fun h ↦ hkn h.symm
    rw [effectiveTransmissionRate_of_ne hkn, effectiveTransmissionRate_of_ne hnk]
    field_simp
    ring

/-- Ratio identity `β^{nk} / β^{kn} = (P k / P n)^2` whenever `P n ≠ 0`, `P k ≠ 0`, and
`β^{kn} ≠ 0`. -/
theorem effectiveTransmissionRate_div_swap {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n k : Fin N} (hPn : P n ≠ 0) (hPk : P k ≠ 0)
    (hne : effectiveTransmissionRate N β f P k n ≠ 0) :
    effectiveTransmissionRate N β f P n k / effectiveTransmissionRate N β f P k n =
      (P k / P n) ^ 2 := by
  have hcomm := effectiveTransmissionRate_mul_sq_comm (β := β) (f := f) hPn hPk
  rw [div_eq_iff hne]
  calc
    effectiveTransmissionRate N β f P n k =
        ((P n) ^ 2 * effectiveTransmissionRate N β f P n k) / (P n) ^ 2 := by
          field_simp
    _ = ((P k) ^ 2 * effectiveTransmissionRate N β f P k n) / (P n) ^ 2 := by
          rw [hcomm]
    _ = (P k / P n) ^ 2 * effectiveTransmissionRate N β f P k n := by
          field_simp

/-- Ratio between off-diagonal `β^{nk}` (`k ≠ n`) and diagonal `β^{nn}`. -/
theorem effectiveTransmissionRate_ne_div_self {N : ℕ} {β : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n k : Fin N} (hkn : k ≠ n) (hβ : β ≠ 0) (hfnn : f n n ≠ 0)
    (hPn : P n ≠ 0) :
    effectiveTransmissionRate N β f P n k / effectiveTransmissionRate N β f P n n =
      ((f n k * f k k + f k n * f n n) / (f n n) ^ 2) * (P k / P n) := by
  rw [effectiveTransmissionRate_of_ne hkn, effectiveTransmissionRate_self]
  field_simp

/-- Explicit multiplicative threshold ensuring `C * β^{nk} < β^{nn}` whenever off-diagonal
travel fractions satisfy `f n k, f k n ≤ δ`. -/
theorem effectiveTransmissionRate_mul_lt_self_of_mul_lt {N : ℕ} {β C δ : ℝ}
    {f : Fin N → Fin N → ℝ} {P : Fin N → ℝ} {n k : Fin N} (hkn : k ≠ n) (hC : 0 ≤ C)
    (hβ : 0 < β) (hPn : 0 < P n) (hPk : 0 ≤ P k) (hfnn : 0 < f n n) (hfkk : 0 ≤ f k k)
    (hfnk : f n k ≤ δ) (hfkn : f k n ≤ δ)
    (hδ : C * δ * (f k k + f n n) * (P k / P n) < (f n n) ^ 2) :
    C * effectiveTransmissionRate N β f P n k < effectiveTransmissionRate N β f P n n := by
  rw [effectiveTransmissionRate_of_ne hkn, effectiveTransmissionRate_self]
  have hdiv : 0 ≤ P k / P n := div_nonneg hPk hPn.le
  have hcross : f n k * f k k + f k n * f n n ≤ δ * (f k k + f n n) := by
    have h1 : f n k * f k k ≤ δ * f k k := mul_le_mul_of_nonneg_right hfnk hfkk
    have h2 : f k n * f n n ≤ δ * f n n := mul_le_mul_of_nonneg_right hfkn hfnn.le
    linarith
  have hle :
      C * (β * (f n k * f k k + f k n * f n n) * (P k / P n)) ≤
        β * (C * δ * (f k k + f n n) * (P k / P n)) := by
    have hmul : C * β * (P k / P n) * (f n k * f k k + f k n * f n n) ≤
        C * β * (P k / P n) * (δ * (f k k + f n n)) :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    linarith
  have hlt : β * (C * δ * (f k k + f n n) * (P k / P n)) < β * (f n n) ^ 2 :=
    mul_lt_mul_of_pos_left hδ hβ
  exact hle.trans_lt hlt

/-- Explicit travel-fraction dominance theorem: if `f n k, f k n ≤ δ` and
`δ < (f n n)^2 / (C * (f k k + f n n) * (P k / P n))`, then `C * β^{nk} < β^{nn}`. -/
theorem effectiveTransmissionRate_mul_lt_self {N : ℕ} {β C δ : ℝ}
    {f : Fin N → Fin N → ℝ} {P : Fin N → ℝ} {n k : Fin N} (hkn : k ≠ n) (hC : 0 < C)
    (hβ : 0 < β) (hPn : 0 < P n) (hPk : 0 < P k) (hfnn : 0 < f n n) (hfkk : 0 ≤ f k k)
    (hfnk : f n k ≤ δ) (hfkn : f k n ≤ δ)
    (hδ : δ < (f n n) ^ 2 / (C * (f k k + f n n) * (P k / P n))) :
    C * effectiveTransmissionRate N β f P n k < effectiveTransmissionRate N β f P n n := by
  have hdenom : 0 < C * (f k k + f n n) * (P k / P n) := by
    have hsum : 0 < f k k + f n n := add_pos_of_nonneg_of_pos hfkk hfnn
    have hdiv : 0 < P k / P n := div_pos hPk hPn
    positivity
  have hmul : C * δ * (f k k + f n n) * (P k / P n) < (f n n) ^ 2 := by
    have h1 := (lt_div_iff₀ hdenom).mp hδ
    linarith
  exact effectiveTransmissionRate_mul_lt_self_of_mul_lt hkn hC.le hβ hPn hPk.le hfnn hfkk
    hfnk hfkn hmul

/-- Unit-multiplier dominance (`β^{nk} < β^{nn}`) under the explicit threshold
`δ < (f n n)^2 / ((f k k + f n n) * (P k / P n))`. -/
theorem effectiveTransmissionRate_lt_self {N : ℕ} {β δ : ℝ} {f : Fin N → Fin N → ℝ}
    {P : Fin N → ℝ} {n k : Fin N} (hkn : k ≠ n) (hβ : 0 < β) (hPn : 0 < P n)
    (hPk : 0 < P k) (hfnn : 0 < f n n) (hfkk : 0 ≤ f k k) (hfnk : f n k ≤ δ)
    (hfkn : f k n ≤ δ) (hδ : δ < (f n n) ^ 2 / ((f k k + f n n) * (P k / P n))) :
    effectiveTransmissionRate N β f P n k < effectiveTransmissionRate N β f P n n := by
  have h1 : (1 : ℝ) * effectiveTransmissionRate N β f P n k <
      effectiveTransmissionRate N β f P n n :=
    effectiveTransmissionRate_mul_lt_self hkn zero_lt_one hβ hPn hPk hfnn hfkk hfnk hfkn
      (by simpa using hδ)
  simpa using h1

/-! ### Lockdown Rate Properties -/

/-- Zero policy effectiveness (`θ = 0`) leaves the effective lockdown rate equal to `βnk`. -/
theorem effectiveLockdownRate_theta_zero (βnk ℓn ℓk : ℝ) :
    effectiveLockdownRate βnk 0 ℓn ℓk = βnk := by
  rw [effectiveLockdownRate_apply]
  ring

/-- Full effectiveness (`θ = 1`) with full lockdown in either region (`ℓn = 1 ∨ ℓk = 1`)
annihilates transmission. -/
theorem effectiveLockdownRate_theta_one {βnk ℓn ℓk : ℝ} (h : ℓn = 1 ∨ ℓk = 1) :
    effectiveLockdownRate βnk 1 ℓn ℓk = 0 := by
  rw [effectiveLockdownRate_apply]
  rcases h with rfl | rfl <;> ring

private lemma one_sub_mul_nonneg {θ ℓ : ℝ} (hθ : θ ∈ Set.Icc 0 1) (hℓ : ℓ ∈ Set.Icc 0 1) :
    0 ≤ 1 - θ * ℓ :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hθ.2 hℓ.1).trans (by simpa using hℓ.2))

/-- Nonnegativity of `effectiveLockdownRate` for `0 ≤ βnk` and `θ, ℓn, ℓk ∈ [0, 1]`. -/
theorem effectiveLockdownRate_nonneg {βnk θ ℓn ℓk : ℝ} (hβ : 0 ≤ βnk)
    (hθ : θ ∈ Set.Icc 0 1) (hℓn : ℓn ∈ Set.Icc 0 1) (hℓk : ℓk ∈ Set.Icc 0 1) :
    0 ≤ effectiveLockdownRate βnk θ ℓn ℓk := by
  rw [effectiveLockdownRate_apply]
  exact mul_nonneg (mul_nonneg hβ (one_sub_mul_nonneg hθ hℓn)) (one_sub_mul_nonneg hθ hℓk)

/-- Antitonicity of `effectiveLockdownRate` in the susceptible region's lockdown level `ℓn` on
`[0, 1]`. -/
theorem effectiveLockdownRate_antitoneOn_left {βnk θ ℓk : ℝ} (hβ : 0 ≤ βnk)
    (hθ : θ ∈ Set.Icc 0 1) (hℓk : ℓk ∈ Set.Icc 0 1) :
    AntitoneOn (fun ℓn ↦ effectiveLockdownRate βnk θ ℓn ℓk) (Set.Icc 0 1) := by
  intro a _ b _ hab
  simp only [effectiveLockdownRate_apply]
  have h1 : 1 - θ * b ≤ 1 - θ * a := by
    linarith [mul_le_mul_of_nonneg_left hab hθ.1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hβ)
    (one_sub_mul_nonneg hθ hℓk)

/-- Antitonicity of `effectiveLockdownRate` in the infectious region's lockdown level `ℓk` on
`[0, 1]`. -/
theorem effectiveLockdownRate_antitoneOn_right {βnk θ ℓn : ℝ} (hβ : 0 ≤ βnk)
    (hθ : θ ∈ Set.Icc 0 1) (hℓn : ℓn ∈ Set.Icc 0 1) :
    AntitoneOn (fun ℓk ↦ effectiveLockdownRate βnk θ ℓn ℓk) (Set.Icc 0 1) := by
  intro a _ b _ hab
  simp only [effectiveLockdownRate_apply]
  have h1 : 1 - θ * b ≤ 1 - θ * a := by
    linarith [mul_le_mul_of_nonneg_left hab hθ.1]
  exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hβ (one_sub_mul_nonneg hθ hℓn))

/-- Joint antitonicity of `effectiveLockdownRate` in both lockdown controls `ℓn, ℓk ∈ [0, 1]`
when `0 ≤ βnk` and `θ ∈ [0, 1]`. -/
theorem effectiveLockdownRate_antitoneOn {βnk θ : ℝ} (hβ : 0 ≤ βnk) (hθ : θ ∈ Set.Icc 0 1)
    {ℓn₁ ℓn₂ ℓk₁ ℓk₂ : ℝ} (hℓn₁ : ℓn₁ ∈ Set.Icc 0 1) (hℓn₂ : ℓn₂ ∈ Set.Icc 0 1)
    (hℓk₁ : ℓk₁ ∈ Set.Icc 0 1) (hℓk₂ : ℓk₂ ∈ Set.Icc 0 1)
    (hn : ℓn₁ ≤ ℓn₂) (hk : ℓk₁ ≤ ℓk₂) :
    effectiveLockdownRate βnk θ ℓn₂ ℓk₂ ≤ effectiveLockdownRate βnk θ ℓn₁ ℓk₁ :=
  calc
    effectiveLockdownRate βnk θ ℓn₂ ℓk₂
        ≤ effectiveLockdownRate βnk θ ℓn₁ ℓk₂ :=
          effectiveLockdownRate_antitoneOn_left hβ hθ hℓk₂ hℓn₁ hℓn₂ hn
    _ ≤ effectiveLockdownRate βnk θ ℓn₁ ℓk₁ :=
          effectiveLockdownRate_antitoneOn_right hβ hθ hℓn₁ hℓk₁ hℓk₂ hk

/-- Lockdown attenuation never increases the baseline transmission rate `βnk` when
`0 ≤ βnk` and `θ, ℓn, ℓk ∈ [0, 1]`. -/
theorem effectiveLockdownRate_le {βnk θ ℓn ℓk : ℝ} (hβ : 0 ≤ βnk)
    (hθ : θ ∈ Set.Icc 0 1) (hℓn : ℓn ∈ Set.Icc 0 1) (hℓk : ℓk ∈ Set.Icc 0 1) :
    effectiveLockdownRate βnk θ ℓn ℓk ≤ βnk := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have hle := effectiveLockdownRate_antitoneOn hβ hθ h0 hℓn h0 hℓk hℓn.1 hℓk.1
  have hzero : effectiveLockdownRate βnk θ 0 0 = βnk := by
    rw [effectiveLockdownRate_apply]
    ring
  exact hle.trans_eq hzero

/-- Antitonicity of `effectiveLockdownRate` in the effectiveness parameter `θ ∈ [0, 1]` when
`0 ≤ βnk` and `ℓn, ℓk ∈ [0, 1]`. -/
theorem effectiveLockdownRate_antitoneOn_theta {βnk ℓn ℓk : ℝ} (hβ : 0 ≤ βnk)
    (hℓn : ℓn ∈ Set.Icc 0 1) (hℓk : ℓk ∈ Set.Icc 0 1) :
    AntitoneOn (fun θ ↦ effectiveLockdownRate βnk θ ℓn ℓk) (Set.Icc 0 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hθ
  simp only [effectiveLockdownRate_apply]
  have h1 : 1 - θ₂ * ℓn ≤ 1 - θ₁ * ℓn := by
    linarith [mul_le_mul_of_nonneg_right hθ hℓn.1]
  have h2 : 1 - θ₂ * ℓk ≤ 1 - θ₁ * ℓk := by
    linarith [mul_le_mul_of_nonneg_right hθ hℓk.1]
  have hn2 := one_sub_mul_nonneg hθ₂ hℓn
  have hk1 := one_sub_mul_nonneg hθ₁ hℓk
  have hstep1 : βnk * (1 - θ₂ * ℓn) * (1 - θ₂ * ℓk) ≤ βnk * (1 - θ₂ * ℓn) * (1 - θ₁ * ℓk) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hβ hn2)
  have hstep2 : βnk * (1 - θ₂ * ℓn) * (1 - θ₁ * ℓk) ≤ βnk * (1 - θ₁ * ℓn) * (1 - θ₁ * ℓk) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hβ) hk1
  exact hstep1.trans hstep2

/-! ### NY-NJ-PA COVID-19 Case-Study Witness -/

/-- Baseline transmission rate `β = 2.2 / 13` estimated for the NY-NJ-PA COVID-19 study. -/
def nyNjPaBeta0 : ℝ := 2.2 / 13

/-- Definitional unfolding of `Papers.arxiv_2012_06745.nyNjPaBeta0`. -/
theorem nyNjPaBeta0_def : nyNjPaBeta0 = 2.2 / 13 := rfl

/-- Positivity of `Papers.arxiv_2012_06745.nyNjPaBeta0`. -/
theorem nyNjPaBeta0_pos : 0 < nyNjPaBeta0 := by
  rw [nyNjPaBeta0_def]
  norm_num

/-- Populations (in millions) of New York (`0`: `19.54`), New Jersey (`1`: `8.91`), and
Pennsylvania (`2`: `12.81`). -/
def nyNjPaPopulations (n : Fin 3) : ℝ :=
  if n = 0 then 19.54 else if n = 1 then 8.91 else 12.81

/-- Definitional unfolding of `Papers.arxiv_2012_06745.nyNjPaPopulations`. -/
theorem nyNjPaPopulations_def :
    nyNjPaPopulations = fun n ↦ if n = 0 then 19.54 else if n = 1 then 8.91 else 12.81 :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_06745.nyNjPaPopulations`. -/
@[simp, grind =]
theorem nyNjPaPopulations_apply (n : Fin 3) :
    nyNjPaPopulations n = if n = 0 then 19.54 else if n = 1 then 8.91 else 12.81 :=
  rfl

/-- Strict positivity of every state population in `Papers.arxiv_2012_06745.nyNjPaPopulations`. -/
theorem nyNjPaPopulations_pos (n : Fin 3) : 0 < nyNjPaPopulations n := by
  fin_cases n <;> simp <;> norm_num

/-- Travel-fraction matrix for NY-NJ-PA (`0.9` on the diagonal and `0.05` off the diagonal). -/
def nyNjPaTravelFraction (n k : Fin 3) : ℝ :=
  if n = k then 0.9 else 0.05

/-- Definitional unfolding of `Papers.arxiv_2012_06745.nyNjPaTravelFraction`. -/
theorem nyNjPaTravelFraction_def :
    nyNjPaTravelFraction = fun n k ↦ if n = k then 0.9 else 0.05 :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2012_06745.nyNjPaTravelFraction`. -/
@[simp, grind =]
theorem nyNjPaTravelFraction_apply (n k : Fin 3) :
    nyNjPaTravelFraction n k = if n = k then 0.9 else 0.05 :=
  rfl

/-- Nonnegativity of every entry of `Papers.arxiv_2012_06745.nyNjPaTravelFraction`. -/
theorem nyNjPaTravelFraction_nonneg (n k : Fin 3) : 0 ≤ nyNjPaTravelFraction n k := by
  fin_cases n <;> fin_cases k <;> simp <;> norm_num

/-- Strict positivity of every entry of `Papers.arxiv_2012_06745.nyNjPaTravelFraction`. -/
theorem nyNjPaTravelFraction_pos (n k : Fin 3) : 0 < nyNjPaTravelFraction n k := by
  fin_cases n <;> fin_cases k <;> simp <;> norm_num

/-- Row-stochasticity of `Papers.arxiv_2012_06745.nyNjPaTravelFraction`: each row sums to `1`. -/
theorem nyNjPaTravelFraction_row_sum (n : Fin 3) :
    ∑ k : Fin 3, nyNjPaTravelFraction n k = 1 := by
  fin_cases n <;> simp [Fin.sum_univ_three] <;> norm_num

/-- Strict positivity of every entry of the NY-NJ-PA effective transmission matrix. -/
theorem nyNjPa_effectiveTransmissionRate_pos (n k : Fin 3) :
    0 < effectiveTransmissionRate 3 nyNjPaBeta0 nyNjPaTravelFraction nyNjPaPopulations n k :=
  effectiveTransmissionRate_pos nyNjPaBeta0_pos nyNjPaPopulations_pos
    nyNjPaTravelFraction_pos n k

/-- Verified numerical dominance for the NY-NJ-PA parameters: `4 * β^{nk} < β^{nn}` for all
`n ≠ k`. -/
theorem nyNjPa_effectiveTransmissionRate_dominance :
    ∀ n k : Fin 3, n ≠ k →
      4 * effectiveTransmissionRate 3 nyNjPaBeta0 nyNjPaTravelFraction nyNjPaPopulations n k <
        effectiveTransmissionRate 3 nyNjPaBeta0 nyNjPaTravelFraction nyNjPaPopulations n n := by
  intro n k hnk
  refine effectiveTransmissionRate_mul_lt_self_of_mul_lt (δ := 0.05) hnk.symm (by norm_num)
    nyNjPaBeta0_pos (nyNjPaPopulations_pos n) (nyNjPaPopulations_pos k).le
    (nyNjPaTravelFraction_pos n n) (nyNjPaTravelFraction_nonneg k k) ?_ ?_ ?_
  · fin_cases n <;> fin_cases k <;> simp_all
  · fin_cases n <;> fin_cases k <;> simp_all
  · fin_cases n <;> fin_cases k <;> simp_all <;> norm_num

end Papers.arxiv_2012_06745
