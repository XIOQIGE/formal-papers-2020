module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prerona Chatterjee, Mrinal Kumar, Adrian
   She, Ben Lee Volk, "A Quadratic Lower Bound for Algebraic Branching Programs",
   lipics-ccc-2020-2, DOI: https://doi.org/10.4230/LIPIcs.CCC.2020.2. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_2.Defs
public import Papers.lipics_ccc_2020_2.AlgebraicGeometry
public import Papers.lipics_ccc_2020_2.Decomposition
public import Papers.lipics_ccc_2020_2.LayeredCut
public import Papers.lipics_ccc_2020_2.FormalDegreeLowerBound
public import Papers.lipics_ccc_2020_2.ValiantCut
public import Papers.lipics_ccc_2020_2.UnlayeredDepthReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower Bounds for Layered, Multilayered, and Unlayered ABPs

This module combines the depth-reduction theorems (`LayeredCut`, `UnlayeredDepthReduction`) with
the formal-degree lower bound (`FormalDegreeLowerBound`) to prove the main theorems of Chatterjee,
Kumar, She, and Volk (*A Quadratic Lower Bound for Algebraic Branching Programs*, LIPIcs CCC 2020,
`doi:10.4230/LIPIcs.CCC.2020.2`):

## Main results

* `Papers.lipics_ccc_2020_2.theorem_7_multilayered` and `Papers.lipics_ccc_2020_2.theorem_7`:
  quadratic size lower bound `Ω(n^2 / Δ)` for multilayered and layered ABPs of edge degree `≤ Δ`
  with `1 ≤ Δ ≤ n / 10` computing `∑_{i=1}^n x_i^n` (`Theorem 7`).
* `Papers.lipics_ccc_2020_2.theorem_2_multilayered` and `Papers.lipics_ccc_2020_2.theorem_2`:
  unconditional `Ω(n^2)` size lower bound for degree-`≤ 1` multilayered and layered ABPs computing
  `∑_{i=1}^n x_i^n` (`Theorem 2`).
* `Papers.lipics_ccc_2020_2.theorem_7_unbounded_delta_counterexample`,
  `Papers.lipics_ccc_2020_2.lemma_15_literal_counterexample`, and
  `Papers.lipics_ccc_2020_2.claim_16_unbounded_delta_counterexample`: explicit standard-axiom
  counterexamples establishing the Case-1 source discrepancies (`Δ ≤ n / 10` in Theorem 7 and
  Claim 16, and the cut-layer interval in Lemma 15).
* `Papers.lipics_ccc_2020_2.corollary_23`, `Papers.lipics_ccc_2020_2.theorem_3`,
  `Papers.lipics_ccc_2020_2.theorem_3_const_deg`, and
  `Papers.lipics_ccc_2020_2.theorem_3_paperLib`: superlinear edge-size lower bound
  `Ω(n log₂ n / (log₂ log₂ n + log₂ Δ))` for unlayered ABPs (`Corollary 23` / `Theorem 3`).
* `Papers.lipics_ccc_2020_2.theorem_2_witness` and `Papers.lipics_ccc_2020_2.theorem_3_witness`:
  non-degenerate joint-hypothesis witnesses for Theorems 2, 3, and 7.
-/

public section

namespace Papers.lipics_ccc_2020_2

open PaperLib

/-! ### 1. Theorem 7 and Theorem 2: Quadratic lower bounds for layered and multilayered ABPs -/

private lemma theorem_7_iter_contra {F : Type*} [Field F] {n Δ τ : ℕ}
    (hchar : ¬ ringChar F ∣ n) (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n)
    (hτ_lt : (τ : ℚ) < (1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ)) :
    ∀ (d : ℕ) (M : MultilayeredABP F (Fin n)) (r : ℕ)
      (A B : Fin r → MvPolynomial (Fin n) F) (R : MvPolynomial (Fin n) F) (d_prev : ℕ),
      M.numLayers = d →
      n / Δ < d_prev →
      M.numLayers ≤ 2 * d_prev / 3 →
      M.size ≤ τ →
      M.HasDegLe Δ →
      (r : ℚ) ≤ (15 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (d_prev : ℚ)) →
      (∀ j, HasZeroConstTerm (A j) ∧ HasZeroConstTerm (B j)) →
      R.totalDegree ≤ n - 1 →
      M.toMvPolynomial = powerSumPoly F n + (∑ j : Fin r, A j * B j) + R →
      False := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M r A B R d_prev hd_eq hdprev_gt hstep hM_size hM_deg hr_le hAB hR hcomp
    by_cases hstop : M.numLayers ≤ n / Δ
    · have h10 := theorem_10_multilayered F hchar hΔ_pos hΔ_le A B (fun j => (hAB j).1)
        (fun j => (hAB j).2) R hR M (Nat.le_succ_of_le hstop) hM_deg hcomp
      have hndiv : n < (n / Δ + 1) * Δ := by
        have := Nat.mod_lt n hΔ_pos; have := Nat.div_add_mod n Δ; nlinarith
      have hn_lt_prod : (n : ℚ) < (Δ : ℚ) * (d_prev : ℚ) := by
        exact_mod_cast (by nlinarith : n < Δ * d_prev)
      have hΔ_q : (0 : ℚ) < (Δ : ℚ) := by positivity
      have hdprev_q : (0 : ℚ) < (d_prev : ℚ) := by exact_mod_cast (by omega : 0 < d_prev)
      have hn2_le : (n : ℚ) ^ 2 ≤ (n : ℚ) * ((Δ : ℚ) * (d_prev : ℚ)) := by
        simpa [sq] using mul_le_mul_of_nonneg_left (le_of_lt hn_lt_prod) (Nat.cast_nonneg n)
      have hdiv_le_n : (n : ℚ) ^ 2 / ((Δ : ℚ) * (d_prev : ℚ)) ≤ (n : ℚ) :=
        (div_le_iff₀ (mul_pos hΔ_q hdprev_q)).mpr (by linarith)
      have hr_bound : (r : ℚ) ≤ (15 : ℚ) / 1000 * (n : ℚ) := by
        have : (15 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (d_prev : ℚ)) =
            (15 : ℚ) / 1000 * ((n : ℚ) ^ 2 / ((Δ : ℚ) * (d_prev : ℚ))) := by ring
        linarith
      have hnum_ge : (485 : ℚ) / 1000 * (n : ℚ) ≤ (n : ℚ) / 2 - (r : ℚ) := by linarith
      have hlow : (485 : ℚ) / 2000 * (n : ℚ) ^ 2 / (Δ : ℚ) ≤
          ((n : ℚ) / 2 - (r : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) := by
        have hdiv := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnum_ge (Nat.cast_nonneg (α := ℚ) n))
          (by positivity : (0 : ℚ) ≤ 2 * (Δ : ℚ))
        linarith [show (485 : ℚ) / 2000 * (n : ℚ) ^ 2 / (Δ : ℚ) =
          ((485 : ℚ) / 1000 * (n : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ)) by ring]
      have hM_le_τ : (M.size : ℚ) ≤ (τ : ℚ) := by exact_mod_cast hM_size
      have hn_pos_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
      have hstrict : (1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ) <
          (485 : ℚ) / 2000 * (n : ℚ) ^ 2 / (Δ : ℚ) :=
        div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos hn_pos_q]) hΔ_q
      linarith
    · push Not at hstop
      obtain ⟨M', r', A', B', R', hM'deg, hM'layers, hM'size, hr'le, hAB', hR', hcomp'⟩ :=
        claim_16 M A B R hΔ_pos hΔ_le hM_deg (Nat.le_of_lt hstop) hM_size (le_of_lt hτ_lt)
          hAB hR hcomp
      have h10_div : 10 ≤ n / Δ := (Nat.le_div_iff_mul_le hΔ_pos).mpr hΔ_le
      have hlt_d : M'.numLayers < d := by omega
      have h3d_q : (3 : ℚ) * (M.numLayers : ℚ) ≤ 2 * (d_prev : ℚ) := by
        exact_mod_cast (by omega : 3 * M.numLayers ≤ 2 * d_prev)
      have hΔ_q : (0 : ℚ) < (Δ : ℚ) := by positivity
      have hd_q : (0 : ℚ) < (M.numLayers : ℚ) := by exact_mod_cast (by omega : 0 < M.numLayers)
      have hdprev_q : (0 : ℚ) < (d_prev : ℚ) := by exact_mod_cast (by omega : 0 < d_prev)
      have h15_to_10 :
          (15 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (d_prev : ℚ)) ≤
            (10 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) := by
        rw [div_le_div_iff₀ (mul_pos hΔ_q hdprev_q) (mul_pos hΔ_q hd_q)]
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : (15 : ℚ) * (M.numLayers : ℚ) ≤ 10 * (d_prev : ℚ))
          (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ 2 / 1000 * (Δ : ℚ))
        linarith
      have hr'_bound :
          (r' : ℚ) ≤ (15 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) := by
        have hsum : (10 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) +
            (5 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) =
            (15 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) := by ring
        linarith
      exact ih M'.numLayers hlt_d M' r' A' B' R' M.numLayers rfl hstop hM'layers hM'size hM'deg
        hr'_bound hAB' hR' hcomp'

/-- **Theorem 7** (multilayered form, `paper.md:202, 456`): any multilayered ABP over `F` of
edge-label degree at most `Δ` (`1 ≤ Δ ≤ n / 10`) computing `∑_{i=1}^n x_i^n` (with `char(F) ∤ n`)
has size at least `0.001 * n^2 / Δ`. -/
theorem theorem_7_multilayered (F : Type*) [Field F] {n Δ : ℕ}
    (hchar : ¬ ringChar F ∣ n) (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n)
    (M : MultilayeredABP F (Fin n)) (hdeg : M.HasDegLe Δ)
    (hcomp : M.toMvPolynomial = powerSumPoly F n) :
    (1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ) ≤ (M.size : ℚ) := by
  by_contra hlt
  push Not at hlt
  by_cases hbase : M.numLayers ≤ n / Δ
  · have h10 := theorem_10_multilayered F hchar (r := 0) hΔ_pos hΔ_le Fin.elim0 Fin.elim0
      (fun j => j.elim0) (fun j => j.elim0) 0 (by simp) M (Nat.le_succ_of_le hbase) hdeg
      (by simpa using hcomp)
    have hΔ_q : (0 : ℚ) < (Δ : ℚ) := by positivity
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
    have heq : (((n : ℚ) / 2 - ((0 : ℕ) : ℚ)) * (n : ℚ) / (2 * (Δ : ℚ))) =
        (1 : ℚ) / 4 * (n : ℚ) ^ 2 / (Δ : ℚ) := by push_cast; ring
    rw [heq] at h10
    have hgap : (1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ) <
        (1 : ℚ) / 4 * (n : ℚ) ^ 2 / (Δ : ℚ) :=
      div_lt_div_of_pos_right (by nlinarith [sq_pos_of_pos hn_pos]) hΔ_q
    linarith
  · push Not at hbase
    obtain ⟨M₁, r₁, A₁, B₁, R₁, hM₁deg, hM₁layers, hM₁size, hr₁, hAB₁, hR₁, hcomp₁⟩ :=
      claim_16 M (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) F) Fin.elim0 0 hΔ_pos hΔ_le hdeg
        (Nat.le_of_lt (by omega)) le_rfl (le_of_lt hlt) (fun j => j.elim0) (by simp)
        (by simpa using hcomp)
    have hr₁_bound : (r₁ : ℚ) ≤ (15 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) := by
      have hpos : (0 : ℚ) ≤ (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) := by positivity
      have h0 : ((0 : ℕ) : ℚ) = 0 := by simp
      rw [h0, zero_add] at hr₁
      have hdiff : (15 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) -
          (5 : ℚ) / 1000 * (n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ)) =
          (10 : ℚ) / 1000 * ((n : ℚ) ^ 2 / ((Δ : ℚ) * (M.numLayers : ℚ))) := by ring
      linarith
    exact theorem_7_iter_contra hchar hΔ_pos hΔ_le hlt M₁.numLayers M₁ r₁ A₁ B₁ R₁ M.numLayers
      rfl (by omega) hM₁layers hM₁size hM₁deg hr₁_bound hAB₁ hR₁ hcomp₁

/-- **Theorem 7** (`paper.md:202, 456`): any layered ABP over `F` of edge-label degree at most
`Δ` (`1 ≤ Δ ≤ n / 10`) computing `∑_{i=1}^n x_i^n` (with `char(F) ∤ n`) has size at least
`0.001 * n^2 / Δ`. -/
theorem theorem_7 (F : Type*) [Field F] {n Δ : ℕ}
    (hchar : ¬ ringChar F ∣ n) (hΔ_pos : 1 ≤ Δ) (hΔ_le : 10 * Δ ≤ n)
    (A : LayeredABP F (Fin n)) (hdeg : A.HasDegLe Δ)
    (hcomp : A.toMvPolynomial = powerSumPoly F n) :
    (1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ) ≤ (A.size : ℚ) := by
  simpa using theorem_7_multilayered F hchar hΔ_pos hΔ_le (MultilayeredABP.ofLayered A)
    (MultilayeredABP.hasDegLe_ofLayered hdeg) (by simpa using hcomp)

/-- **Theorem 2** (multilayered form, `paper.md:79`): for all `n : ℕ` with `char(F) ∤ n`, any
multilayered ABP over `F` with edge-label degree at most `1` computing `∑_{i=1}^n x_i^n` has size
at least `0.001 * n^2`. -/
theorem theorem_2_multilayered (F : Type*) [Field F] {n : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (M : MultilayeredABP F (Fin n)) (hdeg : M.HasDegLe 1)
    (hcomp : M.toMvPolynomial = powerSumPoly F n) :
    (1 : ℚ) / 1000 * (n : ℚ) ^ 2 ≤ (M.size : ℚ) := by
  by_cases hn : 10 ≤ n
  · have h := theorem_7_multilayered F hchar (Δ := 1) le_rfl (by omega) M hdeg hcomp
    simpa using h
  · have hn9 : (n : ℚ) ≤ 9 := by exact_mod_cast (show n ≤ 9 by omega)
    have h2 : (2 : ℚ) ≤ (M.size : ℚ) := by
      exact_mod_cast (show 2 ≤ M.size by rw [M.size_eq]; omega)
    nlinarith

/-- **Theorem 2** (`paper.md:79`): for all `n : ℕ` with `char(F) ∤ n`, any layered ABP over `F`
with edge-label degree at most `1` computing `∑_{i=1}^n x_i^n` has size at least `0.001 * n^2`. -/
theorem theorem_2 (F : Type*) [Field F] {n : ℕ}
    (hchar : ¬ ringChar F ∣ n)
    (A : LayeredABP F (Fin n)) (hdeg : A.HasDegLe 1)
    (hcomp : A.toMvPolynomial = powerSumPoly F n) :
    (1 : ℚ) / 1000 * (n : ℚ) ^ 2 ≤ (A.size : ℚ) := by
  simpa using theorem_2_multilayered F hchar (MultilayeredABP.ofLayered A)
    (MultilayeredABP.hasDegLe_ofLayered hdeg) (by simpa using hcomp)

/-! ### 2. Case-1 source discrepancy counterexamples -/

/-- Counterexample showing that `theorem_7` fails for every positive constant `c > 0` without an
upper bound such as `10 * Δ ≤ n` on the edge degree `Δ`: when `Δ = n`, `powerSumLayeredABP ℚ n n`
has size `2 < c * n = c * n^2 / Δ` for large `n`. -/
theorem theorem_7_unbounded_delta_counterexample :
    ∀ c : ℚ, 0 < c →
      ∃ (n Δ : ℕ), 1 ≤ n ∧ 1 ≤ Δ ∧ ¬ ringChar ℚ ∣ n ∧
        ∃ A : LayeredABP ℚ (Fin n),
          A.HasDegLe Δ ∧
          A.toMvPolynomial = powerSumPoly ℚ n ∧
          (A.size : ℚ) < c * (n : ℚ) ^ 2 / (Δ : ℚ) := by
  intro c hc
  let n : ℕ := max 1 (Nat.ceil (2 / c) + 1)
  have hn : 1 ≤ n := le_max_left _ _
  have hchar : ¬ ringChar ℚ ∣ n := by
    rw [ringChar.eq_zero]; exact fun h => by have := zero_dvd_iff.mp h; omega
  let A : LayeredABP ℚ (Fin n) := powerSumLayeredABP ℚ n n hn hn
  refine ⟨n, n, hn, hn, hchar, A, hasDegLe_powerSumLayeredABP ℚ n n hn hn,
    toMvPolynomial_powerSumLayeredABP ℚ n n hn hn, ?_⟩
  have hdiv : (n + n - 1) / n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hsz : A.size = 2 := by rw [size_powerSumLayeredABP, hdiv, Nat.sub_self, mul_zero, add_zero]
  have hn_gt : (2 / c : ℚ) < (n : ℚ) := by
    have hge_q : (Nat.ceil (2 / c) : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast le_max_right 1 _
    linarith [Nat.le_ceil (2 / c)]
  have h2_lt : (2 : ℚ) < c * (n : ℚ) := by
    have := mul_lt_mul_of_pos_left hn_gt hc
    field_simp [ne_of_gt hc] at this
    linarith
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [hsz]
  simpa [show ((2 : ℕ) : ℚ) = 2 by norm_num] using
    lt_of_lt_of_eq h2_lt (by field_simp [hn_ne] : c * (n : ℚ) = c * (n : ℚ) ^ 2 / (n : ℚ))

private noncomputable abbrev basePowerSum4 : LayeredABP ℚ (Fin 4) :=
  powerSumLayeredABP ℚ 4 1 (by omega) le_rfl

private lemma basePowerSum4_numEdgeLayers : basePowerSum4.numEdgeLayers = 4 := by
  have h := numLayers_powerSumLayeredABP ℚ 4 1 (by omega) le_rfl
  change basePowerSum4.numEdgeLayers + 1 = (4 + 1 - 1) / 1 + 1 at h
  omega

private noncomputable abbrev counterexampleWidth (ℓ : Fin 7) : ℕ :=
  if _ : ℓ.val < 2 then 1
  else basePowerSum4.width ⟨ℓ.val - 2, by rw [basePowerSum4_numEdgeLayers]; omega⟩

private noncomputable abbrev counterexampleABP : LayeredABP ℚ (Fin 4) :=
  { numEdgeLayers := 6
    hpos := by omega
    width := counterexampleWidth
    width_start := by simp [counterexampleWidth]
    width_end := by
      have h6 : ¬ (Fin.last 6 : Fin 7).val < 2 := by simp
      simp only [counterexampleWidth, h6, ↓reduceDIte]
      have hlast : (⟨(Fin.last 6 : Fin 7).val - 2,
          by rw [basePowerSum4_numEdgeLayers]; omega⟩ : Fin (basePowerSum4.numEdgeLayers + 1)) =
          Fin.last basePowerSum4.numEdgeLayers := by ext; simp [basePowerSum4_numEdgeLayers]
      rw [hlast]; exact basePowerSum4.width_end
    weight := fun i u v =>
      if h : i.val < 2 then 1
      else
        let i' : Fin basePowerSum4.numEdgeLayers :=
          ⟨i.val - 2, by rw [basePowerSum4_numEdgeLayers]; omega⟩
        have hu : counterexampleWidth i.castSucc = basePowerSum4.width i'.castSucc := by
          have hc : ¬ i.castSucc.val < 2 := by simpa using h
          simp only [counterexampleWidth, hc, ↓reduceDIte]; rfl
        have hv : counterexampleWidth i.succ = basePowerSum4.width i'.succ := by
          have hs : ¬ i.succ.val < 2 := by simp; omega
          simp only [counterexampleWidth, hs, ↓reduceDIte]
          exact congrArg basePowerSum4.width (Fin.ext (by simp [i']; omega))
        basePowerSum4.weight i' (u.cast hu) (v.cast hv) }

private lemma layeredABP_polyTo_congr' {F σ : Type*} [CommSemiring F] (A : LayeredABP F σ)
    {ℓ₁ ℓ₂ : Fin (A.numEdgeLayers + 1)} (h : ℓ₁ = ℓ₂)
    (u₁ : Fin (A.width ℓ₁)) (u₂ : Fin (A.width ℓ₂)) (hu : u₁.val = u₂.val) :
    A.polyTo ℓ₁ u₁ = A.polyTo ℓ₂ u₂ := by
  subst h; congr 1; exact Fin.ext hu

private lemma layeredABP_toMvPolynomial_eq_polyTo_last {F σ : Type*} [CommSemiring F]
    (A : LayeredABP F σ) :
    A.toMvPolynomial =
      A.polyTo (Fin.last A.numEdgeLayers) ⟨0, by rw [A.width_end]; exact Nat.zero_lt_one⟩ := by
  rw [A.toMvPolynomial_eq_sum_layer (Fin.last A.numEdgeLayers)]
  have hcard := A.width_end
  rw [Finset.sum_eq_single ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩]
  · rw [A.polyFrom_last, mul_one]
  · intro b _ hb; exact absurd (Fin.ext (by have := b.isLt; omega)) hb
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma counterexampleABP_polyTo_succ_one (i : Fin 6)
    (hw : counterexampleABP.width i.castSucc = 1)
    (hprev : counterexampleABP.polyTo i.castSucc ⟨0, by rw [hw]; omega⟩ = 1)
    (hi : i.val < 2) (v : Fin (counterexampleABP.width i.succ)) :
    counterexampleABP.polyTo i.succ v = 1 := by
  rw [LayeredABP.polyTo_succ]
  let u0 : Fin (counterexampleABP.width i.castSucc) := ⟨0, by rw [hw]; omega⟩
  rw [Finset.sum_eq_single u0]
  · rw [hprev, one_mul]; dsimp only [counterexampleABP]; simp [hi]
  · intro w _ hne; exfalso; exact hne (Fin.ext (by have := w.isLt; omega))
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma counterexampleABP_polyTo_two
    (h2 : 2 < counterexampleABP.numEdgeLayers + 1)
    (u : Fin (counterexampleABP.width ⟨2, h2⟩)) :
    counterexampleABP.polyTo ⟨2, h2⟩ u = 1 := by
  have h1 : counterexampleABP.polyTo (0 : Fin 6).succ
      ⟨0, by simp [counterexampleWidth]⟩ = 1 :=
    counterexampleABP_polyTo_succ_one 0 counterexampleABP.width_start
      (counterexampleABP.polyTo_zero _) (by decide) _
  have hsucc1 : (⟨2, h2⟩ : Fin (counterexampleABP.numEdgeLayers + 1)) =
      (⟨1, by omega⟩ : Fin 6).succ := rfl
  rw [layeredABP_polyTo_congr' counterexampleABP hsucc1 u (u.cast (congrArg _ hsucc1)) rfl]
  exact counterexampleABP_polyTo_succ_one ⟨1, by omega⟩ (by simp [counterexampleWidth])
    (by
      have hc : (⟨1, by omega⟩ : Fin 6).castSucc = (0 : Fin 6).succ := rfl
      rw [layeredABP_polyTo_congr' counterexampleABP hc _
        (⟨0, by simp [counterexampleWidth]⟩) rfl, h1])
    (by simp) _

private lemma basePowerSum4_weight_congr {i j : Fin basePowerSum4.numEdgeLayers} (hij : i = j)
    (u₁ : Fin (basePowerSum4.width i.castSucc)) (v₁ : Fin (basePowerSum4.width i.succ))
    (u₂ : Fin (basePowerSum4.width j.castSucc)) (v₂ : Fin (basePowerSum4.width j.succ))
    (hu : u₁.val = u₂.val) (hv : v₁.val = v₂.val) :
    basePowerSum4.weight i u₁ v₁ = basePowerSum4.weight j u₂ v₂ := by
  subst hij; congr 1 <;> exact Fin.ext ‹_›

private lemma counterexampleABP_polyTo_shift
    (k : Fin (basePowerSum4.numEdgeLayers + 1)) (hk : k.val + 2 < 7)
    (u : Fin (counterexampleABP.width ⟨k.val + 2, hk⟩)) (u' : Fin (basePowerSum4.width k))
    (hu : u.val = u'.val) :
    counterexampleABP.polyTo ⟨k.val + 2, hk⟩ u = basePowerSum4.polyTo k u' := by
  induction k using Fin.induction with
  | zero =>
    have h0eq : (⟨(0 : Fin (basePowerSum4.numEdgeLayers + 1)).val + 2, hk⟩ : Fin 7) =
        ⟨2, hk⟩ := Fin.ext (by simp)
    rw [layeredABP_polyTo_congr' counterexampleABP h0eq u (u.cast (congrArg _ h0eq)) rfl,
      counterexampleABP_polyTo_two hk _, basePowerSum4.polyTo_zero u']
  | succ i ih =>
    have hi4 : i.val < 4 := lt_of_lt_of_eq i.isLt basePowerSum4_numEdgeLayers
    let iA : Fin 6 := ⟨i.val + 2, by omega⟩
    have hiA_succ : (⟨i.succ.val + 2, hk⟩ : Fin 7) = iA.succ := Fin.ext rfl
    rw [layeredABP_polyTo_congr' counterexampleABP hiA_succ u (u.cast (congrArg _ hiA_succ)) rfl,
      LayeredABP.polyTo_succ, LayeredABP.polyTo_succ]
    have hwEq : counterexampleABP.width iA.castSucc = basePowerSum4.width i.castSucc := by
      have hc : ¬ iA.castSucc.val < 2 := by simp [iA]
      change counterexampleWidth iA.castSucc = basePowerSum4.width i.castSucc
      simp only [counterexampleWidth, hc, ↓reduceDIte]; rfl
    refine Finset.sum_equiv (finCongr hwEq) (fun _ => by simp) (fun w _ => ?_)
    have hcast_lt : i.castSucc.val + 2 < 7 := by simp; omega
    have hw_cast : iA.castSucc = ⟨i.castSucc.val + 2, hcast_lt⟩ := Fin.ext rfl
    have hih := ih hcast_lt (w.cast (congrArg counterexampleABP.width hw_cast)) (w.cast hwEq) rfl
    have hpt_w : counterexampleABP.polyTo iA.castSucc w =
        counterexampleABP.polyTo ⟨i.castSucc.val + 2, hcast_lt⟩
          (w.cast (congrArg counterexampleABP.width hw_cast)) :=
      layeredABP_polyTo_congr' counterexampleABP hw_cast w _ rfl
    rw [hpt_w, hih]
    congr 1
    have hnot : ¬ iA.val < 2 := by simp [iA]
    dsimp only [counterexampleABP]
    simp only [hnot, ↓reduceDIte]
    have hi'_eq : (⟨iA.val - 2, by rw [basePowerSum4_numEdgeLayers]; omega⟩ :
        Fin basePowerSum4.numEdgeLayers) = i := Fin.ext (by simp [iA])
    exact basePowerSum4_weight_congr hi'_eq _ _ _ _ rfl (by simp [hu])

/-- Counterexample showing that the literal open-interval cut window `(d/3, 2d/3)` in Lemma 15
cannot always reduce the number of layers to `≤ 2d/3`: an explicit `7`-layer ABP `A` of edge
degree `≤ 1` computing `∑_{i=1}^4 x_i^4` has `width = 1` at `0`-indexed layer `2`
(`1`-indexed layer `3 ∈ (7/3, 14/3)`), yet no multilayered ABP `M'` of edge degree `≤ 1` and at
most `2 * 7 / 3 = 4` layers can compute `A - P₁ Q₁ + δ`. -/
theorem lemma_15_literal_counterexample :
    ∃ A : LayeredABP ℚ (Fin 4),
      A.numLayers = 7 ∧
      (∀ h : 2 < A.numLayers, A.width ⟨2, h⟩ = 1) ∧
      A.HasDegLe 1 ∧
      A.toMvPolynomial = powerSumPoly ℚ 4 ∧
      ¬ ∃ (M' : MultilayeredABP ℚ (Fin 4)) (P Q : Fin 1 → MvPolynomial (Fin 4) ℚ) (δ : ℚ),
        M'.HasDegLe 1 ∧
        M'.numLayers ≤ 2 * A.numLayers / 3 ∧
        (∀ i, HasZeroConstTerm (P i) ∧ HasZeroConstTerm (Q i)) ∧
        M'.toMvPolynomial = A.toMvPolynomial - (∑ i, P i * Q i) + MvPolynomial.C δ := by
  have hA_to : counterexampleABP.toMvPolynomial = powerSumPoly ℚ 4 := by
    have hlastB_lt : (Fin.last basePowerSum4.numEdgeLayers).val + 2 < 7 := by
      simp [basePowerSum4_numEdgeLayers]
    have hlastA : Fin.last counterexampleABP.numEdgeLayers =
        (⟨(Fin.last basePowerSum4.numEdgeLayers).val + 2, hlastB_lt⟩ : Fin 7) := by
      ext; simp [basePowerSum4_numEdgeLayers]
    have h1 : counterexampleABP.toMvPolynomial = basePowerSum4.toMvPolynomial := by
      rw [layeredABP_toMvPolynomial_eq_polyTo_last counterexampleABP,
        layeredABP_toMvPolynomial_eq_polyTo_last basePowerSum4,
        layeredABP_polyTo_congr' counterexampleABP hlastA
          ⟨0, by rw [counterexampleABP.width_end]; exact Nat.zero_lt_one⟩
          ⟨0, by rw [← hlastA, counterexampleABP.width_end]; exact Nat.zero_lt_one⟩ rfl]
      exact counterexampleABP_polyTo_shift (Fin.last basePowerSum4.numEdgeLayers) hlastB_lt _ _ rfl
    rw [h1]; exact toMvPolynomial_powerSumLayeredABP ℚ 4 1 (by omega) le_rfl
  refine ⟨counterexampleABP, rfl, ?_, ?_, hA_to, ?_⟩
  · intro h; change counterexampleWidth ⟨2, h⟩ = 1; simp only [counterexampleWidth]
    split_ifs with hlt
    · rfl
    · have h0 : (⟨2 - 2, by rw [basePowerSum4_numEdgeLayers]; omega⟩ :
          Fin (basePowerSum4.numEdgeLayers + 1)) = 0 := rfl
      rw [h0]; exact basePowerSum4.width_start
  · rw [LayeredABP.hasDegLe_iff]; intro i u v; dsimp only [counterexampleABP]; split_ifs with h
    · simp
    · exact (LayeredABP.hasDegLe_iff basePowerSum4 1).mp
        (hasDegLe_powerSumLayeredABP ℚ 4 1 (by omega) le_rfl) _ _ _
  · rintro ⟨M', P, Q, δ, hM'deg, hM'layers, hPQ, hM'poly⟩
    have hlayers4 : M'.numLayers ≤ 4 := by
      have h7 : counterexampleABP.numLayers = 7 := rfl; omega
    have hfd : M'.toUnlayered.HasFormalDegLe 3 := by
      have hfd0 := M'.hasFormalDegLe_toUnlayered hM'deg
      rw [UnlayeredABP.hasFormalDegLe_iff] at hfd0 ⊢
      have hm : (M'.numLayers - 1) * 1 ≤ 3 := by omega
      intro u; exact le_trans (hfd0 u) (WithBot.coe_le_coe.mpr hm)
    have hM'deg_poly : M'.toMvPolynomial.totalDegree ≤ 3 := by
      rw [← M'.toMvPolynomial_toUnlayered]
      by_cases h0 : M'.toUnlayered.polyBetween M'.toUnlayered.source M'.toUnlayered.sink = 0
      · have hzero : M'.toUnlayered.toMvPolynomial = 0 := h0
        rw [hzero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 3
      · have hle : M'.toUnlayered.toMvPolynomial.totalDegree + 0 ≤ 3 :=
          M'.toUnlayered.totalDegree_polyBetween_le_of_fdeg
            M'.toUnlayered.fdeg_source hfd M'.toUnlayered.sink h0
        omega
    let R : MvPolynomial (Fin 4) ℚ := M'.toMvPolynomial - MvPolynomial.C δ
    have hRdeg : R.totalDegree ≤ 4 - 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _) (by simp [hM'deg_poly])
    have hid_rat : powerSumPoly ℚ 4 = R + ∑ i : Fin 1, P i * Q i := by
      have h1 : M'.toMvPolynomial =
          powerSumPoly ℚ 4 - ∑ i : Fin 1, P i * Q i + MvPolynomial.C δ := by
        rw [← hA_to]; exact hM'poly
      dsimp only [R]; rw [h1]; ring
    let K := AlgebraicClosure ℚ
    let f : ℚ →+* K := algebraMap ℚ K
    let P' : Fin 1 → MvPolynomial (Fin 4) K := fun i => MvPolynomial.map f (P i)
    let Q' : Fin 1 → MvPolynomial (Fin 4) K := fun i => MvPolynomial.map f (Q i)
    let R' : MvPolynomial (Fin 4) K := MvPolynomial.map f R
    have h0_mem : (0 : Fin 4 → K) ∈
        affineVariety K (Set.range P' ∪ Set.range Q' ∪
          Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin 4) K) ∪ Set.range Fin.elim0) := by
      rw [mem_affineVariety_iff]; intro g hg; rw [← hasZeroConstTerm_iff_eval_zero]
      rcases hg with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, _⟩) | ⟨j, _⟩
      · exact hasZeroConstTerm_map f (hPQ i).1
      · exact hasZeroConstTerm_map f (hPQ i).2
      · exact j.elim0
      · exact j.elim0
    have hidK : powerSumPoly K 4 +
        ∑ j : Fin 0, (Fin.elim0 j : MvPolynomial (Fin 4) K) * Fin.elim0 j =
        R' + ∑ i : Fin 1, P' i * Q' i := by
      simpa [map_powerSumPoly, P', Q', R', map_add, map_sum, map_mul] using
        congrArg (MvPolynomial.map f) hid_rat
    have hbound : (4 : ℕ) ≤ 2 * 1 + 2 * 0 :=
      lemma_11 K (by norm_num) P' Q' Fin.elim0 Fin.elim0 R'
        (le_trans (totalDegree_map_le f R) hRdeg) ⟨0, h0_mem⟩ hidK
    norm_num at hbound

/-- **Case-1 counterexample to literal Claim 16 without an upper bound on `Δ`** (`paper.md:474`):
at `n = 2000`, `Δ = 2000`, `τ = 2`, `r = 0`, `R = 0` over `ℚ`, the non-empty `1`-component
`2`-layer multilayered ABP `M = MultilayeredABP.ofLayered (powerSumLayeredABP ℚ 2000 2000 _ _)`
satisfies `¬ ringChar ℚ ∣ 2000`, `M.components.length = 1`, `M.HasDegLe 2000`,
`2000 / 2000 ≤ M.numLayers`, `M.size ≤ 2 ≤ 0.001 * n² / Δ`, and computes `∑ x_i^{2000}`, yet no
multilayered ABP `M'` can have `M'.numLayers ≤ 2 * M.numLayers / 3 = 1` (since every
`MultilayeredABP` has `≥ 2` layers). -/
theorem claim_16_unbounded_delta_counterexample :
    let n : ℕ := 2000
    let Δ : ℕ := 2000
    let τ : ℕ := 2
    let M : MultilayeredABP ℚ (Fin n) :=
      MultilayeredABP.ofLayered (powerSumLayeredABP ℚ n Δ (by omega) (by omega))
    (¬ ringChar ℚ ∣ n) ∧
    M.components.length = 1 ∧
    1 ≤ Δ ∧
    M.HasDegLe Δ ∧
    n / Δ ≤ M.numLayers ∧
    M.size ≤ τ ∧
    (τ : ℚ) ≤ (1 : ℚ) / 1000 * (n : ℚ) ^ 2 / (Δ : ℚ) ∧
    (∀ j : Fin 0, HasZeroConstTerm (Fin.elim0 j : MvPolynomial (Fin n) ℚ) ∧
      HasZeroConstTerm (Fin.elim0 j : MvPolynomial (Fin n) ℚ)) ∧
    (0 : MvPolynomial (Fin n) ℚ).totalDegree ≤ n - 1 ∧
    M.toMvPolynomial = powerSumPoly ℚ n +
      (∑ j : Fin 0, (Fin.elim0 j : MvPolynomial (Fin n) ℚ) * Fin.elim0 j) + 0 ∧
    ¬ ∃ M' : MultilayeredABP ℚ (Fin n), M'.numLayers ≤ 2 * M.numLayers / 3 := by
  let A₀ := powerSumLayeredABP ℚ 2000 2000 (by omega) (by omega)
  have hlayers : (MultilayeredABP.ofLayered A₀).numLayers = 2 := by
    rw [MultilayeredABP.numLayers_ofLayered, numLayers_powerSumLayeredABP]
  have hsize : (MultilayeredABP.ofLayered A₀).size = 2 := by
    rw [MultilayeredABP.size_ofLayered, size_powerSumLayeredABP]
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, by norm_num, fun j => j.elim0, ?_, ?_, ?_⟩
  · rw [ringChar.eq_zero]; decide
  · rw [MultilayeredABP.ofLayered_components]; rfl
  · exact MultilayeredABP.hasDegLe_ofLayered
      (hasDegLe_powerSumLayeredABP ℚ 2000 2000 (by omega) (by omega))
  · rw [hlayers]; norm_num
  · rw [hsize]
  · simp
  · rw [MultilayeredABP.toMvPolynomial_ofLayered,
      toMvPolynomial_powerSumLayeredABP ℚ 2000 2000 (by omega) (by omega)]
    simp
  · rintro ⟨M', hM'⟩
    have h2 : 2 ≤ M'.numLayers := M'.two_le_numLayers
    rw [hlayers] at hM'
    omega

/-! ### 3. Corollary 23 and Theorem 3: Superlinear edge-size lower bound for unlayered ABPs -/

private theorem tendsto_logb_two_natCast_main :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 n) Filter.atTop Filter.atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  simpa [Real.logb] using hnat.atTop_div_const hlog2

private theorem ten_mul_logb_le_sqrt_of_large {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    10 * Real.logb 2 n ≤ Real.sqrt n := by
  set x : ℝ := Real.sqrt (Real.sqrt n)
  have h10_8 : (100000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_ge : (10000 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have hx_ge : (100 : ℝ) ≤ x := Real.le_sqrt_of_sq_le (by linarith)
  have hx_pos : 0 < x := by linarith
  have hsqrt_eq : Real.sqrt n = x ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg n)).symm
  have hn_eq : (n : ℝ) = x ^ 4 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg n), hsqrt_eq]; ring
  have hlog_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hlog_n : Real.log n ≤ 4 * x := by rw [hn_eq, Real.log_pow]; push_cast; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul_log2 : 40 ≤ 100 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  calc
    10 * Real.logb 2 n = 10 * Real.log n / Real.log 2 := by rw [Real.logb]; ring
    _ ≤ 10 * (4 * x) / Real.log 2 := by gcongr
    _ = 40 * x / Real.log 2 := by ring
    _ ≤ (100 * Real.log 2) * x / Real.log 2 := by gcongr
    _ = 100 * x := by field_simp [ne_of_gt hlog2_pos]
    _ ≤ x * x := mul_le_mul_of_nonneg_right hx_ge (le_of_lt hx_pos)
    _ = Real.sqrt n := by rw [hsqrt_eq, sq]

/-- **Corollary 23** (`paper.md:206-210`): if `Δ(n) = n^{o(1)}` with `1 ≤ Δ(n)`, then for all
sufficiently large `n` and every field `F` with `char(F) ∤ n`, any unlayered ABP of edge-label
degree at most `Δ(n)` computing `∑_{i=1}^n x_i^n` has at least
`n log₂ n / (1000 (log₂ log₂ n + log₂ Δ(n)))` edges. -/
theorem corollary_23 {Δ : ℕ → ℕ} (hΔ_pos : ∀ n, 1 ≤ Δ n)
    (hΔ_sub : Filter.Tendsto (fun n : ℕ => Real.logb 2 (Δ n) / Real.logb 2 n)
      Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (F : Type*) [Field F], ¬ ringChar F ∣ n →
      ∀ (B : UnlayeredABP F (Fin n)), B.HasDegLe (Δ n) →
        B.toMvPolynomial = powerSumPoly F n →
        (n : ℝ) * Real.logb 2 n /
          (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n))) ≤ (B.edgeSize : ℝ) := by
  have hev := (eventually_corollary_22_params hΔ_pos hΔ_sub).and
    (Filter.eventually_ge_atTop (10 ^ 8))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₀, fun n hn F _ hchar B hdeg hcomp => ?_⟩
  rcases hN₀ n hn with ⟨⟨hn8100, hΔ_sq, h10Δ, hsmall⟩, hn10_8⟩
  by_contra hlt
  push Not at hlt
  set B₀ := B.pruneIsolated
  have hB₀_comp : B₀.toMvPolynomial = powerSumPoly F n := by
    rw [B.toMvPolynomial_pruneIsolated, hcomp]
  have hB₀_edge : (B₀.edgeSize : ℝ) ≤ (B.edgeSize : ℝ) := by
    exact_mod_cast B.edgeSize_pruneIsolated_le
  have hB₀_size : (B₀.size : ℝ) ≤ 2 * (B.edgeSize : ℝ) + 2 := by
    exact_mod_cast B.size_pruneIsolated_le
  obtain ⟨B', r, P, Q, δ, hB'deg, hB'depth, hB'size, hr_le, hPQ, hB'poly⟩ :=
    corollary_22_explicit_all_depth B₀ hn8100 (hΔ_pos n) hΔ_sq hsmall
      (B.hasDegLe_pruneIsolated hdeg) (le_trans hB₀_edge (le_of_lt hlt))
  have hfd' : B'.HasFormalDegLe n := by
    have hfd0 := B'.hasFormalDegLe_depth_mul hB'deg
    rw [UnlayeredABP.hasFormalDegLe_iff] at hfd0 ⊢
    intro u
    have hmul : B'.depth * Δ n ≤ n :=
      le_trans (Nat.mul_le_mul_right (Δ n) hB'depth) (Nat.div_mul_le_self n (Δ n))
    exact le_trans (hfd0 u) (WithBot.coe_le_coe.mpr hmul)
  have hcomp' : B'.toMvPolynomial =
      powerSumPoly F n + (∑ i : Fin r, (-P i) * Q i) + (-MvPolynomial.C δ) := by
    rw [hB'poly, hB₀_comp]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
  have hR' : (-MvPolynomial.C δ : MvPolynomial (Fin n) F).totalDegree ≤ n - 1 := by
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  have h10 := theorem_10_real F hchar (hΔ_pos n) h10Δ (fun i => -P i) Q
    (fun i => hasZeroConstTerm_neg (hPQ i).1) (fun i => (hPQ i).2) (-MvPolynomial.C δ) hR'
    B' hfd' hB'deg hcomp'
  have hΔ_pos_r : (0 : ℝ) < (Δ n : ℝ) := by exact_mod_cast hΔ_pos n
  have hlower : (1 : ℝ) / 5 * (n : ℝ) ^ 2 / (Δ n : ℝ) ≤ (B'.size : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) / 5 * (n : ℝ) ≤ (n : ℝ) / 2 - (r : ℝ))
        (Nat.cast_nonneg (α := ℝ) n))
      (by positivity : (0 : ℝ) ≤ 2 * (Δ n : ℝ))
    linarith [show (2 : ℝ) / 5 * (n : ℝ) * (n : ℝ) / (2 * (Δ n : ℝ)) =
      (1 : ℝ) / 5 * (n : ℝ) ^ 2 / (Δ n : ℝ) by ring]
  have hΔ_sqrt : (Δ n : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hΔ_sq)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn : 0 ≤ Real.logb 2 n := div_nonneg (Real.log_nonneg hn1) (le_of_lt hlog2_pos)
  have h10_prod : 10 * (Δ n : ℝ) * Real.logb 2 n ≤ (n : ℝ) := by
    calc 10 * (Δ n : ℝ) * Real.logb 2 n = (Δ n : ℝ) * (10 * Real.logb 2 n) := by ring
      _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul hΔ_sqrt
          (ten_mul_logb_le_sqrt_of_large hn10_8) (by positivity) (Real.sqrt_nonneg n)
      _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hL_ge : 1 ≤ Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n) := by
    have h4 : (2 : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast (by omega : 2 ^ 2 < n)
    have hlog_n : 2 < Real.logb 2 n := by
      have hlt' := Real.log_lt_log (by norm_num) h4
      rw [Real.log_pow] at hlt'; norm_num at hlt'; rwa [Real.logb, lt_div_iff₀ hlog2_pos]
    have hlog_Δ_nonneg : 0 ≤ Real.logb 2 (Δ n) := by
      rw [Real.logb]; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hΔ_pos n))
        (le_of_lt hlog2_pos)
    have h1_le : 1 ≤ Real.logb 2 (Real.logb 2 n) := by
      have hle' := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ^ 1 ≤ Real.logb 2 n)
      rw [Real.log_pow] at hle'; norm_num at hle'; rw [Real.logb, le_div_iff₀ hlog2_pos]; linarith
    linarith
  have hmul_n : (n : ℝ) * Real.logb 2 n ≤ (n : ℝ) ^ 2 / (10 * (Δ n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) * Real.logb 2 n * (10 * (Δ n : ℝ)) =
          (n : ℝ) * (10 * (Δ n : ℝ) * Real.logb 2 n) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left h10_prod (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 := by ring
  have hdiv_le : (n : ℝ) * Real.logb 2 n /
      (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n))) ≤
      (n : ℝ) * Real.logb 2 n / 1000 :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) hlog_nn) (by norm_num) (by linarith)
  have hedge_upper : 2 * (B.edgeSize : ℝ) < (1 : ℝ) / 5000 * ((n : ℝ) ^ 2 / (Δ n : ℝ)) := by
    have hchain : (B.edgeSize : ℝ) < (1 : ℝ) / 10000 * ((n : ℝ) ^ 2 / (Δ n : ℝ)) := by
      calc (B.edgeSize : ℝ)
          < (n : ℝ) * Real.logb 2 n /
            (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n))) := hlt
        _ ≤ (n : ℝ) * Real.logb 2 n / 1000 := hdiv_le
        _ ≤ ((n : ℝ) ^ 2 / (10 * (Δ n : ℝ))) / 1000 := by gcongr
        _ = (1 : ℝ) / 10000 * ((n : ℝ) ^ 2 / (Δ n : ℝ)) := by ring
    linarith
  have hn_le_n2 : (n : ℝ) ≤ (1 : ℝ) / 10 * ((n : ℝ) ^ 2 / (Δ n : ℝ)) := by
    have h10Δ_r : 10 * (Δ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h10Δ
    rw [← mul_div_assoc, le_div_iff₀ hΔ_pos_r]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_ge_8100 : (8100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8100
  set Q : ℝ := (n : ℝ) ^ 2 / (Δ n : ℝ)
  have hB'_upper : (B'.size : ℝ) < (1 : ℝ) / 5 * Q := by linarith
  have hQ_eq : (1 : ℝ) / 5 * Q = (1 : ℝ) / 5 * (n : ℝ) ^ 2 / (Δ n : ℝ) := by simp [Q]; ring
  linarith [hB'_upper, hQ_eq]

/-- **Theorem 3** (`paper.md:89, 206-210`): asymptotic superlinear edge-size lower bound
`Ω(n log₂ n / (log₂ log₂ n + log₂ Δ(n)))` for unlayered ABPs of edge degree `≤ Δ(n)` with
`Δ(n) = n^{o(1)}` computing `∑_{i=1}^n x_i^n`. -/
theorem theorem_3 {Δ : ℕ → ℕ} (hΔ_pos : ∀ n, 1 ≤ Δ n)
    (hΔ_sub : Filter.Tendsto (fun n : ℕ => Real.logb 2 (Δ n) / Real.logb 2 n)
      Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (F : Type*) [Field F], ¬ ringChar F ∣ n →
      ∀ (B : UnlayeredABP F (Fin n)), B.HasDegLe (Δ n) →
        B.toMvPolynomial = powerSumPoly F n →
        (n : ℝ) * Real.logb 2 n /
          (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 (Δ n))) ≤ (B.edgeSize : ℝ) :=
  corollary_23 hΔ_pos hΔ_sub

/-- **Theorem 3** specialized to any fixed constant edge-degree bound `Δ ≥ 1`. -/
theorem theorem_3_const_deg (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (F : Type*) [Field F], ¬ ringChar F ∣ n →
      ∀ (B : UnlayeredABP F (Fin n)), B.HasDegLe Δ →
        B.toMvPolynomial = powerSumPoly F n →
        (n : ℝ) * Real.logb 2 n /
          (1000 * (Real.logb 2 (Real.logb 2 n) + Real.logb 2 Δ)) ≤ (B.edgeSize : ℝ) := by
  have hinv : Filter.Tendsto (fun n : ℕ => (Real.logb 2 n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_logb_two_natCast_main
  have hsub : Filter.Tendsto (fun n : ℕ => Real.logb 2 (Δ : ℝ) / Real.logb 2 n)
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n : ℕ => Real.logb 2 (Δ : ℝ) * (Real.logb 2 n)⁻¹)
        Filter.atTop (nhds (Real.logb 2 (Δ : ℝ) * 0)) :=
      tendsto_const_nhds.mul hinv
    simpa [div_eq_mul_inv] using hmul
  exact theorem_3 (fun _ => hΔ) hsub

/-- **Theorem 3** stated directly on the canonical `PaperLib.AlgebraicBranchingProgram` carrier
(affine edge labels, degree `≤ 1`). -/
theorem theorem_3_paperLib :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (F : Type*) [Field F], ¬ ringChar F ∣ n →
      ∀ (B : PaperLib.AlgebraicBranchingProgram F (Fin n)),
        B.toMvPolynomial = powerSumPoly F n →
        (n : ℝ) * Real.logb 2 n / (1000 * Real.logb 2 (Real.logb 2 n)) ≤ (B.edgeSize : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := theorem_3_const_deg 1 le_rfl
  refine ⟨N₀, fun n hn F _ hchar B hcomp => ?_⟩
  have h := hN₀ n hn F hchar (UnlayeredABP.ofPaperLibABP B)
    (UnlayeredABP.hasDegLe_one_ofPaperLibABP B)
    (by rw [UnlayeredABP.toMvPolynomial_ofPaperLibABP, hcomp])
  simpa [UnlayeredABP.edgeSize_ofPaperLibABP] using h

/-! ### 4. Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate joint-hypothesis witness for `theorem_2` and `theorem_7` on `n = 10`, `Δ = 1`
over `ℚ` (with size `92`). -/
theorem theorem_2_witness :
    ∃ A : LayeredABP ℚ (Fin 10),
      (¬ ringChar ℚ ∣ 10) ∧
      A.HasDegLe 1 ∧
      A.toMvPolynomial = powerSumPoly ℚ 10 ∧
      A.size = 92 := by
  let A : LayeredABP ℚ (Fin 10) := powerSumLayeredABP ℚ 10 1 (by omega) le_rfl
  refine ⟨A, ?_, hasDegLe_powerSumLayeredABP ℚ 10 1 (by omega) le_rfl,
    toMvPolynomial_powerSumLayeredABP ℚ 10 1 (by omega) le_rfl, ?_⟩
  · rw [ringChar.eq_zero]
    decide
  · simp [A, size_powerSumLayeredABP]

/-- Non-degenerate joint-hypothesis witness for `theorem_3` and `corollary_23` for every `n ≥ 1`
over `ℚ`. -/
theorem theorem_3_witness :
    ∀ n ≥ 1, ∃ B : UnlayeredABP ℚ (Fin n),
      ¬ ringChar ℚ ∣ n ∧
      B.HasDegLe 1 ∧
      B.toMvPolynomial = powerSumPoly ℚ n := by
  intro n hn
  let A : LayeredABP ℚ (Fin n) := powerSumLayeredABP ℚ n 1 hn le_rfl
  refine ⟨A.toUnlayered, ?_, A.hasDegLe_toUnlayered (hasDegLe_powerSumLayeredABP ℚ n 1 hn le_rfl),
    ?_⟩
  · rw [ringChar.eq_zero]
    intro hdvd
    have : n = 0 := zero_dvd_iff.mp hdvd
    omega
  · rw [A.toMvPolynomial_toUnlayered]
    exact toMvPolynomial_powerSumLayeredABP ℚ n 1 hn le_rfl

end Papers.lipics_ccc_2020_2
