module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Léna, Andrea Serio, "Concrete
   method for recovering the Euler characteristic of quantum graphs", arXiv:2002.02911,
   https://arxiv.org/abs/2002.02911v2, DOI: https://doi.org/10.1088/1751-8121/ab95c1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02911.Benchmarks
public import Papers.arxiv_2002_02911.EulerRecovery
public import Papers.arxiv_2002_02911.GraphModels
public import Papers.arxiv_2002_02911.OptimalOrder
public import Papers.arxiv_2002_02911.SpectralTruncation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 5 Concrete Graph Recovery and Extreme Regimes

End-to-end Euler characteristic recovery specializations for Section 5.2--5.4 of
`arXiv:2002.02911v2` (`main.tex`, lines 624--724):

- Concrete recovery theorems `recovery_lassoUnit` (`J* = 48, d* = 1, χ = 0`),
  `recovery_k5Graph` (`J* = 41, d* = 1, χ = -5`), and `recovery_k7Graph`
  (`J* = 98, d* = 2, χ = -14`), covering both exact and approximate spectra.
- Comparison graphs `comparisonGraphs_eulerChar` (`k5Graph`, `k5PendantGraph`, `k33Graph`).
- Section 5.4 theorems on $M$-independence of $J^* - M$ and $d^*$, high-variance
  `lassoGraph 1 ℓ₂` ($\ell_2 \ge 8$, `d* ≥ 2`), loop-free equilateral graphs with $N \ge 17$
  edges (`d* ≥ 2`), and the Table 5.4 `cycleGraph 1` counterexample to unguarded
  Eq. .

## Source correspondence

- `main.tex`: lines 624--724.

## Formalization Notes

- Instantiates `not_thm_opt_d_unguarded` directly on Section 5.4's Table line 709 parameters
  ($M = 1, \rho = 2, \overline{\varepsilon} = 1/4$) realized by `cycleGraph 1 zero_lt_one`.
-/

public section

open Filter MeasureTheory MetricGraph Set
open scoped Real Topology

namespace Papers.arxiv_2002_02911

section Section5ConcreteGraphsAndRegimes

/-- **Section 5.2 Figure 1/2 end-to-end recovery on `lassoUnit`** (`J* = 48`, `d* = 1`, `t = 1`,
`χ = 0`), for both the exact spectrum and any approximate spectrum within `δ ≤ 1 / 384`. -/
theorem recovery_lassoUnit :
    let t : ℝ := 1 / lassoUnit.minOrbitLength
    t = 1 ∧
      lassoUnit.eulerChar = 0 ∧
      round (truncatedSum lassoUnit (cosPowTestFun 1) 48 t) = 0 ∧
      (∀ kTilde : ℕ → ℝ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ maxFreqError t 48 →
        (∀ m < 48, |kTilde m - lassoUnit.kirchhoffEigenfreq m| ≤ δ) →
        round (approxTruncatedSum (cosPowTestFun 1) kTilde 48 t) = 0) := by
  intro t
  have ht : t = 1 := by dsimp [t]; rw [minOrbitLength_lassoUnit, div_one]
  have hchi : lassoUnit.eulerChar = 0 := by
    rw [eulerChar_eq_one_sub_bettiNumber _ isConnected_lassoUnit, lassoUnit_def,
      bettiNumber_lassoGraph]; norm_num
  obtain ⟨JStar, dStar, hd_feas, -, -, rfl, rfl⟩ := optJ_optD_lassoUnit
  have hrec := recovery_cosPowTestFun_of_isFeasibleOrder lassoUnit isConnected_lassoUnit
    (MBar := (Fintype.card Bool : ℝ)) (LBar := lassoUnit.totalLen)
    (lMinUnder := lassoUnit.minOrbitLength) (εBar := 1 / 4) le_rfl le_rfl
    lassoUnit.minOrbitLength_pos le_rfl (by norm_num) (by norm_num) 1 hd_feas
  rw [hchi] at hrec
  exact ⟨ht, hchi, hrec.2.1, fun kTilde δ hδ0 hδ hk ↦ (hrec.2.2 le_rfl kTilde δ hδ0 hδ hk).2⟩

/-- **Section 5.2 Figure 1/3 end-to-end recovery on `k5Graph`** (`J* = 41`, `d* = 1`, `t = 1/2`,
`χ = -5`), for both the exact spectrum and any approximate spectrum within `δ ≤ 1 / 656`. -/
theorem recovery_k5Graph :
    let t : ℝ := 1 / k5Graph.minOrbitLength
    t = 1 / 2 ∧
      k5Graph.eulerChar = -5 ∧
      round (truncatedSum k5Graph (cosPowTestFun 1) 41 t) = -5 ∧
      (∀ kTilde : ℕ → ℝ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ maxFreqError t 41 →
        (∀ m < 41, |kTilde m - k5Graph.kirchhoffEigenfreq m| ≤ δ) →
        round (approxTruncatedSum (cosPowTestFun 1) kTilde 41 t) = -5) := by
  intro t
  have ht : t = 1 / 2 := by dsimp [t]; rw [minOrbitLength_k5Graph]
  have hchi : k5Graph.eulerChar = -5 := by
    rw [eulerChar_def]; exact card_k5Graph.2.2
  obtain ⟨JStar, dStar, hd_feas, -, -, rfl, rfl⟩ := optJ_optD_k5Graph
  have hne : Nonempty { p : Fin 5 × Fin 5 // p.1 < p.2 } := ⟨⟨(0, 1), by decide⟩⟩
  have hrec := recovery_cosPowTestFun_of_isFeasibleOrder k5Graph isConnected_k5Graph
    (MBar := (Fintype.card (Fin 5) : ℝ)) (LBar := k5Graph.totalLen)
    (lMinUnder := k5Graph.minOrbitLength) (εBar := 1 / 4) le_rfl le_rfl
    k5Graph.minOrbitLength_pos le_rfl (by norm_num) (by norm_num) 1 hd_feas
  rw [hchi] at hrec
  exact ⟨ht, hchi, hrec.2.1, fun kTilde δ hδ0 hδ hk ↦ (hrec.2.2 le_rfl kTilde δ hδ0 hδ hk).2⟩

/-- **Section 5.4 end-to-end recovery on `k7Graph`** (`J* = 98`, `d* = 2`, `t = 1/2`,
`χ = -14`), for both the exact spectrum and any approximate spectrum within `δ ≤ 1 / 1568`. -/
theorem recovery_k7Graph :
    let t : ℝ := 1 / k7Graph.minOrbitLength
    t = 1 / 2 ∧
      k7Graph.eulerChar = -14 ∧
      round (truncatedSum k7Graph (cosPowTestFun 2) 98 t) = -14 ∧
      (∀ kTilde : ℕ → ℝ, ∀ δ : ℝ, 0 ≤ δ → δ ≤ maxFreqError t 98 →
        (∀ m < 98, |kTilde m - k7Graph.kirchhoffEigenfreq m| ≤ δ) →
        round (approxTruncatedSum (cosPowTestFun 2) kTilde 98 t) = -14) := by
  intro t
  have ht : t = 1 / 2 := by dsimp [t]; rw [minOrbitLength_k7Graph]
  have hchi : k7Graph.eulerChar = -14 := by
    rw [eulerChar_def]; exact card_k7Graph.2.2
  obtain ⟨JStar, dStar, hd_feas, -, -, rfl, rfl⟩ := optJ_optD_k7Graph
  have hne : Nonempty { p : Fin 7 × Fin 7 // p.1 < p.2 } := ⟨⟨(0, 1), by decide⟩⟩
  have hrec := recovery_cosPowTestFun_of_isFeasibleOrder k7Graph isConnected_k7Graph
    (MBar := (Fintype.card (Fin 7) : ℝ)) (LBar := k7Graph.totalLen)
    (lMinUnder := k7Graph.minOrbitLength) (εBar := 1 / 4) le_rfl le_rfl
    k7Graph.minOrbitLength_pos le_rfl (by norm_num) (by norm_num) 2 hd_feas
  rw [hchi] at hrec
  exact ⟨ht, hchi, hrec.2.1, fun kTilde δ hδ0 hδ hk ↦ (hrec.2.2 le_rfl kTilde δ hδ0 hδ hk).2⟩

/-- **Section 5.3 comparison graphs** (`main.tex` lines 688--690): `k5Graph`, `k5PendantGraph`,
and `k33Graph` are connected equilateral graphs with `eulerChar` equal to `-5`, `-4`, and `-3`. -/
theorem comparisonGraphs_eulerChar :
    k5Graph.eulerChar = -5 ∧ k5PendantGraph.eulerChar = -4 ∧ k33Graph.eulerChar = -3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eulerChar_def]; exact card_k5Graph.2.2
  · rw [eulerChar_def]; exact card_k5PendantGraph.2.2
  · rw [eulerChar_eq_one_sub_bettiNumber _ isConnected_k33Graph, bettiNumber_k33Graph]; norm_num

/-- **Section 5.4 `M`-independence of `J* - M` and `d*`** (`main.tex` lines 702--703): for any
positive integer vertex count `M₀ : ℕ+`, $\beta(\overline{\varepsilon}, M_0, \rho, d) - M_0$
and $\alpha^*(\overline{\varepsilon}, \rho)$ depend only on `ρ` and `εBar`; hence for any
integer $M_0 \ge 1$, the shifted count $J^* - M_0$ and optimal order $d^*$ match the canonical
$(M = 1)$ problem shifted by $M_0 - 1$. -/
theorem optJ_sub_M_and_optD_independent_of_M (M₀ : ℕ+) {ρ εBar : ℝ} (hρ : 0 < ρ)
    (hε : 0 < εBar) {JStar₁ JStar₂ : ℕ} {dStar₁ dStar₂ : ℕ+}
    (h1_ex : ∃ d : ℕ+, IsFeasibleOrder 1 ρ εBar d JStar₁)
    (h1_min : ∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder 1 ρ εBar d J) → JStar₁ ≤ J)
    (hd1_feas : IsFeasibleOrder 1 ρ εBar dStar₁ JStar₁)
    (hd1_min : ∀ d : ℕ+, IsFeasibleOrder 1 ρ εBar d JStar₁ → dStar₁ ≤ d)
    (h2_ex : ∃ d : ℕ+, IsFeasibleOrder (M₀ : ℝ) ρ εBar d JStar₂)
    (h2_min : ∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder (M₀ : ℝ) ρ εBar d J) → JStar₂ ≤ J)
    (hd2_feas : IsFeasibleOrder (M₀ : ℝ) ρ εBar dStar₂ JStar₂)
    (hd2_min : ∀ d : ℕ+, IsFeasibleOrder (M₀ : ℝ) ρ εBar d JStar₂ → dStar₂ ≤ d) :
    (JStar₂ : ℤ) - (M₀ : ℤ) = (JStar₁ : ℤ) - 1 ∧ dStar₂ = dStar₁ := by
  have hceil_shift (m : ℤ) (α : ℝ) :
      Int.ceil (optBeta εBar (m : ℝ) ρ α) = m + Int.ceil (optBeta εBar 0 ρ α) := by
    rw [optBeta_def, optBeta_def, zero_add, add_comm (m : ℝ), Int.ceil_add_intCast, add_comm]
  have hceil_one (α : ℝ) :
      Int.ceil (optBeta εBar 1 ρ α) = 1 + Int.ceil (optBeta εBar 0 ρ α) := by
    simpa using hceil_shift 1 α
  have hceil_M0 (α : ℝ) :
      Int.ceil (optBeta εBar (M₀ : ℝ) ρ α) = (M₀ : ℤ) + Int.ceil (optBeta εBar 0 ρ α) := by
    simpa using hceil_shift (M₀ : ℤ) α
  obtain ⟨hJ1, hS1, hd1⟩ := optJ_optD_repaired_eq one_pos hρ hε h1_ex h1_min hd1_feas hd1_min
  obtain ⟨hJ2, hS2, hd2⟩ := optJ_optD_repaired_eq
    (by exact_mod_cast M₀.pos : (0 : ℝ) < (M₀ : ℝ)) hρ hε h2_ex h2_min hd2_feas hd2_min
  have hc_min :
      (JStar₂ : ℤ) - (M₀ : ℤ) = (JStar₁ : ℤ) - 1 := by
    have h1' : (JStar₁ : ℤ) = 1 +
        min (Int.ceil (optBeta εBar 0 ρ (Int.toNat (max 1 ⌊alphaStar εBar ρ⌋) : ℝ)))
            (Int.ceil (optBeta εBar 0 ρ (Int.toNat (max 1 ⌈alphaStar εBar ρ⌉) : ℝ))) := by
      rw [hJ1, hceil_one, hceil_one, min_add_add_left]
    have h2' : (JStar₂ : ℤ) = (M₀ : ℤ) +
        min (Int.ceil (optBeta εBar 0 ρ (Int.toNat (max 1 ⌊alphaStar εBar ρ⌋) : ℝ)))
            (Int.ceil (optBeta εBar 0 ρ (Int.toNat (max 1 ⌈alphaStar εBar ρ⌉) : ℝ))) := by
      rw [hJ2, hceil_M0, hceil_M0, min_add_add_left]
    omega
  refine ⟨hc_min, PNat.coe_injective ?_⟩
  have heq_set :
      (Finset.Icc 1 (Int.toNat (max 1 ⌈alphaStar εBar ρ⌉))).filter
        (fun d : ℕ ↦ Int.ceil (optBeta εBar (M₀ : ℝ) ρ (d : ℝ)) = (JStar₂ : ℤ)) =
      (Finset.Icc 1 (Int.toNat (max 1 ⌈alphaStar εBar ρ⌉))).filter
        (fun d : ℕ ↦ Int.ceil (optBeta εBar 1 ρ (d : ℝ)) = (JStar₁ : ℤ)) := by
    ext d
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hd, heq⟩ <;> refine ⟨hd, ?_⟩
    · rw [hceil_M0] at heq; rw [hceil_one]; omega
    · rw [hceil_one] at heq; rw [hceil_M0]; omega
  rw [hd2, hd1]
  simp_rw [heq_set]

private lemma exp_one_sixth_gt : (1.18 : ℝ) < Real.exp (1 / 6) := by
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (1.18 : ℝ) ^ 6 < Real.exp (1 / 6) ^ 6 := by
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (1 / 6 : ℝ) = 1 by norm_num]
    linarith [show (1.18 : ℝ) ^ 6 < 2.718 by norm_num, hexp1]
  exact lt_of_pow_lt_pow_left₀ 6 (Real.exp_nonneg _) hpow

private lemma optBeta_two_add_one_lt_optBeta_one_of_17_le {M ρ : ℝ} (hρ : 17 ≤ ρ) :
    optBeta (1 / 4) M ρ 2 + 1 < optBeta (1 / 4) M ρ 1 := by
  have hρ_pos : 0 < ρ := by linarith
  have h1 : optBeta (1 / 4) M ρ 1 - M =
      ρ * (1 + Real.exp (-1) * (4 * ρ * Real.exp (1 / 6)) ^ (1 / 2 : ℝ)) := by
    rw [optBeta_def]; ring_nf
  have h2 : optBeta (1 / 4) M ρ 2 - M =
      2 * ρ * (1 + Real.exp (-1) * (4 * ρ * Real.exp (1 / 6)) ^ (1 / 4 : ℝ)) := by
    rw [optBeta_def]; ring_nf
  set u : ℝ := (4 * ρ * Real.exp (1 / 6)) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.exp_pos _)) _
  have hu_sq : u ^ 2 = (4 * ρ * Real.exp (1 / 6)) ^ (1 / 2 : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast ((4 * ρ * Real.exp (1 / 6)) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
  have hu4 : 80.24 < u ^ 4 := by
    dsimp [u]
    rw [← Real.rpow_natCast ((4 * ρ * Real.exp (1 / 6)) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by positivity), show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hexp := exp_one_sixth_gt
    nlinarith
  have hu_gt : 2.99 < u := by
    have h4 : (2.99 : ℝ) ^ 4 < u ^ 4 := by
      have : (2.99 : ℝ) ^ 4 < 80.24 := by norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 4 hu_pos.le h4
  have hexp1_hi : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_inv : (1 / 2.7183 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp1_hi
  have hquad : 1 + 1 / 17 < Real.exp (-1) * (u ^ 2 - 2 * u) := by
    have hdiff : u ^ 2 - 2 * u = (u - 1) ^ 2 - 1 := by ring
    have hu_sub : (1.99 : ℝ) < u - 1 := by linarith
    have hu_sq_gt : (1.99 : ℝ) ^ 2 < (u - 1) ^ 2 :=
      pow_lt_pow_left₀ hu_sub (by norm_num) (by norm_num)
    have h2' : (2.9601 : ℝ) < u ^ 2 - 2 * u := by
      rw [hdiff]
      linarith [show (2.9601 : ℝ) + 1 ≤ (1.99 : ℝ) ^ 2 by norm_num]
    have htmp : 1 + 1 / 17 < Real.exp (-1) * 2.9601 := by
      have hmul := mul_lt_mul_of_pos_right hexp_inv (by norm_num : (0 : ℝ) < 2.9601)
      have h1_lt : (1 + 1 / 17 : ℝ) < (1 / 2.7183 : ℝ) * 2.9601 := by norm_num
      linarith
    exact htmp.trans (mul_lt_mul_of_pos_left h2' (Real.exp_pos (-1)))
  have hdiff_sub : 1 < (optBeta (1 / 4) M ρ 1 - M) - (optBeta (1 / 4) M ρ 2 - M) := by
    rw [h1, h2, ← hu_sq]
    have heq : ρ * (1 + Real.exp (-1) * u ^ 2) - 2 * ρ * (1 + Real.exp (-1) * u) =
        ρ * (Real.exp (-1) * (u ^ 2 - 2 * u) - 1) := by ring
    rw [heq]
    nlinarith
  linarith

/-- **Section 5.4 first extreme regime (`main.tex` line 721)**: a Lasso graph with loop length `1`
and pendant edge length `ℓ₂ ≥ 8` has `ρ = 2 (1 + ℓ₂) ≥ 18`,
`optBeta (1/4) 2 ρ 2 + 1 < optBeta (1/4) 2 ρ 1`, and optimal test-function order `2 ≤ d*`. -/
theorem lassoGraph_large_variance_dStar_ge_two {ℓ₂ : ℝ} (hℓ₂ : 8 ≤ ℓ₂) :
    let G := lassoGraph 1 ℓ₂ zero_lt_one (by linarith)
    let ρ : ℝ := 2 * (1 / G.minOrbitLength) * G.totalLen
    18 ≤ ρ ∧
      optBeta (1 / 4) 2 ρ 2 + 1 < optBeta (1 / 4) 2 ρ 1 ∧
      ∀ JStar : ℕ, ∀ dStar : ℕ+,
        IsFeasibleOrder 2 ρ (1 / 4) dStar JStar →
        (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder 2 ρ (1 / 4) d J) → JStar ≤ J) →
        (∀ d : ℕ+, IsFeasibleOrder 2 ρ (1 / 4) d JStar → dStar ≤ d) →
        2 ≤ (dStar : ℕ) := by
  intro G ρ
  have hmin : G.minOrbitLength = 1 := by
    rw [minOrbitLength_lassoGraph]; exact min_eq_left (by linarith)
  have htot : G.totalLen = 1 + ℓ₂ := totalLen_lassoGraph 1 ℓ₂ zero_lt_one (by linarith)
  have hρ_eq : ρ = 2 * (1 + ℓ₂) := by dsimp [ρ]; rw [hmin, htot]; ring
  have hρ18 : 18 ≤ ρ := by rw [hρ_eq]; linarith
  have hgap : optBeta (1 / 4) 2 ρ 2 + 1 < optBeta (1 / 4) 2 ρ 1 :=
    optBeta_two_add_one_lt_optBeta_one_of_17_le (by linarith)
  refine ⟨hρ18, hgap, fun JStar dStar hd_feas hJ_min hd_min ↦ ?_⟩
  by_contra hlt
  have hd_val : (dStar : ℕ) = 1 := by have := dStar.pos; omega
  have hd1 : dStar = 1 := PNat.coe_injective (by simpa using hd_val)
  have h1_le : optBeta (1 / 4) 2 ρ 1 ≤ (JStar : ℝ) := by
    have := (isFeasibleOrder_iff_optBeta_le (by linarith) (by norm_num) 1 JStar).mp
      (hd1 ▸ hd_feas)
    simpa using this
  let J₂ : ℕ := Nat.ceil (optBeta (1 / 4) 2 ρ 2)
  have hJ₂_feas : IsFeasibleOrder 2 ρ (1 / 4) 2 J₂ := by
    rw [isFeasibleOrder_iff_optBeta_le (by linarith) (by norm_num) 2 J₂]
    exact Nat.le_ceil _
  have hJStar_le_J₂ : JStar ≤ J₂ := hJ_min J₂ ⟨2, hJ₂_feas⟩
  have hJ₂_lt : (J₂ : ℝ) < optBeta (1 / 4) 2 ρ 2 + 1 := Nat.ceil_lt_add_one (by
    have := lt_optBeta_of_pos (by linarith : 0 < ρ) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 2) (M := 2)
    linarith)
  have hJStar_r : (JStar : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hJStar_le_J₂
  linarith

/-- **Section 5.4 second extreme regime (`main.tex` line 722)**: for any connected loop-free
equilateral metric graph with `N ≥ 17` edges of common length `L > 0` (`ρ = N ≥ 17`),
`optBeta (1/4) M ρ 2 + 1 < optBeta (1/4) M ρ 1` and every optimal test-function order
satisfies `2 ≤ d*`. -/
theorem equilateral_noloop_dStar_ge_two {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [Nonempty BEdge] (G : MetricGraph V BEdge Empty) (hno : ∀ e : BEdge, G.src e ≠ G.tgt e)
    {L : ℝ} (hL : 0 < L) (heq : ∀ e : BEdge, G.edgeLen e = L) (hN : 17 ≤ Fintype.card BEdge) :
    let M : ℝ := (Fintype.card V : ℝ)
    let ρ : ℝ := 2 * (1 / G.minOrbitLength) * G.totalLen
    ρ = (Fintype.card BEdge : ℝ) ∧
      optBeta (1 / 4) M ρ 2 + 1 < optBeta (1 / 4) M ρ 1 ∧
      ∀ JStar : ℕ, ∀ dStar : ℕ+,
        IsFeasibleOrder M ρ (1 / 4) dStar JStar →
        (∀ J : ℕ, (∃ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d J) → JStar ≤ J) →
        (∀ d : ℕ+, IsFeasibleOrder M ρ (1 / 4) d JStar → dStar ≤ d) →
        2 ≤ (dStar : ℕ) := by
  intro M ρ
  have hmin : G.minOrbitLength = 2 * L := by
    rw [G.minOrbitLength_eq_two_mul_iInf_of_no_loop hno, iInf_congr heq, ciInf_const]
  have htot : G.totalLen = (Fintype.card BEdge : ℝ) * L := by
    rw [G.totalLen_def]
    simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : ρ = (Fintype.card BEdge : ℝ) := by
    dsimp [ρ]; rw [hmin, htot]; field_simp [hL.ne']
  have hρ17 : 17 ≤ ρ := by rw [hρ]; exact_mod_cast hN
  have hgap : optBeta (1 / 4) M ρ 2 + 1 < optBeta (1 / 4) M ρ 1 :=
    optBeta_two_add_one_lt_optBeta_one_of_17_le hρ17
  refine ⟨hρ, hgap, fun JStar dStar hd_feas hJ_min hd_min ↦ ?_⟩
  by_contra hlt
  have hd_val : (dStar : ℕ) = 1 := by have := dStar.pos; omega
  have hd1 : dStar = 1 := PNat.coe_injective (by simpa using hd_val)
  have h1_le : optBeta (1 / 4) M ρ 1 ≤ (JStar : ℝ) := by
    have := (isFeasibleOrder_iff_optBeta_le (by linarith) (by norm_num) 1 JStar).mp
      (hd1 ▸ hd_feas)
    simpa using this
  let J₂ : ℕ := Nat.ceil (optBeta (1 / 4) M ρ 2)
  have hJ₂_feas : IsFeasibleOrder M ρ (1 / 4) 2 J₂ := by
    rw [isFeasibleOrder_iff_optBeta_le (by linarith) (by norm_num) 2 J₂]
    exact Nat.le_ceil _
  have hJStar_le_J₂ : JStar ≤ J₂ := hJ_min J₂ ⟨2, hJ₂_feas⟩
  have hM_nn : 0 ≤ M := Nat.cast_nonneg _
  have hJ₂_lt : (J₂ : ℝ) < optBeta (1 / 4) M ρ 2 + 1 := Nat.ceil_lt_add_one (by
    have := lt_optBeta_of_pos (by linarith : 0 < ρ) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 2) (M := M)
    linarith)
  have hJStar_r : (JStar : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hJStar_le_J₂
  linarith

/-- **Table 5.4 (`main.tex` line 709) instantiation on `cycleGraph 1 zero_lt_one`**:
`cycleGraph 1` realizes $M = 1$, $\rho = 2$, $0 < \alpha^*(1/4, 2) < 1$, forcing
$\lfloor \alpha^*(1/4, 2) \rfloor = 0 \notin \mathbb{N}_+$ onto the pole where
$\lim_{\alpha \to 0^+} \beta(1/4, 1, 2, \alpha) = +\infty$. -/
theorem cycleGraph_table54_erratum :
    let G := cycleGraph 1 zero_lt_one
    let M : ℝ := (Fintype.card PUnit : ℝ)
    let ρ : ℝ := 2 * (1 / G.minOrbitLength) * G.totalLen
    M = 1 ∧ ρ = 2 ∧ 0 < alphaStar (1 / 4) ρ ∧ alphaStar (1 / 4) ρ < 1 ∧
      ⌊alphaStar (1 / 4) ρ⌋ = 0 ∧
      Tendsto (optBeta (1 / 4) M ρ) (𝓝[>] (0 : ℝ)) atTop := by
  intro G M ρ
  have hM : M = 1 := by simp [M]
  have hmin : G.minOrbitLength = 1 := minOrbitLength_cycleGraph 1 zero_lt_one
  have htot : G.totalLen = 1 := by
    rw [totalLen_def]
    simp_rw [G, cycleGraph_edgeLen]
    simp
  have hρ : ρ = 2 := by dsimp [ρ]; rw [hmin, htot]; norm_num
  rw [hM, hρ]
  exact ⟨rfl, rfl, zero_lt_alphaStar_table54, alphaStar_table54_lt_one,
    not_thm_opt_d_unguarded.2.2⟩

end Section5ConcreteGraphsAndRegimes

end Papers.arxiv_2002_02911
