module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurentiu Leustean, Pedro Pinto,
   "Quantitative results on a Halpern-type proximal point algorithm", arXiv:2001.10040 (v4),
   https://arxiv.org/abs/2001.10040, DOI: https://doi.org/10.1007/s10589-021-00263-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_10040.QuantitativeXu

import PaperLib.Optimization.MonotoneOperator.JointResolvent
import Mathlib.Analysis.PSeries

/-!
# Quantitative Rates of Asymptotic Regularity and Metastability for the HPPA

Formalization of Section 4 of Lauren\c{t}iu Leu\c{s}tean and Pedro Pinto, *Quantitative results on a
Halpern-type proximal point algorithm* (`arXiv:2001.10040v4`):

- **Quantitative conditions `(C0_q)`–`(C6_q)`** (`CondC0q`, `CondC0qStar`, `CondC1q`–`CondC6q`)
  and asymptotic regularity notions with respect to a map or countable family of maps
  (`IsAsymptoticallyRegularWrt`, `IsAsymptoticallyRegularSeq`, `IsRateOfAsymptoticRegularityWrt`,
  `IsRateOfAsymptoticRegularitySeq`).
- **Explicit convergence rates for $\|x_n - z_n\| \to 0$**: under `(C5_q)` (`thetaV1`,
  `thetaTildeV1`, `isRateOfConvergence_hppaSeq_sub_zSeq_sum_div`,
  `isRateOfConvergence_hppaSeq_sub_zSeq_sum_prod`) and under `(C6_q)` (`thetaStar`,
  `thetaStarTilde`, `isRateOfConvergence_hppaSeq_sub_zSeq_frac_div`,
  `isRateOfConvergence_hppaSeq_sub_zSeq_frac_prod`).
- **Rates of asymptotic regularity**: with respect to $J_{\beta A}$, the family $(J_{\beta_n A})$,
  and each $J_{\beta_i A}$ (`sigmaAsympReg`, `sigmaAsympRegSeq`, `sigmaAsympRegAt`,
  `main_asymptotic_regularity`).
- **Metastability transfer and quantitative main theorems**: general metastability transfer
  (`metaShift`, `gammaMeta`, `isRateOfMetastability_of_isRateOfMetastability_of_rate`), main
  metastability rates under `(C5_q)` (`phiV1`, `phiTildeV1`,
  `isRateOfMetastability_hppaSeq_sum_div`, `isRateOfMetastability_hppaSeq_sum_prod`) and repaired
  under `(C6_q)` (`phiStar`, `phiStarTilde`, `isRateOfMetastability_hppaSeq_frac_div`,
  `isRateOfMetastability_hppaSeq_frac_prod`, together with the counterexample
  `counterexample_main_theorem_quant_2_literal_C5q` for the literal `(C5_q)` typo), `(C0^*_q)`
  quasi-rate variants, and zero-error metastability and $L$-metastability corollaries.

## Main declarations

- Conditions & regularity: `CondC0q`, `CondC0qStar`, `CondC1q`–`CondC6q`,
  `IsAsymptoticallyRegularWrt`, `IsAsymptoticallyRegularSeq`, `IsRateOfAsymptoticRegularityWrt`,
  `IsRateOfAsymptoticRegularitySeq`.
- Sub-`zSeq` rates & asymptotic regularity: `psiV1`, `deltaV1`, `thetaV1`, `thetaTildeV1`,
  `psiStar`, `deltaStar`, `thetaStar`, `thetaStarTilde`,
  `isRateOfConvergence_hppaSeq_sub_zSeq_{sum,frac}_{div,prod}`, `sigmaAsympReg`,
  `sigmaAsympRegSeq`, `sigmaAsympRegAt`, `isRateOfAsymptoticRegularity*`,
  `main_asymptotic_regularity`.
- Metastability & corollaries: `metaShift`, `gammaMeta`,
  `isRateOfMetastability_of_isRateOfMetastability_of_rate`, `omegaMain`, `phiV1`, `phiTildeV1`,
  `phiStar`, `phiStarTilde`, `isRateOfMetastability_hppaSeq_{sum,frac}_{div,prod}`,
  `counterexample_main_theorem_quant_2_literal_C5q`, `phiQuasi{V1,TildeV1,Star,StarTilde}`,
  `isRateOfMetastability_hppaSeq_*_of_quasiRate`, `deltaCor1`, `thetaCor1`, `thetaTildeCor1`,
  `phiCor1`, `phiTildeCor1`, `deltaL`, `deltaLTilde`,
  `isRateOf{,L}Metastability_hppaSeq_zeroErr_{div,prod}`.

## Source correspondence

- `main.tex` (`arXiv:2001.10040v4`), Section 4:
  - `(C0_q)`–`(C6_q)` & Theorem 4.3: `CondC0q`–`CondC6q`, `IsAsymptoticallyRegular*`,
    `sigmaAsympReg*`, `main_asymptotic_regularity`.
  - Proposition 4.1 (Eqs. (23)–(26)), Proposition 4.2 (Eqs. (27)–(30)): `psiV1`–`thetaTildeV1`,
    `psiStar`–`thetaStarTilde`, `isRateOfConvergence_hppaSeq_sub_zSeq_{sum,frac}_{div,prod}`.
  - Proposition 4.4 (Eqs. (31)–(33)) & Theorem 4.5 (Eqs. (34)–(36)): `metaShift`, `gammaMeta`,
    `omegaMain`, `phiV1`, `phiTildeV1`, `isRateOfMetastability_hppaSeq_sum_{div,prod}`.
  - Theorem 4.6 (Eqs. (37)–(38)) & `(C0^*_q)` remark: `phiStar`, `phiStarTilde`,
    `isRateOfMetastability_hppaSeq_frac_{div,prod}`,
    `counterexample_main_theorem_quant_2_literal_C5q`, `phiQuasi*`, `*_of_quasiRate`.
  - Corollary 4.7 (Eqs. (39)–(42)) & Corollary 4.8: `deltaCor1`–`phiTildeCor1`, `deltaL`,
    `deltaLTilde`, `isRateOf{,L}Metastability_hppaSeq_zeroErr_{div,prod}`.

## Formalization notes

- In Theorem 4.6 (`arXiv:2001.10040v4`), the statement prints `(C5_q)` in place of `(C6_q)`
  (needed for `\|e_n\| / \alpha_n \to 0` with rate `\sigma_6` and uniform boundedness of
  `\|e_n\| / \alpha_n`; see `counterexample_main_theorem_quant_2_literal_C5q`) and writes
  `\widetilde{\Phi}` in place of `\widetilde{\Phi^*}` in item (ii).
- In `(C2_q)` (`arXiv:2001.10040v4`), `\prod (1 - a_n)` is printed for `\prod (1 - \alpha_n)`, and
  in the proof of Proposition 4.2, Proposition 4.2 is cited instead of Proposition 4.1.
- In Theorem 4.3(ii), `\Sigma_2` is mentioned in text where `\Sigma^*(k)` is defined.
- In Theorem 4.3 and Corollary 4.7, `\ell \in \mathbb{N}^*` is strictly generalized here to
  `\ell \in \mathbb{N}` (`\beta \ge 1 / (\ell + 1)`).
-/

@[expose] public section

open Filter Finset Set Topology

namespace Papers.arxiv_2001_10040

/-! ### Quantitative Conditions `(C0_q)`–`(C6_q)` and Asymptotic Regularity -/

section QuantitativeConditions

/-- Quantitative condition `(C0_q)`: $\alpha_n \to 0$ with rate of convergence $\sigma_0$. -/
def CondC0q (α : ℕ → ℝ) (σ₀ : ℕ → ℕ) : Prop := IsRateOfConvergence α 0 σ₀
/-- Definitional equality for `CondC0q`. -/
theorem condC0q_def (α : ℕ → ℝ) (σ₀ : ℕ → ℕ) :
    CondC0q α σ₀ = IsRateOfConvergence α 0 σ₀ := rfl
/-- Characterization of `CondC0q`. -/
@[simp, grind =] theorem condC0q_iff {α : ℕ → ℝ} {σ₀ : ℕ → ℕ} :
    CondC0q α σ₀ ↔ ∀ k n : ℕ, σ₀ k ≤ n → |α n| ≤ 1 / ((k : ℝ) + 1) := by
  simp only [CondC0q, isRateOfConvergence_iff, Real.dist_eq, sub_zero]

/-- Quantitative condition `(C0^*_q)`: $\alpha_n \to 0$ with quasi-rate $\sigma_0^*$. -/
def CondC0qStar (α : ℕ → ℝ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ) : Prop :=
  IsQuasiRateOfConvergence α 0 σ₀Star
/-- Definitional equality for `CondC0qStar`. -/
theorem condC0qStar_def (α : ℕ → ℝ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ) :
    CondC0qStar α σ₀Star = IsQuasiRateOfConvergence α 0 σ₀Star := rfl
/-- Characterization of `CondC0qStar`. -/
@[simp, grind =] theorem condC0qStar_iff {α : ℕ → ℝ} {σ₀Star : ℕ → (ℕ → ℕ) → ℕ} :
    CondC0qStar α σ₀Star ↔
      ∀ (k : ℕ) (g : ℕ → ℕ), ∀ n ∈ Set.Icc (σ₀Star k g) (σ₀Star k g + g (σ₀Star k g)),
        |α n| ≤ 1 / ((k : ℝ) + 1) := by
  simp only [CondC0qStar, isQuasiRateOfConvergence_iff, Real.dist_eq, sub_zero]

/-- Quantitative condition `(C1_q)`: $\sum_{n=0}^\infty \alpha_n$ diverges with rate
$\sigma_1$. -/
def CondC1q (α : ℕ → ℝ) (σ₁ : ℕ → ℕ) : Prop := IsRateOfDivergence α σ₁
/-- Definitional equality for `CondC1q`. -/
theorem condC1q_def (α : ℕ → ℝ) (σ₁ : ℕ → ℕ) :
    CondC1q α σ₁ = IsRateOfDivergence α σ₁ := rfl
/-- Characterization of `CondC1q`. -/
@[simp, grind =] theorem condC1q_iff {α : ℕ → ℝ} {σ₁ : ℕ → ℕ} :
    CondC1q α σ₁ ↔ ∀ n : ℕ, (n : ℝ) ≤ ∑ i ∈ Finset.range (σ₁ n + 1), α i := by
  simp only [CondC1q, isRateOfDivergence_iff]

/-- Quantitative condition `(C2_q)`: $\prod_{n=0}^\infty (1 - \alpha_n) = 0$ with rate
$\sigma_2$. -/
def CondC2q (α : ℕ → ℝ) (σ₂ : ℕ → ℕ) : Prop := IsRateOfProdZero α σ₂
/-- Definitional equality for `CondC2q`. -/
theorem condC2q_def (α : ℕ → ℝ) (σ₂ : ℕ → ℕ) : CondC2q α σ₂ = IsRateOfProdZero α σ₂ := rfl
/-- Characterization of `CondC2q`. -/
@[simp, grind =] theorem condC2q_iff {α : ℕ → ℝ} {σ₂ : ℕ → ℕ} :
    CondC2q α σ₂ ↔
      ∀ k n : ℕ, σ₂ k ≤ n →
        |∏ j ∈ Finset.range (n + 1), (1 - α j)| ≤ 1 / ((k : ℝ) + 1) := by
  simp only [CondC2q, isRateOfProdZero_iff]

/-- Quantitative condition `(C3_q)`: $|\alpha_{n+1} - \alpha_n| / \alpha_n^2 \to 0$ with rate
$\sigma_3$. -/
def CondC3q (α : ℕ → ℝ) (σ₃ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ |α (n + 1) - α n| / (α n) ^ 2) 0 σ₃
/-- Definitional equality for `CondC3q`. -/
theorem condC3q_def (α : ℕ → ℝ) (σ₃ : ℕ → ℕ) :
    CondC3q α σ₃ = IsRateOfConvergence (fun n ↦ |α (n + 1) - α n| / (α n) ^ 2) 0 σ₃ := rfl
/-- Characterization of `CondC3q`. -/
@[simp, grind =] theorem condC3q_iff {α : ℕ → ℝ} {σ₃ : ℕ → ℕ} :
    CondC3q α σ₃ ↔
      ∀ k n : ℕ, σ₃ k ≤ n → |α (n + 1) - α n| / (α n) ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  simp only [CondC3q, isRateOfConvergence_iff, Real.dist_eq, sub_zero]
  refine forall₃_congr fun k n _ ↦ ?_
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))]

/-- Quantitative condition `(C4_q)`: $\beta_n \to \beta_0 > 0$ with rate $\sigma_4$. -/
def CondC4q (β : ℕ → ℝ) (β₀ : ℝ) (σ₄ : ℕ → ℕ) : Prop :=
  0 < β₀ ∧ IsRateOfConvergence β β₀ σ₄
/-- Definitional equality for `CondC4q`. -/
theorem condC4q_def (β : ℕ → ℝ) (β₀ : ℝ) (σ₄ : ℕ → ℕ) :
    CondC4q β β₀ σ₄ = (0 < β₀ ∧ IsRateOfConvergence β β₀ σ₄) := rfl
/-- Characterization of `CondC4q`. -/
@[simp, grind =] theorem condC4q_iff {β : ℕ → ℝ} {β₀ : ℝ} {σ₄ : ℕ → ℕ} :
    CondC4q β β₀ σ₄ ↔ 0 < β₀ ∧ ∀ k n : ℕ, σ₄ k ≤ n → |β n - β₀| ≤ 1 / ((k : ℝ) + 1) := by
  simp only [CondC4q, isRateOfConvergence_iff, Real.dist_eq]

/-- Quantitative condition `(C5_q)`: $\sum_{n=0}^\infty \|e_n\| < \infty$ with Cauchy modulus
$\sigma_5$. -/
def CondC5q {H : Type*} [Norm H] (e : ℕ → H) (σ₅ : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun n ↦ ‖e n‖) σ₅
/-- Definitional equality for `CondC5q`. -/
theorem condC5q_def {H : Type*} [Norm H] (e : ℕ → H) (σ₅ : ℕ → ℕ) :
    CondC5q e σ₅ = IsSeriesCauchyModulus (fun n ↦ ‖e n‖) σ₅ := rfl
/-- Characterization of `CondC5q`. -/
@[simp, grind =] theorem condC5q_iff {H : Type*} [Norm H] {e : ℕ → H} {σ₅ : ℕ → ℕ} :
    CondC5q e σ₅ ↔
      ∀ k n p : ℕ, σ₅ k ≤ n →
        |∑ i ∈ Finset.range (n + p + 1), ‖e i‖ - ∑ i ∈ Finset.range (n + 1), ‖e i‖| ≤
          1 / ((k : ℝ) + 1) := by
  simp only [CondC5q, isSeriesCauchyModulus_iff]

/-- Quantitative condition `(C6_q)`: $\|e_n\| / \alpha_n \to 0$ with rate $\sigma_6$. -/
def CondC6q {H : Type*} [Norm H] (e : ℕ → H) (α : ℕ → ℝ) (σ₆ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ ‖e n‖ / α n) 0 σ₆
/-- Definitional equality for `CondC6q`. -/
theorem condC6q_def {H : Type*} [Norm H] (e : ℕ → H) (α : ℕ → ℝ) (σ₆ : ℕ → ℕ) :
    CondC6q e α σ₆ = IsRateOfConvergence (fun n ↦ ‖e n‖ / α n) 0 σ₆ := rfl
/-- Characterization of `CondC6q`. -/
@[simp, grind =] theorem condC6q_iff {H : Type*} [Norm H] {e : ℕ → H} {α : ℕ → ℝ} {σ₆ : ℕ → ℕ} :
    CondC6q e α σ₆ ↔ ∀ k n : ℕ, σ₆ k ≤ n → |‖e n‖ / α n| ≤ 1 / ((k : ℝ) + 1) := by
  simp only [CondC6q, isRateOfConvergence_iff, Real.dist_eq, sub_zero]

section AsymptoticRegularity

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence $(x_n)$ is *asymptotically regular with respect to* $T$ if
$d(x_n, T x_n) \to 0$. -/
def IsAsymptoticallyRegularWrt (x : ℕ → X) (T : X → X) : Prop :=
  Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0)
/-- Definitional equality for `IsAsymptoticallyRegularWrt`. -/
theorem isAsymptoticallyRegularWrt_def (x : ℕ → X) (T : X → X) :
    IsAsymptoticallyRegularWrt x T = Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) := rfl
/-- Characterization of `IsAsymptoticallyRegularWrt`. -/
@[simp, grind =] theorem isAsymptoticallyRegularWrt_iff {x : ℕ → X} {T : X → X} :
    IsAsymptoticallyRegularWrt x T ↔ Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) :=
  Iff.rfl

/-- A sequence $(x_n)$ is *asymptotically regular with respect to* $(T_n)$ if
$d(x_n, T_n x_n) \to 0$. -/
def IsAsymptoticallyRegularSeq (x : ℕ → X) (T : ℕ → X → X) : Prop :=
  Tendsto (fun n ↦ dist (x n) (T n (x n))) atTop (𝓝 0)
/-- Definitional equality for `IsAsymptoticallyRegularSeq`. -/
theorem isAsymptoticallyRegularSeq_def (x : ℕ → X) (T : ℕ → X → X) :
    IsAsymptoticallyRegularSeq x T = Tendsto (fun n ↦ dist (x n) (T n (x n))) atTop (𝓝 0) := rfl
/-- Characterization of `IsAsymptoticallyRegularSeq`. -/
@[simp, grind =] theorem isAsymptoticallyRegularSeq_iff {x : ℕ → X} {T : ℕ → X → X} :
    IsAsymptoticallyRegularSeq x T ↔ Tendsto (fun n ↦ dist (x n) (T n (x n))) atTop (𝓝 0) :=
  Iff.rfl

/-- A rate $\varphi$ of asymptotic regularity of $(x_n)$ with respect to $T$. -/
def IsRateOfAsymptoticRegularityWrt (x : ℕ → X) (T : X → X) (φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (x n) (T (x n))) 0 φ
/-- Definitional equality for `IsRateOfAsymptoticRegularityWrt`. -/
theorem isRateOfAsymptoticRegularityWrt_def (x : ℕ → X) (T : X → X) (φ : ℕ → ℕ) :
    IsRateOfAsymptoticRegularityWrt x T φ =
      IsRateOfConvergence (fun n ↦ dist (x n) (T (x n))) 0 φ := rfl
/-- Characterization of `IsRateOfAsymptoticRegularityWrt`. -/
@[simp, grind =] theorem isRateOfAsymptoticRegularityWrt_iff {x : ℕ → X} {T : X → X} {φ : ℕ → ℕ} :
    IsRateOfAsymptoticRegularityWrt x T φ ↔
      ∀ k n : ℕ, φ k ≤ n → dist (x n) (T (x n)) ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsRateOfAsymptoticRegularityWrt, isRateOfConvergence_iff, Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg]
/-- Any sequence with a rate of asymptotic regularity wrt $T$ is asymptotically regular wrt $T$.
-/
theorem isAsymptoticallyRegularWrt_of_isRateOfAsymptoticRegularityWrt {x : ℕ → X} {T : X → X}
    {φ : ℕ → ℕ} (hφ : IsRateOfAsymptoticRegularityWrt x T φ) : IsAsymptoticallyRegularWrt x T :=
  tendsto_of_isRateOfConvergence hφ

/-- A rate $\varphi$ of asymptotic regularity of $(x_n)$ with respect to $(T_n)$. -/
def IsRateOfAsymptoticRegularitySeq (x : ℕ → X) (T : ℕ → X → X) (φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (x n) (T n (x n))) 0 φ
/-- Definitional equality for `IsRateOfAsymptoticRegularitySeq`. -/
theorem isRateOfAsymptoticRegularitySeq_def (x : ℕ → X) (T : ℕ → X → X) (φ : ℕ → ℕ) :
    IsRateOfAsymptoticRegularitySeq x T φ =
      IsRateOfConvergence (fun n ↦ dist (x n) (T n (x n))) 0 φ := rfl
/-- Characterization of `IsRateOfAsymptoticRegularitySeq`. -/
@[simp, grind =] theorem isRateOfAsymptoticRegularitySeq_iff {x : ℕ → X} {T : ℕ → X → X}
    {φ : ℕ → ℕ} :
    IsRateOfAsymptoticRegularitySeq x T φ ↔
      ∀ k n : ℕ, φ k ≤ n → dist (x n) (T n (x n)) ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsRateOfAsymptoticRegularitySeq, isRateOfConvergence_iff, Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg]
/-- Any sequence with a rate of asymptotic regularity wrt $(T_n)$ is asymptotically regular wrt
$(T_n)$. -/
theorem isAsymptoticallyRegularSeq_of_isRateOfAsymptoticRegularitySeq {x : ℕ → X}
    {T : ℕ → X → X} {φ : ℕ → ℕ} (hφ : IsRateOfAsymptoticRegularitySeq x T φ) :
    IsAsymptoticallyRegularSeq x T :=
  tendsto_of_isRateOfConvergence hφ

end AsymptoticRegularity

end QuantitativeConditions

/-! ### Explicit Convergence Rates for `‖x_n - z_n‖` -/

section SubZSeqRates

/-- First-version drift threshold
$\psi(k) = \max\{\sigma_4(6 b (\ell + 1) (k + 1) - 1), \sigma_3(6 b (k + 1) - 1)\}$. -/
def psiV1 (b l : ℕ) (σ₃ σ₄ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₄ (6 * b * (l + 1) * (k + 1) - 1)) (σ₃ (6 * b * (k + 1) - 1))
/-- Definitional equality for `psiV1`. -/
theorem psiV1_def (b l : ℕ) (σ₃ σ₄ : ℕ → ℕ) :
    psiV1 b l σ₃ σ₄ =
      fun k ↦ max (σ₄ (6 * b * (l + 1) * (k + 1) - 1)) (σ₃ (6 * b * (k + 1) - 1)) := rfl
/-- Pointwise evaluation formula for `psiV1`. -/
@[simp, grind =] theorem psiV1_apply (b l : ℕ) (σ₃ σ₄ : ℕ → ℕ) (k : ℕ) :
    psiV1 b l σ₃ σ₄ k =
      max (σ₄ (6 * b * (l + 1) * (k + 1) - 1)) (σ₃ (6 * b * (k + 1) - 1)) := rfl

/-- Threshold $\delta(k) = \max\{\psi(3k + 2), \sigma_5(3k + 2) + 1\}$ under `(C5_q)`. -/
def deltaV1 (b l : ℕ) (σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) : ℕ := xuDelta (psiV1 b l σ₃ σ₄) σ₅ k
/-- Definitional equality for `deltaV1`. -/
theorem deltaV1_def (b l : ℕ) (σ₃ σ₄ σ₅ : ℕ → ℕ) :
    deltaV1 b l σ₃ σ₄ σ₅ = xuDelta (psiV1 b l σ₃ σ₄) σ₅ := rfl
/-- Pointwise evaluation formula for `deltaV1`. -/
@[simp, grind =] theorem deltaV1_apply (b l : ℕ) (σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) :
    deltaV1 b l σ₃ σ₄ σ₅ k = xuDelta (psiV1 b l σ₃ σ₄) σ₅ k := rfl

/-- Rate $\Theta(k)$ for $\|x_n - z_n\| \to 0$ under `(C1_q)` and `(C5_q)`. -/
noncomputable def thetaV1 (b l D : ℕ) (σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) : ℕ :=
  xuSigma (D + 5 * b) σ₁ (psiV1 b l σ₃ σ₄) σ₅ k
/-- Definitional equality for `thetaV1`. -/
theorem thetaV1_def (b l D : ℕ) (σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) :
    thetaV1 b l D σ₁ σ₃ σ₄ σ₅ = xuSigma (D + 5 * b) σ₁ (psiV1 b l σ₃ σ₄) σ₅ := rfl
/-- Pointwise evaluation formula for `thetaV1`. -/
@[simp, grind =] theorem thetaV1_apply (b l D : ℕ) (σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) :
    thetaV1 b l D σ₁ σ₃ σ₄ σ₅ k = xuSigma (D + 5 * b) σ₁ (psiV1 b l σ₃ σ₄) σ₅ k := rfl

/-- Rate $\widetilde{\Theta}(k)$ for $\|x_n - z_n\| \to 0$ under `(C2_q)` and `(C5_q)`. -/
def thetaTildeV1 (b l D : ℕ) (σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  xuSigmaTilde (D + 5 * b) σ₂ (psiV1 b l σ₃ σ₄) σ₅ δ₀ k
/-- Definitional equality for `thetaTildeV1`. -/
theorem thetaTildeV1_def (b l D : ℕ) (σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) :
    thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀ =
      xuSigmaTilde (D + 5 * b) σ₂ (psiV1 b l σ₃ σ₄) σ₅ δ₀ := rfl
/-- Pointwise evaluation formula for `thetaTildeV1`. -/
@[simp, grind =] theorem thetaTildeV1_apply (b l D : ℕ) (σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) (k : ℕ) :
    thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀ k =
      xuSigmaTilde (D + 5 * b) σ₂ (psiV1 b l σ₃ σ₄) σ₅ δ₀ k := rfl

private lemma norm_hppaSeq_sub_zSeq_step_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {p : H} {b : ℕ} (hp : p ∈ MonotoneOperator.zeroSet A) (hup : ‖u - p‖ ≤ (b : ℝ))
    (hβ₀ : 0 < β₀) (hβ : ∀ n, 0 < β n) (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    ‖hppaSeq A u x₀ α β e (n + 1) - zSeq A u β₀ α (n + 1)‖ ≤
      (1 - α n) * ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖ +
        α n * (3 * (b : ℝ) * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2)) + ‖e n‖ := by
  set x := hppaSeq A u x₀ α β e
  set z := zSeq A u β₀ α
  have h1 := norm_hppaSeq_succ_sub_zSeq_le hA u x₀ e hβ₀ (hβ n) (hα n)
  have h2 := norm_zSeq_sub_zSeq_succ_le hA u hβ₀ (hα n) (hα (n + 1))
  have hj1 : ‖u - MonotoneOperator.resolvent A β₀ (z n)‖ ≤ 3 * (b : ℝ) := by
    rw [norm_sub_rev]
    exact (norm_resolvent_zSeq_sub_anchor_le hA u hβ₀ (hα n) hp).trans (by linarith)
  have hj2 : ‖u - MonotoneOperator.resolvent A β₀ (z (n + 1))‖ ≤ 3 * (b : ℝ) := by
    rw [norm_sub_rev]
    exact (norm_resolvent_zSeq_sub_anchor_le hA u hβ₀ (hα (n + 1)) hp).trans (by linarith)
  have htri := norm_sub_le_norm_sub_add_norm_sub (x (n + 1)) (z n) (z (n + 1))
  have hterm1 : α n * |β₀ - β n| / β₀ * ‖u - MonotoneOperator.resolvent A β₀ (z n)‖ ≤
      α n * (3 * (b : ℝ) * (|β₀ - β n| / β₀)) :=
    (mul_le_mul_of_nonneg_left hj1
      (div_nonneg (mul_nonneg (hα n).1.le (abs_nonneg _)) hβ₀.le)).trans_eq (by ring)
  have hterm2 : |α n - α (n + 1)| / α n * ‖u - MonotoneOperator.resolvent A β₀ (z (n + 1))‖ ≤
      α n * (3 * (b : ℝ) * (|α (n + 1) - α n| / (α n) ^ 2)) := by
    have hm := mul_le_mul_of_nonneg_left hj2 (div_nonneg (abs_nonneg (α n - α (n + 1))) (hα n).1.le)
    have hα_ne : α n ≠ 0 := (hα n).1.ne'
    exact hm.trans_eq (by rw [abs_sub_comm]; field_simp)
  linarith [show α n * (3 * (b : ℝ) * (|β₀ - β n| / β₀)) +
      α n * (3 * (b : ℝ) * (|α (n + 1) - α n| / (α n) ^ 2)) =
      α n * (3 * (b : ℝ) * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2)) by ring]

private lemma drift_bound_le {α β : ℕ → ℝ} {β₀ : ℝ} {b l c : ℕ} {σ₃ σ₄ : ℕ → ℕ}
    (hb_pos : 1 ≤ b) (hc_pos : 1 ≤ c) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) {k n : ℕ}
    (hn : max (σ₄ (c * b * (l + 1) * (k + 1) - 1)) (σ₃ (c * b * (k + 1) - 1)) ≤ n) :
    3 * (b : ℝ) * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2) ≤
      6 / ((c : ℝ) * ((k : ℝ) + 1)) := by
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hc_rpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hβ₀ : 0 < β₀ := (condC4q_iff.mp hC4).1
  have hinv_β₀ : 1 / β₀ ≤ (l : ℝ) + 1 :=
    (div_le_iff₀ hβ₀).mpr (by linarith [(div_le_iff₀ (by positivity)).mp hl])
  have hidx1 : 1 ≤ c * b * (l + 1) * (k + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hc_pos hb_pos) (Nat.succ_pos l)) (Nat.succ_pos k)
  have hidx2 : 1 ≤ c * b * (k + 1) :=
    Nat.mul_pos (Nat.mul_pos hc_pos hb_pos) (Nat.succ_pos k)
  have hβ_rate : |β n - β₀| ≤ 1 / ((c : ℝ) * (b : ℝ) * ((l : ℝ) + 1) * ((k : ℝ) + 1)) := by
    have h := (condC4q_iff.mp hC4).2 (c * b * (l + 1) * (k + 1) - 1) n ((le_max_left _ _).trans hn)
    have hcast : ((c * b * (l + 1) * (k + 1) - 1 : ℕ) : ℝ) + 1 =
        (c : ℝ) * (b : ℝ) * ((l : ℝ) + 1) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.sub_add_cancel hidx1
    rwa [hcast] at h
  have hβ_div : |β₀ - β n| / β₀ ≤ 1 / ((c : ℝ) * (b : ℝ) * ((k : ℝ) + 1)) := by
    rw [abs_sub_comm, div_eq_mul_one_div]
    calc |β n - β₀| * (1 / β₀)
        ≤ (1 / ((c : ℝ) * (b : ℝ) * ((l : ℝ) + 1) * ((k : ℝ) + 1))) * ((l : ℝ) + 1) :=
          mul_le_mul hβ_rate hinv_β₀ (by positivity) (by positivity)
      _ = 1 / ((c : ℝ) * (b : ℝ) * ((k : ℝ) + 1)) := by
          have hl_ne : (l : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hα_rate : |α (n + 1) - α n| / (α n) ^ 2 ≤ 1 / ((c : ℝ) * (b : ℝ) * ((k : ℝ) + 1)) := by
    have h := (condC3q_iff.mp hC3) (c * b * (k + 1) - 1) n ((le_max_right _ _).trans hn)
    have hcast : ((c * b * (k + 1) - 1 : ℕ) : ℝ) + 1 = (c : ℝ) * (b : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.sub_add_cancel hidx2
    rwa [hcast] at h
  calc 3 * (b : ℝ) * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2)
      ≤ 3 * (b : ℝ) *
          (1 / ((c : ℝ) * (b : ℝ) * ((k : ℝ) + 1)) + 1 / ((c : ℝ) * (b : ℝ) * ((k : ℝ) + 1))) := by
        gcongr
    _ = 6 / ((c : ℝ) * ((k : ℝ) + 1)) := by field_simp; ring

private lemma sum_err_le_of_condC5q {H : Type*} [SeminormedAddGroup H] {e : ℕ → H} {σ₅ : ℕ → ℕ}
    {D : ℕ} (hC5 : CondC5q e σ₅) (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ))
    (m : ℕ) : ∑ i ∈ Finset.range (m + 1), ‖e i‖ ≤ (D : ℝ) := by
  rcases le_or_gt m (σ₅ 0) with hm | hm
  · have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ ‖e i‖)
      (Finset.range_mono (Nat.add_le_add_right hm 1)) fun _ _ _ ↦ norm_nonneg _
    linarith
  · have hsplit := (Finset.sum_range_add_sum_Ico (fun i ↦ ‖e i‖)
      (by omega : σ₅ 0 + 1 ≤ m + 1)).symm
    have hIco : Finset.Ico (σ₅ 0 + 1) (m + 1) = Finset.Icc (σ₅ 0 + 1) (σ₅ 0 + (m - σ₅ 0)) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have htail : ∑ i ∈ Finset.Icc (σ₅ 0 + 1) (σ₅ 0 + (m - σ₅ 0)), ‖e i‖ ≤ 1 := by
      simpa using sum_Icc_le_of_isSeriesCauchyModulus (fun i ↦ norm_nonneg (e i))
        (by simpa only [condC5q_def] using hC5) (k := 0) (n := σ₅ 0) le_rfl (m - σ₅ 0)
    rw [hsplit, hIco]; linarith

private lemma err_div_le_of_condC6q {H : Type*} [Norm H] {e : ℕ → H} {α : ℕ → ℝ} {σ₆ : ℕ → ℕ}
    {DStar : ℕ} (hD_pos : 1 ≤ DStar) (hC6 : CondC6q e α σ₆)
    (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ)) (m : ℕ) : ‖e m‖ / α m ≤ (DStar : ℝ) := by
  rcases le_or_gt m (σ₆ 0) with hm | hm
  · exact hD m hm
  · have h := (condC6q_iff.mp hC6) 0 m hm.le; norm_num at h
    exact (le_abs_self _).trans (h.trans (by exact_mod_cast hD_pos))

private lemma hppaSeq_sub_zSeq_sum_setup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l D : ℕ} {σ₃ σ₄ σ₅ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC5 : CondC5q e σ₅)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ)) :
    (∀ n, ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖ ≤ ((D + 5 * b : ℕ) : ℝ)) ∧
      (∀ n, ‖hppaSeq A u x₀ α β e (n + 1) - zSeq A u β₀ α (n + 1)‖ ≤
        (1 - α n) * ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖ +
          α n * (3 * (b : ℝ) * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2)) + ‖e n‖) ∧
      (∀ k n, psiV1 b l σ₃ σ₄ k ≤ n →
        3 * (b : ℝ) * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2) ≤ 1 / ((k : ℝ) + 1)) := by
  obtain ⟨p, hp, hbp⟩ := hb
  have hup : ‖u - p‖ ≤ (b : ℝ) := (le_max_right _ _).trans hbp
  have hβ₀ : 0 < β₀ := (condC4q_iff.mp hC4).1
  refine ⟨fun n ↦ ?_, norm_hppaSeq_sub_zSeq_step_le hA u x₀ hp hup hβ₀ hβ hα, fun k n hn ↦ ?_⟩
  · have hx := norm_hppaSeq_sub_le_of_sum_err_le hA u x₀ hp (fun n ↦ ⟨(hα n).1.le, (hα n).2⟩) hβ
      (sum_err_le_of_condC5q hC5 hD) n
    have hmax : max ‖u - p‖ ‖x₀ - p‖ ≤ (b : ℝ) := by rw [max_comm]; exact hbp
    have hz := norm_zSeq_sub_anchor_le hA u hβ₀ (hα n) hp
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (hppaSeq A u x₀ α β e n) p (zSeq A u β₀ α n)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub p u (zSeq A u β₀ α n)
    rw [norm_sub_rev p u, norm_sub_rev u (zSeq A u β₀ α n)] at htri2; push_cast; linarith
  · exact (drift_bound_le hb_pos (by decide : 1 ≤ 6) hC3 hC4 hl hn).trans_eq
      (by push_cast; field_simp)

/-- Quantitative rate `thetaV1` for $\|x_n - z_n\| \to 0$ under `(C1_q)`, `(C3_q)`, `(C4_q)`,
and `(C5_q)`. -/
theorem isRateOfConvergence_hppaSeq_sub_zSeq_sum_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l D : ℕ} {σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ D)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC5 : CondC5q e σ₅)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ)) :
    IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0
      (thetaV1 b l D σ₁ σ₃ σ₄ σ₅) := by
  obtain ⟨hs_bdd, hrec, hpsi⟩ :=
    hppaSeq_sub_zSeq_sum_setup hA u x₀ hb_pos hb hα hβ hC3 hC4 hC5 hl hD
  rw [thetaV1_def]
  exact isRateOfConvergence_xu02_div (by omega : 1 ≤ D + 5 * b)
    (fun n ↦ ⟨(hα n).1.le, (hα n).2⟩) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hs_bdd hrec hpsi (by simpa only [condC5q_def] using hC5) (by simpa only [condC1q_def] using hC1)

/-- Quantitative rate `thetaTildeV1` for $\|x_n - z_n\| \to 0$ under `(C2_q)`, `(C3_q)`, `(C4_q)`,
and `(C5_q)`. -/
theorem isRateOfConvergence_hppaSeq_sub_zSeq_sum_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l D : ℕ} {σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ D)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC5 : CondC5q e σ₅)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ))
    (hδ₀_pos : ∀ k, 1 ≤ δ₀ k)
    (hδ₀ : ∀ k, 1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaV1 b l σ₃ σ₄ σ₅ k), (1 - α j)) :
    IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0
      (thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) := by
  obtain ⟨hs_bdd, hrec, hpsi⟩ :=
    hppaSeq_sub_zSeq_sum_setup hA u x₀ hb_pos hb hα hβ hC3 hC4 hC5 hl hD
  rw [thetaTildeV1_def]
  exact isRateOfConvergence_xu02_prod (by omega : 1 ≤ D + 5 * b)
    (fun n ↦ ⟨(hα n).1.le, (hα n).2⟩) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hs_bdd hrec hpsi (by simpa only [condC5q_def] using hC5) (by simpa only [condC2q_def] using hC2)
    hδ₀_pos (fun k ↦ by simpa only [deltaV1_apply] using hδ₀ k)

/-- Second-version drift threshold
$\psi^*(k) = \max\{\sigma_4(9 b (\ell + 1) (k + 1) - 1), \sigma_3(9 b (k + 1) - 1),
\sigma_6(3 k + 2)\}$. -/
def psiStar (b l : ℕ) (σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₄ (9 * b * (l + 1) * (k + 1) - 1)) (max (σ₃ (9 * b * (k + 1) - 1)) (σ₆ (3 * k + 2)))

/-- Definitional equality for `psiStar`. -/
theorem psiStar_def (b l : ℕ) (σ₃ σ₄ σ₆ : ℕ → ℕ) :
    psiStar b l σ₃ σ₄ σ₆ =
      fun k ↦ max (σ₄ (9 * b * (l + 1) * (k + 1) - 1))
        (max (σ₃ (9 * b * (k + 1) - 1)) (σ₆ (3 * k + 2))) := rfl
/-- Pointwise evaluation formula for `psiStar`. -/
@[simp, grind =] theorem psiStar_apply (b l : ℕ) (σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) :
    psiStar b l σ₃ σ₄ σ₆ k =
      max (σ₄ (9 * b * (l + 1) * (k + 1) - 1))
        (max (σ₃ (9 * b * (k + 1) - 1)) (σ₆ (3 * k + 2))) := rfl

/-- Threshold $\delta^*(k) = \psi^*(2k + 1)$ under `(C6_q)`. -/
def deltaStar (b l : ℕ) (σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) : ℕ :=
  xuDeltaStar (psiStar b l σ₃ σ₄ σ₆) k
/-- Definitional equality for `deltaStar`. -/
theorem deltaStar_def (b l : ℕ) (σ₃ σ₄ σ₆ : ℕ → ℕ) :
    deltaStar b l σ₃ σ₄ σ₆ = xuDeltaStar (psiStar b l σ₃ σ₄ σ₆) := rfl
/-- Pointwise evaluation formula for `deltaStar`. -/
@[simp, grind =] theorem deltaStar_apply (b l : ℕ) (σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) :
    deltaStar b l σ₃ σ₄ σ₆ k = xuDeltaStar (psiStar b l σ₃ σ₄ σ₆) k := rfl

/-- Rate $\Theta^*(k)$ for $\|x_n - z_n\| \to 0$ under `(C1_q)` and `(C6_q)`. -/
noncomputable def thetaStar (b l DStar : ℕ) (σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) : ℕ :=
  xuSigmaStar (2 * DStar + 6 * b) σ₁ (psiStar b l σ₃ σ₄ σ₆) k
/-- Definitional equality for `thetaStar`. -/
theorem thetaStar_def (b l DStar : ℕ) (σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) :
    thetaStar b l DStar σ₁ σ₃ σ₄ σ₆ =
      xuSigmaStar (2 * DStar + 6 * b) σ₁ (psiStar b l σ₃ σ₄ σ₆) := rfl
/-- Pointwise evaluation formula for `thetaStar`. -/
@[simp, grind =] theorem thetaStar_apply (b l DStar : ℕ) (σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) :
    thetaStar b l DStar σ₁ σ₃ σ₄ σ₆ k =
      xuSigmaStar (2 * DStar + 6 * b) σ₁ (psiStar b l σ₃ σ₄ σ₆) k := rfl

/-- Rate $\widetilde{\Theta^*}(k)$ for $\|x_n - z_n\| \to 0$ under `(C2_q)` and `(C6_q)`. -/
def thetaStarTilde (b l DStar : ℕ) (σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  xuSigmaStarTilde (2 * DStar + 6 * b) σ₂ (psiStar b l σ₃ σ₄ σ₆) δStar₀ k
/-- Definitional equality for `thetaStarTilde`. -/
theorem thetaStarTilde_def (b l DStar : ℕ) (σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ) :
    thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀ =
      xuSigmaStarTilde (2 * DStar + 6 * b) σ₂ (psiStar b l σ₃ σ₄ σ₆) δStar₀ := rfl
/-- Pointwise evaluation formula for `thetaStarTilde`. -/
@[simp, grind =] theorem thetaStarTilde_apply (b l DStar : ℕ) (σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ)
    (k : ℕ) :
    thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀ k =
      xuSigmaStarTilde (2 * DStar + 6 * b) σ₂ (psiStar b l σ₃ σ₄ σ₆) δStar₀ k := rfl

private lemma hppaSeq_sub_zSeq_frac_setup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l DStar : ℕ} {σ₃ σ₄ σ₆ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ DStar)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC6 : CondC6q e α σ₆)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ)) :
    let bₙ : ℕ → ℝ := fun n ↦
      3 * (b : ℝ) * (|β₀ - β n| / β₀ + |α (n + 1) - α n| / (α n) ^ 2) + ‖e n‖ / α n
    (∀ n, ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖ ≤ ((2 * DStar + 6 * b : ℕ) : ℝ)) ∧
      (∀ n, ‖hppaSeq A u x₀ α β e (n + 1) - zSeq A u β₀ α (n + 1)‖ ≤
        (1 - α n) * ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖ + α n * bₙ n) ∧
      (∀ p_idx n, psiStar b l σ₃ σ₄ σ₆ p_idx ≤ n → bₙ n ≤ 1 / ((p_idx : ℝ) + 1)) := by
  intro bₙ
  obtain ⟨p, hp, hbp⟩ := hb
  have hup : ‖u - p‖ ≤ (b : ℝ) := (le_max_right _ _).trans hbp
  have hx₀p : ‖x₀ - p‖ ≤ (b : ℝ) := (le_max_left _ _).trans hbp
  have hβ₀ : 0 < β₀ := (condC4q_iff.mp hC4).1
  have herr_div : ∀ m, ‖e m‖ / α m ≤ (DStar : ℝ) := err_div_le_of_condC6q hD_pos hC6 hD
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun p_idx n hn ↦ ?_⟩
  · have hx := norm_hppaSeq_sub_le_of_err_div_le hA u x₀ hp hα hβ herr_div n
    have hx' : ‖hppaSeq A u x₀ α β e n - p‖ ≤ 2 * ((b : ℝ) + (DStar : ℝ)) :=
      hx.trans (max_le (by linarith) (by have := Nat.cast_nonneg (α := ℝ) DStar; linarith))
    have hz := norm_zSeq_sub_anchor_le hA u hβ₀ (hα n) hp
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (hppaSeq A u x₀ α β e n) p (zSeq A u β₀ α n)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub p u (zSeq A u β₀ α n)
    rw [norm_sub_rev p u, norm_sub_rev u (zSeq A u β₀ α n)] at htri2
    push_cast
    linarith
  · have hstep := norm_hppaSeq_sub_zSeq_step_le hA u x₀ (e := e) hp hup hβ₀ hβ hα n
    have hmul : α n * (‖e n‖ / α n) = ‖e n‖ := mul_div_cancel₀ _ (hα n).1.ne'
    dsimp only [bₙ]
    rw [mul_add, hmul]
    linarith
  · rw [psiStar_apply] at hn
    have hn1 : max (σ₄ (9 * b * (l + 1) * (p_idx + 1) - 1)) (σ₃ (9 * b * (p_idx + 1) - 1)) ≤ n :=
      max_le ((le_max_left _ _).trans hn) ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hd := drift_bound_le hb_pos (by decide : 1 ≤ 9) hC3 hC4 hl hn1
    have he := (condC6q_iff.mp hC6) (3 * p_idx + 2) n
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have he' : ‖e n‖ / α n ≤ 1 / (3 * ((p_idx : ℝ) + 1)) := by
      have h1 : ‖e n‖ / α n ≤ |‖e n‖ / α n| := le_abs_self _
      have hcast : 1 / (((3 * p_idx + 2 : ℕ) : ℝ) + 1) = 1 / (3 * ((p_idx : ℝ) + 1)) := by
        push_cast; ring
      linarith
    have hsum : 6 / ((9 : ℝ) * ((p_idx : ℝ) + 1)) + 1 / (3 * ((p_idx : ℝ) + 1)) =
        1 / ((p_idx : ℝ) + 1) := by field_simp; ring
    dsimp only [bₙ]
    linarith

/-- Quantitative rate `thetaStar` for $\|x_n - z_n\| \to 0$ under `(C1_q)`, `(C3_q)`, `(C4_q)`,
and `(C6_q)`. -/
theorem isRateOfConvergence_hppaSeq_sub_zSeq_frac_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l DStar : ℕ} {σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ DStar)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC6 : CondC6q e α σ₆)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ)) :
    IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0
      (thetaStar b l DStar σ₁ σ₃ σ₄ σ₆) := by
  obtain ⟨hs_bdd, hrec, hpsi⟩ :=
    hppaSeq_sub_zSeq_frac_setup hA u x₀ hb_pos hD_pos hb hα hβ hC3 hC4 hC6 hl hD
  rw [thetaStar_def]
  exact isRateOfConvergence_xu02_zero_err_div (by omega : 1 ≤ 2 * DStar + 6 * b)
    (fun n ↦ ⟨(hα n).1.le, (hα n).2⟩) (fun _ ↦ norm_nonneg _) hs_bdd hrec hpsi
    (by simpa only [condC1q_def] using hC1)

/-- Quantitative rate `thetaStarTilde` for $\|x_n - z_n\| \to 0$ under `(C2_q)`, `(C3_q)`,
`(C4_q)`, and `(C6_q)`. -/
theorem isRateOfConvergence_hppaSeq_sub_zSeq_frac_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l DStar : ℕ} {σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ DStar)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC6 : CondC6q e α σ₆)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ))
    (hδ₀_pos : ∀ k, 1 ≤ δStar₀ k)
    (hδ₀ : ∀ k, 1 / (δStar₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaStar b l σ₃ σ₄ σ₆ k), (1 - α j)) :
    IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0
      (thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀) := by
  obtain ⟨hs_bdd, hrec, hpsi⟩ :=
    hppaSeq_sub_zSeq_frac_setup hA u x₀ hb_pos hD_pos hb hα hβ hC3 hC4 hC6 hl hD
  rw [thetaStarTilde_def]
  exact isRateOfConvergence_xu02_zero_err_prod (by omega : 1 ≤ 2 * DStar + 6 * b)
    (fun n ↦ ⟨(hα n).1.le, (hα n).2⟩) (fun _ ↦ norm_nonneg _) hs_bdd hrec hpsi
    (by simpa only [condC2q_def] using hC2) hδ₀_pos
    (fun k ↦ by simpa only [deltaStar_apply] using hδ₀ k)

end SubZSeqRates

/-! ### Rates of Asymptotic Regularity -/

section AsymptoticRegularityTheorems

/-- Rate of asymptotic regularity $\Sigma(k) = \max\{\sigma_0(6 b (k + 1) - 1), \Lambda(4 k + 3)\}$
of `hppaSeq` with respect to $J_{\beta_0 A}$. -/
def sigmaAsympReg (b : ℕ) (σ₀ Λ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₀ (6 * b * (k + 1) - 1)) (Λ (4 * k + 3))
/-- Definitional equality for `sigmaAsympReg`. -/
theorem sigmaAsympReg_def (b : ℕ) (σ₀ Λ : ℕ → ℕ) :
    sigmaAsympReg b σ₀ Λ = fun k ↦ max (σ₀ (6 * b * (k + 1) - 1)) (Λ (4 * k + 3)) := rfl
/-- Pointwise evaluation formula for `sigmaAsympReg`. -/
@[simp, grind =] theorem sigmaAsympReg_apply (b : ℕ) (σ₀ Λ : ℕ → ℕ) (k : ℕ) :
    sigmaAsympReg b σ₀ Λ k = max (σ₀ (6 * b * (k + 1) - 1)) (Λ (4 * k + 3)) := rfl

/-- Rate of asymptotic regularity $\Sigma^*(k) = \max\{\sigma_4(\ell), \Sigma(2 k + 1)\}$ of
`hppaSeq` with respect to the resolvent family $(J_{\beta_n A})$. -/
def sigmaAsympRegSeq (b l : ℕ) (σ₀ σ₄ Λ : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (σ₄ l) (sigmaAsympReg b σ₀ Λ (2 * k + 1))
/-- Definitional equality for `sigmaAsympRegSeq`. -/
theorem sigmaAsympRegSeq_def (b l : ℕ) (σ₀ σ₄ Λ : ℕ → ℕ) :
    sigmaAsympRegSeq b l σ₀ σ₄ Λ = fun k ↦ max (σ₄ l) (sigmaAsympReg b σ₀ Λ (2 * k + 1)) := rfl
/-- Pointwise evaluation formula for `sigmaAsympRegSeq`. -/
@[simp, grind =] theorem sigmaAsympRegSeq_apply (b l : ℕ) (σ₀ σ₄ Λ : ℕ → ℕ) (k : ℕ) :
    sigmaAsympRegSeq b l σ₀ σ₄ Λ k = max (σ₄ l) (sigmaAsympReg b σ₀ Λ (2 * k + 1)) := rfl

/-- Rate of asymptotic regularity $\Sigma_i(k) = \Sigma((1 + (\ell + 1) M_i)(k + 1) - 1)$ of
`hppaSeq` with respect to each individual resolvent $J_{\beta_i A}$. -/
def sigmaAsympRegAt (b l M_i : ℕ) (σ₀ Λ : ℕ → ℕ) (k : ℕ) : ℕ :=
  sigmaAsympReg b σ₀ Λ ((1 + (l + 1) * M_i) * (k + 1) - 1)
/-- Definitional equality for `sigmaAsympRegAt`. -/
theorem sigmaAsympRegAt_def (b l M_i : ℕ) (σ₀ Λ : ℕ → ℕ) :
    sigmaAsympRegAt b l M_i σ₀ Λ =
      fun k ↦ sigmaAsympReg b σ₀ Λ ((1 + (l + 1) * M_i) * (k + 1) - 1) := rfl
/-- Pointwise evaluation formula for `sigmaAsympRegAt`. -/
@[simp, grind =] theorem sigmaAsympRegAt_apply (b l M_i : ℕ) (σ₀ Λ : ℕ → ℕ) (k : ℕ) :
    sigmaAsympRegAt b l M_i σ₀ Λ k =
      sigmaAsympReg b σ₀ Λ ((1 + (l + 1) * M_i) * (k + 1) - 1) := rfl

private lemma dist_resolvent_shift_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {β₀ β' : ℝ} (hβ₀ : 0 < β₀) (hβ' : 0 < β') {l : ℕ} (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    {M : ℝ} (hM : |β₀ - β'| ≤ M) (x : H) :
    dist x (MonotoneOperator.resolvent A β' x) ≤
      (1 + ((l : ℝ) + 1) * M) * dist x (MonotoneOperator.resolvent A β₀ x) := by
  have hinv : 1 / β₀ ≤ (l : ℝ) + 1 :=
    (div_le_iff₀ hβ₀).mpr (by linarith [(div_le_iff₀ (by positivity)).mp hl])
  have hdiff := hA.norm_resolvent_sub_resolvent_le hβ₀ hβ' x
  have hbd : |β₀ - β'| / β₀ ≤ ((l : ℝ) + 1) * M := by
    rw [div_eq_mul_one_div, mul_comm ((l : ℝ) + 1)]
    exact mul_le_mul hM hinv (div_nonneg zero_le_one hβ₀.le) ((abs_nonneg _).trans hM)
  have htri := norm_sub_le_norm_sub_add_norm_sub x
    (MonotoneOperator.resolvent A β₀ x) (MonotoneOperator.resolvent A β' x)
  have hm := mul_le_mul_of_nonneg_right hbd (norm_nonneg (x - MonotoneOperator.resolvent A β₀ x))
  simp only [dist_eq_norm]
  linarith

/-- Rate `sigmaAsympReg b σ₀ Λ` of asymptotic regularity of `hppaSeq` with respect to
$J_{\beta_0 A}$ given `(C0_q)` and a convergence rate $\Lambda$ for $\|x_n - z_n\| \to 0$. -/
theorem isRateOfAsymptoticRegularityWrt_resolvent_hppaSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b : ℕ} {σ₀ Λ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hβ₀ : 0 < β₀) (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hC0 : CondC0q α σ₀)
    (hΛ : IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0 Λ) :
    IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ α β e) (MonotoneOperator.resolvent A β₀)
      (sigmaAsympReg b σ₀ Λ) := by
  obtain ⟨p, hp, hbp⟩ := hb
  have hup : ‖u - p‖ ≤ (b : ℝ) := (le_max_right _ _).trans hbp
  have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  rw [isRateOfAsymptoticRegularityWrt_iff]
  intro k n hn
  rw [sigmaAsympReg_apply] at hn
  set x := hppaSeq A u x₀ α β e n; set z := zSeq A u β₀ α n
  set jx := MonotoneOperator.resolvent A β₀ x; set jz := MonotoneOperator.resolvent A β₀ z
  have hz_diff : z - jz = α n • (u - jz) := by
    dsimp only [z]; rw [zSeq_eq hA u hβ₀ (hα n), sub_smul, one_smul, smul_sub]; abel
  have hzj_norm : ‖z - jz‖ ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have hjz_bd : ‖u - jz‖ ≤ 3 * (b : ℝ) := by
      rw [norm_sub_rev]
      exact (norm_resolvent_zSeq_sub_anchor_le hA u hβ₀ (hα n) hp).trans (by linarith)
    have hα_le : α n ≤ 1 / (6 * (b : ℝ) * ((k : ℝ) + 1)) := by
      have hidx : 1 ≤ 6 * b * (k + 1) :=
        Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (Nat.succ_pos k)
      have h := (condC0q_iff.mp hC0) (6 * b * (k + 1) - 1) n ((le_max_left _ _).trans hn)
      have hcast : ((6 * b * (k + 1) - 1 : ℕ) : ℝ) + 1 = 6 * (b : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast Nat.sub_add_cancel hidx
      rwa [abs_of_pos (hα n).1, hcast] at h
    calc ‖z - jz‖ = α n * ‖u - jz‖ := by
          rw [hz_diff, norm_smul, Real.norm_of_nonneg (hα n).1.le]
      _ ≤ (1 / (6 * (b : ℝ) * ((k : ℝ) + 1))) * (3 * (b : ℝ)) :=
          mul_le_mul hα_le hjz_bd (norm_nonneg _) (by positivity)
      _ = 1 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
  have hxz_norm : ‖x - z‖ ≤ 1 / (4 * ((k : ℝ) + 1)) := by
    have h := (isRateOfConvergence_iff.mp hΛ) (4 * k + 3) n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans_eq (by push_cast; ring)
  have hj_lip : ‖jz - jx‖ ≤ ‖x - z‖ := by
    have hlip := (hA.lipschitzWith_one_resolvent hβ₀).dist_le_mul z x
    rw [dist_comm z x] at hlip
    simpa [jz, jx, NNReal.coe_one, one_mul, dist_eq_norm] using hlip
  have hsum : 1 / (4 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) + 1 / (4 * ((k : ℝ) + 1)) =
      1 / ((k : ℝ) + 1) := by field_simp; ring
  rw [dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub x z jx, norm_sub_le_norm_sub_add_norm_sub z jz jx]

/-- Rate `sigmaAsympRegSeq b l σ₀ σ₄ Λ` of asymptotic regularity of `hppaSeq` with respect to
the family $(J_{\beta_n A})$. -/
theorem isRateOfAsymptoticRegularitySeq_resolvent_hppaSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l : ℕ} {σ₀ σ₄ Λ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC0 : CondC0q α σ₀) (hC4 : CondC4q β β₀ σ₄) (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hΛ : IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0 Λ) :
    IsRateOfAsymptoticRegularitySeq (hppaSeq A u x₀ α β e)
      (fun n ↦ MonotoneOperator.resolvent A (β n)) (sigmaAsympRegSeq b l σ₀ σ₄ Λ) := by
  have hβ₀ : 0 < β₀ := (condC4q_iff.mp hC4).1
  have hreg := isRateOfAsymptoticRegularityWrt_resolvent_hppaSeq hA u x₀ hb_pos hb hβ₀ hα hC0 hΛ
  rw [isRateOfAsymptoticRegularitySeq_iff]
  intro k n hn
  rw [sigmaAsympRegSeq_apply] at hn
  have hβ_le : |β₀ - β n| ≤ 1 / ((l : ℝ) + 1) := by
    rw [abs_sub_comm]; exact (condC4q_iff.mp hC4).2 l n ((le_max_left _ _).trans hn)
  have hshift := dist_resolvent_shift_le hA hβ₀ (hβ n) hl hβ_le (hppaSeq A u x₀ α β e n)
  have hcancel : (1 + ((l : ℝ) + 1) * (1 / ((l : ℝ) + 1))) = 2 := by
    rw [mul_one_div_cancel (by positivity)]; norm_num
  have hxj₀ := (isRateOfAsymptoticRegularityWrt_iff.mp hreg) (2 * k + 1) n
    ((le_max_right _ _).trans hn)
  rw [hcancel] at hshift
  calc dist (hppaSeq A u x₀ α β e n) (MonotoneOperator.resolvent A (β n) _)
      ≤ 2 * dist (hppaSeq A u x₀ α β e n) (MonotoneOperator.resolvent A β₀ _) := hshift
    _ ≤ 2 * (1 / (((2 * k + 1 : ℕ) : ℝ) + 1)) := by gcongr
    _ = 1 / ((k : ℝ) + 1) := by push_cast; field_simp; ring

/-- Rate `sigmaAsympRegAt b l M_i σ₀ Λ` of asymptotic regularity of `hppaSeq` with respect to
each fixed resolvent $J_{\beta_i A}$ when $|\beta_0 - \beta_i| \le M_i$. -/
theorem isRateOfAsymptoticRegularityWrt_resolvent_at_hppaSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l i M_i : ℕ} {σ₀ Λ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hβ₀ : 0 < β₀) (hβi : 0 < β i) (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hC0 : CondC0q α σ₀) (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hMi : |β₀ - β i| ≤ (M_i : ℝ))
    (hΛ : IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0 Λ) :
    IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ α β e) (MonotoneOperator.resolvent A (β i))
      (sigmaAsympRegAt b l M_i σ₀ Λ) := by
  have hreg := isRateOfAsymptoticRegularityWrt_resolvent_hppaSeq hA u x₀ hb_pos hb hβ₀ hα hC0 hΛ
  rw [isRateOfAsymptoticRegularityWrt_iff]
  intro k n hn
  rw [sigmaAsympRegAt_apply] at hn
  have hshift := dist_resolvent_shift_le hA hβ₀ hβi hl hMi (hppaSeq A u x₀ α β e n)
  have hidx : 1 ≤ (1 + (l + 1) * M_i) * (k + 1) :=
    Nat.mul_pos (by omega : 0 < 1 + (l + 1) * M_i) (Nat.succ_pos k)
  have hxj₀ := (isRateOfAsymptoticRegularityWrt_iff.mp hreg)
    ((1 + (l + 1) * M_i) * (k + 1) - 1) n hn
  have hcast : (((1 + (l + 1) * M_i) * (k + 1) - 1 : ℕ) : ℝ) + 1 =
      (1 + ((l : ℝ) + 1) * (M_i : ℝ)) * ((k : ℝ) + 1) := by exact_mod_cast Nat.sub_add_cancel hidx
  rw [hcast] at hxj₀
  have hne : (1 + ((l : ℝ) + 1) * (M_i : ℝ)) ≠ 0 := by positivity
  calc dist (hppaSeq A u x₀ α β e n) (MonotoneOperator.resolvent A (β i) _)
      ≤ (1 + ((l : ℝ) + 1) * (M_i : ℝ)) *
          dist (hppaSeq A u x₀ α β e n) (MonotoneOperator.resolvent A β₀ _) := hshift
    _ ≤ (1 + ((l : ℝ) + 1) * (M_i : ℝ)) *
          (1 / ((1 + ((l : ℝ) + 1) * (M_i : ℝ)) * ((k : ℝ) + 1))) := by gcongr
    _ = 1 / ((k : ℝ) + 1) := by field_simp

/-- Combined quantitative asymptotic regularity theorem for `hppaSeq` with respect to
$J_{\beta_0 A}$, the family $(J_{\beta_n A})$, and every individual $J_{\beta_i A}$. -/
theorem main_asymptotic_regularity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H)
    {α β : ℕ → ℝ} {e : ℕ → H} {β₀ : ℝ} {b l : ℕ} {σ₀ σ₄ Λ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC0 : CondC0q α σ₀) (hC4 : CondC4q β β₀ σ₄) (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hΛ : IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0 Λ) :
    IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ α β e) (MonotoneOperator.resolvent A β₀)
        (sigmaAsympReg b σ₀ Λ) ∧
      IsRateOfAsymptoticRegularitySeq (hppaSeq A u x₀ α β e)
        (fun n ↦ MonotoneOperator.resolvent A (β n)) (sigmaAsympRegSeq b l σ₀ σ₄ Λ) ∧
      ∀ i M_i : ℕ, |β₀ - β i| ≤ (M_i : ℝ) →
        IsRateOfAsymptoticRegularityWrt (hppaSeq A u x₀ α β e) (MonotoneOperator.resolvent A (β i))
          (sigmaAsympRegAt b l M_i σ₀ Λ) :=
  ⟨isRateOfAsymptoticRegularityWrt_resolvent_hppaSeq hA u x₀ hb_pos hb (condC4q_iff.mp hC4).1 hα
      hC0 hΛ,
    isRateOfAsymptoticRegularitySeq_resolvent_hppaSeq hA u x₀ hb_pos hb hα hβ hC0 hC4 hl hΛ,
    fun i _ hMi ↦ isRateOfAsymptoticRegularityWrt_resolvent_at_hppaSeq hA u x₀ hb_pos hb
      (condC4q_iff.mp hC4).1 (hβ i) hα hC0 hl hMi hΛ⟩

end AsymptoticRegularityTheorems

/-! ### Metastability Transfer and Quantitative Main Theorems -/

section MetastabilityResults

/-- Index-shift function
$\widehat{g}_k(n) = \max\{\varphi(3 k + 2), n\} - n + g(\max\{\varphi(3 k + 2), n\})$. -/
def metaShift (φ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (φ (3 * k + 2)) n - n + g (max (φ (3 * k + 2)) n)
/-- Definitional equality for `metaShift`. -/
theorem metaShift_def (φ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    metaShift φ k g = fun n ↦ max (φ (3 * k + 2)) n - n + g (max (φ (3 * k + 2)) n) := rfl
/-- Pointwise evaluation formula for `metaShift`. -/
@[simp, grind =] theorem metaShift_apply (φ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) (n : ℕ) :
    metaShift φ k g n = max (φ (3 * k + 2)) n - n + g (max (φ (3 * k + 2)) n) := rfl

/-- Transferred metastability rate $\Gamma(k, g) = \max\{\varphi(3 k + 2), \Omega(3 k + 2,
\widehat{g}_k)\}$. -/
def gammaMeta (Ω : ℕ → (ℕ → ℕ) → ℕ) (φ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  max (φ (3 * k + 2)) (Ω (3 * k + 2) (metaShift φ k g))
/-- Definitional equality for `gammaMeta`. -/
theorem gammaMeta_def (Ω : ℕ → (ℕ → ℕ) → ℕ) (φ : ℕ → ℕ) :
    gammaMeta Ω φ = fun k g ↦ max (φ (3 * k + 2)) (Ω (3 * k + 2) (metaShift φ k g)) := rfl
/-- Pointwise evaluation formula for `gammaMeta`. -/
@[simp, grind =] theorem gammaMeta_apply (Ω : ℕ → (ℕ → ℕ) → ℕ) (φ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    gammaMeta Ω φ k g = max (φ (3 * k + 2)) (Ω (3 * k + 2) (metaShift φ k g)) := rfl

/-- Metastability transfer from $(u_n)$ (rate $\Omega$) and $d(u_n, v_n) \to 0$ (rate
$\varphi$) to $(v_n)$ with rate `gammaMeta Ω φ`. -/
theorem isRateOfMetastability_of_isRateOfMetastability_of_rate {X : Type*} [PseudoMetricSpace X]
    {u v : ℕ → X} {Ω : ℕ → (ℕ → ℕ) → ℕ} {φ : ℕ → ℕ} (hΩ : IsRateOfMetastability u Ω)
    (hφ : IsRateOfConvergence (fun n ↦ dist (u n) (v n)) 0 φ) :
    IsRateOfMetastability v (gammaMeta Ω φ) :=
  isRateOfMetastability_of_dist_tendsto hΩ hφ

private lemma isRateOfMetastability_hppaSeq_of_zSeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H} {u x₀ : H}
    {α β : ℕ → ℝ} {e : ℕ → H} {β₀ : ℝ} {Ω : ℕ → (ℕ → ℕ) → ℕ} {θ : ℕ → ℕ}
    (hΩ : IsRateOfMetastability (zSeq A u β₀ α) Ω)
    (hθ : IsRateOfConvergence (fun n ↦ ‖hppaSeq A u x₀ α β e n - zSeq A u β₀ α n‖) 0 θ) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e) (gammaMeta Ω θ) := by
  refine isRateOfMetastability_of_isRateOfMetastability_of_rate hΩ ?_
  rw [isRateOfConvergence_iff] at hθ ⊢
  intro k n hn
  simpa only [dist_comm (zSeq A u β₀ α n), dist_eq_norm] using hθ k n hn

/-- Metastability rate $\Omega(k, g) = \tilde{g}^{(9 b^2 (k + 1)^2)}(0)$ for $(z_n)$. -/
def omegaMain (b k : ℕ) (g : ℕ → ℕ) : ℕ := (funPlus g)^[9 * b ^ 2 * (k + 1) ^ 2] 0
/-- Definitional equality for `omegaMain`. -/
theorem omegaMain_def (b : ℕ) :
    omegaMain b = fun k g ↦ (funPlus g)^[9 * b ^ 2 * (k + 1) ^ 2] 0 := rfl
/-- Pointwise evaluation formula for `omegaMain`. -/
@[simp, grind =] theorem omegaMain_apply (b k : ℕ) (g : ℕ → ℕ) :
    omegaMain b k g = (funPlus g)^[9 * b ^ 2 * (k + 1) ^ 2] 0 := rfl

/-- `omegaMain b` coincides with `omegaD (3 * b)`. -/
theorem omegaMain_eq_omegaD (b : ℕ) : omegaMain b = omegaD (3 * b) := by
  ext k g; rw [omegaMain_apply, omegaD_apply]; ring_nf

private lemma isRateOfMetastability_zSeq_omegaMain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α : ℕ → ℝ} {β₀ : ℝ} {b : ℕ}
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hβ₀ : 0 < β₀) (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hanti : Antitone α) :
    IsRateOfMetastability (zSeq A u β₀ α) (omegaMain b) := by
  obtain ⟨p, hp, hbp⟩ := hb
  have hd : 3 * ‖u - p‖ ≤ ((3 * b : ℕ) : ℝ) := by
    push_cast; linarith [(le_max_right _ _).trans hbp]
  rw [omegaMain_eq_omegaD]
  exact isRateOfMetastability_zSeq_antitone hA u hβ₀ hp hd hα hanti

/-- Metastability rate $\Phi(k, g)$ for `hppaSeq` under `(C1_q)` and `(C5_q)`. -/
noncomputable def phiV1 (b l D : ℕ) (σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaMain b) (thetaV1 b l D σ₁ σ₃ σ₄ σ₅) k g
/-- Definitional equality for `phiV1`. -/
theorem phiV1_def (b l D : ℕ) (σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) :
    phiV1 b l D σ₁ σ₃ σ₄ σ₅ = gammaMeta (omegaMain b) (thetaV1 b l D σ₁ σ₃ σ₄ σ₅) := rfl
/-- Pointwise evaluation formula for `phiV1`. -/
@[simp, grind =] theorem phiV1_apply (b l D : ℕ) (σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    phiV1 b l D σ₁ σ₃ σ₄ σ₅ k g = gammaMeta (omegaMain b) (thetaV1 b l D σ₁ σ₃ σ₄ σ₅) k g := rfl

/-- Metastability rate $\widetilde{\Phi}(k, g)$ for `hppaSeq` under `(C2_q)` and `(C5_q)`. -/
def phiTildeV1 (b l D : ℕ) (σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaMain b) (thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) k g
/-- Definitional equality for `phiTildeV1`. -/
theorem phiTildeV1_def (b l D : ℕ) (σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) :
    phiTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀ =
      gammaMeta (omegaMain b) (thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) := rfl
/-- Pointwise evaluation formula for `phiTildeV1`. -/
@[simp, grind =] theorem phiTildeV1_apply (b l D : ℕ) (σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) (k : ℕ)
    (g : ℕ → ℕ) :
    phiTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀ k g =
      gammaMeta (omegaMain b) (thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) k g := rfl

/-- Quantitative metastability rate `phiV1` for `hppaSeq` under `(C1_q)`, `(C3_q)`, `(C4_q)`,
`(C5_q)`, and nonincreasing $(\alpha_n)$. -/
theorem isRateOfMetastability_hppaSeq_sum_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l D : ℕ} {σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ D)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC5 : CondC5q e σ₅)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e) (phiV1 b l D σ₁ σ₃ σ₄ σ₅) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaMain hA u x₀ hb (condC4q_iff.mp hC4).1 hα hanti)
    (isRateOfConvergence_hppaSeq_sub_zSeq_sum_div hA u x₀ hb_pos hD_pos hb hα hβ hC1 hC3 hC4 hC5
      hl hD)

/-- Quantitative metastability rate `phiTildeV1` for `hppaSeq` under `(C2_q)`, `(C3_q)`,
`(C4_q)`, `(C5_q)`, and nonincreasing $(\alpha_n)$. -/
theorem isRateOfMetastability_hppaSeq_sum_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l D : ℕ} {σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ D)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC5 : CondC5q e σ₅)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ))
    (hδ₀_pos : ∀ k, 1 ≤ δ₀ k)
    (hδ₀ : ∀ k, 1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaV1 b l σ₃ σ₄ σ₅ k), (1 - α j)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e) (phiTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaMain hA u x₀ hb (condC4q_iff.mp hC4).1 hα hanti)
    (isRateOfConvergence_hppaSeq_sub_zSeq_sum_prod hA u x₀ hb_pos hD_pos hb hα hβ hC2 hC3 hC4 hC5
      hl hD hδ₀_pos hδ₀)

/-- Metastability rate $\Phi^*(k, g)$ for `hppaSeq` under `(C1_q)` and `(C6_q)`. -/
noncomputable def phiStar (b l DStar : ℕ) (σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaMain b) (thetaStar b l DStar σ₁ σ₃ σ₄ σ₆) k g
/-- Definitional equality for `phiStar`. -/
theorem phiStar_def (b l DStar : ℕ) (σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) :
    phiStar b l DStar σ₁ σ₃ σ₄ σ₆ =
      gammaMeta (omegaMain b) (thetaStar b l DStar σ₁ σ₃ σ₄ σ₆) := rfl
/-- Pointwise evaluation formula for `phiStar`. -/
@[simp, grind =] theorem phiStar_apply (b l DStar : ℕ) (σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ)
    (g : ℕ → ℕ) :
    phiStar b l DStar σ₁ σ₃ σ₄ σ₆ k g =
      gammaMeta (omegaMain b) (thetaStar b l DStar σ₁ σ₃ σ₄ σ₆) k g := rfl

/-- Metastability rate $\widetilde{\Phi^*}(k, g)$ for `hppaSeq` under `(C2_q)` and `(C6_q)`. -/
def phiStarTilde (b l DStar : ℕ) (σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaMain b) (thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀) k g
/-- Definitional equality for `phiStarTilde`. -/
theorem phiStarTilde_def (b l DStar : ℕ) (σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ) :
    phiStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀ =
      gammaMeta (omegaMain b) (thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀) := rfl
/-- Pointwise evaluation formula for `phiStarTilde`. -/
@[simp, grind =] theorem phiStarTilde_apply (b l DStar : ℕ) (σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ)
    (k : ℕ) (g : ℕ → ℕ) :
    phiStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀ k g =
      gammaMeta (omegaMain b) (thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀) k g := rfl

/-- Quantitative metastability rate `phiStar` for `hppaSeq` under `(C1_q)`, `(C3_q)`, `(C4_q)`,
`(C6_q)`, and nonincreasing $(\alpha_n)$. -/
theorem isRateOfMetastability_hppaSeq_frac_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l DStar : ℕ} {σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ DStar)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC6 : CondC6q e α σ₆)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e) (phiStar b l DStar σ₁ σ₃ σ₄ σ₆) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaMain hA u x₀ hb (condC4q_iff.mp hC4).1 hα hanti)
    (isRateOfConvergence_hppaSeq_sub_zSeq_frac_div hA u x₀ hb_pos hD_pos hb hα hβ hC1 hC3 hC4 hC6
      hl hD)

/-- Quantitative metastability rate `phiStarTilde` for `hppaSeq` under `(C2_q)`, `(C3_q)`,
`(C4_q)`, `(C6_q)`, and nonincreasing $(\alpha_n)$. -/
theorem isRateOfMetastability_hppaSeq_frac_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l DStar : ℕ} {σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ} (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ DStar)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC6 : CondC6q e α σ₆)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ))
    (hδ₀_pos : ∀ k, 1 ≤ δStar₀ k)
    (hδ₀ : ∀ k, 1 / (δStar₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaStar b l σ₃ σ₄ σ₆ k), (1 - α j)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e) (phiStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaMain hA u x₀ hb (condC4q_iff.mp hC4).1 hα hanti)
    (isRateOfConvergence_hppaSeq_sub_zSeq_frac_prod hA u x₀ hb_pos hD_pos hb hα hβ hC2 hC3 hC4
      hC6 hl hD hδ₀_pos hδ₀)

/-- Counterexample showing that replacing `(C6_q)` by the printed `(C5_q)` assumption in the
second quantitative metastability theorem fails on a genuine maximally monotone operator on
$\mathbb{R}$: all standing hypotheses, `(C1_q)`, `(C3_q)`, `(C4_q)`, `(C5_q)`, `(C5)`, `(C6)`,
and $\max_{i \le \sigma_6(0)} \{\|e_i\| / \alpha_i, 1\} \le 1$ hold, yet `phiStar` fails. -/
theorem counterexample_main_theorem_quant_2_literal_C5q :
    let A : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let α : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((n : ℝ) + 2)
    let β : ℕ → ℝ := fun _ ↦ 1
    let σ₁ : ℕ → ℕ := fun k ↦ 4 ^ (k + 1) - 2
    let σ₃ : ℕ → ℕ := fun k ↦ (k + 1) ^ 2
    let σ₄ : ℕ → ℕ := fun _ ↦ 0
    let σ₆ : ℕ → ℕ := fun _ ↦ 0
    let K : ℕ := phiStar 1 0 1 σ₁ σ₃ σ₄ σ₆ 0 (fun _ ↦ 2)
    let e : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n ≤ K + 1 then (-1 : ℝ) ^ (n + 1) * 10 else 0
    MonotoneOperator.IsMaximalMonotone A ∧
      ((0 : ℝ) ∈ MonotoneOperator.zeroSet A ∧ max ‖(0 : ℝ) - 0‖ ‖(0 : ℝ) - 0‖ ≤ (1 : ℝ)) ∧
      (∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) ∧ (∀ n, 0 < β n) ∧ Antitone α ∧
      CondC1q α σ₁ ∧ CondC3q α σ₃ ∧ CondC4q β 1 σ₄ ∧
      (∃ σ₅ : ℕ → ℕ, CondC5q e σ₅) ∧ CondC5 e ∧ CondC6 e α ∧
      (1 : ℝ) / ((0 : ℝ) + 1) ≤ 1 ∧ (∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (1 : ℝ)) ∧
      ¬ IsRateOfMetastability (hppaSeq A 0 0 α β e) (phiStar 1 0 1 σ₁ σ₃ σ₄ σ₆) := by
  intro A α β σ₁ σ₃ σ₄ σ₆ K e
  have hA := MonotoneOperator.isMaximalMonotone_ofFun_id (H := ℝ)
  have hα_mem : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1 := fun n ↦ by
    have hpos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
    exact ⟨div_pos zero_lt_one hpos, div_le_one_of_le₀
      (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])) hpos.le⟩
  have hanti : Antitone α := fun m n hmn ↦
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hmn 2))
  have hC1 : CondC1q α σ₁ := by
    rw [condC1q_iff]; intro k
    have hharm := (isRateOfDivergence_iff.mp isRateOfDivergence_harmonic_pow_four) (k + 1)
    have h4 : 2 ≤ 4 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.succ_pos k); omega
    rw [show 4 ^ (k + 1) - 1 + 1 = (4 ^ (k + 1) - 2 + 1) + 1 by omega,
      Finset.sum_range_succ'] at hharm
    have hk_le : (k : ℝ) ≤ ∑ i ∈ Finset.range (σ₁ k + 1), (1 / ((i : ℝ) + 2)) := by
      have hs : ∀ i : ℕ, (1 : ℝ) / (((i + 1 : ℕ) : ℝ) + 1) = 1 / ((i : ℝ) + 2) := fun i ↦ by
        push_cast; ring
      simp_rw [hs] at hharm; push_cast at hharm; dsimp only [σ₁]
      linarith [show (1 : ℝ) / ((0 : ℝ) + 1) = 1 by norm_num]
    refine hk_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) i]⟩)
  have hC3 : CondC3q α σ₃ := by
    rw [condC3q_iff]; intro k n hn
    set u : ℝ := (n : ℝ) + 2
    have hu_pos : (0 : ℝ) < u := by positivity
    have hsu_pos : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsu1_pos : (0 : ℝ) < Real.sqrt (u + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsu_le : Real.sqrt u ≤ Real.sqrt (u + 1) := Real.sqrt_le_sqrt (by linarith)
    have h1 := Real.mul_self_sqrt (by linarith : 0 ≤ u + 1)
    have h2 := Real.mul_self_sqrt hu_pos.le
    have hsub : |α (n + 1) - α n| = 1 / Real.sqrt u - 1 / Real.sqrt (u + 1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hanti (Nat.le_succ n))), neg_sub]
      dsimp only [α, u]; push_cast; ring_nf
    have hrat_eq : |α (n + 1) - α n| / (α n) ^ 2 =
        Real.sqrt u / (Real.sqrt (u + 1) * (Real.sqrt (u + 1) + Real.sqrt u)) := by
      rw [hsub, show (α n) ^ 2 = 1 / u by dsimp only [α, u]; rw [div_pow, one_pow,
        Real.sq_sqrt hu_pos.le]]
      field_simp; nlinarith
    have hle_inv : Real.sqrt u / (Real.sqrt (u + 1) * (Real.sqrt (u + 1) + Real.sqrt u)) ≤
        1 / Real.sqrt u := by
      rw [div_le_div_iff₀ (mul_pos hsu1_pos (by linarith)) hsu_pos]; nlinarith
    have hkn : ((k : ℝ) + 1) ^ 2 ≤ u := by
      have : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [u]; push_cast at this; linarith
    have hk_le_su : (k : ℝ) + 1 ≤ Real.sqrt u := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]; exact Real.sqrt_le_sqrt hkn
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) hk_le_su]
  have he_zero : ∀ n, K + 2 ≤ n → e n = 0 := fun n hn ↦ by
    dsimp only [e]; split_ifs <;> first | rfl | omega
  have hC5q : CondC5q e (fun _ ↦ K + 1) := by
    rw [condC5q_iff]; intro k n p hn
    have hsplit : ∑ i ∈ Finset.range (n + p + 1), ‖e i‖ - ∑ i ∈ Finset.range (n + 1), ‖e i‖ =
        ∑ i ∈ Finset.Ico (n + 1) (n + p + 1), ‖e i‖ := by
      linarith [Finset.sum_range_add_sum_Ico (fun i ↦ ‖e i‖) (by omega : n + 1 ≤ n + p + 1)]
    have hsum0 : ∑ i ∈ Finset.Ico (n + 1) (n + p + 1), ‖e i‖ = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; rw [he_zero i (by omega), norm_zero]
    rw [hsplit, hsum0, abs_zero]; positivity
  refine ⟨hA, ⟨by simp [A], by simp⟩, hα_mem, fun _ ↦ zero_lt_one, hanti, hC1, hC3,
    condC4q_iff.mpr ⟨zero_lt_one, fun _ _ _ ↦ by simp only [β, sub_self, abs_zero]; positivity⟩,
    ⟨fun _ ↦ K + 1, hC5q⟩, condC5_iff.mpr (summable_of_ne_finset_zero (s := Finset.range (K + 2))
      fun n hn ↦ by rw [he_zero n (not_lt.mp (mt Finset.mem_range.mpr hn)), norm_zero]),
    condC6_iff.mpr (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K + 2, fun n hn ↦ by
      simp [he_zero n hn]⟩)), by norm_num,
    fun i hi ↦ by rw [Nat.eq_zero_of_le_zero hi]; simp [e], ?_⟩
  intro hmeta
  obtain ⟨N, hNle, hN⟩ := (isRateOfMetastability_iff.mp hmeta) 0 (fun _ ↦ 2)
  set x : ℕ → ℝ := hppaSeq A 0 0 α β e
  have hx_step : ∀ n, x (n + 1) = ((1 - α n) / 2) * x n + e n := fun n ↦ by
    change hppaSeq A 0 0 α β e (n + 1) = _
    rw [hppaSeq_succ, show β n = 1 from rfl,
      MonotoneOperator.resolvent_ofFun_id (by norm_num : (1 : ℝ) + 1 ≠ 0)]
    simp only [smul_eq_mul, mul_zero, zero_add]; ring
  have hx1 : x 1 = 0 := by rw [hx_step 0, show x 0 = 0 by simp [x]]; simp [e]
  have hx2 : x 2 = 10 := by rw [hx_step 1, hx1, mul_zero, zero_add]; simp [e]
  have hbound : ∀ m, 2 ≤ m → m ≤ K + 2 → 5 ≤ (-1 : ℝ) ^ m * x m ∧ (-1 : ℝ) ^ m * x m ≤ 10 := by
    intro m; induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm2 hmK
      rcases eq_or_lt_of_le hm2 with hm_eq | hm_gt
      · rw [show m + 1 = 2 from hm_eq.symm, hx2]; norm_num
      · obtain ⟨ih_lo, ih_hi⟩ := ih (by omega) (by omega)
        have hem : e m = (-1 : ℝ) ^ (m + 1) * 10 := by
          dsimp only [e]; split_ifs <;> first | rfl | omega
        rw [hx_step m, hem]
        have hps : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
          rw [← mul_pow]; norm_num
        have hrew : (-1 : ℝ) ^ (m + 1) * (((1 - α m) / 2) * x m + (-1 : ℝ) ^ (m + 1) * 10) =
            10 - ((1 - α m) / 2) * ((-1 : ℝ) ^ m * x m) := by
          have hp : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by rw [pow_succ]; ring
          calc _ = ((1 - α m) / 2) * ((-1 : ℝ) ^ (m + 1) * x m) +
                  ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * 10 := by ring
            _ = _ := by rw [hps, hp]; ring
        rw [hrew]
        have hc0 : 0 ≤ (1 - α m) / 2 := by linarith [(hα_mem m).2]
        have hc1 : (1 - α m) / 2 ≤ 1 / 2 := by linarith [(hα_mem m).1]
        exact ⟨by nlinarith, by nlinarith⟩
  rcases eq_or_ne N 0 with rfl | hN_pos
  · have h12 := hN 1 ⟨by omega, by omega⟩ 2 ⟨by omega, by omega⟩
    rw [Real.dist_eq, hx1, hx2] at h12; norm_num at h12
  · have hdist := hN (N + 1) ⟨by omega, by omega⟩ (N + 2) ⟨by omega, by omega⟩
    obtain ⟨h1_lo, _⟩ := hbound (N + 1) (by omega) (by omega)
    obtain ⟨h2_lo, _⟩ := hbound (N + 2) (by omega) (by omega)
    have hsum_ge : 10 ≤ (-1 : ℝ) ^ (N + 1) * (x (N + 1) - x (N + 2)) := by
      have : (-1 : ℝ) ^ (N + 2) = -(-1 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
      linarith [show (-1 : ℝ) ^ (N + 1) * (x (N + 1) - x (N + 2)) =
        (-1 : ℝ) ^ (N + 1) * x (N + 1) + (-1 : ℝ) ^ (N + 2) * x (N + 2) by rw [this]; ring]
    have habs : 10 ≤ |x (N + 1) - x (N + 2)| := by
      have hm : |(-1 : ℝ) ^ (N + 1) * (x (N + 1) - x (N + 2))| = |x (N + 1) - x (N + 2)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hm ▸ hsum_ge.trans (le_abs_self _)
    rw [Real.dist_eq] at hdist; norm_num at hdist; linarith

private lemma isRateOfMetastability_zSeq_omegaTilde {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α : ℕ → ℝ} {β₀ : ℝ} {b : ℕ}
    {σ₀Star : ℕ → (ℕ → ℕ) → ℕ} {h : ℕ → ℕ}
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hβ₀ : 0 < β₀) (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1)
    (hC0Star : CondC0qStar α σ₀Star) (hh : ∀ n, 1 / ((h n : ℝ) + 1) ≤ α n) :
    IsRateOfMetastability (zSeq A u β₀ α) (omegaTilde σ₀Star h (3 * b)) := by
  obtain ⟨p, hp, hbp⟩ := hb
  have hd : 3 * ‖u - p‖ ≤ ((3 * b : ℕ) : ℝ) := by push_cast; linarith [(le_max_right _ _).trans hbp]
  exact isRateOfMetastability_zSeq_quasiRate hA u hβ₀ hp hd hα
    (by simpa only [condC0qStar_def] using hC0Star) hh

/-- Quasi-rate metastability rate `phiQuasiV1` under `(C0^*_q)`, `(C1_q)`, and `(C5_q)`. -/
noncomputable def phiQuasiV1 (b l D : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaV1 b l D σ₁ σ₃ σ₄ σ₅) k g
/-- Definitional equality for `phiQuasiV1`. -/
theorem phiQuasiV1_def (b l D : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ) (h σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) :
    phiQuasiV1 b l D σ₀Star h σ₁ σ₃ σ₄ σ₅ =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaV1 b l D σ₁ σ₃ σ₄ σ₅) := rfl
/-- Pointwise evaluation formula for `phiQuasiV1`. -/
@[simp, grind =] theorem phiQuasiV1_apply (b l D : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    phiQuasiV1 b l D σ₀Star h σ₁ σ₃ σ₄ σ₅ k g =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaV1 b l D σ₁ σ₃ σ₄ σ₅) k g := rfl

/-- Quasi-rate metastability rate `phiQuasiTildeV1` under `(C0^*_q)`, `(C2_q)`, and `(C5_q)`. -/
def phiQuasiTildeV1 (b l D : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) k g
/-- Definitional equality for `phiQuasiTildeV1`. -/
theorem phiQuasiTildeV1_def (b l D : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) :
    phiQuasiTildeV1 b l D σ₀Star h σ₂ σ₃ σ₄ σ₅ δ₀ =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) := rfl
/-- Pointwise evaluation formula for `phiQuasiTildeV1`. -/
@[simp, grind =] theorem phiQuasiTildeV1_apply (b l D : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    phiQuasiTildeV1 b l D σ₀Star h σ₂ σ₃ σ₄ σ₅ δ₀ k g =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaTildeV1 b l D σ₂ σ₃ σ₄ σ₅ δ₀) k g := rfl

/-- Quasi-rate metastability rate `phiQuasiStar` under `(C0^*_q)`, `(C1_q)`, and `(C6_q)`. -/
noncomputable def phiQuasiStar (b l DStar : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaStar b l DStar σ₁ σ₃ σ₄ σ₆) k g
/-- Definitional equality for `phiQuasiStar`. -/
theorem phiQuasiStar_def (b l DStar : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ) (h σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) :
    phiQuasiStar b l DStar σ₀Star h σ₁ σ₃ σ₄ σ₆ =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaStar b l DStar σ₁ σ₃ σ₄ σ₆) := rfl
/-- Pointwise evaluation formula for `phiQuasiStar`. -/
@[simp, grind =] theorem phiQuasiStar_apply (b l DStar : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    phiQuasiStar b l DStar σ₀Star h σ₁ σ₃ σ₄ σ₆ k g =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaStar b l DStar σ₁ σ₃ σ₄ σ₆) k g := rfl

/-- Quasi-rate metastability rate `phiQuasiStarTilde` under `(C0^*_q)`, `(C2_q)`, and `(C6_q)`. -/
def phiQuasiStarTilde (b l DStar : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀) k g
/-- Definitional equality for `phiQuasiStarTilde`. -/
theorem phiQuasiStarTilde_def (b l DStar : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ) :
    phiQuasiStarTilde b l DStar σ₀Star h σ₂ σ₃ σ₄ σ₆ δStar₀ =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀) := rfl
/-- Pointwise evaluation formula for `phiQuasiStarTilde`. -/
@[simp, grind =] theorem phiQuasiStarTilde_apply (b l DStar : ℕ) (σ₀Star : ℕ → (ℕ → ℕ) → ℕ)
    (h σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    phiQuasiStarTilde b l DStar σ₀Star h σ₂ σ₃ σ₄ σ₆ δStar₀ k g =
      gammaMeta (omegaTilde σ₀Star h (3 * b)) (thetaStarTilde b l DStar σ₂ σ₃ σ₄ σ₆ δStar₀)
        k g := rfl

/-- Metastability rate `phiQuasiV1` under `(C0^*_q)`, `(C1_q)`, `(C3_q)`, `(C4_q)`, `(C5_q)`. -/
theorem isRateOfMetastability_hppaSeq_sum_div_of_quasiRate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l D : ℕ} {σ₀Star : ℕ → (ℕ → ℕ) → ℕ} {h σ₁ σ₃ σ₄ σ₅ : ℕ → ℕ}
    (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ D)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC0Star : CondC0qStar α σ₀Star) (hh : ∀ n, 1 / ((h n : ℝ) + 1) ≤ α n)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC5 : CondC5q e σ₅)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e) (phiQuasiV1 b l D σ₀Star h σ₁ σ₃ σ₄ σ₅) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaTilde hA u x₀ hb (condC4q_iff.mp hC4).1 hα hC0Star hh)
    (isRateOfConvergence_hppaSeq_sub_zSeq_sum_div hA u x₀ hb_pos hD_pos hb hα hβ hC1 hC3 hC4 hC5
      hl hD)

/-- Metastability rate `phiQuasiTildeV1` under `(C0^*_q)`, `(C2_q)`, `(C3_q)`, `(C4_q)`,
`(C5_q)`. -/
theorem isRateOfMetastability_hppaSeq_sum_prod_of_quasiRate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l D : ℕ} {σ₀Star : ℕ → (ℕ → ℕ) → ℕ} {h σ₂ σ₃ σ₄ σ₅ δ₀ : ℕ → ℕ}
    (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ D)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC0Star : CondC0qStar α σ₀Star) (hh : ∀ n, 1 / ((h n : ℝ) + 1) ≤ α n)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC5 : CondC5q e σ₅)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀)
    (hD : (∑ i ∈ Finset.range (σ₅ 0 + 1), ‖e i‖) + 1 ≤ (D : ℝ))
    (hδ₀_pos : ∀ k, 1 ≤ δ₀ k)
    (hδ₀ : ∀ k, 1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaV1 b l σ₃ σ₄ σ₅ k), (1 - α j)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e)
      (phiQuasiTildeV1 b l D σ₀Star h σ₂ σ₃ σ₄ σ₅ δ₀) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaTilde hA u x₀ hb (condC4q_iff.mp hC4).1 hα hC0Star hh)
    (isRateOfConvergence_hppaSeq_sub_zSeq_sum_prod hA u x₀ hb_pos hD_pos hb hα hβ hC2 hC3 hC4 hC5
      hl hD hδ₀_pos hδ₀)

/-- Metastability rate `phiQuasiStar` under `(C0^*_q)`, `(C1_q)`, `(C3_q)`, `(C4_q)`, `(C6_q)`. -/
theorem isRateOfMetastability_hppaSeq_frac_div_of_quasiRate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l DStar : ℕ} {σ₀Star : ℕ → (ℕ → ℕ) → ℕ} {h σ₁ σ₃ σ₄ σ₆ : ℕ → ℕ}
    (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ DStar)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC0Star : CondC0qStar α σ₀Star) (hh : ∀ n, 1 / ((h n : ℝ) + 1) ≤ α n)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC6 : CondC6q e α σ₆)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e) (phiQuasiStar b l DStar σ₀Star h σ₁ σ₃ σ₄ σ₆) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaTilde hA u x₀ hb (condC4q_iff.mp hC4).1 hα hC0Star hh)
    (isRateOfConvergence_hppaSeq_sub_zSeq_frac_div hA u x₀ hb_pos hD_pos hb hα hβ hC1 hC3 hC4 hC6
      hl hD)

/-- Metastability rate `phiQuasiStarTilde` under `(C0^*_q)`, `(C2_q)`, `(C3_q)`, `(C4_q)`,
`(C6_q)`. -/
theorem isRateOfMetastability_hppaSeq_frac_prod_of_quasiRate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {e : ℕ → H}
    {β₀ : ℝ} {b l DStar : ℕ} {σ₀Star : ℕ → (ℕ → ℕ) → ℕ} {h σ₂ σ₃ σ₄ σ₆ δStar₀ : ℕ → ℕ}
    (hb_pos : 1 ≤ b) (hD_pos : 1 ≤ DStar)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n)
    (hC0Star : CondC0qStar α σ₀Star) (hh : ∀ n, 1 / ((h n : ℝ) + 1) ≤ α n)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄) (hC6 : CondC6q e α σ₆)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hD : ∀ i ≤ σ₆ 0, ‖e i‖ / α i ≤ (DStar : ℝ))
    (hδ₀_pos : ∀ k, 1 ≤ δStar₀ k)
    (hδ₀ : ∀ k, 1 / (δStar₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaStar b l σ₃ σ₄ σ₆ k), (1 - α j)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β e)
      (phiQuasiStarTilde b l DStar σ₀Star h σ₂ σ₃ σ₄ σ₆ δStar₀) :=
  isRateOfMetastability_hppaSeq_of_zSeq
    (isRateOfMetastability_zSeq_omegaTilde hA u x₀ hb (condC4q_iff.mp hC4).1 hα hC0Star hh)
    (isRateOfConvergence_hppaSeq_sub_zSeq_frac_prod hA u x₀ hb_pos hD_pos hb hα hβ hC2 hC3 hC4
      hC6 hl hD hδ₀_pos hδ₀)

/-- Zero-error threshold $\delta(k) = \max\{\psi(3k + 2), 1\}$. -/
def deltaCor1 (b l : ℕ) (σ₃ σ₄ : ℕ → ℕ) (k : ℕ) : ℕ := max (psiV1 b l σ₃ σ₄ (3 * k + 2)) 1
/-- Definitional equality for `deltaCor1`. -/
theorem deltaCor1_def (b l : ℕ) (σ₃ σ₄ : ℕ → ℕ) :
    deltaCor1 b l σ₃ σ₄ = fun k ↦ max (psiV1 b l σ₃ σ₄ (3 * k + 2)) 1 := rfl
/-- Pointwise evaluation formula for `deltaCor1`. -/
@[simp, grind =] theorem deltaCor1_apply (b l : ℕ) (σ₃ σ₄ : ℕ → ℕ) (k : ℕ) :
    deltaCor1 b l σ₃ σ₄ k = max (psiV1 b l σ₃ σ₄ (3 * k + 2)) 1 := rfl
/-- `deltaCor1` equals `deltaV1` with `σ₅ = fun _ ↦ 0`. -/
theorem deltaCor1_eq_deltaV1 (b l : ℕ) (σ₃ σ₄ : ℕ → ℕ) :
    deltaCor1 b l σ₃ σ₄ = deltaV1 b l σ₃ σ₄ (fun _ ↦ 0) := rfl

/-- Zero-error rate $\Theta(k)$ under `(C1_q)`, `(C3_q)`, and `(C4_q)`. -/
noncomputable def thetaCor1 (b l : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) : ℕ :=
  thetaV1 b l 1 σ₁ σ₃ σ₄ (fun _ ↦ 0) k
/-- Definitional equality for `thetaCor1`. -/
theorem thetaCor1_def (b l : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) :
    thetaCor1 b l σ₁ σ₃ σ₄ = thetaV1 b l 1 σ₁ σ₃ σ₄ (fun _ ↦ 0) := rfl
/-- Pointwise evaluation formula for `thetaCor1`. -/
@[simp, grind =] theorem thetaCor1_apply (b l : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) :
    thetaCor1 b l σ₁ σ₃ σ₄ k = thetaV1 b l 1 σ₁ σ₃ σ₄ (fun _ ↦ 0) k := rfl

/-- Zero-error rate $\widetilde{\Theta}(k)$ under `(C2_q)`, `(C3_q)`, and `(C4_q)`. -/
def thetaTildeCor1 (b l : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  thetaTildeV1 b l 1 σ₂ σ₃ σ₄ (fun _ ↦ 0) δ₀ k
/-- Definitional equality for `thetaTildeCor1`. -/
theorem thetaTildeCor1_def (b l : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) :
    thetaTildeCor1 b l σ₂ σ₃ σ₄ δ₀ = thetaTildeV1 b l 1 σ₂ σ₃ σ₄ (fun _ ↦ 0) δ₀ := rfl
/-- Pointwise evaluation formula for `thetaTildeCor1`. -/
@[simp, grind =] theorem thetaTildeCor1_apply (b l : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) (k : ℕ) :
    thetaTildeCor1 b l σ₂ σ₃ σ₄ δ₀ k = thetaTildeV1 b l 1 σ₂ σ₃ σ₄ (fun _ ↦ 0) δ₀ k := rfl

/-- Zero-error metastability rate $\Phi(k, g)$ under `(C1_q)`, `(C3_q)`, and `(C4_q)`. -/
noncomputable def phiCor1 (b l : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  phiV1 b l 1 σ₁ σ₃ σ₄ (fun _ ↦ 0) k g
/-- Definitional equality for `phiCor1`. -/
theorem phiCor1_def (b l : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) :
    phiCor1 b l σ₁ σ₃ σ₄ = phiV1 b l 1 σ₁ σ₃ σ₄ (fun _ ↦ 0) := rfl
/-- Pointwise evaluation formula for `phiCor1`. -/
@[simp, grind =] theorem phiCor1_apply (b l : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    phiCor1 b l σ₁ σ₃ σ₄ k g = phiV1 b l 1 σ₁ σ₃ σ₄ (fun _ ↦ 0) k g := rfl

/-- Zero-error metastability rate $\widetilde{\Phi}(k, g)$ under `(C2_q)`, `(C3_q)`, `(C4_q)`. -/
def phiTildeCor1 (b l : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  phiTildeV1 b l 1 σ₂ σ₃ σ₄ (fun _ ↦ 0) δ₀ k g
/-- Definitional equality for `phiTildeCor1`. -/
theorem phiTildeCor1_def (b l : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) :
    phiTildeCor1 b l σ₂ σ₃ σ₄ δ₀ = phiTildeV1 b l 1 σ₂ σ₃ σ₄ (fun _ ↦ 0) δ₀ := rfl
/-- Pointwise evaluation formula for `phiTildeCor1`. -/
@[simp, grind =] theorem phiTildeCor1_apply (b l : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    phiTildeCor1 b l σ₂ σ₃ σ₄ δ₀ k g = phiTildeV1 b l 1 σ₂ σ₃ σ₄ (fun _ ↦ 0) δ₀ k g := rfl

private lemma condC5q_zero {H : Type*} [NormedAddCommGroup H] :
    CondC5q (fun _ : ℕ ↦ (0 : H)) (fun _ ↦ 0) := by
  rw [condC5q_iff]; intro k n p _
  simp only [norm_zero, Finset.sum_const_zero, sub_self, abs_zero]
  exact div_nonneg zero_le_one (by positivity)

/-- Metastability rate `phiCor1` for the error-free HPPA under `(C1_q)`, `(C3_q)`, `(C4_q)`. -/
theorem isRateOfMetastability_hppaSeq_zeroErr_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {β₀ : ℝ}
    {b l : ℕ} {σ₁ σ₃ σ₄ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) :
    IsRateOfMetastability (hppaSeq A u x₀ α β (fun _ ↦ 0)) (phiCor1 b l σ₁ σ₃ σ₄) := by
  rw [phiCor1_def]
  exact isRateOfMetastability_hppaSeq_sum_div hA u x₀ hb_pos le_rfl hb hα hβ hanti hC1 hC3 hC4
    condC5q_zero hl (by simp)

/-- Metastability rate `phiTildeCor1` for the error-free HPPA under `(C2_q)`, `(C3_q)`,
`(C4_q)`. -/
theorem isRateOfMetastability_hppaSeq_zeroErr_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {β₀ : ℝ}
    {b l : ℕ} {σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hδ₀_pos : ∀ k, 1 ≤ δ₀ k)
    (hδ₀ : ∀ k, 1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaCor1 b l σ₃ σ₄ k), (1 - α j)) :
    IsRateOfMetastability (hppaSeq A u x₀ α β (fun _ ↦ 0)) (phiTildeCor1 b l σ₂ σ₃ σ₄ δ₀) := by
  rw [phiTildeCor1_def]
  exact isRateOfMetastability_hppaSeq_sum_prod hA u x₀ hb_pos le_rfl hb hα hβ hanti hC2 hC3 hC4
    condC5q_zero hl (by simp) hδ₀_pos (fun k ↦ by simpa only [deltaCor1_eq_deltaV1] using hδ₀ k)

/-- Rate of $L$-metastability $\Delta(k) = \Theta(3 k + 2) + 81 b^2 (k + 1)^2 L$ under `(C1_q)`,
`(C3_q)`, `(C4_q)`. -/
noncomputable def deltaL (b l L : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) : ℕ :=
  thetaCor1 b l σ₁ σ₃ σ₄ (3 * k + 2) + 81 * b ^ 2 * (k + 1) ^ 2 * L
/-- Definitional equality for `deltaL`. -/
theorem deltaL_def (b l L : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) :
    deltaL b l L σ₁ σ₃ σ₄ =
      fun k ↦ thetaCor1 b l σ₁ σ₃ σ₄ (3 * k + 2) + 81 * b ^ 2 * (k + 1) ^ 2 * L := rfl
/-- Pointwise evaluation formula for `deltaL`. -/
@[simp, grind =] theorem deltaL_apply (b l L : ℕ) (σ₁ σ₃ σ₄ : ℕ → ℕ) (k : ℕ) :
    deltaL b l L σ₁ σ₃ σ₄ k =
      thetaCor1 b l σ₁ σ₃ σ₄ (3 * k + 2) + 81 * b ^ 2 * (k + 1) ^ 2 * L := rfl

/-- Rate of $L$-metastability $\widetilde{\Delta}(k) = \widetilde{\Theta}(3 k + 2) +
81 b^2 (k + 1)^2 L$ under `(C2_q)`, `(C3_q)`, `(C4_q)`. -/
def deltaLTilde (b l L : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) (k : ℕ) : ℕ :=
  thetaTildeCor1 b l σ₂ σ₃ σ₄ δ₀ (3 * k + 2) + 81 * b ^ 2 * (k + 1) ^ 2 * L
/-- Definitional equality for `deltaLTilde`. -/
theorem deltaLTilde_def (b l L : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) :
    deltaLTilde b l L σ₂ σ₃ σ₄ δ₀ =
      fun k ↦ thetaTildeCor1 b l σ₂ σ₃ σ₄ δ₀ (3 * k + 2) + 81 * b ^ 2 * (k + 1) ^ 2 * L := rfl
/-- Pointwise evaluation formula for `deltaLTilde`. -/
@[simp, grind =] theorem deltaLTilde_apply (b l L : ℕ) (σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ) (k : ℕ) :
    deltaLTilde b l L σ₂ σ₃ σ₄ δ₀ k =
      thetaTildeCor1 b l σ₂ σ₃ σ₄ δ₀ (3 * k + 2) + 81 * b ^ 2 * (k + 1) ^ 2 * L := rfl

private lemma gammaMeta_omegaMain_const_eq (θ : ℕ → ℕ) {b : ℕ} (hb : 1 ≤ b) (L k : ℕ) :
    gammaMeta (omegaMain b) θ k (fun _ ↦ L) = θ (3 * k + 2) + 81 * b ^ 2 * (k + 1) ^ 2 * L := by
  have hstep : ∀ n : ℕ,
      funPlus (metaShift θ k (fun _ ↦ L)) n = max (θ (3 * k + 2)) n + L := fun n ↦ by
    rw [funPlus_apply, metaShift_apply]; omega
  have hiter : ∀ r : ℕ, (funPlus (metaShift θ k (fun _ ↦ L)))^[r + 1] 0 =
      θ (3 * k + 2) + (r + 1) * L := fun r ↦ by
    induction r with
    | zero =>
      rw [zero_add, Function.iterate_one, hstep, max_eq_left (Nat.zero_le _), one_mul]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, hstep,
        max_eq_right (Nat.le_add_right _ _), add_assoc, ← Nat.succ_mul]
  have hpow : 9 * b ^ 2 * (3 * k + 2 + 1) ^ 2 = 81 * b ^ 2 * (k + 1) ^ 2 := by ring
  have hpos : 1 ≤ 81 * b ^ 2 * (k + 1) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (Nat.pow_pos (Nat.succ_pos k))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hpos
  rw [gammaMeta_apply, omegaMain_apply, hpow, hr, hiter, max_eq_right (Nat.le_add_right _ _)]

/-- Explicit $L$-metastability rate `deltaL` for the error-free HPPA under `(C1_q)`, `(C3_q)`,
`(C4_q)`. -/
theorem isRateOfLMetastability_hppaSeq_zeroErr_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {β₀ : ℝ}
    {b l : ℕ} (L : ℕ) {σ₁ σ₃ σ₄ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC1 : CondC1q α σ₁) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) :
    IsRateOfLMetastability (hppaSeq A u x₀ α β (fun _ ↦ 0)) L (deltaL b l L σ₁ σ₃ σ₄) := by
  have hm := isRateOfMetastability_hppaSeq_zeroErr_div hA u x₀ hb_pos hb hα hβ hanti hC1 hC3 hC4 hl
  rw [isRateOfLMetastability_iff]
  intro k
  obtain ⟨N, hNle, hN⟩ := (isRateOfMetastability_iff.mp hm) k (fun _ ↦ L)
  have heq : phiCor1 b l σ₁ σ₃ σ₄ k (fun _ ↦ L) = deltaL b l L σ₁ σ₃ σ₄ k := by
    rw [phiCor1_apply, phiV1_apply, deltaL_apply, thetaCor1_apply]
    exact gammaMeta_omegaMain_const_eq _ hb_pos L k
  exact ⟨N, heq ▸ hNle, hN⟩

/-- Explicit $L$-metastability rate `deltaLTilde` for the error-free HPPA under `(C2_q)`,
`(C3_q)`, `(C4_q)`. -/
theorem isRateOfLMetastability_hppaSeq_zeroErr_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (u x₀ : H) {α β : ℕ → ℝ} {β₀ : ℝ}
    {b l : ℕ} (L : ℕ) {σ₂ σ₃ σ₄ δ₀ : ℕ → ℕ} (hb_pos : 1 ≤ b)
    (hb : ∃ p ∈ MonotoneOperator.zeroSet A, max ‖x₀ - p‖ ‖u - p‖ ≤ (b : ℝ))
    (hα : ∀ n, α n ∈ Set.Ioc (0 : ℝ) 1) (hβ : ∀ n, 0 < β n) (hanti : Antitone α)
    (hC2 : CondC2q α σ₂) (hC3 : CondC3q α σ₃) (hC4 : CondC4q β β₀ σ₄)
    (hl : 1 / ((l : ℝ) + 1) ≤ β₀) (hδ₀_pos : ∀ k, 1 ≤ δ₀ k)
    (hδ₀ : ∀ k, 1 / (δ₀ k : ℝ) ≤ ∏ j ∈ Finset.range (deltaCor1 b l σ₃ σ₄ k), (1 - α j)) :
    IsRateOfLMetastability (hppaSeq A u x₀ α β (fun _ ↦ 0)) L (deltaLTilde b l L σ₂ σ₃ σ₄ δ₀) := by
  have hm := isRateOfMetastability_hppaSeq_zeroErr_prod hA u x₀ hb_pos hb hα hβ hanti hC2 hC3 hC4
    hl hδ₀_pos hδ₀
  rw [isRateOfLMetastability_iff]
  intro k
  obtain ⟨N, hNle, hN⟩ := (isRateOfMetastability_iff.mp hm) k (fun _ ↦ L)
  have heq : phiTildeCor1 b l σ₂ σ₃ σ₄ δ₀ k (fun _ ↦ L) = deltaLTilde b l L σ₂ σ₃ σ₄ δ₀ k := by
    rw [phiTildeCor1_apply, phiTildeV1_apply, deltaLTilde_apply, thetaTildeCor1_apply]
    exact gammaMeta_omegaMain_const_eq _ hb_pos L k
  exact ⟨N, heq ▸ hNle, hN⟩

end MetastabilityResults

end Papers.arxiv_2001_10040
