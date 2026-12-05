module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehssan Khanmohammadi, Omid Khanmohamadi,
   "From Uniform Boundedness to the Boundary Between Convergence and Divergence",
   arXiv:2011.13871v1, https://arxiv.org/abs/2011.13871. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13871.UniformBoundedness
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.PSeries

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Boundary Between Convergence and Divergence, `ℓ²` Counterexamples, and Fourier Decay

This module formalizes the end of Section 4 and all of Section 5 of Ehssan Khanmohammadi and
Omid Khanmohamadi, *From Uniform Boundedness to the Boundary Between Convergence and Divergence*
(`arXiv:2011.13871v1`):

* **Question 1 (`Q:beyond-subsequences`)** — whether every unbounded strictly norm-increasing
  sequence `(sₙ)` in a normed space admits a continuous linear functional `φ` with
  `|φ (s_{n+1})| > |φ (sₙ)|` and `|φ (sₙ)| → ∞` — is refuted in
  `not_forall_unbounded_strictMono_dual_tendsto` using the `ℓ²` witness from Example 1.
* **Question 2 (`Q:Abel-du-Bois-Reymond`)** — the classical Abel–Dini–du Bois-Reymond theorems:
  - `abel_duBoisReymond_convergent`: every convergent series of positive terms admits `yₙ → ∞` with
    `∑ xₙ yₙ` still convergent (no fastest convergent series).
  - `abel_duBoisReymond_divergent`: every divergent series of positive terms admits `yₙ → 0` with
    `∑ xₙ yₙ` still divergent (no slowest divergent series).
  - `no_slowest_divergent_sequence`: for any positive sequence `xₙ → ∞`, there exists `yₙ → ∞`
    with `yₙ / xₙ → 0` (no slowest divergent sequence).
* **Question 3 (`Q:main-question`) & Example 1 (`Ex:counterexample`)**:
  - `p`-series boundary for `xₙ = √n`: `inv_sqrt_one_add_mem_l2` shows
    `((n + 1 : ℝ) ^ (-(1 + ε) / 2)) ∈ ℓ²` for `ε > 0`, and `inv_sqrt_one_sub_not_mem_l2` shows
    `((n + 1 : ℝ) ^ (-(1 - ε) / 2)) ∉ ℓ²` for `0 ≤ ε`.
  - `l2_subsequence_of_dual_ubp`: applying quantitative dual uniform boundedness
    (`exists_dual_seq_tendsto_atTop_of_not_isBounded`) together with the Riesz representation
    theorem (`InnerProductSpace.toDual ℝ`) yields `y ∈ ℓ²` and a subsequence `(x_{n_k})` with
    `|x_{n_{k+1}} y_{n_{k+1}}| > |x_{n_k} y_{n_k}| → ∞`.
  - `sqrt_subsequence_witness`: concrete subsequence `n_k = (k + 1) ^ 4 - 1` and `(1 / (k + 1))`
    for `xₙ = √(n + 1)`.
  - `not_mem_l2_of_sqrt_mul_tendsto_atTop`, `not_forall_tendsto_atTop_l2_mul`,
    `not_forall_tendsto_atTop_summable_mul`, `not_forall_tendsto_atTop_lp_mul`: negative
    resolutions of Question 3 in `ℓ²`, for convergent series (`Summable y`), and for general
    `ℓ^p` (`0 < p`).
* **Closing Fourier analysis results (Section 5)**:
  - `fourierCoeff_mem_l2_of_mem_L2` (Riesz–Fischer / Parseval): for `f : Lp ℂ 2 haarAddCircle`,
    `fourierCoeff f ∈ ℓ²(ℤ)`.
  - `fourierCoeff_isLittleO_of_contDiff` (Riemann–Lebesgue + integration by parts): for `C^k`
    periodic `f : AddCircle 1 → ℂ`, `fourierCoeff f n = o(|n| ^ (-k))` as `|n| → ∞`.
  - `int_pow_mul_fourierCoeff_mem_l2_of_contDiff`: for `C^k` periodic `f : AddCircle 1 → ℂ`,
    `(n ↦ (n : ℂ) ^ k * fourierCoeff f n) ∈ ℓ²(ℤ)`.
  - `exists_Lp_int_pow_mul_fourierCoeff_mem_l2_and_not_contDiff`: for every `k : ℕ`, there exists
    `f ∈ L²(AddCircle 1)` whose Fourier coefficients satisfy `(n^k \widehat{f}(n)) ∈ ℓ²(ℤ)` and
    `\widehat{f}(n) = o(|n| ^ (-k))` without admitting any `C^k` representative on `ℝ`, refuting
    the converse.

## Main declarations

* `Papers.arxiv_2011_13871.abel_duBoisReymond_convergent`
* `Papers.arxiv_2011_13871.abel_duBoisReymond_divergent`
* `Papers.arxiv_2011_13871.no_slowest_divergent_sequence`
* `Papers.arxiv_2011_13871.inv_sqrt_one_add_mem_l2`
* `Papers.arxiv_2011_13871.inv_sqrt_one_sub_not_mem_l2`
* `Papers.arxiv_2011_13871.l2_subsequence_of_dual_ubp`
* `Papers.arxiv_2011_13871.sqrt_subsequence_witness`
* `Papers.arxiv_2011_13871.not_mem_l2_of_sqrt_mul_tendsto_atTop`
* `Papers.arxiv_2011_13871.not_forall_tendsto_atTop_l2_mul`
* `Papers.arxiv_2011_13871.not_forall_tendsto_atTop_summable_mul`
* `Papers.arxiv_2011_13871.not_forall_tendsto_atTop_lp_mul`
* `Papers.arxiv_2011_13871.not_forall_unbounded_strictMono_dual_tendsto`
* `Papers.arxiv_2011_13871.fourierCoeff_mem_l2_of_mem_L2`
* `Papers.arxiv_2011_13871.fourierCoeff_isLittleO_of_contDiff`
* `Papers.arxiv_2011_13871.int_pow_mul_fourierCoeff_mem_l2_of_contDiff`
* `Papers.arxiv_2011_13871.exists_Lp_int_pow_mul_fourierCoeff_mem_l2_and_not_contDiff`

## Source correspondence

* `main.tex` (`arXiv:2011.13871v1`):
  - `\label{Q:beyond-subsequences}` (line 220): `not_forall_unbounded_strictMono_dual_tendsto`
  - `\label{Q:Abel-du-Bois-Reymond}` (lines 224–226):
    `abel_duBoisReymond_convergent`, `abel_duBoisReymond_divergent`, `no_slowest_divergent_sequence`
  - `\label{Q:main-question}` (line 227) & `\label{Ex:counterexample}` (lines 241–252):
    `inv_sqrt_one_add_mem_l2`, `inv_sqrt_one_sub_not_mem_l2`, `l2_subsequence_of_dual_ubp`,
    `sqrt_subsequence_witness`, `not_mem_l2_of_sqrt_mul_tendsto_atTop`,
    `not_forall_tendsto_atTop_l2_mul`, `not_forall_tendsto_atTop_summable_mul`,
    `not_forall_tendsto_atTop_lp_mul`
  - Closing Fourier regularity paragraph (line 253):
    `fourierCoeff_mem_l2_of_mem_L2`, `fourierCoeff_isLittleO_of_contDiff`,
    `int_pow_mul_fourierCoeff_mem_l2_of_contDiff`,
    `exists_Lp_int_pow_mul_fourierCoeff_mem_l2_and_not_contDiff`

## Implementation notes

Sequences indexed from `n = 1` in the prose are shifted to `n : ℕ` with `n + 1` where positivity
or nonzero denominators require `1`-based terms.
-/

public section

open Filter MeasureTheory Real Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2011_13871

/-! ### Abel–Dini–du Bois-Reymond Series and Sequences -/

section AbelDuBoisReymond

/-- For every convergent series `∑' n, x n` of positive terms, there exists a sequence `(y n)`
with `1 ≤ y n` and `y n → ∞` such that `∑' n, x n * y n` converges. -/
theorem abel_duBoisReymond_convergent {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n)
    (hx_sum : Summable x) :
    ∃ y : ℕ → ℝ, (∀ n, 1 ≤ y n) ∧ Tendsto y atTop atTop ∧ Summable (fun n ↦ x n * y n) := by
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦ (hx_pos n).le
  have htail_zero : Tendsto (fun N : ℕ ↦ ∑' n, x (n + N)) atTop (𝓝 0) := by
    have hsum := hx_sum.hasSum.tendsto_sum_nat
    have heq : ∀ N : ℕ, (∑' n, x (n + N)) = (∑' n, x n) - ∑ i ∈ Finset.range N, x i := fun N ↦ by
      have hsplit := hx_sum.sum_add_tsum_nat_add N
      linarith
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := ∑' n, x n)).sub hsum
    simpa only [sub_self] using hsub
  have hexN : ∀ k : ℕ, ∃ N : ℕ, ∑' n, x (n + N) < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_zero ((1 / 2 : ℝ) ^ k) hpos
    refine ⟨N, ?_⟩
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ hx0 (n + N))] at hlt
    exact hlt
  choose N₀ hN₀ using hexN
  let M : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_ge : ∀ k, N₀ k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have htail_M : ∀ k, ∑' n, x (n + M k) < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hle : ∑' n, x (n + M k) ≤ ∑' n, x (n + N₀ k) := by
      have h1 := hx_sum.sum_add_tsum_nat_add (M k)
      have h2 := hx_sum.sum_add_tsum_nat_add (N₀ k)
      have hsum_le : ∑ i ∈ Finset.range (N₀ k), x i ≤ ∑ i ∈ Finset.range (M k), x i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hM_ge k)) fun _ _ _ ↦ hx0 _
      linarith
    exact hle.trans_lt (hN₀ k)
  let ind : ℕ → ℕ → ℝ := fun k n ↦ @ite ℝ (M k ≤ n) (Nat.decLe (M k) n) 1 0
  have hind_nonneg : ∀ k n, 0 ≤ ind k n := fun k n ↦ by
    dsimp only [ind]
    split_ifs <;> norm_num
  have hind_one : ∀ k n, M k ≤ n → ind k n = 1 := fun k n h ↦ by
    dsimp only [ind]
    split_ifs
    rfl
  let y : ℕ → ℝ := fun n ↦ 1 + ∑ k ∈ Finset.range (n + 1), ind k n
  have hy_ge_one : ∀ n, 1 ≤ y n := fun n ↦ by
    dsimp only [y]
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), ind k n :=
      Finset.sum_nonneg fun k _ ↦ hind_nonneg k n
    linarith
  have hy_atTop : Tendsto y atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_gt b
    refine ⟨M K, fun n hn ↦ ?_⟩
    have hK_le_n : K ≤ n := (hM_strict.id_le K).trans hn
    have hsub : Finset.range K ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    have hsum_ge : (K : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), ind k n := by
      have h1 : ∑ k ∈ Finset.range K, ind k n = (K : ℝ) := by
        have hterm : ∀ k ∈ Finset.range K, ind k n = 1 := fun k hk ↦
          hind_one k n ((hM_strict.monotone (Finset.mem_range.mp hk).le).trans hn)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hind_nonneg k n
    dsimp only [y]
    linarith
  have hy_sum : Summable (fun n ↦ x n * y n) := by
    refine summable_of_sum_range_le (fun n ↦ mul_nonneg (hx0 n) (by linarith [hy_ge_one n]))
      (c := (∑' n, x n) + 2) fun N ↦ ?_
    have hsplit : ∑ n ∈ Finset.range N, x n * y n =
        (∑ n ∈ Finset.range N, x n) +
          ∑ n ∈ Finset.range N, x n * ∑ k ∈ Finset.range (n + 1), ind k n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [y]
      ring
    rw [hsplit]
    have hfirst : ∑ n ∈ Finset.range N, x n ≤ ∑' n, x n :=
      hx_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ hx0 _
    have hsecond : ∑ n ∈ Finset.range N, x n * ∑ k ∈ Finset.range (n + 1), ind k n ≤ 2 := by
      have hle_N : ∑ n ∈ Finset.range N, x n * ∑ k ∈ Finset.range (n + 1), ind k n ≤
          ∑ n ∈ Finset.range N, x n * ∑ k ∈ Finset.range N, ind k n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hx0 n)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ hind_nonneg k n
        exact Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
      have hswap : ∑ n ∈ Finset.range N, x n * ∑ k ∈ Finset.range N, ind k n =
          ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, ind k n * x n := by
        calc
          ∑ n ∈ Finset.range N, x n * ∑ k ∈ Finset.range N, ind k n
              = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N, ind k n * x n := by
                  refine Finset.sum_congr rfl fun n _ ↦ ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
          _ = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, ind k n * x n := Finset.sum_comm
      have hterm_k : ∀ k ∈ Finset.range N,
          ∑ n ∈ Finset.range N, ind k n * x n ≤ (1 / 2 : ℝ) ^ k := fun k _ ↦ by
        have hle_tail : ∑ n ∈ Finset.range N, ind k n * x n ≤ ∑' m, x (m + M k) := by
          have hsub : ∑ n ∈ Finset.range N, ind k n * x n =
              ∑ n ∈ (Finset.range N).filter (fun n ↦ M k ≤ n), x n := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [ind]
            split_ifs <;> ring
          rw [hsub]
          let S : Finset ℕ := ((Finset.range N).filter (fun n ↦ M k ≤ n)).image (fun n ↦ n - M k)
          have hinj : ∑ n ∈ (Finset.range N).filter (fun n ↦ M k ≤ n), x n =
              ∑ m ∈ S, x (m + M k) := by
            symm
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun n hn ↦ ?_
              rw [Nat.sub_add_cancel (Finset.mem_filter.mp hn).2]
            · intro a ha b hb hab
              have ha2 := (Finset.mem_filter.mp ha).2
              have hb2 := (Finset.mem_filter.mp hb).2
              dsimp only at hab
              omega
          rw [hinj]
          exact ((summable_nat_add_iff (M k)).mpr hx_sum).sum_le_tsum S fun m _ ↦ hx0 (m + M k)
        exact hle_tail.trans (htail_M k).le
      have hsum_k : ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, ind k n * x n ≤
          ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hterm_k
      have hgeom : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
        have htsum : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        have hsumm : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans htsum.le
      exact hle_N.trans (hswap.symm ▸ hsum_k.trans hgeom)
    linarith
  exact ⟨y, hy_ge_one, hy_atTop, hy_sum⟩

/-- For every divergent series of positive terms (`¬ Summable x`), there exists a positive
sequence `y n → 0` such that `∑' n, x n * y n` still diverges (`¬ Summable (fun n ↦ x n * y n)`). -/
theorem abel_duBoisReymond_divergent {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n)
    (hx_div : ¬ Summable x) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧ Tendsto y atTop (𝓝 0) ∧ ¬ Summable (fun n ↦ x n * y n) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), x k
  have hS_pos : ∀ n, 0 < S n := fun n ↦ by
    dsimp only [S]
    exact Finset.sum_pos (fun k _ ↦ hx_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hS_mono : Monotone S := by
    intro a b hab
    dsimp only [S]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun k _ _ ↦ (hx_pos k).le
  have hS_atTop : Tendsto S atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hnot_bdd : ¬ ∃ C : ℝ, ∀ N : ℕ, ∑ k ∈ Finset.range N, x k ≤ C := by
      rintro ⟨C, hC⟩
      exact hx_div (summable_of_sum_range_le (fun k ↦ (hx_pos k).le) hC)
    push Not at hnot_bdd
    obtain ⟨N, hN⟩ := hnot_bdd b
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : ∑ k ∈ Finset.range N, x k ≤ S n := by
      dsimp only [S]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun k _ _ ↦ (hx_pos k).le
    exact hN.le.trans hle
  let y : ℕ → ℝ := fun n ↦ (S n)⁻¹
  have hy_pos : ∀ n, 0 < y n := fun n ↦ inv_pos.mpr (hS_pos n)
  have hy_zero : Tendsto y atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hS_atTop
  have hxy_div : ¬ Summable (fun n ↦ x n * y n) := by
    intro hsum
    have hconv := hsum.hasSum.tendsto_sum_nat
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hconv (1 / 4) (by norm_num)
    have hcauchy : ∀ n ≥ N0, ∑ k ∈ Finset.Ico N0 n, x k * y k < 1 / 2 := by
      intro n hn
      have h1 := hN0 N0 le_rfl
      have h2 := hN0 n hn
      rw [Real.dist_eq] at h1 h2
      have hdiff : ∑ k ∈ Finset.Ico N0 n, x k * y k =
          (∑ k ∈ Finset.range n, x k * y k - ∑' k, x k * y k) -
            (∑ k ∈ Finset.range N0, x k * y k - ∑' k, x k * y k) := by
        rw [Finset.sum_Ico_eq_sub _ hn]
        ring
      have hle : |∑ k ∈ Finset.Ico N0 n, x k * y k| ≤
          |∑ k ∈ Finset.range n, x k * y k - ∑' k, x k * y k| +
            |∑ k ∈ Finset.range N0, x k * y k - ∑' k, x k * y k| := by
        rw [hdiff]
        exact abs_sub _ _
      have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico N0 n, x k * y k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hx_pos k).le (hy_pos k).le
      rw [abs_of_nonneg hnonneg] at hle
      linarith
    have hSn_atTop : Tendsto S atTop atTop := hS_atTop
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hSn_atTop (2 * S (N0 + 1)))
    let K : ℕ := max M (N0 + 2)
    have hK_ge_M : M ≤ K := le_max_left _ _
    have hK_ge_N0 : N0 ≤ K + 1 := by omega
    have hS_split : ∑ k ∈ Finset.Ico N0 (K + 1), x k = S K - ∑ k ∈ Finset.range N0, x k := by
      rw [Finset.sum_Ico_eq_sub _ (by omega)]
    have hS_bound : S K ≤ 2 * (S K - S (N0 + 1)) := by linarith [hM K hK_ge_M]
    have hdiff_le : S K - S (N0 + 1) ≤ ∑ k ∈ Finset.Ico N0 (K + 1), x k := by
      have h1 : S (N0 + 1) ≥ ∑ k ∈ Finset.range N0, x k := by
        dsimp only [S]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ ↦ (hx_pos _).le
      linarith [hS_split]
    have htail_ge : 1 / 2 ≤ ∑ k ∈ Finset.Ico N0 (K + 1), x k * y k := by
      have hterm : ∀ k ∈ Finset.Ico N0 (K + 1), x k / S K ≤ x k * y k := by
        intro k hk
        have hk_le : k ≤ K := by
          have := (Finset.mem_Ico.mp hk).2
          omega
        have hSk_le : S k ≤ S K := hS_mono hk_le
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (hx_pos k).le
        exact inv_anti₀ (hS_pos k) hSk_le
      have hSK_pos : 0 ≤ S K := (hS_pos K).le
      have hnum : S K / 2 ≤ S K - S (N0 + 1) := by linarith [hS_bound]
      calc
        1 / 2 = (S K / 2) / S K := by
          field_simp [(hS_pos K).ne']
        _ ≤ (S K - S (N0 + 1)) / S K := div_le_div_of_nonneg_right hnum hSK_pos
        _ ≤ (∑ k ∈ Finset.Ico N0 (K + 1), x k) / S K := div_le_div_of_nonneg_right hdiff_le hSK_pos
        _ = ∑ k ∈ Finset.Ico N0 (K + 1), x k / S K := by
          rw [Finset.sum_div]
        _ ≤ ∑ k ∈ Finset.Ico N0 (K + 1), x k * y k := Finset.sum_le_sum hterm
    linarith [hcauchy (K + 1) hK_ge_N0, htail_ge]
  exact ⟨y, hy_pos, hy_zero, hxy_div⟩

/-- There is no slowest divergent sequence: for any positive sequence `(x n)` diverging to `∞`,
`y n = √(x n)` also satisfies `y n → ∞` while `y n / x n → 0`. -/
theorem no_slowest_divergent_sequence {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n)
    (hx_atTop : Tendsto x atTop atTop) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧ Tendsto y atTop atTop ∧
      Tendsto (fun n ↦ y n / x n) atTop (𝓝 0) := by
  refine ⟨fun n ↦ √(x n), fun n ↦ Real.sqrt_pos.mpr (hx_pos n), ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hx_atTop ((max b 0) ^ 2))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : max b 0 ≤ √(x n) := by
      have h1 : (max b 0) ^ 2 ≤ x n := hN n hn
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (le_max_right _ _)] at h2
    exact (le_max_left b 0).trans hle
  · have hdiv_eq : (fun n ↦ √(x n) / x n) = (fun n ↦ (√(x n))⁻¹) := by
      ext n
      have hpos : 0 < √(x n) := Real.sqrt_pos.mpr (hx_pos n)
      have hsq : √(x n) * √(x n) = x n := Real.mul_self_sqrt (hx_pos n).le
      calc
        √(x n) / x n = √(x n) / (√(x n) * √(x n)) := by rw [hsq]
        _ = (√(x n))⁻¹ := by
          field_simp [hpos.ne']
    rw [hdiv_eq]
    have hsqrt_atTop : Tendsto (fun n ↦ √(x n)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hx_atTop ((max b 0) ^ 2))
      refine ⟨N, fun n hn ↦ ?_⟩
      have h2 := Real.sqrt_le_sqrt (hN n hn)
      rw [Real.sqrt_sq (le_max_right _ _)] at h2
      exact (le_max_left b 0).trans h2
    exact tendsto_inv_atTop_zero.comp hsqrt_atTop

end AbelDuBoisReymond

/-! ### `ℓ²` Subsequences and Counterexamples at the Convergence–Divergence Boundary -/

section CounterexampleAndQuestions

/-- For `ε > 0`, `n ↦ ((n + 1 : ℝ) ^ ((1 + ε) / 2))⁻¹` belongs to `ℓ²(ℕ, ℝ)`. -/
theorem inv_sqrt_one_add_mem_l2 {ε : ℝ} (hε : 0 < ε) :
    Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ ((1 + ε) / 2))⁻¹) 2 := by
  rw [memℓp_gen_iff (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hrew : (fun n : ℕ ↦ ‖((n + 1 : ℝ) ^ ((1 + ε) / 2))⁻¹‖ ^ (2 : ℝ)) =
      (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (1 + ε))⁻¹) := by
    ext n
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), inv_rpow (by positivity),
      ← Real.rpow_mul hpos.le, show ((1 + ε) / 2) * 2 = 1 + ε by ring]
  rw [hrew]
  have hsumm : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsumm_shift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + ε))⁻¹) :=
    (summable_nat_add_iff 1).mpr hsumm
  exact hsumm_shift.congr fun n ↦ by push_cast; rfl

/-- For `ε ≥ 0`, `n ↦ ((n + 1 : ℝ) ^ ((1 - ε) / 2))⁻¹` does not belong to `ℓ²(ℕ, ℝ)`. -/
theorem inv_sqrt_one_sub_not_mem_l2 {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ ((1 - ε) / 2))⁻¹) 2 := by
  rw [memℓp_gen_iff (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hrew : (fun n : ℕ ↦ ‖((n + 1 : ℝ) ^ ((1 - ε) / 2))⁻¹‖ ^ (2 : ℝ)) =
      (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (1 - ε))⁻¹) := by
    ext n
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), inv_rpow (by positivity),
      ← Real.rpow_mul hpos.le, show ((1 - ε) / 2) * 2 = 1 - ε by ring]
  rw [hrew]
  intro hsumm
  have hsumm' : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 - ε))⁻¹) :=
    hsumm.congr fun n ↦ by push_cast; rfl
  have hshift : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (1 - ε))⁻¹) :=
    (summable_nat_add_iff 1).mp hsumm'
  have hlt : 1 < 1 - ε := Real.summable_nat_rpow_inv.mp hshift
  linarith

/-- For any real sequence `(x n)` with `|x n| < |x (n + 1)|` and `|x n| → ∞`, applying
quantitative dual uniform boundedness to `S = {x n • e n | n : ℕ}` in `ℓ²(ℕ, ℝ)` together with
Riesz representation yields `y ∈ ℓ²(ℕ, ℝ)` and a strictly increasing index sequence `(n k)` such
that `|x (n k) * y (n k)|` is strictly increasing and diverges to `∞`. -/
theorem l2_subsequence_of_dual_ubp {x : ℕ → ℝ}
    (hx_mono : ∀ n, |x n| < |x (n + 1)|) (hx_tendsto : Tendsto (fun n ↦ |x n|) atTop atTop) :
    ∃ (y : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ → ℕ),
      StrictMono n ∧
      (∀ k, |x (n k) * y (n k)| < |x (n (k + 1)) * y (n (k + 1))|) ∧
      Tendsto (fun k ↦ |x (n k) * y (n k)|) atTop atTop := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 k (1 : ℝ)
  let s : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ x k • e k
  let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Set.range s
  have hs_norm : ∀ k, ‖s k‖ = |x k| := by
    intro k
    dsimp only [s, e]
    rw [norm_smul, Real.norm_eq_abs, lp.norm_single (p := 2) (by norm_num),
      norm_one, mul_one]
  have hS_unbdd : ¬ Bornology.IsBounded S := by
    intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hx_tendsto (M + 1))
    have hmem : s N ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) M := hM ⟨N, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hs_norm N] at hmem
    have hge := hN N le_rfl
    linarith
  obtain ⟨φ, seq, hseq_mem, hseq_norm_lt, hφ_lt, hφ_tendsto⟩ :=
    exists_dual_seq_tendsto_atTop_of_not_isBounded hS_unbdd
  have hidx_ex : ∀ k, ∃ n : ℕ, s n = seq k := fun k ↦ hseq_mem k
  choose n hn_eq using hidx_ex
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    have hlt := hseq_norm_lt k
    rw [← hn_eq k, ← hn_eq (k + 1), hs_norm, hs_norm] at hlt
    have habs_strict : StrictMono (fun m ↦ |x m|) := strictMono_nat_of_lt_succ hx_mono
    by_contra hle
    push Not at hle
    exact (habs_strict.monotone hle).not_gt hlt
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm φ
  have hy_eval : ∀ k, φ (seq k) = x (n k) * y (n k) := by
    intro k
    rw [← hn_eq k]
    have hriesz : φ (s (n k)) = ⟪y, s (n k)⟫_ℝ := by
      have hspec : InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) y = φ :=
        (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).apply_symm_apply φ
      exact congr_arg (fun ψ ↦ ψ (s (n k))) hspec.symm
    dsimp only [s, e] at hriesz ⊢
    rw [hriesz, inner_smul_right, lp.inner_single_right]
    simp [RCLike.inner_apply, conj_trivial]
  refine ⟨y, n, hn_strict, ?_, ?_⟩
  · intro k
    have h1 := hφ_lt k
    rwa [hy_eval k, hy_eval (k + 1)] at h1
  · have heq : (fun k ↦ |x (n k) * y (n k)|) = (fun k ↦ |φ (seq k)|) := by
      ext k
      rw [hy_eval k]
    rw [heq]
    exact hφ_tendsto

/-- For `xₙ = √(n + 1)`, taking `n_k = (k + 1) ^ 4 - 1` and `y_m = 1 / (k + 1)` on `m = n_k` (and
`0` elsewhere) gives `(y_m) ∈ ℓ²` with `x (n_k) * y (n_k) = k + 1`, which is strictly increasing and
diverges to `∞`. -/
theorem sqrt_subsequence_witness :
    ∃ (y : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ → ℕ),
      StrictMono n ∧
      (∀ k, √((n k + 1 : ℕ) : ℝ) * y (n k) = (k + 1 : ℝ)) ∧
      (∀ k, |√((n k + 1 : ℕ) : ℝ) * y (n k)| <
        |√((n (k + 1) + 1 : ℕ) : ℝ) * y (n (k + 1))|) ∧
      Tendsto (fun k ↦ |√((n k + 1 : ℕ) : ℝ) * y (n k)|) atTop atTop := by
  classical
  let n : ℕ → ℕ := fun k ↦ (k + 1) ^ 4 - 1
  have hn_pos : ∀ k, 1 ≤ (k + 1) ^ 4 := fun k ↦ by
    have : 1 ≤ k + 1 := Nat.succ_pos k
    exact Nat.one_le_pow 4 (k + 1) this
  have hn_add : ∀ k, n k + 1 = (k + 1) ^ 4 := fun k ↦ Nat.sub_add_cancel (hn_pos k)
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : (k + 1) ^ 4 < (k + 1 + 1) ^ 4 :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self (k + 1)) (by norm_num)
    have hlt_sub : (k + 1) ^ 4 - 1 < (k + 1 + 1) ^ 4 - 1 := by
      have hp1 := hn_pos k
      omega
    exact hlt_sub
  let yFun : ℕ → ℝ := fun m ↦
    if h : ∃ k : ℕ, n k = m then 1 / ((Classical.choose h + 1 : ℕ) : ℝ) else 0
  have hyFun_mem : Memℓp yFun 2 := by
    rw [memℓp_gen_iff (p := 2) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hbase : Summable (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) ^ 2) := by
      have hs := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      have hs_shift := (summable_nat_add_iff 1).mpr hs
      refine hs_shift.congr fun k ↦ ?_
      rw [one_div, one_div, inv_pow]
    have hcomp : Summable (fun k : ℕ ↦ ‖yFun (n k)‖ ^ (2 : ℝ)) := by
      refine hbase.congr fun k ↦ ?_
      have hchoose : ∀ m, (h : ∃ j : ℕ, n j = m) → n (Classical.choose h) = m := fun m h ↦
        Classical.choose_spec h
      have hval : yFun (n k) = 1 / ((k + 1 : ℕ) : ℝ) := by
        have hk : ∃ j : ℕ, n j = n k := ⟨k, rfl⟩
        have heq_idx : Classical.choose hk = k := hn_strict.injective (hchoose (n k) hk)
        simp only [yFun, hk, ↓reduceDIte, heq_idx]
      rw [hval, Real.norm_of_nonneg (by positivity)]
      norm_cast
    have heq_on : ∀ m, m ∉ Set.range n → ‖yFun m‖ ^ (2 : ℝ) = 0 := by
      intro m hm
      have hnot : ¬ ∃ k : ℕ, n k = m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk⟩
      simp [yFun, hnot]
    exact (hn_strict.injective.summable_iff (f := fun m ↦ ‖yFun m‖ ^ (2 : ℝ)) heq_on).mp hcomp
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨yFun, hyFun_mem⟩
  have hy_at : ∀ k, y (n k) = 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
    change yFun (n k) = 1 / ((k + 1 : ℕ) : ℝ)
    have hk : ∃ j : ℕ, n j = n k := ⟨k, rfl⟩
    have heq_idx : Classical.choose hk = k := hn_strict.injective (Classical.choose_spec hk)
    simp only [yFun, hk, ↓reduceDIte, heq_idx]
  have hprod : ∀ k, √((n k + 1 : ℕ) : ℝ) * y (n k) = (k + 1 : ℝ) := by
    intro k
    rw [hy_at k, hn_add k]
    have hsqrt : √(((k + 1) ^ 4 : ℕ) : ℝ) = ((k + 1 : ℝ)) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one,
        show ((k : ℝ) + 1) ^ 4 = (((k : ℝ) + 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    push_cast
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
  refine ⟨y, n, hn_strict, hprod, ?_, ?_⟩
  · intro k
    rw [hprod k, hprod (k + 1), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    push_cast
    linarith
  · have heq : (fun k ↦ |√((n k + 1 : ℕ) : ℝ) * y (n k)|) = (fun k : ℕ ↦ (k : ℝ) + 1) := by
      ext k
      rw [hprod k, abs_of_nonneg (by positivity)]
    rw [heq]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- For `xₙ = √(n + 1)`, if `y : ℕ → ℝ` satisfies `|xₙ * yₙ| → ∞`, then `∑' n, yₙ ^ 2`
diverges, so `(yₙ) ∉ ℓ²(ℕ, ℝ)`. -/
theorem not_mem_l2_of_sqrt_mul_tendsto_atTop {y : ℕ → ℝ}
    (hy : Tendsto (fun n ↦ |√((n + 1 : ℕ) : ℝ) * y n|) atTop atTop) :
    ¬ Memℓp y 2 := by
  intro hmem
  rw [memℓp_gen_iff (p := 2) (by norm_num)] at hmem
  simp only [ENNReal.toReal_ofNat] at hmem
  have hsq_sum : Summable (fun n : ℕ ↦ y n ^ 2) := by
    refine hmem.congr fun n ↦ ?_
    norm_cast
    rw [Real.norm_eq_abs, sq_abs]
  have hsq_tendsto : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * y n ^ 2) atTop atTop := by
    have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * y n ^ 2) =
        (fun n : ℕ ↦ |√((n + 1 : ℕ) : ℝ) * y n| * |√((n + 1 : ℕ) : ℝ) * y n|) := by
      ext n
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
      have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
      calc
        ((n + 1 : ℕ) : ℝ) * y n ^ 2 = (√((n + 1 : ℕ) : ℝ)) ^ 2 * y n ^ 2 := by
          rw [Real.sq_sqrt hpos]
        _ = (√((n + 1 : ℕ) : ℝ) * y n) * (√((n + 1 : ℕ) : ℝ) * y n) := by ring
    rw [heq]
    exact hy.atTop_mul_atTop₀ hy
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hsq_tendsto 1)
  have hdom : ∀ n ≥ N, 1 / ((n + 1 : ℕ) : ℝ) ≤ y n ^ 2 := fun n hn ↦ by
    have h1 := hN n hn
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    linarith
  have htail_comp : Summable (fun k : ℕ ↦ 1 / ((k + N + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hsq_sum)
    have hge : N ≤ k + N := Nat.le_add_left N k
    simpa [Nat.add_right_comm, Nat.add_assoc] using hdom (k + N) hge
  have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    rw [← summable_nat_add_iff (N + 1)]
    refine htail_comp.congr fun k ↦ ?_
    have hk_eq : k + (N + 1) = k + N + 1 := by omega
    rw [hk_eq]
  exact Real.not_summable_one_div_natCast hharm

/-- There exists a real sequence `(x n)` diverging to `∞` (namely `x n = √(n + 1)`) for which no
`y ∈ ℓ²(ℕ, ℝ)` satisfies `|x n * y n| → ∞` (or `x n * y n → ∞`). -/
theorem not_forall_tendsto_atTop_l2_mul :
    ¬ ∀ x : ℕ → ℝ, Tendsto x atTop atTop →
      ∃ y : lp (fun _ : ℕ ↦ ℝ) 2, Tendsto (fun n ↦ |x n * y n|) atTop atTop := by
  intro hall
  have hx_tendsto : Tendsto (fun n ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((max b 0) ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : (max b 0) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
      have hcast : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_trans hn (Nat.le_succ n))
      linarith
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (le_max_right _ _)] at hsq
    exact (le_max_left b 0).trans hsq
  obtain ⟨y, hy⟩ := hall (fun n ↦ √((n + 1 : ℕ) : ℝ)) hx_tendsto
  exact not_mem_l2_of_sqrt_mul_tendsto_atTop hy y.2

/-- There exists a real sequence `(x n)` diverging to `∞` (namely `x n = n + 1`) for which no
summable sequence `y` satisfies `x n * y n → ∞`. -/
theorem not_forall_tendsto_atTop_summable_mul :
    ¬ ∀ x : ℕ → ℝ, Tendsto x atTop atTop →
      ∃ y : ℕ → ℝ, Summable y ∧ Tendsto (fun n ↦ x n * y n) atTop atTop := by
  intro hall
  have hx_tendsto : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
        Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop)
  obtain ⟨y, hy_sum, hy_mul⟩ := hall (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) hx_tendsto
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hy_mul 1)
  have hdom : ∀ k : ℕ, 1 / ((k + N + 1 : ℕ) : ℝ) ≤ y (k + N) := fun k ↦ by
    have h1 := hN (k + N) (Nat.le_add_left N k)
    have hpos : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    have hcast : (((k + N : ℕ) + 1 : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) := by push_cast; rfl
    linarith [hcast]
  have htail : Summable (fun k : ℕ ↦ 1 / ((k + N + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom ((summable_nat_add_iff N).mpr hy_sum)
  have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    rw [← summable_nat_add_iff (N + 1)]
    refine htail.congr fun k ↦ ?_
    have hk_eq : k + (N + 1) = k + N + 1 := by omega
    rw [hk_eq]
  exact Real.not_summable_one_div_natCast hharm

/-- For every `p > 0`, there exists a sequence `(x n)` diverging to `∞` (namely `(n + 1) ^ (1 / p)`)
for which no `y ∈ ℓ^p` satisfies `|x n * y n| → ∞`. -/
theorem not_forall_tendsto_atTop_lp_mul (p : ℝ) (hp : 0 < p) :
    ¬ ∀ x : ℕ → ℝ, Tendsto x atTop atTop →
      ∃ y : ℕ → ℝ, Memℓp y (ENNReal.ofReal p) ∧ Tendsto (fun n ↦ |x n * y n|) atTop atTop := by
  intro hall
  let x : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / p)
  have hx_tendsto : Tendsto x atTop atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
          Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop)
    exact (tendsto_rpow_atTop (one_div_pos.mpr hp)).comp hbase
  obtain ⟨y, hy_mem, hy_mul⟩ := hall x hx_tendsto
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [memℓp_gen_iff (by simpa [hp_toReal] using hp), hp_toReal] at hy_mem
  have hpow_ge : ∀ᶠ n : ℕ in atTop, 1 / ((n + 1 : ℕ) : ℝ) ≤ ‖y n‖ ^ p := by
    filter_upwards [tendsto_atTop.mp hy_mul 1] with n hn
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hx_pos : 0 < x n := Real.rpow_pos_of_pos hnpos (1 / p)
    have hmul_abs : x n * ‖y n‖ = |x n * y n| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx_pos]
    have hge_one : 1 ≤ x n * ‖y n‖ := by
      rw [hmul_abs]
      exact hn
    have hpow := Real.rpow_le_rpow zero_le_one hge_one hp.le
    rw [Real.one_rpow, Real.mul_rpow hx_pos.le (norm_nonneg _)] at hpow
    have hx_pow : x n ^ p = ((n + 1 : ℕ) : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_mul hnpos.le, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    rw [hx_pow] at hpow
    rw [div_le_iff₀ hnpos]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpow_ge
  have htail : Summable (fun k : ℕ ↦ 1 / ((k + N + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ hN (k + N) (Nat.le_add_left N k))
      ((summable_nat_add_iff N).mpr hy_mem)
  have hharm : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    rw [← summable_nat_add_iff (N + 1)]
    refine htail.congr fun k ↦ ?_
    have hk_eq : k + (N + 1) = k + N + 1 := by omega
    rw [hk_eq]
  exact Real.not_summable_one_div_natCast hharm

/-- Even in the real Hilbert space `ℓ²(ℕ, ℝ)`, a sequence `(s n)` with `‖s n‖ < ‖s (n + 1)‖` and
`‖s n‖ → ∞` need not admit a continuous linear functional `φ : StrongDual ℝ X` with
`|φ (s n)| < |φ (s (n + 1))|` and `|φ (s n)| → ∞`. -/
theorem not_forall_unbounded_strictMono_dual_tendsto :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (s : ℕ → X),
      (∀ n, ‖s n‖ < ‖s (n + 1)‖) → Tendsto (fun n ↦ ‖s n‖) atTop atTop →
      ∃ φ : StrongDual ℝ X,
        (∀ n, |φ (s n)| < |φ (s (n + 1))|) ∧ Tendsto (fun n ↦ |φ (s n)|) atTop atTop := by
  intro hall
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  let s : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ √((n + 1 : ℕ) : ℝ) • e n
  have hs_norm : ∀ n, ‖s n‖ = √((n + 1 : ℕ) : ℝ) := fun n ↦ by
    dsimp only [s, e]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      lp.norm_single (p := 2) (by norm_num), norm_one, mul_one]
  have hs_mono : ∀ n, ‖s n‖ < ‖s (n + 1)‖ := fun n ↦ by
    rw [hs_norm n, hs_norm (n + 1)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    push_cast
    linarith
  have hs_atTop : Tendsto (fun n ↦ ‖s n‖) atTop atTop := by
    simp_rw [hs_norm]
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((max b 0) ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : (max b 0) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
      have hcast : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_trans hn (Nat.le_succ n))
      linarith
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (le_max_right _ _)] at hsq
    exact (le_max_left b 0).trans hsq
  obtain ⟨φ, _, hφ_atTop⟩ := hall (lp (fun _ : ℕ ↦ ℝ) 2) s hs_mono hs_atTop
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm φ
  have heval : ∀ n, φ (s n) = √((n + 1 : ℕ) : ℝ) * y n := fun n ↦ by
    have hriesz : φ (s n) = ⟪y, s n⟫_ℝ := by
      have hspec : InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) y = φ :=
        (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).apply_symm_apply φ
      exact congr_arg (fun ψ ↦ ψ (s n)) hspec.symm
    dsimp only [s, e] at hriesz ⊢
    rw [hriesz, inner_smul_right, lp.inner_single_right]
    simp [RCLike.inner_apply, conj_trivial]
  have hy_atTop : Tendsto (fun n ↦ |√((n + 1 : ℕ) : ℝ) * y n|) atTop atTop := by
    have heq : (fun n ↦ |√((n + 1 : ℕ) : ℝ) * y n|) = (fun n ↦ |φ (s n)|) := by
      ext n
      rw [heval n]
    rw [heq]
    exact hφ_atTop
  exact not_mem_l2_of_sqrt_mul_tendsto_atTop hy_atTop y.2

end CounterexampleAndQuestions

/-! ### Closing Fourier Regularity Results -/

section FourierRegularity

/-- Riesz–Fischer / Parseval on the unit circle: if `f ∈ L²(AddCircle 1)`, then its sequence of
Fourier coefficients `fourierCoeff f` belongs to `ℓ²(ℤ, ℂ)`. -/
theorem fourierCoeff_mem_l2_of_mem_L2
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) :
    Memℓp (fourierCoeff f) 2 := by
  rw [memℓp_gen_iff (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hsum := (hasSum_sq_fourierCoeff f).summable
  exact_mod_cast hsum

/-- Riemann–Lebesgue and integration by parts: if `f : AddCircle 1 → ℂ` is `C^k` as a periodic
function on `ℝ`, then its Fourier coefficients satisfy `fourierCoeff f n = o(|n| ^ (-k))` along
`cocompact ℤ`. -/
theorem fourierCoeff_isLittleO_of_contDiff {k : ℕ} {f : AddCircle 1 → ℂ}
    (hf : ContDiff ℝ k fun x : ℝ ↦ f x) :
    (fun n : ℤ ↦ fourierCoeff f n) =o[cocompact ℤ] fun n : ℤ ↦ |(n : ℝ)| ^ (-(k : ℝ)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g : ℝ → ℂ := Set.indicator (Set.Ioc 0 1) (iteratedDeriv k fun x : ℝ ↦ f x)
  have hrl : Tendsto (fun w : ℝ ↦ ∫ v : ℝ, Real.fourierChar (-(v * w)) • g v)
      (cocompact ℝ) (𝓝 0) := Real.tendsto_integral_exp_smul_cocompact g
  have hcoe_rl : Tendsto (fun n : ℤ ↦ ∫ v : ℝ, Real.fourierChar (-(v * (n : ℝ))) • g v)
      (cocompact ℤ) (𝓝 0) := by
    rw [cocompact_eq_cofinite ℤ]
    have hcoe_real : Tendsto (Int.cast : ℤ → ℝ) cofinite (cocompact ℝ) := by
      have h_emb : IsClosedEmbedding (Int.cast : ℤ → ℝ) := Int.isClosedEmbedding_coe_real
      rw [← cocompact_eq_cofinite ℤ]
      exact h_emb.tendsto_cocompact
    exact hrl.comp hcoe_real
  let h01 : (0 : ℝ) < 0 + 1 := lt_add_of_pos_right 0 ‹Fact ((0 : ℝ) < 1)›.out
  have hderiv_zero : Tendsto (fun n : ℤ ↦ fourierCoeffOn h01
      (iteratedDeriv k fun x : ℝ ↦ f x) n) (cocompact ℤ) (𝓝 0) := by
    have heq : (fun n : ℤ ↦ fourierCoeffOn h01
        (iteratedDeriv k fun x : ℝ ↦ f x) n) =
        (fun n : ℤ ↦ ∫ v : ℝ, Real.fourierChar (-(v * (n : ℝ))) • g v) := by
      ext n
      rw [fourierCoeffOn_eq_integral, sub_zero, zero_add, div_one, one_smul,
        intervalIntegral.integral_of_le zero_le_one,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ Set.Ioc 0 1
      · simp only [g, Set.indicator_of_mem hv, smul_eq_mul, fourier_coe_apply, Int.cast_neg]
        congr 2
        push_cast
        ring
      · simp [g, Set.indicator_of_notMem hv]
    rw [heq]
    exact hcoe_rl
  have hper : Function.Periodic (fun x : ℝ ↦ f x) 1 := fun x ↦ by
    simp
  have hrel : ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeff f n‖ / |(n : ℝ)| ^ (-(k : ℝ)) =
        (2 * Real.pi) ^ (-(k : ℝ)) *
          ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ := by
    intro n hn
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 f n]
    have hIBP := TauCeti.fourierCoeffOn_iteratedDeriv (T := (1 : ℝ)) hf hper 0 n le_rfl
    have hcoeff_norm : ‖(2 * Real.pi * Complex.I * n / (1 : ℝ) : ℂ)‖ =
        2 * Real.pi * |(n : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    have hnorm : ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ =
        (2 * Real.pi * |(n : ℝ)|) ^ k * ‖fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖ := by
      rw [hIBP, norm_mul, norm_pow, hcoeff_norm]
    have hnorm_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hpi_pow : (2 * Real.pi) ^ k ≠ 0 := by positivity
    calc
      ‖fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖ / |(n : ℝ)| ^ (-(k : ℝ))
          = ‖fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖ * |(n : ℝ)| ^ k := by
            rw [Real.rpow_neg hnorm_pos.le, Real.rpow_natCast, div_inv_eq_mul]
      _ = ((2 * Real.pi) ^ k)⁻¹ *
            ((2 * Real.pi * |(n : ℝ)|) ^ k * ‖fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖) := by
            rw [mul_pow (2 * Real.pi) |(n : ℝ)| k]
            field_simp [hpi_pow]
      _ = (2 * Real.pi) ^ (-(k : ℝ)) *
            ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ := by
            rw [← hnorm, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [← Asymptotics.isLittleO_norm_left]
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · have hcof : ∀ᶠ n : ℤ in cocompact ℤ, n ≠ 0 := by
      rw [cocompact_eq_cofinite ℤ]
      exact Filter.eventually_cofinite.mpr (by simp)
    filter_upwards [hcof] with n hn h0
    have hpos : 0 < |(n : ℝ)| ^ (-(k : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) _
    exact absurd h0 hpos.ne'
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℤ ↦ (2 * Real.pi) ^ (-(k : ℝ)) *
        ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖)
        (cocompact ℤ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 * Real.pi) ^ (-(k : ℝ)))).mul hderiv_zero.norm
    refine hlim.congr' ?_
    have hcof : ∀ᶠ n : ℤ in cocompact ℤ, n ≠ 0 := by
      rw [cocompact_eq_cofinite ℤ]
      exact Filter.eventually_cofinite.mpr (by simp)
    filter_upwards [hcof] with n hn
    have hpos : (0 : ℝ) < |(n : ℝ)| ^ (-(k : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) _
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpos.le), hrel n hn]

/-- Weighted Fourier `ℓ²` summability: if `f : AddCircle 1 → ℂ` is `C^k` as a periodic function on
`ℝ`, then `(fun n : ℤ ↦ (n : ℂ) ^ k * fourierCoeff f n)` belongs to `ℓ²(ℤ, ℂ)`. -/
theorem int_pow_mul_fourierCoeff_mem_l2_of_contDiff {k : ℕ} {f : AddCircle 1 → ℂ}
    (hf : ContDiff ℝ k fun x : ℝ ↦ f x) :
    Memℓp (fun n : ℤ ↦ (n : ℂ) ^ k * fourierCoeff f n) 2 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let h01 : (0 : ℝ) < 0 + 1 := lt_add_of_pos_right 0 ‹Fact ((0 : ℝ) < 1)›.out
  rw [memℓp_gen_iff (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hper : Function.Periodic (fun x : ℝ ↦ f x) 1 := fun x ↦ by simp
  have hg_cont : ContinuousOn (iteratedDeriv k fun x : ℝ ↦ f x) (Set.Icc 0 (0 + 1)) :=
    (hf.continuous_iteratedDeriv k le_rfl).continuousOn
  have hg_memLp : MemLp (iteratedDeriv k fun x : ℝ ↦ f x) 2
      (volume.restrict (Set.Ioc 0 (0 + 1))) :=
    hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Set.Ioc_subset_Icc_self 2
  have hparseval := hasSum_sq_fourierCoeffOn h01 hg_memLp
  have hsumm_deriv : Summable (fun n : ℤ ↦
      ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ ^ 2) :=
    hparseval.summable
  have hscale : Summable (fun n : ℤ ↦
      ((2 * Real.pi) ^ (2 * k))⁻¹ *
        ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ ^ 2) :=
    hsumm_deriv.mul_left _
  have hcomp_zero : ∀ᶠ n : ℤ in cofinite,
      ‖(n : ℂ) ^ k * fourierCoeff f n‖ ^ (2 : ℝ) =
        ((2 * Real.pi) ^ (2 * k))⁻¹ *
          ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ ^ 2 := by
    have hcof : ∀ᶠ n : ℤ in cofinite, n ≠ 0 :=
      Filter.eventually_cofinite.mpr (by simp)
    filter_upwards [hcof] with n _
    rw [Real.rpow_two, TauCeti.fourierCoeff_eq_fourierCoeffOn 0 f n]
    have hIBP := TauCeti.fourierCoeffOn_iteratedDeriv (T := (1 : ℝ)) hf hper 0 n le_rfl
    have hcoeff_norm : ‖(2 * Real.pi * Complex.I * n / (1 : ℝ) : ℂ)‖ =
        2 * Real.pi * |(n : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    have hnorm : ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ =
        (2 * Real.pi * |(n : ℝ)|) ^ k * ‖fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖ := by
      rw [hIBP, norm_mul, norm_pow, hcoeff_norm]
    have hpi_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 := by positivity
    calc
      ‖(n : ℂ) ^ k * fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖ ^ 2
          = (|(n : ℝ)| ^ k * ‖fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖) ^ 2 := by
            rw [norm_mul, norm_pow, Complex.norm_intCast]
      _ = ((2 * Real.pi) ^ (2 * k))⁻¹ *
            ((2 * Real.pi * |(n : ℝ)|) ^ k * ‖fourierCoeffOn h01 (fun x : ℝ ↦ f x) n‖) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2]
            field_simp [hpi_ne]
            ring
      _ = ((2 * Real.pi) ^ (2 * k))⁻¹ *
            ‖fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ f x) n‖ ^ 2 := by
            rw [← hnorm]
  exact (summable_congr_cofinite hcomp_zero).mpr hscale

/-- Indicator of `(0, 1/2]` as a complex-valued function on `ℝ`, whose Fourier coefficients give
the jump discontinuity witness for Fourier-Sobolev converse falsity. -/
private noncomputable def jumpIndicator : ℝ → ℂ :=
  Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))

private lemma memLp_jumpIndicator :
    MemLp jumpIndicator 2 (volume.restrict (Set.Ioc 0 (0 + 1))) := by
  refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc) 1
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [jumpIndicator, Set.indicator]
  split_ifs <;> simp

private noncomputable def jumpIndicatorLp : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  (memLp_jumpIndicator.memLp_liftIoc.haarAddCircle).toLp
    (AddCircle.liftIoc 1 0 jumpIndicator)

private lemma fourierCoeff_jumpIndicatorLp (n : ℤ) :
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    fourierCoeff jumpIndicatorLp n =
      fourierCoeffOn (lt_add_of_pos_right 0 ‹Fact ((0 : ℝ) < 1)›.out) jumpIndicator n := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  dsimp only [jumpIndicatorLp]
  rw [fourierCoeff_congr_ae (MemLp.coeFn_toLp _), fourierCoeff_liftIoc_eq]

private noncomputable def integratedJumpCoeffs (k : ℕ) : ℤ → ℂ := fun n ↦
  if n = 0 then 0 else ((2 * (Real.pi : ℂ) * Complex.I * n) ^ k)⁻¹ * fourierCoeff jumpIndicatorLp n

private lemma norm_two_pi_I_mul_int (n : ℤ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I * n)‖ = 2 * Real.pi * |(n : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]

private lemma integratedJumpCoeffs_mem_l2 (k : ℕ) : Memℓp (integratedJumpCoeffs k) 2 := by
  have h0_l2 : Summable (fun n : ℤ ↦ ‖fourierCoeff jumpIndicatorLp n‖ ^ 2) :=
    (hasSum_sq_fourierCoeff jumpIndicatorLp).summable
  rw [memℓp_gen_iff (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  refine (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h0_l2).congr
    (fun _ ↦ rfl)
  by_cases hn : n = 0
  · simp [integratedJumpCoeffs, hn]
  · have hnorm_base : 1 ≤ ‖(2 * (Real.pi : ℂ) * Complex.I * n)‖ := by
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      rw [norm_two_pi_I_mul_int]
      nlinarith
    have hpow_ge : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ) * Complex.I * n)‖ ^ k := one_le_pow₀ hnorm_base
    have hle_norm : ‖integratedJumpCoeffs k n‖ ≤ ‖fourierCoeff jumpIndicatorLp n‖ := by
      simp only [integratedJumpCoeffs, hn, ↓reduceIte]
      rw [norm_mul, norm_inv, norm_pow]
      calc
        (‖2 * (Real.pi : ℂ) * Complex.I * n‖ ^ k)⁻¹ * ‖fourierCoeff jumpIndicatorLp n‖
            ≤ 1 * ‖fourierCoeff jumpIndicatorLp n‖ := by
              gcongr
              exact inv_le_one_of_one_le₀ hpow_ge
        _ = ‖fourierCoeff jumpIndicatorLp n‖ := one_mul _
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) hle_norm 2

private lemma integratedJumpCoeffs_weighted_mem_l2 (k : ℕ) :
    Memℓp (fun n : ℤ ↦ (n : ℂ) ^ k * integratedJumpCoeffs k n) 2 := by
  have h0_l2 : Summable (fun n : ℤ ↦ ‖fourierCoeff jumpIndicatorLp n‖ ^ 2) :=
    (hasSum_sq_fourierCoeff jumpIndicatorLp).summable
  rw [memℓp_gen_iff (p := 2) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hscale : Summable (fun n : ℤ ↦
      ((2 * Real.pi) ^ (2 * k))⁻¹ * ‖fourierCoeff jumpIndicatorLp n‖ ^ 2) :=
    h0_l2.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hscale
  rw [Real.rpow_two]
  by_cases hn : n = 0
  · cases k with
    | zero =>
      simp only [hn, Int.cast_zero, pow_zero, integratedJumpCoeffs, ↓reduceIte,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    | succ k =>
      simp only [hn, Int.cast_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  · simp only [integratedJumpCoeffs, hn, ↓reduceIte]
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_intCast]
    have hpi_ne : (2 * Real.pi) ^ k ≠ 0 := by positivity
    have hn_ne : |(n : ℝ)| ^ k ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn))
    have heq : |(n : ℝ)| ^ k * ((‖(2 * (Real.pi : ℂ) * Complex.I * n)‖ ^ k)⁻¹ *
        ‖fourierCoeff jumpIndicatorLp n‖) =
        ((2 * Real.pi) ^ k)⁻¹ * ‖fourierCoeff jumpIndicatorLp n‖ := by
      rw [norm_two_pi_I_mul_int, mul_pow]
      field_simp [hpi_ne, hn_ne]
    rw [heq, mul_pow, inv_pow, ← pow_mul, mul_comm k 2]

private lemma integratedJumpCoeffs_isLittleO (k : ℕ) :
    (fun n : ℤ ↦ integratedJumpCoeffs k n) =o[cocompact ℤ]
      fun n : ℤ ↦ |(n : ℝ)| ^ (-(k : ℝ)) := by
  have h0_l2 : Summable (fun n : ℤ ↦ ‖fourierCoeff jumpIndicatorLp n‖ ^ 2) :=
    (hasSum_sq_fourierCoeff jumpIndicatorLp).summable
  have hh0_tendsto :
      Tendsto (fun n : ℤ ↦ ‖fourierCoeff jumpIndicatorLp n‖) (cocompact ℤ) (𝓝 0) := by
    rw [cocompact_eq_cofinite ℤ]
    have hsq_tendsto : Tendsto (fun n : ℤ ↦ ‖fourierCoeff jumpIndicatorLp n‖ ^ 2) cofinite (𝓝 0) :=
      h0_l2.tendsto_cofinite_zero
    have hsqrt : Tendsto (fun n : ℤ ↦ √(‖fourierCoeff jumpIndicatorLp n‖ ^ 2)) cofinite (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  rw [← Asymptotics.isLittleO_norm_left]
  refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
  · have hcof : ∀ᶠ n : ℤ in cocompact ℤ, n ≠ 0 := by
      rw [cocompact_eq_cofinite ℤ]
      exact Filter.eventually_cofinite.mpr (by simp)
    filter_upwards [hcof] with n hn h00
    have hpos : 0 < |(n : ℝ)| ^ (-(k : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) _
    exact absurd h00 hpos.ne'
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℤ ↦ ((2 * Real.pi) ^ k)⁻¹ * ‖fourierCoeff jumpIndicatorLp n‖)
        (cocompact ℤ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((2 * Real.pi) ^ k)⁻¹)).mul hh0_tendsto
    refine hlim.congr' ?_
    have hcof : ∀ᶠ n : ℤ in cocompact ℤ, n ≠ 0 := by
      rw [cocompact_eq_cofinite ℤ]
      exact Filter.eventually_cofinite.mpr (by simp)
    filter_upwards [hcof] with n hn
    have hpos : (0 : ℝ) < |(n : ℝ)| ^ (-(k : ℝ)) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) _
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
    simp only [integratedJumpCoeffs, hn, ↓reduceIte]
    rw [norm_mul, norm_inv, norm_pow, norm_two_pi_I_mul_int]
    have hnorm_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hpi_pow : (2 * Real.pi) ^ k ≠ 0 := by positivity
    have hn_pow : |(n : ℝ)| ^ k ≠ 0 := pow_ne_zero _ hnorm_pos.ne'
    rw [Real.rpow_neg hnorm_pos.le, Real.rpow_natCast, div_inv_eq_mul, mul_pow]
    field_simp [hpi_pow, hn_pow]
    ring

private lemma not_exists_contDiff_ae_eq_integratedJump {k : ℕ} :
    let f : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
      fourierBasis.repr.symm ⟨integratedJumpCoeffs k, integratedJumpCoeffs_mem_l2 k⟩
    ¬ ∃ g : AddCircle 1 → ℂ,
        ContDiff ℝ k (fun x : ℝ ↦ g x) ∧
        f =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩] g := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let h01 : (0 : ℝ) < 0 + 1 := lt_add_of_pos_right 0 ‹Fact ((0 : ℝ) < 1)›.out
  intro f ⟨g, hg_cd, hfg_ae⟩
  have hf_coeff : ∀ n : ℤ, fourierCoeff f n = integratedJumpCoeffs k n := fun n ↦ by
    rw [← fourierBasis_repr]
    simp [f]
  have hper : Function.Periodic (fun x : ℝ ↦ g x) 1 := fun x ↦ by simp
  have hg_coeff : ∀ n : ℤ, fourierCoeff g n = fourierCoeff f n := fun n ↦
    (fourierCoeff_congr_ae hfg_ae.symm ▸ rfl : fourierCoeff g n = fourierCoeff f n)
  have hint_const :
      IntervalIntegrable (fun _ : ℝ ↦ fourierCoeff jumpIndicatorLp 0) volume 0 (0 + 1) :=
    intervalIntegrable_const
  have hint_raw : IntervalIntegrable jumpIndicator volume 0 (0 + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 0 + 1)).mpr
      (memLp_jumpIndicator.integrable (by norm_num))
  have hderiv_coeff : ∀ n : ℤ,
      fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ g x) n =
        fourierCoeffOn h01 (fun x : ℝ ↦ jumpIndicator x - fourierCoeff jumpIndicatorLp 0) n := by
    intro n
    have hIBP := TauCeti.fourierCoeffOn_iteratedDeriv (T := (1 : ℝ)) hg_cd hper 0 n le_rfl
    rw [← TauCeti.fourierCoeff_eq_fourierCoeffOn 0 g n, hg_coeff n, hf_coeff n] at hIBP
    by_cases hn : n = 0
    · subst hn
      have hzero : fourierCoeffOn h01 (iteratedDeriv k fun x : ℝ ↦ g x) 0 = 0 := by
        by_cases hk : k = 0
        · subst hk
          simp only [iteratedDeriv_zero, integratedJumpCoeffs, ↓reduceIte, pow_zero,
            one_mul] at hIBP
          exact hIBP
        · simp only [Int.cast_zero, mul_zero, zero_div, zero_pow hk, zero_mul] at hIBP
          exact hIBP
      rw [hzero, TauCeti.fourierCoeffOn_sub h01 hint_raw hint_const 0,
        ← fourierCoeff_jumpIndicatorLp 0, fourierCoeffOn_eq_integral, sub_zero, zero_add,
        div_one, one_smul]
      simp only [neg_zero, fourier_zero, one_smul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, one_mul, sub_self]
    · simp only [integratedJumpCoeffs, hn, ↓reduceIte] at hIBP
      have hnz : (2 * (Real.pi : ℂ) * Complex.I * n) ^ k ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        simp [hpi, Complex.I_ne_zero, hnC]
      rw [Complex.ofReal_one, div_one] at hIBP
      rw [hIBP, mul_inv_cancel_left₀ hnz,
        fourierCoeff_jumpIndicatorLp n, TauCeti.fourierCoeffOn_sub h01 hint_raw hint_const n]
      have hconst_n : fourierCoeffOn h01 (fun _ : ℝ ↦ fourierCoeff jumpIndicatorLp 0) n = 0 := by
        rw [fourierCoeffOn_eq_integral, sub_zero, zero_add, div_one, one_smul]
        have hfc :=
          TauCeti.fourierCoeffOn_const_add_mul_fourier h01 (fourierCoeff jumpIndicatorLp 0) 0 0 n
        simpa [fourierCoeffOn_eq_integral, Pi.single_apply, hn] using hfc
      rw [hconst_n, sub_zero]
  have hdiff_memLp : MemLp (fun x : ℝ ↦
      iteratedDeriv k (fun y : ℝ ↦ g y) x - (jumpIndicator x - fourierCoeff jumpIndicatorLp 0))
      2 (volume.restrict (Set.Ioc 0 (0 + 1))) := by
    have hg_deriv_memLp : MemLp (iteratedDeriv k fun x : ℝ ↦ g x) 2
        (volume.restrict (Set.Ioc 0 (0 + 1))) :=
      (hg_cd.continuous_iteratedDeriv k le_rfl).continuousOn.memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self 2
    exact hg_deriv_memLp.sub (memLp_jumpIndicator.sub (memLp_const _))
  have hdiff_coeff_zero : ∀ n : ℤ, fourierCoeffOn h01 (fun x : ℝ ↦
      iteratedDeriv k (fun y : ℝ ↦ g y) x -
        (jumpIndicator x - fourierCoeff jumpIndicatorLp 0)) n = 0 := fun n ↦ by
    have hg_int : IntervalIntegrable (iteratedDeriv k fun x : ℝ ↦ g x) volume 0 (0 + 1) :=
      (hg_cd.continuous_iteratedDeriv k le_rfl).intervalIntegrable 0 (0 + 1)
    rw [TauCeti.fourierCoeffOn_sub h01 hg_int (hint_raw.sub hint_const) n,
      hderiv_coeff n, sub_self]
  have hae_diff :=
    MeasureTheory.IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero h01
      (hdiff_memLp.integrable (by norm_num)) hdiff_coeff_zero
  have hae_eq : iteratedDeriv k (fun x : ℝ ↦ g x) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun x : ℝ ↦ jumpIndicator x - fourierCoeff jumpIndicatorLp 0 := by
    have hae0 := hae_diff.mono fun x hx ↦ sub_eq_zero.mp hx
    change (iteratedDeriv k fun x : ℝ ↦ g x) =ᵐ[volume.restrict (Set.Ioc 0 (0 + 1))]
      fun x : ℝ ↦ jumpIndicator x - fourierCoeff jumpIndicatorLp 0 at hae0
    rwa [zero_add] at hae0
  have hae_Ioo1 : iteratedDeriv k (fun x : ℝ ↦ g x) =ᵐ[volume.restrict (Set.Ioo 0 (1 / 2))]
      fun _ : ℝ ↦ (1 : ℂ) - fourierCoeff jumpIndicatorLp 0 := by
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right (by norm_num : (1 / 2 : ℝ) ≤ 1)))
      hae_eq
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
    have hmem : x ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hxmem.1, hxmem.2.le⟩
    rw [hx, jumpIndicator, Set.indicator_of_mem hmem]
  have hae_Ioo2 : iteratedDeriv k (fun x : ℝ ↦ g x) =ᵐ[volume.restrict (Set.Ioo (1 / 2) 1)]
      fun _ : ℝ ↦ (0 : ℂ) - fourierCoeff jumpIndicatorLp 0 := by
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      hae_eq
    filter_upwards [hsub, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
    have hxNot : x ∉ Set.Ioc (0 : ℝ) (1 / 2) := fun ⟨_, hle⟩ ↦ by linarith [hxmem.1]
    rw [hx, jumpIndicator, Set.indicator_of_notMem hxNot]
  have heq1 := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1 / 2)
    (by rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_Ioo1)
    (hg_cd.continuous_iteratedDeriv k le_rfl).continuousOn continuousOn_const
  have heq2 := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (1 / 2 : ℝ) ≠ 1)
    (by rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_Ioo2)
    (hg_cd.continuous_iteratedDeriv k le_rfl).continuousOn continuousOn_const
  have hcontr : (1 : ℂ) - fourierCoeff jumpIndicatorLp 0 =
      0 - fourierCoeff jumpIndicatorLp 0 :=
    (heq1 ⟨by norm_num, le_rfl⟩).symm.trans (heq2 ⟨le_rfl, by norm_num⟩)
  exact one_ne_zero (sub_left_inj.mp hcontr)

/-- Falsity of the converse: for every `k : ℕ`, there exists `f ∈ L²(AddCircle 1)` whose Fourier
coefficients satisfy `(n^k \widehat{f}(n)) ∈ ℓ²(ℤ)` (and `\widehat{f}(n) = o(|n| ^ (-k))`), yet `f`
has no `C^k` periodic representative on `ℝ`. -/
theorem exists_Lp_int_pow_mul_fourierCoeff_mem_l2_and_not_contDiff (k : ℕ) :
    ∃ f : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩),
      Memℓp (fun n : ℤ ↦ (n : ℂ) ^ k * fourierCoeff f n) 2 ∧
      ((fun n : ℤ ↦ fourierCoeff f n) =o[cocompact ℤ] fun n : ℤ ↦ |(n : ℝ)| ^ (-(k : ℝ))) ∧
      ¬ ∃ g : AddCircle 1 → ℂ,
          ContDiff ℝ k (fun x : ℝ ↦ g x) ∧
          f =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩] g := by
  let f : Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
    fourierBasis.repr.symm ⟨integratedJumpCoeffs k, integratedJumpCoeffs_mem_l2 k⟩
  have hf_coeff : ∀ n : ℤ, fourierCoeff f n = integratedJumpCoeffs k n := fun n ↦ by
    rw [← fourierBasis_repr]
    simp [f]
  refine ⟨f, ?_, ?_, not_exists_contDiff_ae_eq_integratedJump⟩
  · simpa [hf_coeff] using integratedJumpCoeffs_weighted_mem_l2 k
  · simpa [hf_coeff] using integratedJumpCoeffs_isLittleO k

end FourierRegularity

end Papers.arxiv_2011_13871
