module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Wei, Sıla Çetinkaya, Daren B. H. Cline,
   "Inbound Replenishment and Outbound Dispatch Decisions under Hybrid Shipment Consolidation
   Policies: An Analytical Model and Comparison", arXiv:2012.02392,
   https://arxiv.org/abs/2012.02392. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02392.TruncatedPoissonMoments
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Discrete Renewal Functions for Truncated and Untruncated Poisson Loads (`arXiv:2012.02392`)

Formalizes the discrete probability mass functions, cumulative distribution functions, `k`-fold
convolutions, summability proofs, and renewal functions `m_{g_H}`, `M_{G_H}`, `m_{g_T}`, and
`M_{G_T}` used in Sections 3.2 and 4.1 of Wei, Cetinkaya, and Cline (`arXiv:2012.02392`).

## Main Declarations

* `truncPoissonPMF`, `truncPoissonCDF`, `truncPoissonConvPMF`, `truncPoissonConvCDF`,
  `truncRenewalMass`, `truncRenewalFunc`: discrete PMF, CDF, `k`-fold convolutions, and renewal
  functions `m_{g_H}(i)` and `M_{G_H}(i)` of `Y_{q_H} = min(Y, q_H)` for `Y ~ Poisson(μ)`.
* `summable_truncPoissonConvCDF`, `summable_truncPoissonConvPMF`,
  `truncRenewalFunc_eq_sum_mass`, `one_le_truncRenewalFunc`, `strictMono_truncRenewalFunc`:
  convergence, sum identities, and strict monotonicity.
* `truncRenewalMass_div_truncRenewalFunc_nonneg`, `sum_truncRenewalMass_div_truncRenewalFunc`,
  `sum_truncRenewalMass_div_truncRenewalFunc_eq_one_iff`: steady-state inventory distribution and
  denominator characterization.
* `poissonConvPMF`, `poissonConvCDF`, `poissonRenewalMass`, `poissonRenewalFunc`: untruncated
  Poisson discrete convolutions and renewal functions `m_{g_T}(i)` and `M_{G_T}(i)`.

## Source correspondence

* Truncated Poisson convolutions & renewal functions (`main.tex:347–355`, `404–408`).
* Remark 1 (`main.tex:413–421`): `sum_truncRenewalMass_div_truncRenewalFunc` and
  `sum_truncRenewalMass_div_truncRenewalFunc_eq_one_iff`.
* Untruncated Poisson convolutions & renewal functions (`main.tex:596–607`).

## Formalization Notes

* Remark 1 (`main.tex:417–419`) prints `M_{G_H}(Q_T)` in the denominator of the steady-state
  probability on `{0, ..., Q_H}`; `sum_truncRenewalMass_div_truncRenewalFunc` uses the repaired
  denominator `M_{G_H}(Q_H)`, while `sum_truncRenewalMass_div_truncRenewalFunc_ne_one_of_ne`
  refutes unit normalization whenever `Q_T ≠ Q_H`.
-/

namespace Papers.arxiv_2012_02392

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

@[expose] public section

/-! ### Discrete Renewal Functions for Truncated Poisson Loads -/

/-- Probability mass function `g_H(i) = P(min(Y, q) = i)` for `Y ~ Poisson(μ)`. -/
noncomputable def truncPoissonPMF (μ : ℝ≥0) (q i : ℕ) : ℝ :=
  (poissonMeasure μ).real {x | min x q = i}

theorem truncPoissonPMF_def (μ : ℝ≥0) (q i : ℕ) :
    truncPoissonPMF μ q i = (poissonMeasure μ).real {x | min x q = i} :=
  rfl

/-- Cumulative distribution function `G_H(i) = P(min(Y, q) ≤ i)` for `Y ~ Poisson(μ)`. -/
noncomputable def truncPoissonCDF (μ : ℝ≥0) (q i : ℕ) : ℝ :=
  (poissonMeasure μ).real {x | min x q ≤ i}

theorem truncPoissonCDF_def (μ : ℝ≥0) (q i : ℕ) :
    truncPoissonCDF μ q i = (poissonMeasure μ).real {x | min x q ≤ i} :=
  rfl

/-- Nonnegativity of `truncPoissonPMF μ q i`. -/
theorem truncPoissonPMF_nonneg (μ : ℝ≥0) (q i : ℕ) : 0 ≤ truncPoissonPMF μ q i :=
  measureReal_nonneg

/-- Nonnegativity of `truncPoissonCDF μ q i`. -/
theorem truncPoissonCDF_nonneg (μ : ℝ≥0) (q i : ℕ) : 0 ≤ truncPoissonCDF μ q i :=
  measureReal_nonneg

/-- Upper bound `truncPoissonCDF μ q i ≤ 1`. -/
theorem truncPoissonCDF_le_one (μ : ℝ≥0) (q i : ℕ) : truncPoissonCDF μ q i ≤ 1 :=
  measureReal_le_one

/-- Cumulative distribution `G_H(i) = ∑_{j=0}^i g_H(j)`. -/
theorem truncPoissonCDF_eq_sum_pmf (μ : ℝ≥0) (q i : ℕ) :
    truncPoissonCDF μ q i = ∑ j ∈ Finset.range (i + 1), truncPoissonPMF μ q j := by
  rw [truncPoissonCDF_def]
  have hunion : {x : ℕ | min x q ≤ i} =
      ⋃ j ∈ Finset.range (i + 1), {x : ℕ | min x q = j} := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_range, mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨min x q, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨_, hj, hEq⟩ ↦ hEq ▸ Nat.lt_succ_iff.mp hj⟩
  rw [hunion, measureReal_biUnion_finset]
  · rfl
  · intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    rw [mem_ofPred_eq] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  · intro _ _
    exact .of_discrete

/-- Zero-mass value `g_H(0) = exp(-μ)` when `1 ≤ q`. -/
theorem truncPoissonPMF_zero (μ : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) :
    truncPoissonPMF μ q 0 = Real.exp (-(μ : ℝ)) := by
  rw [truncPoissonPMF_def]
  have hset : {x : ℕ | min x q = 0} = {0} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    omega
  rw [hset, TauCeti.Probability.poissonMeasure_real_singleton_zero]

/-- Zero-value CDF `G_H(0) = exp(-μ)` when `1 ≤ q`. -/
theorem truncPoissonCDF_zero (μ : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) :
    truncPoissonCDF μ q 0 = Real.exp (-(μ : ℝ)) := by
  rw [truncPoissonCDF_eq_sum_pmf, Finset.sum_range_one, truncPoissonPMF_zero μ hq]

/-- Strict positivity `0 < g_H(1)` when `0 < μ` and `1 ≤ q`. -/
theorem truncPoissonPMF_one_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) :
    0 < truncPoissonPMF μ q 1 := by
  rw [truncPoissonPMF_def]
  have hsub : ({1} : Set ℕ) ⊆ {x | min x q = 1} := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact min_eq_left hq
  exact lt_of_lt_of_le (poissonMeasure_real_singleton_pos 1 hμ) (measureReal_mono hsub)

/-- `k`-fold discrete convolution `g_H^{(k)}(i)` of `truncPoissonPMF μ q`. -/
noncomputable def truncPoissonConvPMF (μ : ℝ≥0) (q : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | k + 1, i => ∑ j ∈ Finset.range (i + 1),
      truncPoissonConvPMF μ q k j * truncPoissonPMF μ q (i - j)

@[simp]
theorem truncPoissonConvPMF_zero (μ : ℝ≥0) (q i : ℕ) :
    truncPoissonConvPMF μ q 0 i = if i = 0 then 1 else 0 :=
  rfl

/-- Successor convolution recurrence for `g_H^{(k + 1)}(i)`. -/
theorem truncPoissonConvPMF_succ (μ : ℝ≥0) (q k i : ℕ) :
    truncPoissonConvPMF μ q (k + 1) i =
      ∑ j ∈ Finset.range (i + 1), truncPoissonConvPMF μ q k j * truncPoissonPMF μ q (i - j) :=
  rfl

/-- `k`-fold discrete convolution CDF `G_H^{(k)}(i) = ∑_{j=0}^i g_H^{(k)}(j)`. -/
noncomputable def truncPoissonConvCDF (μ : ℝ≥0) (q k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), truncPoissonConvPMF μ q k j

theorem truncPoissonConvCDF_def (μ : ℝ≥0) (q k i : ℕ) :
    truncPoissonConvCDF μ q k i = ∑ j ∈ Finset.range (i + 1), truncPoissonConvPMF μ q k j :=
  rfl

@[simp]
theorem truncPoissonConvCDF_zero (μ : ℝ≥0) (q i : ℕ) :
    truncPoissonConvCDF μ q 0 i = 1 := by
  rw [truncPoissonConvCDF_def, Finset.sum_range_succ']
  simp

/-- Nonnegativity of `truncPoissonConvPMF μ q k i`. -/
theorem truncPoissonConvPMF_nonneg (μ : ℝ≥0) (q k i : ℕ) :
    0 ≤ truncPoissonConvPMF μ q k i := by
  induction k generalizing i with
  | zero =>
    rw [truncPoissonConvPMF_zero]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [truncPoissonConvPMF_succ]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ih j) (truncPoissonPMF_nonneg μ q _)

/-- Nonnegativity of `truncPoissonConvCDF μ q k i`. -/
theorem truncPoissonConvCDF_nonneg (μ : ℝ≥0) (q k i : ℕ) :
    0 ≤ truncPoissonConvCDF μ q k i :=
  Finset.sum_nonneg fun j _ ↦ truncPoissonConvPMF_nonneg μ q k j

/-- Strict positivity of the diagonal convolution mass `g_H^{(k)}(k)` for `0 < μ` and `1 ≤ q`. -/
theorem truncPoissonConvPMF_diag_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    0 < truncPoissonConvPMF μ q k k := by
  induction k with
  | zero =>
    rw [truncPoissonConvPMF_zero]
    simp
  | succ k ih =>
    rw [truncPoissonConvPMF_succ]
    have hle := Finset.single_le_sum
      (f := fun j ↦ truncPoissonConvPMF μ q k j * truncPoissonPMF μ q (k + 1 - j))
      (fun j _ ↦ mul_nonneg (truncPoissonConvPMF_nonneg μ q k j)
        (truncPoissonPMF_nonneg μ q (k + 1 - j)))
      (Finset.mem_range.mpr (show k < k + 1 + 1 by omega))
    rw [Nat.add_sub_cancel_left] at hle
    exact lt_of_lt_of_le (mul_pos ih (truncPoissonPMF_one_pos hμ hq)) hle

/-- Convolution CDF recurrence `G_H^{(k + 1)}(i) = ∑_{j=0}^i g_H^{(k)}(j) G_H(i - j)`. -/
theorem truncPoissonConvCDF_succ (μ : ℝ≥0) (q k i : ℕ) :
    truncPoissonConvCDF μ q (k + 1) i =
      ∑ j ∈ Finset.range (i + 1), truncPoissonConvPMF μ q k j * truncPoissonCDF μ q (i - j) := by
  rw [truncPoissonConvCDF_def]
  simp_rw [truncPoissonConvPMF_succ, truncPoissonCDF_eq_sum_pmf, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
    have h1 : p1.2 = p2.2 := congrArg Sigma.fst heq
    have h2 : p1.1 - p1.2 = p2.1 - p2.2 := by
      have := congrArg Sigma.snd heq
      simpa [h1] using this
    rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩
    dsimp only at h1 h2 hp1 hp2
    subst h1
    have ha : a1 = a2 := by omega
    subst ha
    rfl
  · intro b hb
    simp only [Finset.mem_sigma, Finset.mem_range] at hb
    refine ⟨⟨b.1 + b.2, b.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rcases b with ⟨b1, b2⟩
      simp
  · intro _ _
    rfl

/-- Upper bound `G_H^{(k)}(i) ≤ 1` for every convolution order `k`. -/
theorem truncPoissonConvCDF_le_one (μ : ℝ≥0) (q k i : ℕ) :
    truncPoissonConvCDF μ q k i ≤ 1 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [truncPoissonConvCDF_succ]
    calc ∑ j ∈ Finset.range (i + 1), truncPoissonConvPMF μ q k j * truncPoissonCDF μ q (i - j)
        ≤ ∑ j ∈ Finset.range (i + 1), truncPoissonConvPMF μ q k j * 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (truncPoissonCDF_le_one μ q _)
            (truncPoissonConvPMF_nonneg μ q k j)
      _ = truncPoissonConvCDF μ q k i := by simp [truncPoissonConvCDF_def]
      _ ≤ 1 := ih i

private lemma truncPoissonConvCDF_succ_step_le (μ : ℝ≥0) {q : ℕ} (hq : 1 ≤ q) (k i : ℕ) :
    truncPoissonConvCDF μ q (k + 1) (i + 1) ≤
      Real.exp (-(μ : ℝ)) * truncPoissonConvCDF μ q k (i + 1) +
        (1 - Real.exp (-(μ : ℝ))) * truncPoissonConvCDF μ q k i := by
  rw [truncPoissonConvCDF_succ, Finset.sum_range_succ, Nat.sub_self,
    truncPoissonCDF_zero μ hq]
  have hfirst : ∑ j ∈ Finset.range (i + 1),
      truncPoissonConvPMF μ q k j * truncPoissonCDF μ q (i + 1 - j) ≤
      truncPoissonConvCDF μ q k i := by
    calc ∑ j ∈ Finset.range (i + 1),
          truncPoissonConvPMF μ q k j * truncPoissonCDF μ q (i + 1 - j)
        ≤ ∑ j ∈ Finset.range (i + 1), truncPoissonConvPMF μ q k j * 1 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (truncPoissonCDF_le_one μ q _) (truncPoissonConvPMF_nonneg μ q k j)
      _ = truncPoissonConvCDF μ q k i := by simp [truncPoissonConvCDF_def]
  have hpmf : truncPoissonConvPMF μ q k (i + 1) =
      truncPoissonConvCDF μ q k (i + 1) - truncPoissonConvCDF μ q k i := by
    rw [truncPoissonConvCDF_def, truncPoissonConvCDF_def, Finset.sum_range_succ]
    ring
  rw [hpmf] at *
  linarith

/-- Summability of `k ↦ G_H^{(k)}(i)` for `0 < μ` and `1 ≤ q`. -/
theorem summable_truncPoissonConvCDF {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    Summable (fun k : ℕ ↦ truncPoissonConvCDF μ q k i) := by
  have hexp_lt : Real.exp (-(μ : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by exact_mod_cast neg_lt_zero.mpr hμ)
  have hexp_nonneg : 0 ≤ Real.exp (-(μ : ℝ)) := Real.exp_nonneg _
  have h1sub_pos : 0 < 1 - Real.exp (-(μ : ℝ)) := sub_pos.mpr hexp_lt
  induction i with
  | zero =>
    have hgeom : ∀ k : ℕ, truncPoissonConvCDF μ q k 0 = (Real.exp (-(μ : ℝ))) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [truncPoissonConvCDF_succ, Finset.sum_range_one, Nat.sub_zero,
          truncPoissonCDF_zero μ hq, pow_succ]
        have h0 : truncPoissonConvPMF μ q k 0 = truncPoissonConvCDF μ q k 0 := by
          simp [truncPoissonConvCDF_def]
        rw [h0, ih]
    simp_rw [hgeom]
    exact summable_geometric_of_lt_one hexp_nonneg hexp_lt
  | succ i ih =>
    refine summable_of_sum_range_le (c := (1 + (1 - Real.exp (-(μ : ℝ))) *
      ∑' k : ℕ, truncPoissonConvCDF μ q k i) / (1 - Real.exp (-(μ : ℝ))))
      (fun k ↦ truncPoissonConvCDF_nonneg μ q k (i + 1)) fun N ↦ ?_
    have hrec : ∑ k ∈ Finset.range N, truncPoissonConvCDF μ q (k + 1) (i + 1) ≤
        Real.exp (-(μ : ℝ)) * (∑ k ∈ Finset.range N, truncPoissonConvCDF μ q k (i + 1)) +
          (1 - Real.exp (-(μ : ℝ))) * (∑ k ∈ Finset.range N, truncPoissonConvCDF μ q k i) := by
      calc ∑ k ∈ Finset.range N, truncPoissonConvCDF μ q (k + 1) (i + 1)
          ≤ ∑ k ∈ Finset.range N,
              (Real.exp (-(μ : ℝ)) * truncPoissonConvCDF μ q k (i + 1) +
                (1 - Real.exp (-(μ : ℝ))) * truncPoissonConvCDF μ q k i) :=
            Finset.sum_le_sum fun k _ ↦ truncPoissonConvCDF_succ_step_le μ hq k i
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.range N, truncPoissonConvCDF μ q k (i + 1) ≤
        1 + ∑ k ∈ Finset.range N, truncPoissonConvCDF μ q (k + 1) (i + 1) := by
      calc ∑ k ∈ Finset.range N, truncPoissonConvCDF μ q k (i + 1)
          ≤ ∑ k ∈ Finset.range (N + 1), truncPoissonConvCDF μ q k (i + 1) := by
            rw [Finset.sum_range_succ]
            linarith [truncPoissonConvCDF_nonneg μ q N (i + 1)]
        _ = 1 + ∑ k ∈ Finset.range N, truncPoissonConvCDF μ q (k + 1) (i + 1) := by
            rw [Finset.sum_range_succ', truncPoissonConvCDF_zero, add_comm]
    have hsum_i : ∑ k ∈ Finset.range N, truncPoissonConvCDF μ q k i ≤
        ∑' k : ℕ, truncPoissonConvCDF μ q k i :=
      ih.sum_le_tsum (Finset.range N) fun k _ ↦ truncPoissonConvCDF_nonneg μ q k i
    rw [le_div_iff₀ h1sub_pos]
    nlinarith

/-- Summability of `k ↦ g_H^{(k)}(i)` for `0 < μ` and `1 ≤ q`. -/
theorem summable_truncPoissonConvPMF {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    Summable (fun k : ℕ ↦ truncPoissonConvPMF μ q k i) := by
  refine Summable.of_nonneg_of_le (fun k ↦ truncPoissonConvPMF_nonneg μ q k i)
    (fun k ↦ ?_) (summable_truncPoissonConvCDF hμ hq i)
  rw [truncPoissonConvCDF_def]
  exact Finset.single_le_sum (fun j _ ↦ truncPoissonConvPMF_nonneg μ q k j)
    (Finset.mem_range.mpr (Nat.lt_succ_self i))

/-- Discrete renewal mass function `m_{g_H}(i) = ∑_{k=0}^∞ g_H^{(k)}(i)` of `min(Y, q)` for
`Y ~ Poisson(μ)`. -/
noncomputable def truncRenewalMass (μ : ℝ≥0) (q i : ℕ) : ℝ :=
  ∑' k : ℕ, truncPoissonConvPMF μ q k i

theorem truncRenewalMass_def (μ : ℝ≥0) (q i : ℕ) :
    truncRenewalMass μ q i = ∑' k : ℕ, truncPoissonConvPMF μ q k i :=
  rfl

/-- Discrete renewal function `M_{G_H}(i) = ∑_{k=0}^∞ G_H^{(k)}(i)` of `min(Y, q)` for
`Y ~ Poisson(μ)`. -/
noncomputable def truncRenewalFunc (μ : ℝ≥0) (q i : ℕ) : ℝ :=
  ∑' k : ℕ, truncPoissonConvCDF μ q k i

theorem truncRenewalFunc_def (μ : ℝ≥0) (q i : ℕ) :
    truncRenewalFunc μ q i = ∑' k : ℕ, truncPoissonConvCDF μ q k i :=
  rfl

/-- Nonnegativity of `truncRenewalMass μ q i`. -/
theorem truncRenewalMass_nonneg (μ : ℝ≥0) (q i : ℕ) : 0 ≤ truncRenewalMass μ q i :=
  tsum_nonneg fun k ↦ truncPoissonConvPMF_nonneg μ q k i

/-- Nonnegativity of `truncRenewalFunc μ q i`. -/
theorem truncRenewalFunc_nonneg (μ : ℝ≥0) (q i : ℕ) : 0 ≤ truncRenewalFunc μ q i :=
  tsum_nonneg fun k ↦ truncPoissonConvCDF_nonneg μ q k i

/-- Exact identity `M_{G_H}(i) = ∑_{j=0}^i m_{g_H}(j)` for `0 < μ` and `1 ≤ q`. -/
theorem truncRenewalFunc_eq_sum_mass {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    truncRenewalFunc μ q i = ∑ j ∈ Finset.range (i + 1), truncRenewalMass μ q j := by
  rw [truncRenewalFunc_def]
  simp_rw [truncRenewalMass_def, truncPoissonConvCDF_def]
  exact Summable.tsum_finsetSum fun j _ ↦ summable_truncPoissonConvPMF hμ hq j

/-- Lower bound `1 ≤ M_{G_H}(i)` for `0 < μ` and `1 ≤ q`. -/
theorem one_le_truncRenewalFunc {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    1 ≤ truncRenewalFunc μ q i := by
  rw [truncRenewalFunc_def]
  calc (1 : ℝ) = truncPoissonConvCDF μ q 0 i := (truncPoissonConvCDF_zero μ q i).symm
    _ ≤ ∑' k : ℕ, truncPoissonConvCDF μ q k i :=
      (summable_truncPoissonConvCDF hμ hq i).le_tsum 0
        fun k _ ↦ truncPoissonConvCDF_nonneg μ q k i

/-- Strict positivity `0 < M_{G_H}(i)` for `0 < μ` and `1 ≤ q`. -/
theorem truncRenewalFunc_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    0 < truncRenewalFunc μ q i :=
  lt_of_lt_of_le zero_lt_one (one_le_truncRenewalFunc hμ hq i)

/-- Strict positivity `0 < m_{g_H}(i)` for `0 < μ` and `1 ≤ q`. -/
theorem truncRenewalMass_pos {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    0 < truncRenewalMass μ q i := by
  rw [truncRenewalMass_def]
  exact lt_of_lt_of_le (truncPoissonConvPMF_diag_pos hμ hq i)
    ((summable_truncPoissonConvPMF hμ hq i).le_tsum i
      fun k _ ↦ truncPoissonConvPMF_nonneg μ q k i)

/-- Strict monotonicity of `i ↦ M_{G_H}(i)` for `0 < μ` and `1 ≤ q`. -/
theorem strictMono_truncRenewalFunc {μ : ℝ≥0} (hμ : 0 < μ) {q : ℕ} (hq : 1 ≤ q) :
    StrictMono (truncRenewalFunc μ q) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [truncRenewalFunc_eq_sum_mass hμ hq i, truncRenewalFunc_eq_sum_mass hμ hq (i + 1),
    Finset.sum_range_succ (n := i + 1)]
  exact lt_add_of_pos_right _ (truncRenewalMass_pos hμ hq (i + 1))

/-- Nonnegativity of normalized renewal weights `m_{g_H}(j) / M_{G_H}(Q_H)`. -/
theorem truncRenewalMass_div_truncRenewalFunc_nonneg (μ : ℝ≥0) (qH QH j : ℕ) :
    0 ≤ truncRenewalMass μ qH j / truncRenewalFunc μ qH QH :=
  div_nonneg (truncRenewalMass_nonneg μ qH j) (truncRenewalFunc_nonneg μ qH QH)

/-- Normalized renewal weights `m_{g_H}(j) / M_{G_H}(Q_H)` sum to `1` over `{0, ..., Q_H}` when
`0 < μ` and `1 ≤ q_H`. -/
theorem sum_truncRenewalMass_div_truncRenewalFunc {μ : ℝ≥0} (hμ : 0 < μ) {qH : ℕ} (hqH : 1 ≤ qH)
    (QH : ℕ) :
    ∑ j ∈ Finset.range (QH + 1), (truncRenewalMass μ qH j / truncRenewalFunc μ qH QH) = 1 := by
  rw [← Finset.sum_div, ← truncRenewalFunc_eq_sum_mass hμ hqH QH,
    div_self (truncRenewalFunc_pos hμ hqH QH).ne']

/-- Normalizing `m_{g_H}(j)` on `{0, ..., Q_H}` by `M_{G_H}(Q_T)` sums to `1` if and only if
`Q_T = Q_H` (when `0 < μ` and `1 ≤ q_H`). -/
theorem sum_truncRenewalMass_div_truncRenewalFunc_eq_one_iff {μ : ℝ≥0} (hμ : 0 < μ)
    {qH : ℕ} (hqH : 1 ≤ qH) (QH QT : ℕ) :
    (∑ j ∈ Finset.range (QH + 1),
      (truncRenewalMass μ qH j / truncRenewalFunc μ qH QT)) = 1 ↔ QT = QH := by
  rw [← Finset.sum_div, ← truncRenewalFunc_eq_sum_mass hμ hqH QH,
    div_eq_one_iff_eq (truncRenewalFunc_pos hμ hqH QT).ne']
  exact (strictMono_truncRenewalFunc hμ hqH).injective.eq_iff.trans eq_comm

/-- When `Q_T ≠ Q_H`, normalizing `m_{g_H}(j)` on `{0, ..., Q_H}` by `M_{G_H}(Q_T)` fails to
sum to `1`. -/
theorem sum_truncRenewalMass_div_truncRenewalFunc_ne_one_of_ne {μ : ℝ≥0} (hμ : 0 < μ)
    {qH : ℕ} (hqH : 1 ≤ qH) {QH QT : ℕ} (hne : QT ≠ QH) :
    (∑ j ∈ Finset.range (QH + 1),
      (truncRenewalMass μ qH j / truncRenewalFunc μ qH QT)) ≠ 1 :=
  (sum_truncRenewalMass_div_truncRenewalFunc_eq_one_iff hμ hqH QH QT).not.mpr hne

/-! ### Untruncated Poisson Renewal Functions for `TP` (Section 4.1) -/

/-- `k`-fold Poisson PMF `g_T^{(k)}(i) = (k μ)^i e^{-k μ} / i!` (with `g_T^{(0)}(i) = 𝟏_{i=0}`). -/
noncomputable def poissonConvPMF (μ : ℝ≥0) (k i : ℕ) : ℝ :=
  (poissonMeasure (k • μ)).real {i}

theorem poissonConvPMF_def (μ : ℝ≥0) (k i : ℕ) :
    poissonConvPMF μ k i = (poissonMeasure (k • μ)).real {i} :=
  rfl

/-- `k`-fold Poisson CDF `G_T^{(k)}(i) = ∑_{j=0}^i g_T^{(k)}(j)`. -/
noncomputable def poissonConvCDF (μ : ℝ≥0) (k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i + 1), poissonConvPMF μ k j

theorem poissonConvCDF_def (μ : ℝ≥0) (k i : ℕ) :
    poissonConvCDF μ k i = ∑ j ∈ Finset.range (i + 1), poissonConvPMF μ k j :=
  rfl

/-- Nonnegativity of `poissonConvPMF μ k i`. -/
theorem poissonConvPMF_nonneg (μ : ℝ≥0) (k i : ℕ) : 0 ≤ poissonConvPMF μ k i :=
  measureReal_nonneg

/-- Nonnegativity of `poissonConvCDF μ k i`. -/
theorem poissonConvCDF_nonneg (μ : ℝ≥0) (k i : ℕ) : 0 ≤ poissonConvCDF μ k i :=
  Finset.sum_nonneg fun j _ ↦ poissonConvPMF_nonneg μ k j

@[simp]
theorem poissonConvCDF_zero (μ : ℝ≥0) (i : ℕ) : poissonConvCDF μ 0 i = 1 := by
  rw [poissonConvCDF_def, Finset.sum_range_succ']
  simp [poissonConvPMF_def, TauCeti.Probability.poissonMeasure_zero]

@[simp]
theorem poissonConvPMF_zero (μ : ℝ≥0) (i : ℕ) :
    poissonConvPMF μ 0 i = if i = 0 then 1 else 0 := by
  rw [poissonConvPMF_def, zero_smul, TauCeti.Probability.poissonMeasure_zero]
  split_ifs with hi
  · subst hi
    simp
  · rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton i)]
    simp [Set.indicator_of_notMem, Ne.symm hi]

/-- One-fold Poisson PMF `g_T^{(1)}(i) = P(Y = i)` for `Y ~ Poisson(μ)`. -/
theorem poissonConvPMF_one (μ : ℝ≥0) (i : ℕ) :
    poissonConvPMF μ 1 i = (poissonMeasure μ).real {i} := by
  rw [poissonConvPMF_def, one_smul]

/-- Convolution recurrence for `g_T^{(k + 1)}(i)`. -/
theorem poissonConvPMF_succ (μ : ℝ≥0) (k i : ℕ) :
    poissonConvPMF μ (k + 1) i =
      ∑ j ∈ Finset.range (i + 1), poissonConvPMF μ k j * poissonConvPMF μ 1 (i - j) := by
  simp_rw [poissonConvPMF_def, one_smul, poissonMeasure_real_singleton]
  have hsmul : (((k + 1) • μ : ℝ≥0) : ℝ) = (k : ℝ) * (μ : ℝ) + (μ : ℝ) := by
    simp [nsmul_eq_mul, add_mul]
  have hksmul : ((k • μ : ℝ≥0) : ℝ) = (k : ℝ) * (μ : ℝ) := by
    simp [nsmul_eq_mul]
  rw [hsmul]
  simp_rw [hksmul]
  rw [neg_add, Real.exp_add, add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : (i.choose j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ) =
      (Nat.factorial i : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hji
  have hjpos : (Nat.factorial j : ℝ) ≠ 0 := by positivity
  have hijpos : (Nat.factorial (i - j) : ℝ) ≠ 0 := by positivity
  have hipos : (Nat.factorial i : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← hfac]
  ring

/-- Summability of `k ↦ g_T^{(k)}(i)` for `0 < μ`. -/
theorem summable_poissonConvPMF {μ : ℝ≥0} (hμ : 0 < μ) (i : ℕ) :
    Summable (fun k : ℕ ↦ poissonConvPMF μ k i) := by
  have hμr : (0 : ℝ) < μ := hμ
  have htend := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (i + 2)).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hμr)
  have hev : ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) * (μ : ℝ)) ^ (i + 2) * Real.exp (-((k : ℝ) * (μ : ℝ))) ≤ 1 ∧ 1 ≤ k := by
    exact (htend.eventually (ge_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)
  rw [eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun k ↦ poissonConvPMF_nonneg μ (k + K) i) (fun k ↦ ?_)
    (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective K)).mul_left (1 / ((μ : ℝ) ^ 2 * (Nat.factorial i : ℝ))))
  obtain ⟨hbnd, hk1⟩ := hK (k + K) (Nat.le_add_left K k)
  rw [poissonConvPMF_def, poissonMeasure_real_singleton]
  have hkpos : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by positivity
  have hfacpos : (0 : ℝ) < (Nat.factorial i : ℝ) := by positivity
  have hsmul : (((k + K) • μ : ℝ≥0) : ℝ) = ((k + K : ℕ) : ℝ) * (μ : ℝ) := by
    simp [nsmul_eq_mul]
  rw [hsmul]
  have hmul : (((k + K : ℕ) : ℝ) * (μ : ℝ)) ^ (i + 2) *
      Real.exp (-(((k + K : ℕ) : ℝ) * (μ : ℝ))) =
      (((k + K : ℕ) : ℝ) ^ 2 * (μ : ℝ) ^ 2) *
        (Real.exp (-(((k + K : ℕ) : ℝ) * (μ : ℝ))) *
          (((k + K : ℕ) : ℝ) * (μ : ℝ)) ^ i) := by
    rw [pow_add]
    ring
  dsimp only [Function.comp_def]
  have hrhs : (1 / ((μ : ℝ) ^ 2 * (Nat.factorial i : ℝ))) * (1 / ((k + K : ℕ) : ℝ) ^ 2) =
      1 / (((k + K : ℕ) : ℝ) ^ 2 * (μ : ℝ) ^ 2 * (Nat.factorial i : ℝ)) := by
    ring
  rw [hrhs, div_le_div_iff₀ hfacpos (by positivity)]
  calc Real.exp (-(((k + K : ℕ) : ℝ) * (μ : ℝ))) * (((k + K : ℕ) : ℝ) * (μ : ℝ)) ^ i *
        (((k + K : ℕ) : ℝ) ^ 2 * (μ : ℝ) ^ 2 * (Nat.factorial i : ℝ))
      = ((((k + K : ℕ) : ℝ) * (μ : ℝ)) ^ (i + 2) *
          Real.exp (-(((k + K : ℕ) : ℝ) * (μ : ℝ)))) * (Nat.factorial i : ℝ) := by
        rw [hmul]
        ring
    _ ≤ 1 * (Nat.factorial i : ℝ) := mul_le_mul_of_nonneg_right hbnd hfacpos.le

/-- Summability of `k ↦ G_T^{(k)}(i)` for `0 < μ`. -/
theorem summable_poissonConvCDF {μ : ℝ≥0} (hμ : 0 < μ) (i : ℕ) :
    Summable (fun k : ℕ ↦ poissonConvCDF μ k i) :=
  summable_sum fun j _ ↦ summable_poissonConvPMF hμ j

/-- Poisson renewal mass function `m_{g_T}(i) = ∑_{k=0}^∞ g_T^{(k)}(i)`. -/
noncomputable def poissonRenewalMass (μ : ℝ≥0) (i : ℕ) : ℝ :=
  ∑' k : ℕ, poissonConvPMF μ k i

theorem poissonRenewalMass_def (μ : ℝ≥0) (i : ℕ) :
    poissonRenewalMass μ i = ∑' k : ℕ, poissonConvPMF μ k i :=
  rfl

/-- Poisson renewal function `M_{G_T}(i) = ∑_{k=0}^∞ G_T^{(k)}(i)`. -/
noncomputable def poissonRenewalFunc (μ : ℝ≥0) (i : ℕ) : ℝ :=
  ∑' k : ℕ, poissonConvCDF μ k i

theorem poissonRenewalFunc_def (μ : ℝ≥0) (i : ℕ) :
    poissonRenewalFunc μ i = ∑' k : ℕ, poissonConvCDF μ k i :=
  rfl

/-- Exact identity `M_{G_T}(i) = ∑_{j=0}^i m_{g_T}(j)` for `0 < μ`. -/
theorem poissonRenewalFunc_eq_sum_mass {μ : ℝ≥0} (hμ : 0 < μ) (i : ℕ) :
    poissonRenewalFunc μ i = ∑ j ∈ Finset.range (i + 1), poissonRenewalMass μ j := by
  rw [poissonRenewalFunc_def]
  simp_rw [poissonRenewalMass_def, poissonConvCDF_def]
  exact Summable.tsum_finsetSum fun j _ ↦ summable_poissonConvPMF hμ j

/-- Lower bound `1 ≤ M_{G_T}(i)` for `0 < μ`. -/
theorem one_le_poissonRenewalFunc {μ : ℝ≥0} (hμ : 0 < μ) (i : ℕ) :
    1 ≤ poissonRenewalFunc μ i := by
  rw [poissonRenewalFunc_def]
  calc (1 : ℝ) = poissonConvCDF μ 0 i := (poissonConvCDF_zero μ i).symm
    _ ≤ ∑' k : ℕ, poissonConvCDF μ k i :=
      (summable_poissonConvCDF hμ i).le_tsum 0 fun k _ ↦ poissonConvCDF_nonneg μ k i

/-- Strict positivity `0 < M_{G_T}(i)` for `0 < μ`. -/
theorem poissonRenewalFunc_pos {μ : ℝ≥0} (hμ : 0 < μ) (i : ℕ) :
    0 < poissonRenewalFunc μ i :=
  lt_of_lt_of_le zero_lt_one (one_le_poissonRenewalFunc hμ i)

end

end Papers.arxiv_2012_02392
