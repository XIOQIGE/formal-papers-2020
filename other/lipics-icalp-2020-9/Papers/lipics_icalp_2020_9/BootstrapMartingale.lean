module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Bassilakis, Andrew Drucker, Mika Göös,
   Lunjia Hu, Weiyun Ma, and Li-Yang Tan, "The Power of Many Samples in Query Complexity",
   lipics-icalp-2020-9, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2020_9.ErrorReduction
public import Papers.lipics_icalp_2020_9.LikelihoodBooster
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bootstrapping Overall Boosters to Uniform Boosters and Theorem 1.2 (Section 4)

This module formalizes Section 4 of the paper and derives the headline equivalence
`Corr(f) = Θ(R(f))` (**Theorem 1.2**):

- **Lemma 4.4** (`lemma_4_4_log_ineq`): for `M ≥ 0` and `t ∈ (0, e^M]`,
  `t * log t - (t - 1) ≥ (1 / (M + 2)) * t * (log t)^2`.
- **Lemma 4.2** (`lemma_4_2_submartingale`): the truncated log-likelihood ratio (`TLLR` / `OTLLR`)
  is a submartingale with one-step conditional drift at least `0.001` times its conditional
  second moment on every unsettled query.
- **Lemma 4.3** (`lemma_4_3_phase_progress`): each bootstrapping phase increases the progress
  potential `P = S + OTLLR` by at least `0.001` in conditional expectation.
- **Theorem 4.1** (`theorem_4_1_bootstrap_uniform`): given depth-`L` `(0.1, 25)`-overall
  likelihood boosters for every distribution pair `(d0^k, d1^k)`, there exists a depth-`O(K * L)`
  `(0.1, 0.1, 100)`-uniform likelihood booster for `(d0^K, d1^K)` whenever
  `K ≥ 1000 * k * (|A| + 1)^n`.
- **Theorem 1.2** (`theorem_1_2_corr_eq_theta_randomized`, `theorem_1_2_total`):
  `Corr_{1/3}(f) = Θ(R_{1/3}(f))` for every partial or total Boolean function `f`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9

/-! ## Helper Inequality (Lemma 4.4) -/

/-- **Lemma 4.4**: For all `M ≥ 0` and `t ∈ (0, e^M]`,
`t * log t - (t - 1) ≥ (1 / (M + 2)) * t * (log t)^2`. -/
theorem lemma_4_4_log_ineq {M t : ℝ} (hM : 0 ≤ M) (ht0 : 0 < t) (htM : t ≤ Real.exp M) :
    (1 / (M + 2)) * (t * (Real.log t) ^ 2) ≤ t * Real.log t - (t - 1) := by
  let h : ℝ → ℝ := fun x =>
    x * Real.log x - (x - 1) - (1 / (M + 2)) * (x * (Real.log x) ^ 2)
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt h ((1 - (Real.log x + 2) / (M + 2)) * Real.log x) x := by
    intro x hx
    have hne : x ≠ 0 := hx.ne'
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hne
    have h1 : HasDerivAt (fun y => y * Real.log y) (Real.log x + 1) x := by
      have hm := (hasDerivAt_id' x).mul hlog
      convert hm using 1
      field_simp [hne]
    have h2 : HasDerivAt (fun y => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have hlog2 : HasDerivAt (fun y => (Real.log y) ^ 2) (2 * Real.log x * x⁻¹) x := by
      convert hlog.pow 2 using 1
      norm_num
    have h3 : HasDerivAt (fun y => y * (Real.log y) ^ 2)
        ((Real.log x) ^ 2 + 2 * Real.log x) x := by
      have hm := (hasDerivAt_id' x).mul hlog2
      convert hm using 1
      field_simp [hne]
    have hcomb := (h1.sub h2).sub (h3.const_mul (1 / (M + 2)))
    convert hcomb using 1
    have hMpos : M + 2 ≠ 0 := by linarith
    field_simp
    ring
  have h1val : h 1 = 0 := by simp [h]
  have hgoal : 0 ≤ h t := by
    rcases le_or_gt 1 t with h1t | ht1
    · have hmono : MonotoneOn h (Set.Icc 1 (Real.exp M)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (Real.exp M)) ?_ ?_ ?_
        · intro x hx
          exact (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := by linarith [hx.1]
          rw [(hderiv x hxpos).deriv]
          have hlog_ge : 0 ≤ Real.log x := Real.log_nonneg hx.1.le
          have hlog_le : Real.log x ≤ M := by
            rw [← Real.log_exp M]
            exact Real.log_le_log hxpos hx.2.le
          have hfac : 0 ≤ 1 - (Real.log x + 2) / (M + 2) := by
            rw [sub_nonneg, div_le_one (by linarith)]
            linarith
          exact mul_nonneg hfac hlog_ge
      have h1mem : (1 : ℝ) ∈ Set.Icc 1 (Real.exp M) := ⟨le_rfl, Real.one_le_exp hM⟩
      have htmem : t ∈ Set.Icc 1 (Real.exp M) := ⟨h1t, htM⟩
      simpa [h1val] using hmono h1mem htmem h1t
    · have hanti : AntitoneOn h (Set.Icc t 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t 1) ?_ ?_ ?_
        · intro x hx
          exact (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hxpos : 0 < x := by linarith [hx.1]
          rw [(hderiv x hxpos).deriv]
          have hlog_le0 : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx.2.le
          have hfac : 0 ≤ 1 - (Real.log x + 2) / (M + 2) := by
            rw [sub_nonneg, div_le_one (by linarith)]
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos hfac hlog_le0
      have h1mem : (1 : ℝ) ∈ Set.Icc t 1 := ⟨ht1.le, le_rfl⟩
      have htmem : t ∈ Set.Icc t 1 := ⟨le_rfl, ht1.le⟩
      simpa [h1val] using hanti htmem h1mem ht1.le
  dsimp [h] at hgoal
  linarith

/-! ## Settled Samples, Conditional Distributions, and TLLR / OTLLR / Progress -/

/-- Sample partial assignment `ρ` is unsettled when both `d0(ρ), d1(ρ) > 0` and
`e^(-100) ≤ d1(ρ) / d0(ρ) ≤ e^100`. -/
@[expose] def IsUnsettled {n : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) : Prop :=
  0 < PartialAssign.mass d0 ρ ∧
  0 < PartialAssign.mass d1 ρ ∧
  Real.exp (-100) * PartialAssign.mass d0 ρ ≤ PartialAssign.mass d1 ρ ∧
  PartialAssign.mass d1 ρ ≤ Real.exp 100 * PartialAssign.mass d0 ρ

/-- Sample partial assignment `ρ` is settled when it is not unsettled. -/
@[expose] def IsSettled {n : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) : Prop :=
  ¬ IsUnsettled d0 d1 ρ

/-- Truncated log-likelihood ratio `TLLR(ρ)` (Section 4.2): equals `log (d1(ρ) / d0(ρ))` when
`ρ` is unsettled, and `500` when `ρ` is settled. -/
@[expose] noncomputable def tllr {n : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) : ℝ := by
  classical
  exact if IsUnsettled d0 d1 ρ then
    Real.log (PartialAssign.mass d1 ρ / PartialAssign.mass d0 ρ)
  else 500

theorem tllr_of_unsettled {n : ℕ} {A : Type*} {d0 d1 : PMF (Fin n → A)}
    {ρ : PartialAssign (Fin n) A} (h : IsUnsettled d0 d1 ρ) :
    tllr d0 d1 ρ = Real.log (PartialAssign.mass d1 ρ / PartialAssign.mass d0 ρ) := by
  classical
  unfold tllr
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem tllr_of_settled {n : ℕ} {A : Type*} {d0 d1 : PMF (Fin n → A)}
    {ρ : PartialAssign (Fin n) A} (h : IsSettled d0 d1 ρ) :
    tllr d0 d1 ρ = 500 := by
  classical
  unfold tllr
  exact ite_eq_right h

theorem neg_100_le_tllr {n : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) : -100 ≤ tllr d0 d1 ρ := by
  by_cases h : IsUnsettled d0 d1 ρ
  · rw [tllr_of_unsettled h]
    have hdiv : Real.exp (-100) ≤ PartialAssign.mass d1 ρ / PartialAssign.mass d0 ρ := by
      rw [le_div_iff₀ h.1]; exact h.2.2.1
    have hlog := Real.log_le_log (Real.exp_pos _) hdiv
    rwa [Real.log_exp] at hlog
  · rw [tllr_of_settled h]; norm_num

theorem tllr_le_100_of_unsettled {n : ℕ} {A : Type*} {d0 d1 : PMF (Fin n → A)}
    {ρ : PartialAssign (Fin n) A} (h : IsUnsettled d0 d1 ρ) :
    tllr d0 d1 ρ ≤ 100 := by
  rw [tllr_of_unsettled h]
  have hdiv : PartialAssign.mass d1 ρ / PartialAssign.mass d0 ρ ≤ Real.exp 100 := by
    rw [div_le_iff₀ h.1]; exact h.2.2.2
  have hlog := Real.log_le_log (div_pos h.2.1 h.1) hdiv
  rwa [Real.log_exp] at hlog

theorem tllr_le_500 {n : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) : tllr d0 d1 ρ ≤ 500 := by
  by_cases h : IsUnsettled d0 d1 ρ
  · exact (tllr_le_100_of_unsettled h).trans (by norm_num)
  · rw [tllr_of_settled h]

@[simp] theorem tllr_empty {n : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A)) :
    tllr d0 d1 PartialAssign.empty = 0 := by
  have hun : IsUnsettled d0 d1 PartialAssign.empty := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp only [PartialAssign.mass_empty, mul_one]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    · simp only [PartialAssign.mass_empty, mul_one]
      exact Real.one_le_exp (by norm_num)
  rw [tllr_of_unsettled hun]
  simp

/-- Overall truncated log-likelihood ratio `OTLLR(v) = ∑_j TLLR(v_j)`. -/
@[expose] noncomputable def otllr {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) : ℝ :=
  ∑ j : Fin K, tllr d0 d1 (v j)

/-- Number of settled samples `S(v)` at state `v`. -/
@[expose] noncomputable def settledCount {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) : ℕ :=
  Set.ncard {j : Fin K | IsSettled d0 d1 (v j)}

/-- Progress potential `P(v) = S(v) + OTLLR(v)`. -/
@[expose] noncomputable def progress {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) : ℝ :=
  (settledCount d0 d1 v : ℝ) + otllr d0 d1 v

theorem settledCount_le {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) : settledCount d0 d1 v ≤ K := by
  classical
  unfold settledCount
  have hcard : Set.ncard {j : Fin K | IsSettled d0 d1 (v j)} =
      (Finset.univ.filter fun j : Fin K => IsSettled d0 d1 (v j)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext j; simp
  rw [hcard]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem progress_le {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) : progress d0 d1 v ≤ 501 * (K : ℝ) := by
  unfold progress otllr
  have h1 : (settledCount d0 d1 v : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (settledCount_le d0 d1 v)
  have h2 : ∑ j : Fin K, tllr d0 d1 (v j) ≤ 500 * (K : ℝ) := by
    calc ∑ j : Fin K, tllr d0 d1 (v j)
        ≤ ∑ _j : Fin K, (500 : ℝ) := Finset.sum_le_sum fun j _ => tllr_le_500 d0 d1 (v j)
      _ = 500 * (K : ℝ) := by simp [mul_comm]
  linarith

@[simp] theorem progress_empty {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A)) :
    progress d0 d1 (fun _ : Fin K => PartialAssign.empty) = 0 := by
  classical
  have hun : IsUnsettled d0 d1 (PartialAssign.empty : PartialAssign (Fin n) A) := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp only [PartialAssign.mass_empty, mul_one]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    · simp only [PartialAssign.mass_empty, mul_one]
      exact Real.one_le_exp (by norm_num)
  have hsc : settledCount d0 d1 (fun _ : Fin K => PartialAssign.empty) = 0 := by
    unfold settledCount
    have hemp : {j : Fin K | IsSettled d0 d1 (PartialAssign.empty : PartialAssign (Fin n) A)} =
        ∅ := by
      ext j; simp [IsSettled, hun]
    rw [hemp, Set.ncard_empty]
  simp [progress, otllr, hsc]

/-- Conditional distribution `d|_ρ` on inputs agreeing with `ρ` (when `mass d ρ > 0`). -/
noncomputable def condDist {n : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (hpos : 0 < PartialAssign.mass d ρ) : PMF (Fin n → A) := by
  classical
  refine PMF.ofFintype
    (fun x => if ρ.Agrees x then ENNReal.ofReal ((d x).toReal / PartialAssign.mass d ρ) else 0) ?_
  have hsum : ∑ x : Fin n → A,
      (if ρ.Agrees x then (d x).toReal / PartialAssign.mass d ρ else 0) = 1 := by
    have : (∑ x : Fin n → A, if ρ.Agrees x then (d x).toReal / PartialAssign.mass d ρ else 0) =
        (∑ x : Fin n → A, if ρ.Agrees x then (d x).toReal else 0) / PartialAssign.mass d ρ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [this, ← PartialAssign.mass_eq_sum, div_self hpos.ne']
  have hof : ∑ x : Fin n → A,
      (if ρ.Agrees x then ENNReal.ofReal ((d x).toReal / PartialAssign.mass d ρ) else 0) =
      ENNReal.ofReal (∑ x : Fin n → A,
        if ρ.Agrees x then (d x).toReal / PartialAssign.mass d ρ else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => by
      split_ifs
      · exact div_nonneg ENNReal.toReal_nonneg hpos.le
      · exact le_rfl]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hof, hsum, ENNReal.ofReal_one]

theorem condDist_apply_toReal {n : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (hpos : 0 < PartialAssign.mass d ρ) (x : Fin n → A)
    [Decidable (ρ.Agrees x)] :
    (condDist d ρ hpos x).toReal =
      if ρ.Agrees x then (d x).toReal / PartialAssign.mass d ρ else 0 := by
  classical
  unfold condDist
  rw [PMF.ofFintype_apply]
  by_cases hx : ρ.Agrees x
  · simp only [hx, ↓reduceIte]
    exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le)
  · simp [hx]

theorem condDist_support_subset {n : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (hpos : 0 < PartialAssign.mass d ρ) {x : Fin n → A}
    (hx : x ∈ (condDist d ρ hpos).support) : x ∈ d.support ∧ ρ.Agrees x := by
  classical
  have hne : (condDist d ρ hpos x).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (PMF.apply_ne_top _ _)).ne'
  rw [condDist_apply_toReal] at hne
  by_cases hag : ρ.Agrees x
  · refine ⟨?_, hag⟩
    simp only [hag, ↓reduceIte] at hne
    have hdx : (d x).toReal ≠ 0 := fun h => hne (by simp [h])
    exact (PMF.mem_support_iff _ _).mpr fun h0 => hdx (by simp [h0])
  · simp [hag] at hne

/-- Mass of a refinement `ρ'` under `condDist d ρ` when `ρ'` agrees with `ρ` (i.e., `ρ'.Agrees x →
ρ.Agrees x`). -/
theorem mass_condDist {n : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (ρ ρ' : PartialAssign (Fin n) A) (hpos : 0 < PartialAssign.mass d ρ)
    (href : ∀ x, ρ'.Agrees x → ρ.Agrees x) :
    PartialAssign.mass (condDist d ρ hpos) ρ' =
      PartialAssign.mass d ρ' / PartialAssign.mass d ρ := by
  classical
  rw [PartialAssign.mass_eq_sum, PartialAssign.mass_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [condDist_apply_toReal]
  by_cases hx' : ρ'.Agrees x
  · simp [hx', href x hx']
  · simp [hx']

/-- Querying a single coordinate `i` of `x ∼ d|_ρ` gives outcome `s` with probability
`d(ρ[i ↦ s]) / d(ρ)`. -/
noncomputable def outcomeProb {n : ℕ} {A : Type*} (d : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (i : Fin n) (s : A) : ℝ :=
  PartialAssign.mass d (Function.update ρ i (some s)) / PartialAssign.mass d ρ

/-- One-step conditional expected change `Δ(ρ, i) = E[TLLR(ρ[i ↦ s]) - TLLR(ρ)]` under `d1|_ρ`. -/
noncomputable def oneStepDrift {n : ℕ} {A : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (i : Fin n) : ℝ :=
  match ρ i with
  | some _ => 0
  | none =>
      ∑ s : A, outcomeProb d1 ρ i s *
        (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ)

/-- One-step conditional second moment `E[(TLLR(ρ[i ↦ s]) - TLLR(ρ))^2]` under `d1|_ρ`. -/
noncomputable def oneStepSecondMoment {n : ℕ} {A : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (i : Fin n) : ℝ :=
  match ρ i with
  | some _ => 0
  | none =>
      ∑ s : A, outcomeProb d1 ρ i s *
        (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ) ^ 2

/-- One-step conditional variance `Δ₂(ρ, i) = E[(W - Δ)^2]` under `d1|_ρ`. -/
noncomputable def oneStepVar {n : ℕ} {A : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (i : Fin n) : ℝ :=
  match ρ i with
  | some _ => 0
  | none =>
      ∑ s : A, outcomeProb d1 ρ i s *
        (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ - oneStepDrift d0 d1 ρ i) ^ 2

theorem sum_outcomeProb {n : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (i : Fin n) (hnone : ρ i = none)
    (hpos : 0 < PartialAssign.mass d ρ) :
    ∑ s : A, outcomeProb d ρ i s = 1 := by
  unfold outcomeProb
  rw [← Finset.sum_div, PartialAssign.sum_mass_update d ρ i hnone, div_self hpos.ne']

theorem outcomeProb_nonneg {n : ℕ} {A : Type*} (d : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (i : Fin n) (s : A) :
    0 ≤ outcomeProb d ρ i s :=
  div_nonneg (PartialAssign.mass_nonneg _ _) (PartialAssign.mass_nonneg _ _)

theorem oneStepVar_le_secondMoment {n : ℕ} {A : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A))
    (ρ : PartialAssign (Fin n) A) (i : Fin n) (hpos : 0 < PartialAssign.mass d1 ρ) :
    oneStepVar d0 d1 ρ i ≤ oneStepSecondMoment d0 d1 ρ i := by
  unfold oneStepVar oneStepSecondMoment
  cases hρi : ρ i with
  | some _ => exact le_rfl
  | none =>
    have hsum1 : ∑ s : A, outcomeProb d1 ρ i s = 1 := sum_outcomeProb d1 ρ i hρi hpos
    have hdrift : oneStepDrift d0 d1 ρ i =
        ∑ s : A, outcomeProb d1 ρ i s *
          (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ) := by
      simp [oneStepDrift, hρi]
    set μ := oneStepDrift d0 d1 ρ i
    have hexpand :
        (∑ s : A, outcomeProb d1 ρ i s *
          (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ - μ) ^ 2) =
        (∑ s : A, outcomeProb d1 ρ i s *
          (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ) ^ 2) - μ ^ 2 := by
      have hterm (s : A) :
          outcomeProb d1 ρ i s *
            (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ - μ) ^ 2 =
          outcomeProb d1 ρ i s *
            (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ) ^ 2 -
          2 * μ * (outcomeProb d1 ρ i s *
            (tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ)) +
          outcomeProb d1 ρ i s * μ ^ 2 := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hsum1, ← hdrift]
      ring
    rw [hexpand]
    nlinarith [sq_nonneg μ]

/-! ## Submartingale Property of TLLR / OTLLR (Lemma 4.2) -/

/-- **Lemma 4.2 (Submartingale inequality)**: For any unsettled partial assignment `ρ` and any
coordinate `i`, the conditional expected drift `E[Δ]` under `d1|_ρ` satisfies
`E[Δ] ≥ 0.001 * E[Δ^2] ≥ 0`. -/
theorem lemma_4_2_submartingale {n : ℕ} {A : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (ρ : PartialAssign (Fin n) A) (i : Fin n)
    (hun : IsUnsettled d0 d1 ρ) :
    (1 / 1000 : ℝ) * oneStepSecondMoment d0 d1 ρ i ≤ oneStepDrift d0 d1 ρ i ∧
      0 ≤ oneStepSecondMoment d0 d1 ρ i := by
  classical
  have hsec_nn : 0 ≤ oneStepSecondMoment d0 d1 ρ i := by
    unfold oneStepSecondMoment
    cases ρ i with
    | some _ => exact le_rfl
    | none => exact Finset.sum_nonneg fun s _ =>
        mul_nonneg (outcomeProb_nonneg d1 ρ i s) (sq_nonneg _)
  refine ⟨?_, hsec_nn⟩
  unfold oneStepDrift oneStepSecondMoment
  cases hρi : ρ i with
  | some _ => norm_num
  | none =>
    let W (s : A) : ℝ := tllr d0 d1 (Function.update ρ i (some s)) - tllr d0 d1 ρ
    let p0 (s : A) : ℝ := outcomeProb d0 ρ i s
    let p1 (s : A) : ℝ := outcomeProb d1 ρ i s
    let H : Finset A := Finset.univ.filter fun s => IsSettled d0 d1 (Function.update ρ i (some s))
    let U : Finset A := Finset.univ.filter fun s =>
      IsUnsettled d0 d1 (Function.update ρ i (some s))
    have hdisj : Disjoint H U := Finset.disjoint_filter.mpr fun s _ hs hu => hs hu
    have hunion : H ∪ U = Finset.univ := by
      ext s
      simp only [H, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact or_comm.mp (em _)
    have hsum_p0 : ∑ s : A, p0 s = 1 := sum_outcomeProb d0 ρ i hρi hun.1
    have hsum_p1 : ∑ s : A, p1 s = 1 := sum_outcomeProb d1 ρ i hρi hun.2.1
    have htllr_lo : -100 ≤ tllr d0 d1 ρ := neg_100_le_tllr d0 d1 ρ
    have htllr_hi : tllr d0 d1 ρ ≤ 100 := tllr_le_100_of_unsettled hun
    -- On settled outcomes `s ∈ H`, `W s ∈ [400, 600]`.
    have hH_ge : ∀ s ∈ H, 400 ≤ W s := by
      intro s hs
      have hset : IsSettled d0 d1 (Function.update ρ i (some s)) := (Finset.mem_filter.mp hs).2
      dsimp [W]
      rw [tllr_of_settled hset]
      linarith
    have hH_sq : ∀ s ∈ H, (1 / 1000 : ℝ) * (W s) ^ 2 ≤ 399 := by
      intro s hs
      have hset : IsSettled d0 d1 (Function.update ρ i (some s)) := (Finset.mem_filter.mp hs).2
      dsimp [W]
      rw [tllr_of_settled hset]
      nlinarith
    -- On unsettled outcomes `s ∈ U`, `W s = log (p1 s / p0 s) ∈ [-200, 200]`, apply Lemma 4.4.
    have hU_bound : ∀ s ∈ U,
        p1 s - p0 s + (1 / 400 : ℝ) * (p1 s * (W s) ^ 2) ≤ p1 s * W s := by
      intro s hs
      have hus : IsUnsettled d0 d1 (Function.update ρ i (some s)) := (Finset.mem_filter.mp hs).2
      have hp0_pos : 0 < p0 s := div_pos hus.1 hun.1
      have hp1_pos : 0 < p1 s := div_pos hus.2.1 hun.2.1
      have hW_eq : W s = Real.log (p1 s / p0 s) := by
        rw [Real.log_div hp1_pos.ne' hp0_pos.ne']
        dsimp [W, p0, p1, outcomeProb]
        rw [tllr_of_unsettled hus, tllr_of_unsettled hun,
          Real.log_div hus.2.1.ne' hus.1.ne', Real.log_div hun.2.1.ne' hun.1.ne',
          Real.log_div hus.2.1.ne' hun.2.1.ne', Real.log_div hus.1.ne' hun.1.ne']
        ring
      have hW_le : W s ≤ 200 := by
        dsimp [W]
        linarith [tllr_le_100_of_unsettled hus]
      have hratio_le : p1 s / p0 s ≤ Real.exp 200 := by
        rw [← Real.exp_log (div_pos hp1_pos hp0_pos), ← hW_eq]
        exact Real.exp_le_exp.mpr hW_le
      have h44 := lemma_4_4_log_ineq (M := 200) (t := p1 s / p0 s) (by norm_num)
        (div_pos hp1_pos hp0_pos) hratio_le
      have h44' : (1 / 400 : ℝ) * ((p1 s / p0 s) * (W s) ^ 2) ≤
          (p1 s / p0 s) * W s - (p1 s / p0 s - 1) := by
        rw [← hW_eq] at h44
        have hnn : 0 ≤ (p1 s / p0 s) * (W s) ^ 2 := by positivity
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left h44' hp0_pos.le
      have hsimp1 : p0 s * ((1 / 400 : ℝ) * ((p1 s / p0 s) * (W s) ^ 2)) =
          (1 / 400 : ℝ) * (p1 s * (W s) ^ 2) := by
        field_simp [hp0_pos.ne']
      have hsimp2 : p0 s * ((p1 s / p0 s) * W s - (p1 s / p0 s - 1)) =
          p1 s * W s - (p1 s - p0 s) := by
        field_simp [hp0_pos.ne']
      rw [hsimp1, hsimp2] at hmul
      linarith
    have hp0_U_le : ∑ s ∈ U, p0 s ≤ 1 := by
      calc ∑ s ∈ U, p0 s ≤ ∑ s : A, p0 s :=
            Finset.sum_le_univ_sum_of_nonneg fun s => outcomeProb_nonneg d0 ρ i s
        _ = 1 := hsum_p0
    have hp1_split : ∑ s ∈ H, p1 s + ∑ s ∈ U, p1 s = 1 := by
      rw [← Finset.sum_union hdisj, hunion]; exact hsum_p1
    have hW_split : ∑ s : A, p1 s * W s = ∑ s ∈ H, p1 s * W s + ∑ s ∈ U, p1 s * W s := by
      rw [← Finset.sum_union hdisj, hunion]
    have hW2_split :
        ∑ s : A, p1 s * (W s) ^ 2 = ∑ s ∈ H, p1 s * (W s) ^ 2 + ∑ s ∈ U, p1 s * (W s) ^ 2 := by
      rw [← Finset.sum_union hdisj, hunion]
    have hH_sum : 400 * ∑ s ∈ H, p1 s ≤ ∑ s ∈ H, p1 s * W s := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s hs => by
        have := mul_le_mul_of_nonneg_left (hH_ge s hs) (outcomeProb_nonneg d1 ρ i s)
        linarith
    have hH_sq_sum : (1 / 1000 : ℝ) * ∑ s ∈ H, p1 s * (W s) ^ 2 ≤ 399 * ∑ s ∈ H, p1 s := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun s hs => by
        have := mul_le_mul_of_nonneg_left (hH_sq s hs) (outcomeProb_nonneg d1 ρ i s)
        linarith
    have hU_sum : (∑ s ∈ U, p1 s) - (∑ s ∈ U, p0 s) +
        (1 / 400 : ℝ) * ∑ s ∈ U, p1 s * (W s) ^ 2 ≤ ∑ s ∈ U, p1 s * W s := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s hs => hU_bound s hs
    have hU_sq_nn : 0 ≤ ∑ s ∈ U, p1 s * (W s) ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (outcomeProb_nonneg d1 ρ i s) (sq_nonneg _)
    change (1 / 1000 : ℝ) * ∑ s : A, p1 s * (W s) ^ 2 ≤ ∑ s : A, p1 s * W s
    rw [hW_split, hW2_split]
    linarith

/-! ## Multi-Sample Tree States, Conditional Product Expectations, and Martingale Identities -/

/-- Product partial assignment on `Fin K × Fin n` viewed as a tuple of per-sample states. -/
@[expose] def stateToAssign {n K : ℕ} {A : Type*} (v : Fin K → PartialAssign (Fin n) A) :
    PartialAssign (Fin K × Fin n) A :=
  fun p => v p.1 p.2

/-- Update sample `j`'s partial assignment at coordinate `i` with `some s`. -/
@[expose] def updateState {n K : ℕ} {A : Type*} (v : Fin K → PartialAssign (Fin n) A)
    (j : Fin K) (i : Fin n) (s : A) : Fin K → PartialAssign (Fin n) A :=
  Function.update v j (Function.update (v j) i (some s))

/-- Final per-sample partial assignment reached by running `t` from initial state `v` on `x`. -/
@[expose] def finalState {n K : ℕ} {A β : Type*} :
    AlphabetDecisionTree (Fin K × Fin n) A β →
      (Fin K → PartialAssign (Fin n) A) → (Fin K × Fin n → A) →
        Fin K → PartialAssign (Fin n) A
  | .leaf _, v, _ => v
  | .node (j, i) ch, v, x => finalState (ch (x (j, i))) (updateState v j i (x (j, i))) x

theorem finalState_eq_leafAssignFrom {n K : ℕ} {A β : Type*}
    (t : AlphabetDecisionTree (Fin K × Fin n) A β)
    (v : Fin K → PartialAssign (Fin n) A) (x : Fin K × Fin n → A) :
    stateToAssign (finalState t v x) = t.leafAssignFrom (stateToAssign v) x := by
  induction t generalizing v with
  | leaf _ => rfl
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    simp only [finalState, AlphabetDecisionTree.leafAssignFrom_node]
    have hupd : stateToAssign (updateState v j i (x (j, i))) =
        Function.update (stateToAssign v) (j, i) (some (x (j, i))) := by
      funext ⟨j', i'⟩
      by_cases hj : j' = j
      · subst hj
        by_cases hi : i' = i
        · subst hi; simp [stateToAssign, updateState]
        · have hne : (j', i') ≠ (j', i) := fun h => hi (congrArg Prod.snd h)
          simp [stateToAssign, updateState, hi, hne]
      · have hne : (j', i') ≠ (j, i) := fun h => hj (congrArg Prod.fst h)
        simp [stateToAssign, updateState, hj, hne]
    rw [← hupd]
    exact ih (x (j, i)) (updateState v j i (x (j, i)))

/-- Predicate that a tree `t` starting from state `v` never queries a settled sample. -/
@[expose] def NeverQueriesSettled {n K : ℕ} {A β : Type*} (d0 d1 : PMF (Fin n → A)) :
    AlphabetDecisionTree (Fin K × Fin n) A β → (Fin K → PartialAssign (Fin n) A) → Prop
  | .leaf _, _ => True
  | .node (j, i) ch, v =>
      IsUnsettled d0 d1 (v j) ∧
        ∀ s : A, NeverQueriesSettled d0 d1 (ch s) (updateState v j i s)

/-- Cumulative one-step conditional drift along `x`'s path in `t`. -/
noncomputable def driftSum {n K : ℕ} {A β : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A)) :
    AlphabetDecisionTree (Fin K × Fin n) A β →
      (Fin K → PartialAssign (Fin n) A) → (Fin K × Fin n → A) → ℝ
  | .leaf _, _, _ => 0
  | .node (j, i) ch, v, x =>
      oneStepDrift d0 d1 (v j) i +
        driftSum d0 d1 (ch (x (j, i))) (updateState v j i (x (j, i))) x

/-- Cumulative one-step conditional variance along `x`'s path in `t`. -/
noncomputable def varSum {n K : ℕ} {A β : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A)) :
    AlphabetDecisionTree (Fin K × Fin n) A β →
      (Fin K → PartialAssign (Fin n) A) → (Fin K × Fin n → A) → ℝ
  | .leaf _, _, _ => 0
  | .node (j, i) ch, v, x =>
      oneStepVar d0 d1 (v j) i +
        varSum d0 d1 (ch (x (j, i))) (updateState v j i (x (j, i))) x

theorem driftSum_nonneg_and_varSum_le {n K : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (t : AlphabetDecisionTree (Fin K × Fin n) A β)
    (v : Fin K → PartialAssign (Fin n) A) (hnqs : NeverQueriesSettled d0 d1 t v)
    (x : Fin K × Fin n → A) :
    0 ≤ driftSum d0 d1 t v x ∧ (1 / 1000 : ℝ) * varSum d0 d1 t v x ≤ driftSum d0 d1 t v x := by
  induction t generalizing v with
  | leaf _ => simp [driftSum, varSum]
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    rcases hnqs with ⟨hun, hch⟩
    have h42 := lemma_4_2_submartingale d0 d1 (v j) i hun
    have hvar_le := oneStepVar_le_secondMoment d0 d1 (v j) i hun.2.1
    have hsub := ih (x (j, i)) (updateState v j i (x (j, i))) (hch (x (j, i)))
    simp only [driftSum, varSum]
    constructor <;> linarith

/-- Conditional product distribution `∏ j, d|_v_j` on `Fin K × Fin n → A` when every sample has
positive mass under `d`. -/
noncomputable def condProd {n K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d (v j)) : PMF (Fin K × Fin n → A) :=
  (Cslib.Probability.PMF.pi fun j : Fin K => condDist d (v j) (hpos j)).map Function.uncurry

theorem condProd_apply_toReal {n K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d (v j))
    (x : Fin K × Fin n → A) :
    (condProd d v hpos x).toReal =
      ∏ j : Fin K, (condDist d (v j) (hpos j) (fun i => x (j, i))).toReal := by
  unfold condProd
  rw [PMF.map_apply, tsum_eq_single (Function.curry x)]
  · simp only [Function.uncurry_curry, ↓reduceIte, Cslib.Probability.PMF.pi_apply,
      ENNReal.toReal_prod]
    rfl
  · intro y hy
    exact ite_eq_right fun h => hy (by rw [h]; rfl)

theorem condProd_empty {n K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A)) :
    condProd d (fun _ : Fin K => PartialAssign.empty) (fun _ => by simp) = sampleProd d K := by
  classical
  ext x
  have hreal : (condProd d (fun _ : Fin K => PartialAssign.empty) (fun _ => by simp) x).toReal =
      (sampleProd d K x).toReal := by
    rw [condProd_apply_toReal, sampleProd_apply_toReal]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [condDist_apply_toReal]
    simp
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hreal

/-- Expectation of `F` under `condProd d v hpos`. -/
@[expose] noncomputable def condExp {n K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d (v j))
    (F : (Fin K × Fin n → A) → ℝ) : ℝ :=
  ∑ x : Fin K × Fin n → A, (condProd d v hpos x).toReal * F x

/-- Conditioning `condExp` on the outcome `s = x (j, i)` of an unassigned coordinate `i` of sample
`j`. -/
theorem condExp_split_query {n K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d (v j))
    (j : Fin K) (i : Fin n) (hnone : v j i = none)
    (F : (Fin K × Fin n → A) → ℝ) :
    condExp d v hpos F =
      ∑ s : A, outcomeProb d (v j) i s *
        if hs : 0 < PartialAssign.mass d (Function.update (v j) i (some s)) then
          condExp d (updateState v j i s) (fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa [updateState] using hs
            · simpa [updateState, hqj] using hpos q) F
        else 0 := by
  classical
  unfold condExp
  have hmove : (∑ s : A, outcomeProb d (v j) i s *
        if hs : 0 < PartialAssign.mass d (Function.update (v j) i (some s)) then
          ∑ x : Fin K × Fin n → A, (condProd d (updateState v j i s) (fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa [updateState] using hs
            · simpa [updateState, hqj] using hpos q) x).toReal * F x
        else 0) =
      ∑ s : A, ∑ x : Fin K × Fin n → A,
        (if hs : 0 < PartialAssign.mass d (Function.update (v j) i (some s)) then
          outcomeProb d (v j) i s * (condProd d (updateState v j i s) (fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa [updateState] using hs
            · simpa [updateState, hqj] using hpos q) x).toReal
        else 0) * F x := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : 0 < PartialAssign.mass d (Function.update (v j) i (some s))
    · simp only [hs, ↓reduceDIte, Finset.mul_sum, mul_assoc]
    · simp [hs]
  rw [hmove, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (x (j, i))]
  · by_cases hs : 0 < PartialAssign.mass d (Function.update (v j) i (some (x (j, i))))
    · simp only [hs, ↓reduceDIte, condProd_apply_toReal]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
      have hrest :
          (∏ q ∈ Finset.univ.erase j,
            (condDist d (v q) (hpos q) (fun l => x (q, l))).toReal) =
          ∏ q ∈ Finset.univ.erase j,
            (condDist d (updateState v j i (x (j, i)) q) (by
              by_cases hqj : q = j
              · subst hqj; simpa [updateState] using hs
              · simpa [updateState, hqj] using hpos q) (fun l => x (q, l))).toReal := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hne : q ≠ j := (Finset.mem_erase.mp hq).1
        rw [condDist_apply_toReal, condDist_apply_toReal]
        simp [updateState, hne]
      rw [hrest]
      congr 1
      rw [condDist_apply_toReal, condDist_apply_toReal]
      simp only [updateState, Function.update_self]
      by_cases hag : (v j).Agrees (fun l => x (j, l))
      · have hag' : PartialAssign.Agrees (Function.update (v j) i (some (x (j, i))))
            (fun l => x (j, l)) :=
          (PartialAssign.agrees_update_of_none hnone (x (j, i)) _).mpr ⟨hag, rfl⟩
        simp only [hag, hag', ↓reduceIte, outcomeProb]
        field_simp [hs.ne', (hpos j).ne']
      · have hag' : ¬ PartialAssign.Agrees (Function.update (v j) i (some (x (j, i))))
            (fun l => x (j, l)) := fun h =>
          hag ((PartialAssign.agrees_update_of_none hnone (x (j, i)) _).mp h).1
        simp [hag, hag']
    · simp only [hs, ↓reduceDIte]
      have hmass0 : PartialAssign.mass d (Function.update (v j) i (some (x (j, i)))) = 0 :=
        le_antisymm (not_lt.mp hs) (PartialAssign.mass_nonneg _ _)
      rw [condProd_apply_toReal]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [condDist_apply_toReal]
      by_cases hag : (v j).Agrees (fun l => x (j, l))
      · simp only [hag, ↓reduceIte]
        have hag' : PartialAssign.Agrees (Function.update (v j) i (some (x (j, i))))
            (fun l => x (j, l)) :=
          (PartialAssign.agrees_update_of_none hnone (x (j, i)) _).mpr ⟨hag, rfl⟩
        have hdx0 : (d (fun l => x (j, l))).toReal = 0 := by
          have hle : (d (fun l => x (j, l))).toReal ≤
              PartialAssign.mass d (Function.update (v j) i (some (x (j, i)))) := by
            rw [PartialAssign.mass_eq_sum]
            have hmem := Finset.single_le_sum (s := Finset.univ)
              (f := fun y : Fin n → A =>
                if PartialAssign.Agrees (Function.update (v j) i (some (x (j, i)))) y
                then (d y).toReal else 0)
              (fun y _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (Finset.mem_univ (fun l => x (j, l)))
            simpa [hag'] using hmem
          linarith [ENNReal.toReal_nonneg (a := d (fun l => x (j, l)))]
        simp [hdx0]
      · simp [hag]
  · intro s _ hsne
    by_cases hs : 0 < PartialAssign.mass d (Function.update (v j) i (some s))
    · simp only [hs, ↓reduceDIte]
      have hzero : (condProd d (updateState v j i s) (fun q => by
          by_cases hqj : q = j
          · subst hqj; simpa [updateState] using hs
          · simpa [updateState, hqj] using hpos q) x).toReal = 0 := by
        rw [condProd_apply_toReal]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [condDist_apply_toReal]
        have hnag : ¬ PartialAssign.Agrees (updateState v j i s j) (fun l => x (j, l)) := by
          intro h
          have := h i s (by simp [updateState])
          exact hsne this.symm
        simp [hnag]
      simp [hzero]
    · simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- On an already-assigned coordinate `v j i = some s₀`, `condProd` puts all mass on `x (j, i) =
s₀`. -/
theorem condExp_eq_of_assigned {n K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d (v j))
    (j : Fin K) (i : Fin n) (s₀ : A) (hval : v j i = some s₀)
    (F G : (Fin K × Fin n → A) → ℝ)
    (hfg : ∀ x, x (j, i) = s₀ → F x = G x) :
    condExp d v hpos F = condExp d v hpos G := by
  classical
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x (j, i) = s₀
  · rw [hfg x hx]
  · have hzero : (condProd d v hpos x).toReal = 0 := by
      rw [condProd_apply_toReal]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [condDist_apply_toReal]
      have hnag : ¬ (v j).Agrees (fun l => x (j, l)) := fun h => hx (h i s₀ hval)
      simp [hnag]
    simp [hzero]

theorem updateState_eq_self {n K : ℕ} {A : Type*} (v : Fin K → PartialAssign (Fin n) A)
    (j : Fin K) (i : Fin n) (s₀ : A) (hval : v j i = some s₀) :
    updateState v j i s₀ = v := by
  funext q l
  by_cases hqj : q = j
  · subst hqj
    by_cases hli : l = i
    · subst hli; simp [updateState, hval]
    · simp [updateState, hli]
  · simp [updateState, hqj]

theorem otllr_updateState_sub {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) (j : Fin K) (i : Fin n) (s : A) :
    otllr d0 d1 (updateState v j i s) - otllr d0 d1 v =
      tllr d0 d1 (Function.update (v j) i (some s)) - tllr d0 d1 (v j) := by
  unfold otllr
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : (∑ q ∈ Finset.univ.erase j, tllr d0 d1 (updateState v j i s q)) =
      ∑ q ∈ Finset.univ.erase j, tllr d0 d1 (v q) :=
    Finset.sum_congr rfl fun q hq => by simp [updateState, (Finset.mem_erase.mp hq).1]
  rw [hrest]
  simp only [updateState, Function.update_self]
  ring

/-- **Tower property of OTLLR drift**: `E_v[OTLLR(final) - OTLLR(v)] = E_v[driftSum]`. -/
theorem condExp_otllr_sub_eq_driftSum {n K : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (t : AlphabetDecisionTree (Fin K × Fin n) A β)
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d1 (v j)) :
    condExp d1 v hpos (fun x => otllr d0 d1 (finalState t v x) - otllr d0 d1 v) =
      condExp d1 v hpos (driftSum d0 d1 t v) := by
  induction t generalizing v with
  | leaf _ => simp [condExp, finalState, driftSum]
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    cases hji : v j i with
    | some s₀ =>
      have hupd := updateState_eq_self v j i s₀ hji
      have hL := condExp_eq_of_assigned d1 v hpos j i s₀ hji
        (fun x => otllr d0 d1 (finalState (.node (j, i) ch) v x) - otllr d0 d1 v)
        (fun x => otllr d0 d1 (finalState (ch s₀) v x) - otllr d0 d1 v)
        (fun x hx => by simp [finalState, hx, hupd])
      have hR := condExp_eq_of_assigned d1 v hpos j i s₀ hji
        (driftSum d0 d1 (.node (j, i) ch) v)
        (driftSum d0 d1 (ch s₀) v)
        (fun x hx => by simp [driftSum, oneStepDrift, hji, hx, hupd])
      rw [hL, hR]
      exact ih s₀ v hpos
    | none =>
      rw [condExp_split_query d1 v hpos j i hji, condExp_split_query d1 v hpos j i hji]
      have hterm (s : A) (hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))) :
          let v' := updateState v j i s
          let hpos' : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v' q) := fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa [v', updateState] using hs
            · simpa [v', updateState, hqj] using hpos q
          condExp d1 v' hpos'
              (fun x => otllr d0 d1 (finalState (.node (j, i) ch) v x) - otllr d0 d1 v) =
            (tllr d0 d1 (Function.update (v j) i (some s)) - tllr d0 d1 (v j)) +
              condExp d1 v' hpos' (driftSum d0 d1 (ch s) v') := by
        intro v' hpos'
        have hval : v' j i = some s := by simp [v', updateState]
        rw [condExp_eq_of_assigned d1 v' hpos' j i s hval _
          (fun x => (tllr d0 d1 (Function.update (v j) i (some s)) - tllr d0 d1 (v j)) +
            (otllr d0 d1 (finalState (ch s) v' x) - otllr d0 d1 v'))
          (fun x hx => by
            simp only [finalState, hx]
            linarith [otllr_updateState_sub d0 d1 v j i s])]
        unfold condExp
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
        congr 1
        exact ih s v' hpos'
      have hRterm (s : A) (hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))) :
          let v' := updateState v j i s
          let hpos' : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v' q) := fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa [v', updateState] using hs
            · simpa [v', updateState, hqj] using hpos q
          condExp d1 v' hpos' (driftSum d0 d1 (.node (j, i) ch) v) =
            oneStepDrift d0 d1 (v j) i + condExp d1 v' hpos' (driftSum d0 d1 (ch s) v') := by
        intro v' hpos'
        have hval : v' j i = some s := by simp [v', updateState]
        rw [condExp_eq_of_assigned d1 v' hpos' j i s hval _
          (fun x => oneStepDrift d0 d1 (v j) i + driftSum d0 d1 (ch s) v' x)
          (fun x hx => by simp [driftSum, hx, v'])]
        unfold condExp
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
      let mkPos (s : A) (hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))) :
          ∀ q : Fin K, 0 < PartialAssign.mass d1 (updateState v j i s q) := fun q => by
        by_cases hqj : q = j
        · subst hqj; simpa [updateState] using hs
        · simpa [updateState, hqj] using hpos q
      have hLHS :
          (∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs)
                (fun x => otllr d0 d1 (finalState (.node (j, i) ch) v x) - otllr d0 d1 v)
            else 0) =
          (∑ s : A, outcomeProb d1 (v j) i s *
            (tllr d0 d1 (Function.update (v j) i (some s)) - tllr d0 d1 (v j))) +
          ∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs)
                (driftSum d0 d1 (ch s) (updateState v j i s))
            else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))
        · simp only [hs, ↓reduceDIte]
          rw [hterm s hs]; ring
        · have hp0 : outcomeProb d1 (v j) i s = 0 := by
            unfold outcomeProb
            have h0 : PartialAssign.mass d1 (Function.update (v j) i (some s)) = 0 :=
              le_antisymm (not_lt.mp hs) (PartialAssign.mass_nonneg _ _)
            simp [h0]
          simp [hs, hp0]
      have hRHS :
          (∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs) (driftSum d0 d1 (.node (j, i) ch) v)
            else 0) =
          oneStepDrift d0 d1 (v j) i +
          ∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs)
                (driftSum d0 d1 (ch s) (updateState v j i s))
            else 0 := by
        have h1 : oneStepDrift d0 d1 (v j) i =
            ∑ s : A, outcomeProb d1 (v j) i s * oneStepDrift d0 d1 (v j) i := by
          rw [← Finset.sum_mul, sum_outcomeProb d1 (v j) i hji (hpos j), one_mul]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))
        · simp only [hs, ↓reduceDIte]
          rw [hRterm s hs]; ring
        · have hp0 : outcomeProb d1 (v j) i s = 0 := by
            unfold outcomeProb
            have h0 : PartialAssign.mass d1 (Function.update (v j) i (some s)) = 0 :=
              le_antisymm (not_lt.mp hs) (PartialAssign.mass_nonneg _ _)
            simp [h0]
          simp [hs, hp0]
      rw [hLHS, hRHS]
      simp [oneStepDrift, hji]

/-- **Martingale orthogonality identity**:
`E_v[((OTLLR(final) - OTLLR(v)) - driftSum)^2] = E_v[varSum]`. -/
theorem condExp_martingale_sq_eq_varSum {n K : ℕ} {A β : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (t : AlphabetDecisionTree (Fin K × Fin n) A β)
    (v : Fin K → PartialAssign (Fin n) A)
    (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d1 (v j)) :
    condExp d1 v hpos
        (fun x => (otllr d0 d1 (finalState t v x) - otllr d0 d1 v - driftSum d0 d1 t v x) ^ 2) =
      condExp d1 v hpos (varSum d0 d1 t v) := by
  induction t generalizing v with
  | leaf _ => simp [condExp, finalState, driftSum, varSum]
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    cases hji : v j i with
    | some s₀ =>
      have hupd := updateState_eq_self v j i s₀ hji
      have hL := condExp_eq_of_assigned d1 v hpos j i s₀ hji
        (fun x => (otllr d0 d1 (finalState (.node (j, i) ch) v x) - otllr d0 d1 v -
          driftSum d0 d1 (.node (j, i) ch) v x) ^ 2)
        (fun x => (otllr d0 d1 (finalState (ch s₀) v x) - otllr d0 d1 v -
          driftSum d0 d1 (ch s₀) v x) ^ 2)
        (fun x hx => by simp [finalState, driftSum, oneStepDrift, hji, hx, hupd])
      have hR := condExp_eq_of_assigned d1 v hpos j i s₀ hji
        (varSum d0 d1 (.node (j, i) ch) v)
        (varSum d0 d1 (ch s₀) v)
        (fun x hx => by simp [varSum, oneStepVar, hji, hx, hupd])
      rw [hL, hR]
      exact ih s₀ v hpos
    | none =>
      rw [condExp_split_query d1 v hpos j i hji, condExp_split_query d1 v hpos j i hji]
      have hterm (s : A) (hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))) :
          let v' := updateState v j i s
          let hpos' : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v' q) := fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa [v', updateState] using hs
            · simpa [v', updateState, hqj] using hpos q
          condExp d1 v' hpos'
              (fun x => (otllr d0 d1 (finalState (.node (j, i) ch) v x) - otllr d0 d1 v -
                driftSum d0 d1 (.node (j, i) ch) v x) ^ 2) =
            (tllr d0 d1 (Function.update (v j) i (some s)) - tllr d0 d1 (v j) -
              oneStepDrift d0 d1 (v j) i) ^ 2 +
            condExp d1 v' hpos' (varSum d0 d1 (ch s) v') := by
        intro v' hpos'
        let c : ℝ :=
          tllr d0 d1 (Function.update (v j) i (some s)) - tllr d0 d1 (v j) -
            oneStepDrift d0 d1 (v j) i
        let M (x : Fin K × Fin n → A) : ℝ :=
          otllr d0 d1 (finalState (ch s) v' x) - otllr d0 d1 v' - driftSum d0 d1 (ch s) v' x
        have hval : v' j i = some s := by simp [v', updateState]
        rw [condExp_eq_of_assigned d1 v' hpos' j i s hval _
          (fun x => c ^ 2 + 2 * c * M x + (M x) ^ 2)
          (fun x hx => by
            have hdecomp :
                otllr d0 d1 (finalState (.node (j, i) ch) v x) - otllr d0 d1 v -
                  driftSum d0 d1 (.node (j, i) ch) v x = c + M x := by
              simp only [finalState, driftSum, hx, c, M, v']
              linarith [otllr_updateState_sub d0 d1 v j i s]
            rw [hdecomp]; ring)]
        have hM0 : condExp d1 v' hpos' M = 0 := by
          have hsub := condExp_otllr_sub_eq_driftSum d0 d1 (ch s) v' hpos'
          unfold condExp at hsub ⊢
          have hrew : (∑ x : Fin K × Fin n → A, (condProd d1 v' hpos' x).toReal * M x) =
              (∑ x : Fin K × Fin n → A, (condProd d1 v' hpos' x).toReal *
                (otllr d0 d1 (finalState (ch s) v' x) - otllr d0 d1 v')) -
              ∑ x : Fin K × Fin n → A, (condProd d1 v' hpos' x).toReal *
                driftSum d0 d1 (ch s) v' x := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by dsimp [M]; ring
          linarith
        have hM2 : condExp d1 v' hpos' (fun x => (M x) ^ 2) =
            condExp d1 v' hpos' (varSum d0 d1 (ch s) v') := ih s v' hpos'
        unfold condExp at hM0 hM2 ⊢
        have hexp :
            (∑ x : Fin K × Fin n → A,
              (condProd d1 v' hpos' x).toReal * (c ^ 2 + 2 * c * M x + (M x) ^ 2)) =
            (∑ x : Fin K × Fin n → A, (condProd d1 v' hpos' x).toReal) * c ^ 2 +
            2 * c * (∑ x : Fin K × Fin n → A, (condProd d1 v' hpos' x).toReal * M x) +
            ∑ x : Fin K × Fin n → A, (condProd d1 v' hpos' x).toReal * (M x) ^ 2 := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hexp, Cslib.Probability.PMF.sum_toReal, one_mul, hM0, hM2]
        ring
      have hRterm (s : A) (hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))) :
          let v' := updateState v j i s
          let hpos' : ∀ q : Fin K, 0 < PartialAssign.mass d1 (v' q) := fun q => by
            by_cases hqj : q = j
            · subst hqj; simpa [v', updateState] using hs
            · simpa [v', updateState, hqj] using hpos q
          condExp d1 v' hpos' (varSum d0 d1 (.node (j, i) ch) v) =
            oneStepVar d0 d1 (v j) i + condExp d1 v' hpos' (varSum d0 d1 (ch s) v') := by
        intro v' hpos'
        have hval : v' j i = some s := by simp [v', updateState]
        rw [condExp_eq_of_assigned d1 v' hpos' j i s hval _
          (fun x => oneStepVar d0 d1 (v j) i + varSum d0 d1 (ch s) v' x)
          (fun x hx => by simp [varSum, hx, v'])]
        unfold condExp
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          Cslib.Probability.PMF.sum_toReal, one_mul]
      let mkPos (s : A) (hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))) :
          ∀ q : Fin K, 0 < PartialAssign.mass d1 (updateState v j i s q) := fun q => by
        by_cases hqj : q = j
        · subst hqj; simpa [updateState] using hs
        · simpa [updateState, hqj] using hpos q
      have hLHS :
          (∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs)
                (fun x => (otllr d0 d1 (finalState (.node (j, i) ch) v x) - otllr d0 d1 v -
                  driftSum d0 d1 (.node (j, i) ch) v x) ^ 2)
            else 0) =
          oneStepVar d0 d1 (v j) i +
          ∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs)
                (varSum d0 d1 (ch s) (updateState v j i s))
            else 0 := by
        simp only [oneStepVar, hji]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))
        · simp only [hs, ↓reduceDIte]
          rw [hterm s hs]; ring
        · have hp0 : outcomeProb d1 (v j) i s = 0 := by
            unfold outcomeProb
            have h0 : PartialAssign.mass d1 (Function.update (v j) i (some s)) = 0 :=
              le_antisymm (not_lt.mp hs) (PartialAssign.mass_nonneg _ _)
            simp [h0]
          simp [hs, hp0]
      have hRHS :
          (∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs) (varSum d0 d1 (.node (j, i) ch) v)
            else 0) =
          oneStepVar d0 d1 (v j) i +
          ∑ s : A, outcomeProb d1 (v j) i s *
            if hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s)) then
              condExp d1 (updateState v j i s) (mkPos s hs)
                (varSum d0 d1 (ch s) (updateState v j i s))
            else 0 := by
        have h1 : oneStepVar d0 d1 (v j) i =
            ∑ s : A, outcomeProb d1 (v j) i s * oneStepVar d0 d1 (v j) i := by
          rw [← Finset.sum_mul, sum_outcomeProb d1 (v j) i hji (hpos j), one_mul]
        rw [h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : 0 < PartialAssign.mass d1 (Function.update (v j) i (some s))
        · simp only [hs, ↓reduceDIte]
          rw [hRterm s hs]; ring
        · have hp0 : outcomeProb d1 (v j) i s = 0 := by
            unfold outcomeProb
            have h0 : PartialAssign.mass d1 (Function.update (v j) i (some s)) = 0 :=
              le_antisymm (not_lt.mp hs) (PartialAssign.mass_nonneg _ _)
            simp [h0]
          simp [hs, hp0]
      rw [hLHS, hRHS]

/-! ## Single-Phase Early-Halting Tree and Lemma 4.3 -/

/-- Modify a tree `t` on `Fin K × Fin n` so that it halts immediately whenever the next sample it
would query is already settled or any sample in `idx` has become settled since the start. -/
noncomputable def stopOnSettled {n K : ℕ} {A β : Type*} (d0 d1 : PMF (Fin n → A)) :
    AlphabetDecisionTree (Fin K × Fin n) A β → (Fin K → PartialAssign (Fin n) A) →
      AlphabetDecisionTree (Fin K × Fin n) A Unit
  | .leaf _, _ => .leaf ()
  | .node (j, i) ch, v => by
      classical
      exact if IsUnsettled d0 d1 (v j) then
        .node (j, i) fun s =>
          if IsUnsettled d0 d1 (Function.update (v j) i (some s)) then
            stopOnSettled d0 d1 (ch s) (updateState v j i s)
          else .leaf ()
      else .leaf ()

theorem depth_stopOnSettled_le {n K : ℕ} {A β : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A))
    (t : AlphabetDecisionTree (Fin K × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A) :
    (stopOnSettled d0 d1 t v).depth ≤ t.depth := by
  classical
  induction t generalizing v with
  | leaf _ => simp [stopOnSettled]
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    unfold stopOnSettled
    split_ifs with hun
    · simp only [AlphabetDecisionTree.depth_node]
      refine Nat.add_le_add_right (Finset.sup_le fun s _ => ?_) 1
      split_ifs with hs
      · exact (ih s (updateState v j i s)).trans
          (Finset.le_sup (f := fun a => (ch a).depth) (Finset.mem_univ s))
      · simp
    · simp

theorem neverQueriesSettled_stopOnSettled {n K : ℕ} {A β : Type*} (d0 d1 : PMF (Fin n → A))
    (t : AlphabetDecisionTree (Fin K × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A) :
    NeverQueriesSettled d0 d1 (stopOnSettled d0 d1 t v) v := by
  classical
  induction t generalizing v with
  | leaf _ => simp [stopOnSettled, NeverQueriesSettled]
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    unfold stopOnSettled
    split_ifs with hun
    · refine ⟨hun, fun s => ?_⟩
      dsimp only
      split_ifs with hs
      · exact ih s (updateState v j i s)
      · simp [NeverQueriesSettled]
    · simp [NeverQueriesSettled]

/-- Settledness is monotone along `stopOnSettled` (no settled sample is ever queried). -/
theorem settled_mono_of_nqs {n K : ℕ} {A β : Type*} (d0 d1 : PMF (Fin n → A))
    (t : AlphabetDecisionTree (Fin K × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A)
    (hnqs : NeverQueriesSettled d0 d1 t v) (x : Fin K × Fin n → A) (q : Fin K)
    (hq : IsSettled d0 d1 (v q)) :
    finalState t v x q = v q := by
  induction t generalizing v with
  | leaf _ => rfl
  | node p ch ih =>
    rcases p with ⟨j, i⟩
    rcases hnqs with ⟨hun, hch⟩
    have hne : q ≠ j := fun h => hq (h ▸ hun)
    have hq' : updateState v j i (x (j, i)) q = v q := by simp [updateState, hne]
    simp only [finalState]
    rw [ih (x (j, i)) (updateState v j i (x (j, i))) (hch (x (j, i))) (hq'.symm ▸ hq), hq']

theorem settledCount_mono_of_nqs {n K : ℕ} {A β : Type*} (d0 d1 : PMF (Fin n → A))
    (t : AlphabetDecisionTree (Fin K × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A)
    (hnqs : NeverQueriesSettled d0 d1 t v) (x : Fin K × Fin n → A) :
    settledCount d0 d1 v ≤ settledCount d0 d1 (finalState t v x) := by
  classical
  unfold settledCount
  have hsub : {q : Fin K | IsSettled d0 d1 (v q)} ⊆
      {q : Fin K | IsSettled d0 d1 (finalState t v x q)} := fun q hq => by
    simp only [Set.mem_ofPred_eq] at hq ⊢
    rwa [settled_mono_of_nqs d0 d1 t v hnqs x q hq]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- If `stopOnSettled` applied to an embedded `k`-sample tree `t` does not settle any sample in
`idx`, then it reaches the exact same final state as running `t` without early halting. -/
theorem finalState_stopOnSettled_embed_eq {n k K : ℕ} {A β : Type*}
    (d0 d1 : PMF (Fin n → A)) (idx : Fin k ↪ Fin K)
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A)
    (x : Fin K × Fin n → A)
    (hstart : ∀ r : Fin k, IsUnsettled d0 d1 (v (idx r)))
    (hfinal : ∀ r : Fin k,
      IsUnsettled d0 d1 (finalState
        (stopOnSettled d0 d1 (t.mapQueries fun p => (idx p.1, p.2)) v) v x (idx r))) :
    finalState (stopOnSettled d0 d1 (t.mapQueries fun p => (idx p.1, p.2)) v) v x =
      finalState (t.mapQueries fun p => (idx p.1, p.2)) v x := by
  classical
  induction t generalizing v with
  | leaf _ => rfl
  | node p ch ih =>
    rcases p with ⟨r, i⟩
    have hun : IsUnsettled d0 d1 (v (idx r)) := hstart r
    have hstep_eq : stopOnSettled d0 d1
        ((AlphabetDecisionTree.node (r, i) ch).mapQueries fun p => (idx p.1, p.2)) v =
        AlphabetDecisionTree.node (idx r, i) fun s =>
          if IsUnsettled d0 d1 (Function.update (v (idx r)) i (some s)) then
            stopOnSettled d0 d1 ((ch s).mapQueries fun p => (idx p.1, p.2))
              (updateState v (idx r) i s)
          else .leaf () := by
      simp only [AlphabetDecisionTree.mapQueries_node]
      conv_lhs => unfold stopOnSettled
      simp [hun]
    rw [hstep_eq] at hfinal ⊢
    simp only [finalState, AlphabetDecisionTree.mapQueries_node] at hfinal ⊢
    by_cases hs : IsUnsettled d0 d1 (Function.update (v (idx r)) i (some (x (idx r, i))))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hfinal ⊢
      refine ih (x (idx r, i)) (updateState v (idx r) i (x (idx r, i))) (fun r' => ?_) hfinal
      by_cases hrr' : r' = r
      · subst hrr'; simpa [updateState] using hs
      · have hne : idx r' ≠ idx r := fun h => hrr' (idx.injective h)
        simpa [updateState, hne] using hstart r'
    · rw [ite_eq_right hs] at hfinal
      have hbad := hfinal r
      simp only [finalState, updateState, Function.update_self] at hbad
      exact absurd hbad hs

/-- An embedded tree `t.mapQueries (idx, id)` leaves every sample outside `range idx` unchanged. -/
theorem finalState_embed_outside {n k K : ℕ} {A β : Type*} (idx : Fin k ↪ Fin K)
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) (v : Fin K → PartialAssign (Fin n) A)
    (x : Fin K × Fin n → A) (q : Fin K) (hq : ∀ r : Fin k, idx r ≠ q) :
    finalState (t.mapQueries fun p => (idx p.1, p.2)) v x q = v q := by
  induction t generalizing v with
  | leaf _ => rfl
  | node p ch ih =>
    rcases p with ⟨r, i⟩
    simp only [AlphabetDecisionTree.mapQueries_node, finalState]
    have hq' : updateState v (idx r) i (x (idx r, i)) q = v q := by
      simp [updateState, (hq r).symm]
    rw [ih (x (idx r, i)) (updateState v (idx r) i (x (idx r, i))), hq']

/-- For `x` agreeing with `v` on sample `idx r`, `finalState` of an embedded tree on `idx r` agrees
with `y` iff `v (idx r)` agrees with `y` and `t`'s leaf assignment on sample `r` agrees with `y`.
-/
theorem agrees_finalState_embed_iff {n k K : ℕ} {A β : Type*} (idx : Fin k ↪ Fin K)
    (t : AlphabetDecisionTree (Fin k × Fin n) A β)
    (v : Fin K → PartialAssign (Fin n) A)
    (x : Fin K × Fin n → A)
    (hagree_x : ∀ r : Fin k, (v (idx r)).Agrees (fun i => x (idx r, i))) :
    ∀ (r : Fin k) (y : Fin n → A),
      (finalState (t.mapQueries fun p => (idx p.1, p.2)) v x (idx r)).Agrees y ↔
        (v (idx r)).Agrees y ∧
          PartialAssign.Agrees (fun i => t.leafAssign (fun p => x (idx p.1, p.2)) (r, i)) y := by
  -- Prove a more general version with arbitrary starting `ρ` on `t`.
  have hgen : ∀ (t' : AlphabetDecisionTree (Fin k × Fin n) A β)
      (v' : Fin K → PartialAssign (Fin n) A) (ρ' : PartialAssign (Fin k × Fin n) A),
      (∀ r : Fin k, (v' (idx r)).Agrees (fun i => x (idx r, i))) →
      (∀ (r : Fin k) (y : Fin n → A),
        (v' (idx r)).Agrees y ↔
          (v (idx r)).Agrees y ∧ PartialAssign.Agrees (fun i => ρ' (r, i)) y) →
      ∀ (r : Fin k) (y : Fin n → A),
        (finalState (t'.mapQueries fun p => (idx p.1, p.2)) v' x (idx r)).Agrees y ↔
          (v (idx r)).Agrees y ∧
            PartialAssign.Agrees (fun i => t'.leafAssignFrom ρ' (fun p => x (idx p.1, p.2)) (r, i))
              y := by
    intro t'
    induction t' with
    | leaf _ =>
      intro v' ρ' _ hinv r y
      exact hinv r y
    | node p ch ih =>
      rcases p with ⟨r₀, i₀⟩
      intro v' ρ' hagx hinv
      simp only [AlphabetDecisionTree.mapQueries_node, finalState,
        AlphabetDecisionTree.leafAssignFrom_node]
      refine ih (x (idx r₀, i₀)) (updateState v' (idx r₀) i₀ (x (idx r₀, i₀)))
        (Function.update ρ' (r₀, i₀) (some (x (idx r₀, i₀)))) (fun r => ?_) (fun r y => ?_)
      · by_cases hrr : r = r₀
        · subst hrr
          simp only [updateState, Function.update_self]
          rw [PartialAssign.agrees_update_iff]
          exact ⟨rfl, fun j t _ hj => hagx r j t hj⟩
        · have hne : idx r ≠ idx r₀ := fun h => hrr (idx.injective h)
          simpa [updateState, hne] using hagx r
      · by_cases hrr : r = r₀
        · subst hrr
          simp only [updateState, Function.update_self]
          rw [PartialAssign.agrees_update_iff]
          have hupd_ρ : (fun i => Function.update ρ' (r, i₀) (some (x (idx r, i₀))) (r, i)) =
              Function.update (fun i => ρ' (r, i)) i₀ (some (x (idx r, i₀))) := by
            funext i
            by_cases hi : i = i₀
            · subst hi; simp
            · have hne : (r, i) ≠ (r, i₀) := fun h => hi (congrArg Prod.snd h)
              simp [hi, hne]
          rw [hupd_ρ, PartialAssign.agrees_update_iff]
          have hstep_v : (y i₀ = x (idx r, i₀) ∧
              ∀ j t, j ≠ i₀ → v' (idx r) j = some t → y j = t) ↔
              (v' (idx r)).Agrees y ∧ y i₀ = x (idx r, i₀) := by
            constructor
            · rintro ⟨hyi, hrest⟩
              refine ⟨fun j t hj => ?_, hyi⟩
              by_cases hji : j = i₀
              · subst hji; rw [hyi]; exact hagx r j t hj
              · exact hrest j t hji hj
            · rintro ⟨hy, hyi⟩
              exact ⟨hyi, fun j t _ hj => hy j t hj⟩
          have hstep_ρ : (y i₀ = x (idx r, i₀) ∧
              ∀ j t, j ≠ i₀ → ρ' (r, j) = some t → y j = t) ↔
              PartialAssign.Agrees (fun i => ρ' (r, i)) y ∧ y i₀ = x (idx r, i₀) := by
            constructor
            · rintro ⟨hyi, hrest⟩
              refine ⟨fun j t hj => ?_, hyi⟩
              by_cases hji : j = i₀
              · subst hji
                have hx_ag : PartialAssign.Agrees (fun i => ρ' (r, i)) (fun i => x (idx r, i)) :=
                  ((hinv r (fun i => x (idx r, i))).mp (hagx r)).2
                rw [hyi]; exact hx_ag j t hj
              · exact hrest j t hji hj
            · rintro ⟨hy, hyi⟩
              exact ⟨hyi, fun j t _ hj => hy j t hj⟩
          rw [hstep_v, hstep_ρ, hinv r y]
          tauto
        · have hne : idx r ≠ idx r₀ := fun h => hrr (idx.injective h)
          have hupd_ρ : (fun i => Function.update ρ' (r₀, i₀) (some (x (idx r₀, i₀))) (r, i)) =
              fun i => ρ' (r, i) := by
            funext i
            have hne' : (r, i) ≠ (r₀, i₀) := fun h => hrr (congrArg Prod.fst h)
            simp [hne']
          simp only [updateState, Function.update_of_ne hne, hupd_ρ]
          exact hinv r y
  exact hgen t v PartialAssign.empty hagree_x (fun r y => by
    simp [PartialAssign.agrees_iff, PartialAssign.empty_apply])

/-- Marginal of `condProd d v hpos` onto the `k` coordinates `idx` (all sharing state `v_*`) is
`sampleProd (condDist d v_* hpos_star) k`. -/
theorem map_proj_condProd {n k K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) (hpos : ∀ q : Fin K, 0 < PartialAssign.mass d (v q))
    (idx : Fin k ↪ Fin K) (vStar : PartialAssign (Fin n) A)
    (hposStar : 0 < PartialAssign.mass d vStar) (hval : ∀ r : Fin k, v (idx r) = vStar) :
    (condProd d v hpos).map (fun (x : Fin K × Fin n → A) (p : Fin k × Fin n) => x (idx p.1, p.2)) =
      sampleProd (condDist d vStar hposStar) k := by
  classical
  let proj : (Fin K × Fin n → A) → (Fin k × Fin n → A) := fun x p => x (idx p.1, p.2)
  let inImg : Finset (Fin K) := Finset.univ.image idx
  let outImg : Finset (Fin K) := Finset.univ \ inImg
  let e : (Fin K × Fin n → A) ≃ (Fin k × Fin n → A) × ({q : Fin K // q ∈ outImg} → Fin n → A) :=
    { toFun := fun x => (proj x, fun q i => x (q.1, i))
      invFun := fun p q =>
        if h : q.1 ∈ inImg then
          let r := Classical.choose (Finset.mem_image.mp h)
          p.1 (r, q.2)
        else
          p.2 ⟨q.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩ q.2
      left_inv := fun x => by
        funext ⟨q, i⟩
        dsimp only
        by_cases h : q ∈ inImg
        · simp only [h, ↓reduceDIte]
          have hr := (Classical.choose_spec (Finset.mem_image.mp h)).2
          dsimp only [proj]
          rw [hr]
        · simp [h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨r, i⟩
          have hmem : idx r ∈ inImg := Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
          dsimp only [proj]
          simp only [hmem, ↓reduceDIte]
          have hr : Classical.choose (Finset.mem_image.mp hmem) = r :=
            idx.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          rw [hr]
        · funext ⟨q, hq⟩ i
          have hnot : q ∉ inImg := (Finset.mem_sdiff.mp hq).2
          dsimp only
          simp [hnot] }
  ext z
  rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hproj_symm : ∀ a b, proj (e.symm (a, b)) = a := fun a b =>
    congrArg Prod.fst (e.right_inv (a, b))
  have hterm : ∀ a b,
      (if z = proj (e.symm (a, b)) then condProd d v hpos (e.symm (a, b)) else 0) =
      if z = a then
        sampleProd (condDist d vStar hposStar) k a *
          ∏ q : {q : Fin K // q ∈ outImg}, condDist d (v q.1) (hpos q.1) (b q)
      else 0 := by
    intro a b
    rw [hproj_symm]
    by_cases hza : z = a
    · simp only [hza, ↓reduceIte]
      have hreal :
          (condProd d v hpos (e.symm (a, b))).toReal =
          (sampleProd (condDist d vStar hposStar) k a *
            ∏ q : {q : Fin K // q ∈ outImg}, condDist d (v q.1) (hpos q.1) (b q)).toReal := by
        rw [condProd_apply_toReal, ENNReal.toReal_mul, sampleProd_apply_toReal, ENNReal.toReal_prod]
        have hdisj : Disjoint inImg outImg := Finset.disjoint_sdiff
        have hunion : inImg ∪ outImg = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [← hunion, Finset.prod_union hdisj]
        congr 1
        · rw [Finset.prod_image (fun r₁ _ r₂ _ h => idx.injective h)]
          refine Finset.prod_congr rfl fun r _ => ?_
          have h1 : (fun i => e.symm (a, b) (idx r, i)) = fun i => a (r, i) := by
            funext i; exact congrFun (hproj_symm a b) (r, i)
          rw [h1]
          have hv := hval r
          rw [condDist_apply_toReal, condDist_apply_toReal]
          simp [hv]
        · rw [← Finset.prod_coe_sort outImg]
          refine Finset.prod_congr rfl fun ⟨q, hq⟩ _ => ?_
          have hnot : q ∉ inImg := (Finset.mem_sdiff.mp hq).2
          have h1 : (fun i => e.symm (a, b) (q, i)) = b ⟨q, hq⟩ := by
            funext i; dsimp [e]; simp [hnot]
          rw [h1]
      exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (ENNReal.prod_ne_top fun q _ => PMF.apply_ne_top _ _))).mp hreal
    · simp [hza]
  trans (∑ a : Fin k × Fin n → A, ∑ b : {q : Fin K // q ∈ outImg} → Fin n → A,
    if z = a then
      sampleProd (condDist d vStar hposStar) k a *
        ∏ q : {q : Fin K // q ∈ outImg}, condDist d (v q.1) (hpos q.1) (b q)
    else 0)
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by convert hterm a b
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hsum1 : ∑ b : {q : Fin K // q ∈ outImg} → Fin n → A,
        ∏ q : {q : Fin K // q ∈ outImg}, condDist d (v q.1) (hpos q.1) (b q) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun q _ => ?_
      simpa [tsum_fintype] using (condDist d (v q.1) (hpos q.1)).tsum_coe
    rw [hsum1, mul_one]
  · intro a _ haz
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => haz h.symm
  · intro h; exact absurd (Finset.mem_univ z) h

/-! ## Public Characterization Lemmas -/

/-- Sum formula for `condExp`. -/
theorem condExp_eq {n K : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) (hpos : ∀ j : Fin K, 0 < PartialAssign.mass d (v j))
    (F : (Fin K × Fin n → A) → ℝ) :
    condExp d v hpos F = ∑ x : Fin K × Fin n → A, (condProd d v hpos x).toReal * F x := rfl

/-- Sum formula for `otllr`. -/
theorem otllr_eq {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) :
    otllr d0 d1 v = ∑ j : Fin K, tllr d0 d1 (v j) := rfl

/-- Definition formula for `progress`. -/
theorem progress_eq {n K : ℕ} {A : Type*} (d0 d1 : PMF (Fin n → A))
    (v : Fin K → PartialAssign (Fin n) A) :
    progress d0 d1 v = (settledCount d0 d1 v : ℝ) + otllr d0 d1 v := rfl

/-- Formula for `updateState`. -/
theorem updateState_eq {n K : ℕ} {A : Type*} (v : Fin K → PartialAssign (Fin n) A)
    (j : Fin K) (i : Fin n) (s : A) :
    updateState v j i s = Function.update v j (Function.update (v j) i (some s)) := rfl

/-- `finalState` at a leaf returns the current state. -/
theorem finalState_leaf {n K : ℕ} {A β : Type*} (b : β)
    (v : Fin K → PartialAssign (Fin n) A) (x : Fin K × Fin n → A) :
    finalState (AlphabetDecisionTree.leaf b : AlphabetDecisionTree (Fin K × Fin n) A β) v x = v :=
  rfl

/-- `finalState` at an internal node updates the queried coordinate and recurses. -/
theorem finalState_node {n K : ℕ} {A β : Type*} (p : Fin K × Fin n)
    (ch : A → AlphabetDecisionTree (Fin K × Fin n) A β)
    (v : Fin K → PartialAssign (Fin n) A) (x : Fin K × Fin n → A) :
    finalState (AlphabetDecisionTree.node p ch) v x =
      finalState (ch (x p)) (updateState v p.1 p.2 (x p)) x := rfl

end Papers.lipics_icalp_2020_9
