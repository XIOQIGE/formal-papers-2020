module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Bergamaschi, "Simulated Quantum
   Annealing is Efficient on the Spike Hamiltonian", arXiv:2011.15094,
   https://arxiv.org/abs/2011.15094. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15094.CanonicalPaths
import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaky Markov Chains (Section 3, Theorem 3.2)

This module formalizes Theorem 3.2 (`\label{coupling}`, `main.tex:256-260`, attributed to
Crosson–Harrow 2016) of Thiago Bergamaschi, *Simulated Quantum Annealing is Efficient on the Spike
Hamiltonian* (`arXiv:2011.15094`):

- `subStochasticStep` and `subStochasticPow`: the substochastic transition operator
  `P_G(x, y) = P(x, y) 𝟙_{x ∈ G} 𝟙_{y ∈ G}` and its `t`-step evolution `μ P_G^t`.
- `leaky_markov_chain_mixing` (Theorem 3.2): for every lazy reversible
  Markov chain `(π, Ω, P)` with partition `Ω = G ∪ B`, `|G| ≥ 2`, congestion `ρ` on `G`, and
  `M`-warm start `μ` supported on `G`,
  `‖μ P_G^t - π‖₁ ≤ M t π(B) + π_min⁻¹ exp (-t / ρ)` for all `t : ℕ`.
- `leaky_markov_chain_nonlazy_counterexample`: proves on a 2-state periodic chain (`Ω_B = ∅`)
  that laziness is required for Theorem 3.2.
- `leaky_markov_chain_witness`: concrete 3-state lazy reversible witness inhabiting all
  hypotheses of Theorem 3.2.
-/

public section

namespace Papers.arxiv_2011_15094

open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Substochastic Restriction `P_G` and Leakage Bounds -/

/-- One step of the substochastic transition matrix `P_G(x, y) = P(x, y) 𝟙_{x ∈ G} 𝟙_{y ∈ G}`
applied to a row vector `ν : S → ℝ` (`main.tex:256`). -/
noncomputable def subStochasticStep {S : Type*} [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) (ν : S → ℝ) (y : S) : ℝ :=
  if y ∈ G then ∑ x ∈ G, ν x * (P x y).toReal else 0

/-- `t`-step substochastic evolution `ν P_G^t` (`main.tex:258`). -/
noncomputable def subStochasticPow {S : Type*} [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) (t : ℕ) (ν : S → ℝ) : S → ℝ :=
  (subStochasticStep P G)^[t] ν

/-- Zero steps of `subStochasticPow` leave the distribution vector unchanged. -/
theorem subStochasticPow_zero {S : Type*} [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) (ν : S → ℝ) :
    subStochasticPow P G 0 ν = ν := by
  rfl

/-- Successor recurrence for `subStochasticPow`. -/
theorem subStochasticPow_succ {S : Type*} [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) (t : ℕ) (ν : S → ℝ) :
    subStochasticPow P G (t + 1) ν = subStochasticStep P G (subStochasticPow P G t ν) := by
  rw [subStochasticPow, Function.iterate_succ_apply']
  rfl

private theorem subStochasticPow_eq_zero_of_not_mem {S : Type*} [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S) {ν : S → ℝ}
    (hsupp : ∀ x, x ∉ G → ν x = 0) :
    ∀ t x, x ∉ G → subStochasticPow P G t ν x = 0 := by
  intro t
  induction t with
  | zero => exact hsupp
  | succ t _ =>
    intro y hy
    rw [subStochasticPow_succ, subStochasticStep, ite_eq_right hy]

private theorem subStochasticPow_le_mul_stationary {S : Type*} [Finite S] [DecidableEq S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S} (hstat : P.IsStationary π)
    (G : Finset S) {ν : S → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hν_le : ∀ x ∈ G, ν x ≤ M * (π x).toReal) :
    ∀ t, ∀ x ∈ G, subStochasticPow P G t ν x ≤ M * (π x).toReal := by
  have : Fintype S := Fintype.ofFinite S
  intro t
  induction t with
  | zero => exact hν_le
  | succ t ih =>
    intro y hy
    rw [subStochasticPow_succ, subStochasticStep, ite_eq_left hy]
    calc ∑ x ∈ G, subStochasticPow P G t ν x * (P x y).toReal
        ≤ ∑ x ∈ G, (M * (π x).toReal) * (P x y).toReal :=
          Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_right (ih x hx) ENNReal.toReal_nonneg
      _ ≤ ∑ x : S, (M * (π x).toReal) * (P x y).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦
            mul_nonneg (mul_nonneg hM_nn ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = M * ∑ x : S, (π x).toReal * (P x y).toReal := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = M * (π y).toReal := by
          congr 1
          have hbind := congrArg (fun p : PMF S ↦ (p y).toReal) hstat
          rw [PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum (fun x _ ↦
              ENNReal.mul_ne_top (π.apply_ne_top x) ((P x).apply_ne_top y))] at hbind
          simpa [ENNReal.toReal_mul] using hbind

private theorem subStochasticPow_le_reflectedPow {S : Type*} [Fintype S] [DecidableEq S]
    (P : Cslib.Probability.MarkovChain S) (G : Finset S)
    {μ : PMF S}
    (μG : PMF {x // x ∈ G}) (hμG : ∀ x : {x // x ∈ G}, (μG x).toReal = (μ x.1).toReal) :
    ∀ t (y : {x // x ∈ G}),
      subStochasticPow P G t (fun z ↦ (μ z).toReal) y.1 ≤
        ((μG.bind ((reflectedChain P G) ^ t : Cslib.Probability.MarkovChain _)) y).toReal := by
  intro t
  induction t with
  | zero =>
    intro y
    rw [subStochasticPow_zero, pow_zero]
    have h1 : (μG.bind (1 : Cslib.Probability.MarkovChain {x // x ∈ G})) = μG := by
      ext z
      change (μG.bind fun a ↦ PMF.pure a) z = μG z
      rw [PMF.bind_pure]
    rw [h1, hμG y]
  | succ t ih =>
    intro y
    rw [subStochasticPow_succ, subStochasticStep, ite_eq_left y.2]
    have hstep :
        ((μG.bind ((reflectedChain P G) ^ (t + 1) : Cslib.Probability.MarkovChain _)) y).toReal =
          ∑ x : {x // x ∈ G},
            ((μG.bind ((reflectedChain P G) ^ t : Cslib.Probability.MarkovChain _)) x).toReal *
              (reflectedChain P G x y).toReal := by
      have hpow :
          μG.bind ((reflectedChain P G) ^ (t + 1) : Cslib.Probability.MarkovChain _) =
            (μG.bind ((reflectedChain P G) ^ t : Cslib.Probability.MarkovChain _)).bind
              (reflectedChain P G) := by
        rw [PMF.bind_bind]
        exact congrArg (μG.bind) (funext fun a ↦
          Cslib.Probability.MarkovChain.pow_succ_apply (reflectedChain P G) t a)
      rw [hpow, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ y))]
      simp [ENNReal.toReal_mul]
    rw [hstep, ← Finset.sum_coe_sort G (fun x ↦
      subStochasticPow P G t (fun z ↦ (μ z).toReal) x * (P x y.1).toReal)]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hP_le : (P x.1 y.1).toReal ≤ (reflectedChain P G x y).toReal := by
      rcases eq_or_ne x y with rfl | hxy
      · rw [reflectedChain_apply_self]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
            ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.apply_ne_top _ _⟩)
          le_self_add
      · rw [reflectedChain_apply_ne P G hxy]
    exact mul_le_mul (ih x) hP_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem one_sub_sum_subStochasticPow_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (hlazy : ∀ x : S, (2 : ℝ≥0∞)⁻¹ ≤ P x x)
    (G : Finset S) {μ : PMF S} (hsupp : ∀ x, x ∉ G → μ x = 0)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x ∈ G, (μ x).toReal ≤ M * (π x).toReal) (t : ℕ) :
    1 - ∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x ≤
      (1 / 2) * M * (t : ℝ) * ∑ b ∈ Finset.univ \ G, (π b).toReal := by
  have hescape :
      ∑ x ∈ G, (π x).toReal * (∑ b ∈ Finset.univ \ G, (P x b).toReal) ≤
        (1 / 2) * ∑ b ∈ Finset.univ \ G, (π b).toReal := by
    calc ∑ x ∈ G, (π x).toReal * (∑ b ∈ Finset.univ \ G, (P x b).toReal)
        = ∑ x ∈ G, ∑ b ∈ Finset.univ \ G, (π x).toReal * (P x b).toReal := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
      _ = ∑ b ∈ Finset.univ \ G, ∑ x ∈ G, (π b).toReal * (P b x).toReal := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦
            hrev.toReal_mul_eq x b
      _ = ∑ b ∈ Finset.univ \ G, (π b).toReal * ∑ x ∈ G, (P b x).toReal := by
          refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ b ∈ Finset.univ \ G, (π b).toReal * (1 / 2) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hb_not : b ∉ G := (Finset.mem_sdiff.mp hb).2
          have hG_sub : G ⊆ Finset.univ.erase b := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun hxb ↦ hb_not (hxb ▸ hx), Finset.mem_univ x⟩
          have hsum_le : ∑ x ∈ G, (P b x).toReal ≤ 1 / 2 := by
            have h1 := Cslib.Probability.PMF.sum_toReal (P b)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at h1
            have hhalf : (1 / 2 : ℝ) ≤ (P b b).toReal := by
              simpa using ENNReal.toReal_mono (PMF.apply_ne_top (P b) b) (hlazy b)
            calc ∑ x ∈ G, (P b x).toReal
                ≤ ∑ x ∈ Finset.univ.erase b, (P b x).toReal :=
                  Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
              _ = 1 - (P b b).toReal := by linarith
              _ ≤ 1 / 2 := by linarith
          exact mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
      _ = (1 / 2) * ∑ b ∈ Finset.univ \ G, (π b).toReal := by
          rw [← Finset.sum_mul, mul_comm]
  induction t with
  | zero =>
    have hsumG : ∑ x ∈ G, (μ x).toReal = 1 := by
      have h1 := Cslib.Probability.PMF.sum_toReal μ
      rw [← Finset.sum_add_sum_compl G (fun x ↦ (μ x).toReal)] at h1
      have h0 : ∑ x ∈ Finset.univ \ G, (μ x).toReal = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [hsupp x (Finset.mem_sdiff.mp hx).2, ENNReal.toReal_zero]
      have hcompl : Gᶜ = Finset.univ \ G := by ext x; simp
      rw [hcompl, h0, add_zero] at h1
      exact h1
    simp [subStochasticPow_zero, hsumG]
  | succ t ih =>
    have hdrop :
        (∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x) -
          (∑ y ∈ G, subStochasticPow P G (t + 1) (fun z ↦ (μ z).toReal) y) ≤
          (1 / 2) * M * ∑ b ∈ Finset.univ \ G, (π b).toReal := by
      have hnext :
          ∑ y ∈ G, subStochasticPow P G (t + 1) (fun z ↦ (μ z).toReal) y =
            ∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x *
              ∑ y ∈ G, (P x y).toReal := by
        have hstep : ∀ y ∈ G,
            subStochasticPow P G (t + 1) (fun z ↦ (μ z).toReal) y =
              ∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x * (P x y).toReal :=
          fun y hy ↦ by rw [subStochasticPow_succ, subStochasticStep, ite_eq_left hy]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      rw [hnext, ← Finset.sum_sub_distrib]
      have hdiff_eq : ∀ x ∈ G,
          subStochasticPow P G t (fun z ↦ (μ z).toReal) x -
            subStochasticPow P G t (fun z ↦ (μ z).toReal) x * ∑ y ∈ G, (P x y).toReal =
          subStochasticPow P G t (fun z ↦ (μ z).toReal) x *
            ∑ b ∈ Finset.univ \ G, (P x b).toReal := by
        intro x _
        have h1 := Cslib.Probability.PMF.sum_toReal (P x)
        rw [← Finset.sum_add_sum_compl G (fun y ↦ (P x y).toReal)] at h1
        have hcompl : Gᶜ = Finset.univ \ G := by ext y; simp
        rw [hcompl] at h1
        have hsub : 1 - ∑ y ∈ G, (P x y).toReal = ∑ b ∈ Finset.univ \ G, (P x b).toReal := by
          linarith
        calc subStochasticPow P G t (fun z ↦ (μ z).toReal) x -
              subStochasticPow P G t (fun z ↦ (μ z).toReal) x * ∑ y ∈ G, (P x y).toReal
            = subStochasticPow P G t (fun z ↦ (μ z).toReal) x * (1 - ∑ y ∈ G, (P x y).toReal) :=
              by ring
          _ = subStochasticPow P G t (fun z ↦ (μ z).toReal) x *
                ∑ b ∈ Finset.univ \ G, (P x b).toReal := by rw [hsub]
      rw [Finset.sum_congr rfl hdiff_eq]
      calc ∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x *
              ∑ b ∈ Finset.univ \ G, (P x b).toReal
          ≤ ∑ x ∈ G, (M * (π x).toReal) * ∑ b ∈ Finset.univ \ G, (P x b).toReal :=
            Finset.sum_le_sum fun x hx ↦
              mul_le_mul_of_nonneg_right
                (subStochasticPow_le_mul_stationary hrev.isStationary G hM_nn hM t x hx)
                (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        _ = M * ∑ x ∈ G, (π x).toReal * ∑ b ∈ Finset.univ \ G, (P x b).toReal := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ M * ((1 / 2) * ∑ b ∈ Finset.univ \ G, (π b).toReal) :=
            mul_le_mul_of_nonneg_left hescape hM_nn
        _ = (1 / 2) * M * ∑ b ∈ Finset.univ \ G, (π b).toReal := by ring
    push_cast
    linarith

/-! ### Theorem 3.2: Leaky Markov Chains -/

private theorem small_t_leaky_algebra {b M pmin ρ : ℝ} {t : ℕ}
    (hb0 : 0 < b) (hb1 : b < 1) (hpmin_pos : 0 < pmin)
    (hpmin_b : pmin ≤ b) (hpmin_g : pmin ≤ (1 - b) / 2)
    (hM_lo : 1 / (1 - b) ≤ M) (hρ : 1 ≤ ρ) (ht1 : 1 ≤ t) (ht_small : M * (t : ℝ) < 4) :
    (2 - (1 / 2) * M * (t : ℝ)) * b ≤
      (pmin⁻¹ - Real.sqrt (M - 1)) * Real.exp (-((t : ℝ) / ρ)) := by
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1mb_pos : 0 < 1 - b := by linarith
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ 1 / (1 - b) := (one_le_div h1mb_pos).mpr (by linarith)
    linarith
  have hpinv_b : b⁻¹ ≤ pmin⁻¹ := inv_anti₀ hpmin_pos hpmin_b
  have hpinv_g : 2 / (1 - b) ≤ pmin⁻¹ := by
    have h1 := inv_anti₀ hpmin_pos hpmin_g
    have h2 : ((1 - b) / 2)⁻¹ = 2 / (1 - b) := by field_simp
    rwa [h2] at h1
  have hpinv_3 : 3 ≤ pmin⁻¹ := by
    by_cases h : b ≤ 1 / 3
    · have : (3 : ℝ) ≤ b⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hb0]; linarith
      linarith
    · have : (3 : ℝ) ≤ 2 / (1 - b) := by
        rw [le_div_iff₀ h1mb_pos]; linarith
      linarith
  have hsqrt_half : Real.sqrt (M - 1) ≤ M / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_nonneg (M - 2)]⟩
  have hexp_ge : (Real.exp 1)⁻¹ ^ t ≤ Real.exp (-((t : ℝ) / ρ)) := by
    have h1 : -((t : ℝ)) ≤ -((t : ℝ) / ρ) := by
      have : (t : ℝ) / ρ ≤ (t : ℝ) := div_le_self (Nat.cast_nonneg t) hρ
      linarith
    calc (Real.exp 1)⁻¹ ^ t
        = Real.exp (-(t : ℝ)) := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg_one]
      _ ≤ Real.exp (-((t : ℝ) / ρ)) := Real.exp_le_exp.mpr h1
  have ht_lt4 : t < 4 := by
    have : (t : ℝ) < 4 := by nlinarith
    exact_mod_cast this
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht_cases with rfl | rfl | rfl
  · -- t = 1
    have he1 : (2.72 : ℝ)⁻¹ ≤ Real.exp (-(((1 : ℕ) : ℝ) / ρ)) := by
      have h1 : (2.72 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ :=
        inv_anti₀ (Real.exp_pos 1) he_lt.le
      have h2 := h1.trans (by simpa [pow_one] using hexp_ge)
      simpa using h2
    have hM_lt4 : M < 4 := by simpa using ht_small
    have hdiff_nn : 0 ≤ pmin⁻¹ - Real.sqrt (M - 1) := by linarith
    have hstep1 : (pmin⁻¹ - M / 2) * (2.72 : ℝ)⁻¹ ≤
        (pmin⁻¹ - Real.sqrt (M - 1)) * Real.exp (-(((1 : ℕ) : ℝ) / ρ)) := by
      calc (pmin⁻¹ - M / 2) * (2.72 : ℝ)⁻¹
          ≤ (pmin⁻¹ - Real.sqrt (M - 1)) * (2.72 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ (pmin⁻¹ - Real.sqrt (M - 1)) * Real.exp (-(((1 : ℕ) : ℝ) / ρ)) :=
            mul_le_mul_of_nonneg_left he1 hdiff_nn
    refine le_trans ?_ hstep1
    by_cases hb_le : b ≤ 1 / 3
    · have hpinv_ge : 1 ≤ pmin⁻¹ * b := by
        have := mul_le_mul_of_nonneg_right hpinv_b hb0.le
        rwa [inv_mul_cancel₀ hb0.ne'] at this
      nlinarith
    · push Not at hb_le
      have hpinv_ge : 2 ≤ pmin⁻¹ * (1 - b) := by
        have := mul_le_mul_of_nonneg_right hpinv_g h1mb_pos.le
        rwa [div_mul_cancel₀ _ h1mb_pos.ne'] at this
      have hM_ge : 1 ≤ M * (1 - b) := by
        have := mul_le_mul_of_nonneg_right hM_lo h1mb_pos.le
        rwa [one_div_mul_cancel h1mb_pos.ne'] at this
      have hkey :
          2.72 * (2 - (1 / 2) * M) * b * (1 - b) ≤ (pmin⁻¹ - M / 2) * (1 - b) := by
        by_cases hb272 : 2.72 * b ≤ 1
        · have hterm1 : (M / 2) * (1 - b) * (1 - 2.72 * b) ≤ 2 * (1 - b) * (1 - 2.72 * b) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
          nlinarith
        · push Not at hb272
          have hterm1 : (M / 2) * (1 - b) * (1 - 2.72 * b) ≤ (1 / 2) * (1 - 2.72 * b) := by
            have hneg : 1 - 2.72 * b < 0 := by linarith
            nlinarith
          have hquad : 0 ≤ (5.44 * b - 2.04) ^ 2 := sq_nonneg _
          nlinarith
      have hpos_f : 0 < 2.72 * (1 - b) := by linarith
      have hmul : ((2 - (1 / 2) * M * ((1 : ℕ) : ℝ)) * b) * (2.72 * (1 - b)) ≤
          ((pmin⁻¹ - M / 2) * (2.72 : ℝ)⁻¹) * (2.72 * (1 - b)) := by
        have hrhs : ((pmin⁻¹ - M / 2) * (2.72 : ℝ)⁻¹) * (2.72 * (1 - b)) =
            (pmin⁻¹ - M / 2) * (1 - b) := by ring
        rw [hrhs]
        have hlhs : ((2 - (1 / 2) * M * ((1 : ℕ) : ℝ)) * b) * (2.72 * (1 - b)) =
            2.72 * (2 - (1 / 2) * M) * b * (1 - b) := by push_cast; ring
        rw [hlhs]
        exact hkey
      exact le_of_mul_le_mul_right hmul hpos_f
  · -- t = 2
    have hM_lt2 : M < 2 := by
      have : M * 2 < 4 := by simpa using ht_small
      linarith
    have hsqrt_le1 : Real.sqrt (M - 1) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have he2 : (2.72 : ℝ)⁻¹ ^ 2 ≤ Real.exp (-(((2 : ℕ) : ℝ) / ρ)) := by
      have h1 : (2.72 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ :=
        inv_anti₀ (Real.exp_pos 1) he_lt.le
      exact le_trans (pow_le_pow_left₀ (by norm_num) h1 2) hexp_ge
    have hdiff_nn : 0 ≤ pmin⁻¹ - Real.sqrt (M - 1) := by linarith
    have hstep : (pmin⁻¹ - 1) * (2.72 : ℝ)⁻¹ ^ 2 ≤
        (pmin⁻¹ - Real.sqrt (M - 1)) * Real.exp (-(((2 : ℕ) : ℝ) / ρ)) := by
      calc (pmin⁻¹ - 1) * (2.72 : ℝ)⁻¹ ^ 2
          ≤ (pmin⁻¹ - Real.sqrt (M - 1)) * (2.72 : ℝ)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ (pmin⁻¹ - Real.sqrt (M - 1)) * Real.exp (-(((2 : ℕ) : ℝ) / ρ)) :=
            mul_le_mul_of_nonneg_left he2 hdiff_nn
    refine le_trans ?_ hstep
    have hM_ge : 1 ≤ M * (1 - b) := by
      have := mul_le_mul_of_nonneg_right hM_lo h1mb_pos.le
      rwa [one_div_mul_cancel h1mb_pos.ne'] at this
    by_cases hb_le : b ≤ 1 / 4
    · have hpinv4 : 4 ≤ pmin⁻¹ := by
        have : (4 : ℝ) ≤ b⁻¹ := by rw [le_inv_comm₀ (by norm_num) hb0]; linarith
        linarith
      have hcast : (2 - (1 / 2) * M * ((2 : ℕ) : ℝ)) * b = (2 - M) * b := by push_cast; ring
      rw [hcast]
      nlinarith
    · push Not at hb_le
      have hcast : (2 - (1 / 2) * M * ((2 : ℕ) : ℝ)) * b = (2 - M) * b := by push_cast; ring
      rw [hcast]
      have hprod : (2 - M) * b * (1 - b) ≤ (1 - 2 * b) * b := by nlinarith
      have hmax : (1 - 2 * b) * b ≤ 1 / 8 := by nlinarith [sq_nonneg (b - 1 / 4)]
      have hpinv_ge : 2 ≤ pmin⁻¹ * (1 - b) := by
        have := mul_le_mul_of_nonneg_right hpinv_g h1mb_pos.le
        rwa [div_mul_cancel₀ _ h1mb_pos.ne'] at this
      have hb_lt_half : b < 1 / 2 := by nlinarith
      have hkey : ((2 - M) * b) * (1 - b) ≤ ((pmin⁻¹ - 1) * (2.72 : ℝ)⁻¹ ^ 2) * (1 - b) := by
        have hrhs : ((pmin⁻¹ - 1) * (2.72 : ℝ)⁻¹ ^ 2) * (1 - b) =
            (pmin⁻¹ * (1 - b) - (1 - b)) * (2.72 : ℝ)⁻¹ ^ 2 := by ring
        rw [hrhs]
        nlinarith
      exact le_of_mul_le_mul_right hkey h1mb_pos
  · -- t = 3
    have hM_lt : M < 4 / 3 := by
      have : M * 3 < 4 := by simpa using ht_small
      linarith
    have hsqrt_le : Real.sqrt (M - 1) ≤ 3 / 5 := by
      rw [Real.sqrt_le_iff]; constructor <;> linarith
    have he3 : (3 : ℝ)⁻¹ ^ 3 ≤ Real.exp (-(((3 : ℕ) : ℝ) / ρ)) := by
      have h1 : (3 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ :=
        inv_anti₀ (Real.exp_pos 1) (by linarith)
      exact le_trans (pow_le_pow_left₀ (by norm_num) h1 3) hexp_ge
    have hM_ge : 1 ≤ M * (1 - b) := by
      have := mul_le_mul_of_nonneg_right hM_lo h1mb_pos.le
      rwa [one_div_mul_cancel h1mb_pos.ne'] at this
    have hb_lt : b < 1 / 4 := by nlinarith
    have hpinv4 : 4 ≤ pmin⁻¹ := by
      have : (4 : ℝ) ≤ b⁻¹ := by rw [le_inv_comm₀ (by norm_num) hb0]; linarith
      linarith
    have hdiff_nn : 0 ≤ pmin⁻¹ - Real.sqrt (M - 1) := by linarith
    have hstep : (pmin⁻¹ - 3 / 5) * (3 : ℝ)⁻¹ ^ 3 ≤
        (pmin⁻¹ - Real.sqrt (M - 1)) * Real.exp (-(((3 : ℕ) : ℝ) / ρ)) := by
      calc (pmin⁻¹ - 3 / 5) * (3 : ℝ)⁻¹ ^ 3
          ≤ (pmin⁻¹ - Real.sqrt (M - 1)) * (3 : ℝ)⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ (pmin⁻¹ - Real.sqrt (M - 1)) * Real.exp (-(((3 : ℕ) : ℝ) / ρ)) :=
            mul_le_mul_of_nonneg_left he3 hdiff_nn
    refine le_trans ?_ hstep
    have hcast : (2 - (1 / 2) * M * ((3 : ℕ) : ℝ)) * b = (2 - (3 / 2) * M) * b := by
      push_cast; ring
    rw [hcast]
    have hlhs_le : (2 - (3 / 2) * M) * b ≤ (1 / 2) * (1 / 4) := by
      have h1 : 2 - (3 / 2) * M ≤ 1 / 2 := by linarith [hM_ge1]
      have h2 : (2 - (3 / 2) * M) * b ≤ (1 / 2) * b := mul_le_mul_of_nonneg_right h1 hb0.le
      have h3 : (1 / 2 : ℝ) * b ≤ (1 / 2) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hb_lt.le (by norm_num)
      exact h2.trans h3
    have hrhs_ge : (4 - 3 / 5 : ℝ) * (3 : ℝ)⁻¹ ^ 3 ≤ (pmin⁻¹ - 3 / 5) * (3 : ℝ)⁻¹ ^ 3 :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hpinv4 (3 / 5)) (by norm_num)
    have hnum : (1 / 2 : ℝ) * (1 / 4) ≤ (4 - 3 / 5 : ℝ) * (3 : ℝ)⁻¹ ^ 3 := by norm_num
    exact (hlhs_le.trans hnum).trans hrhs_ge

/-- **Theorem 3.2 (Leaky Markov Chains, `main.tex:256-260`, Crosson–Harrow
2016)**: For a lazy reversible Markov chain `(π, Ω, P)` with partition `Ω = G ∪ B`, `|G| ≥ 2`,
canonical paths on `G` achieving congestion `ρ > 0` for the reflected chain on `G`, and an
`M`-warm initial distribution `μ` supported on `G`,
`‖μ P_G^t - π‖₁ ≤ M t π(B) + π_min⁻¹ exp (-t / ρ)` for every `t : ℕ`. -/
theorem leaky_markov_chain_mixing {S : Type*} [Fintype S] [DecidableEq S]
    {P : Cslib.Probability.MarkovChain S} {π : PMF S}
    (hrev : P.IsReversible π) (hlazy : ∀ x : S, (2 : ℝ≥0∞)⁻¹ ≤ P x x)
    {πmin : ℝ} (hπmin_pos : 0 < πmin) (hπmin : ∀ x : S, πmin ≤ (π x).toReal)
    (G : Finset S) (hG_card : 2 ≤ G.card)
    (hG_pos : 0 < ∑ x ∈ G, (π x).toReal)
    {Γ : CanonicalPathsOn (reflectedChain P G) Finset.univ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hcong : HasPathCongestionOn (reflectedChain P G) (condPMF π G hG_pos) Finset.univ Γ ρ)
    {μ : PMF S} (hsupp : ∀ x, x ∉ G → μ x = 0)
    {M : ℝ} (hM : ∀ x ∈ G, (μ x).toReal ≤ M * (π x).toReal) (t : ℕ) :
    ∑ x : S, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal| ≤
      M * (t : ℝ) * (∑ b ∈ Finset.univ \ G, (π b).toReal) +
        πmin⁻¹ * Real.exp (-((t : ℝ) / ρ)) := by
  have hG_nontriv : Nontrivial {x // x ∈ G} := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]
    omega
  set pG : ℝ := ∑ x ∈ G, (π x).toReal
  set b : ℝ := ∑ x ∈ Finset.univ \ G, (π x).toReal
  have hpG_add_b : pG + b = 1 := by
    have h1 := Cslib.Probability.PMF.sum_toReal π
    rw [← Finset.sum_add_sum_compl G (fun x ↦ (π x).toReal)] at h1
    have hcompl : Gᶜ = Finset.univ \ G := by ext x; simp
    rwa [hcompl] at h1
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hpG_le1 : pG ≤ 1 := by linarith
  have hπG_ne : ∀ x : {x // x ∈ G}, condPMF π G hG_pos x ≠ 0 := by
    intro x hx0
    have hpos : 0 < (condPMF π G hG_pos x).toReal := by
      rw [condPMF_apply_toReal]
      exact div_pos (hπmin_pos.trans_le (hπmin x.1)) hG_pos
    simp [hx0] at hpos
  have hsumG_μ : ∑ x ∈ G, (μ x).toReal = 1 := by
    have h1 := Cslib.Probability.PMF.sum_toReal μ
    rw [← Finset.sum_add_sum_compl G (fun x ↦ (μ x).toReal)] at h1
    have hcompl : Gᶜ = Finset.univ \ G := by ext x; simp
    have h0 : ∑ x ∈ Finset.univ \ G, (μ x).toReal = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hsupp x (Finset.mem_sdiff.mp hx).2, ENNReal.toReal_zero]
    rw [hcompl, h0, add_zero] at h1
    exact h1
  have hM_lo : 1 / pG ≤ M := by
    have h1 : 1 ≤ M * pG := by
      calc (1 : ℝ) = ∑ x ∈ G, (μ x).toReal := hsumG_μ.symm
        _ ≤ ∑ x ∈ G, M * (π x).toReal := Finset.sum_le_sum hM
        _ = M * pG := (Finset.mul_sum G (fun x ↦ (π x).toReal) M).symm
    exact (div_le_iff₀ hG_pos).mpr h1
  have hM_ge1 : 1 ≤ M := le_trans ((one_le_div hG_pos).mpr hpG_le1) hM_lo
  have hM_nn : 0 ≤ M := by linarith
  have hπmin_g : πmin ≤ pG / 2 := by
    have hlb : (G.card : ℝ) * πmin ≤ pG := by
      calc (G.card : ℝ) * πmin = ∑ _x ∈ G, πmin := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ G, (π x).toReal := Finset.sum_le_sum fun x _ ↦ hπmin x
    have hc : (2 : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hG_card
    nlinarith
  have hπmin_le_half : πmin ≤ 1 / 2 := by linarith
  let μG : PMF {x // x ∈ G} := PMF.ofFintype (fun x : {x // x ∈ G} ↦ μ x.1) <| by
    have hsum : ∑ x : {x // x ∈ G}, μ x.1 = ∑ x ∈ G, μ x := Finset.sum_coe_sort G fun x ↦ μ x
    rw [hsum]
    have h1 : ∑ x : S, μ x = 1 := by
      have hts := μ.tsum_coe; rwa [tsum_fintype] at hts
    rw [← Finset.sum_add_sum_compl G (fun x ↦ μ x)] at h1
    have hcompl : Gᶜ = Finset.univ \ G := by ext x; simp
    have h0 : ∑ x ∈ Finset.univ \ G, μ x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hsupp x (Finset.mem_sdiff.mp hx).2
    rw [hcompl, h0, add_zero] at h1
    exact h1
  have hμG : ∀ x : {x // x ∈ G}, (μG x).toReal = (μ x.1).toReal := fun x ↦ by
    simp [μG, PMF.ofFintype_apply]
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have hL1_le2 :
        ∑ x : S, |subStochasticPow P G 0 (fun z ↦ (μ z).toReal) x - (π x).toReal| ≤ 2 := by
      calc ∑ x : S, |(μ x).toReal - (π x).toReal|
          ≤ ∑ x : S, ((μ x).toReal + (π x).toReal) :=
            Finset.sum_le_sum fun x _ ↦ by
              have h1 := abs_sub (μ x).toReal (π x).toReal
              rwa [abs_of_nonneg ENNReal.toReal_nonneg,
                abs_of_nonneg ENNReal.toReal_nonneg] at h1
        _ = (∑ x : S, (μ x).toReal) + ∑ x : S, (π x).toReal := Finset.sum_add_distrib
        _ = 2 := by
            rw [Cslib.Probability.PMF.sum_toReal μ, Cslib.Probability.PMF.sum_toReal π]; norm_num
    have h2_le : 2 ≤ πmin⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hπmin_pos]; linarith
    simpa [subStochasticPow_zero] using hL1_le2.trans h2_le
  let PR := reflectedChain P G
  let πG := condPMF π G hG_pos
  have hrevR : PR.IsReversible πG := reflectedChain_isReversible hrev G hG_pos
  have hlazyR : ∀ x : {x // x ∈ G}, (2 : ℝ≥0∞)⁻¹ ≤ PR x x := half_le_reflectedChain_self hlazy G
  have hρ_ge1 : 1 ≤ ρ := one_le_congestion_of_lazy hπG_ne hlazyR hcong
  have hgap : ρ⁻¹ ≤ PR.spectralGap πG :=
    one_div_congestion_le_spectralGap hrevR hπG_ne hρ_pos hcong
  have hcontr : PR.spectralContraction πG ≤ Real.exp (-ρ⁻¹) := by
    calc PR.spectralContraction πG
        ≤ 1 - PR.spectralGap πG :=
          spectralContraction_le_one_sub_spectralGap_of_lazy hrevR hπG_ne hlazyR
      _ ≤ 1 - ρ⁻¹ := by linarith
      _ ≤ Real.exp (-ρ⁻¹) := by linarith [Real.add_one_le_exp (-ρ⁻¹)]
  have hcontr_pow : PR.spectralContraction πG ^ t ≤ Real.exp (-((t : ℝ) / ρ)) := by
    calc PR.spectralContraction πG ^ t
        ≤ Real.exp (-ρ⁻¹) ^ t :=
          pow_le_pow_left₀ (PR.spectralContraction_nonneg πG) hcontr t
      _ = Real.exp (-((t : ℝ) / ρ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hchi_le_M : Cslib.Probability.PMF.chiSquare μG πG ≤ M - 1 := by
    have hsupp_sub : μG.support ⊆ πG.support := fun x _ ↦ (πG.mem_support_iff x).mpr (hπG_ne x)
    rw [Cslib.Probability.PMF.chiSquare_eq_sum_div_sub_one hsupp_sub]
    have hsum_le : ∑ x : {x // x ∈ G}, (μG x).toReal ^ 2 / (πG x).toReal ≤ M := by
      calc ∑ x : {x // x ∈ G}, (μG x).toReal ^ 2 / (πG x).toReal
          ≤ ∑ x : {x // x ∈ G}, M * (μG x).toReal := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hx_pos : 0 < (πG x).toReal := ENNReal.toReal_pos (hπG_ne x) (πG.apply_ne_top x)
            rw [div_le_iff₀ hx_pos, hμG x, condPMF_apply_toReal]
            have hle : (μ x.1).toReal ≤ M * ((π x.1).toReal / pG) := by
              calc (μ x.1).toReal ≤ M * (π x.1).toReal := hM x.1 x.2
                _ ≤ M * ((π x.1).toReal / pG) := by
                  gcongr
                  exact le_div_self ENNReal.toReal_nonneg hG_pos hpG_le1
            nlinarith [ENNReal.toReal_nonneg (a := μ x.1)]
        _ = M * ∑ x : {x // x ∈ G}, (μG x).toReal := (Finset.mul_sum ..).symm
        _ = M := by rw [Cslib.Probability.PMF.sum_toReal μG, mul_one]
    linarith
  have hchi_le_pmin : Cslib.Probability.PMF.chiSquare μG πG ≤ πmin⁻¹ - 1 := by
    have hsupp_sub : μG.support ⊆ πG.support := fun x _ ↦ (πG.mem_support_iff x).mpr (hπG_ne x)
    rw [Cslib.Probability.PMF.chiSquare_eq_sum_div_sub_one hsupp_sub]
    have hsum_le : ∑ x : {x // x ∈ G}, (μG x).toReal ^ 2 / (πG x).toReal ≤ πmin⁻¹ := by
      calc ∑ x : {x // x ∈ G}, (μG x).toReal ^ 2 / (πG x).toReal
          ≤ ∑ x : {x // x ∈ G}, πmin⁻¹ * (μG x).toReal := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hx_pos : 0 < (πG x).toReal := ENNReal.toReal_pos (hπG_ne x) (πG.apply_ne_top x)
            have hx_ge : πmin ≤ (πG x).toReal := by
              rw [condPMF_apply_toReal]
              exact (hπmin x.1).trans (le_div_self ENNReal.toReal_nonneg hG_pos hpG_le1)
            have hμ_le1 : (μG x).toReal ≤ 1 := by
              have h1 := Cslib.Probability.PMF.sum_toReal μG
              have hle := Finset.single_le_sum (f := fun y ↦ (μG y).toReal)
                (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
              linarith
            rw [div_le_iff₀ hx_pos]
            have hinv : 1 ≤ πmin⁻¹ * (πG x).toReal := by
              have := mul_le_mul_of_nonneg_left hx_ge (inv_nonneg.mpr hπmin_pos.le)
              rwa [inv_mul_cancel₀ hπmin_pos.ne'] at this
            nlinarith [ENNReal.toReal_nonneg (a := μG x)]
        _ = πmin⁻¹ * ∑ x : {x // x ∈ G}, (μG x).toReal := (Finset.mul_sum ..).symm
        _ = πmin⁻¹ := by rw [Cslib.Probability.PMF.sum_toReal μG, mul_one]
    linarith
  set νR : PMF {x // x ∈ G} := μG.bind (PR ^ t : Cslib.Probability.MarkovChain _)
  have hR_to_πG :
      ∑ x : {x // x ∈ G}, |(νR x).toReal - (πG x).toReal| ≤
        Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) * Real.exp (-((t : ℝ) / ρ)) := by
    have hd := hrevR.dist_bind_pow_le hπG_ne μG t
    rw [Cslib.Probability.PMF.dist_eq] at hd
    have hmul : ∑ x : {x // x ∈ G}, |(νR x).toReal - (πG x).toReal| ≤
        Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) * PR.spectralContraction πG ^ t := by
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_left hcontr_pow (Real.sqrt_nonneg _))
  have hleak := one_sub_sum_subStochasticPow_le hrev hlazy G hsupp hM_nn hM t
  have hsub_le_R := subStochasticPow_le_reflectedPow P G μG hμG t
  have hG_tri :
      ∑ x ∈ G, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal| ≤
        (1 - ∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x) +
          (∑ x : {x // x ∈ G}, |(νR x).toReal - (πG x).toReal|) + b := by
    rw [← Finset.sum_coe_sort G
      (fun x ↦ |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal|)]
    calc ∑ x : {x // x ∈ G}, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x.1 - (π x.1).toReal|
        ≤ ∑ x : {x // x ∈ G},
            (|subStochasticPow P G t (fun z ↦ (μ z).toReal) x.1 - (νR x).toReal| +
              |(νR x).toReal - (πG x).toReal| + |(πG x).toReal - (π x.1).toReal|) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h1 := abs_sub_le (subStochasticPow P G t (fun z ↦ (μ z).toReal) x.1)
            (νR x).toReal (π x.1).toReal
          have h2 := abs_sub_le (νR x).toReal (πG x).toReal (π x.1).toReal
          linarith
      _ = (∑ x : {x // x ∈ G},
              ((νR x).toReal - subStochasticPow P G t (fun z ↦ (μ z).toReal) x.1)) +
            (∑ x : {x // x ∈ G}, |(νR x).toReal - (πG x).toReal|) +
            ∑ x : {x // x ∈ G}, ((πG x).toReal - (π x.1).toReal) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsub_le_R x))]
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hle : (π x.1).toReal ≤ (πG x).toReal := by
              rw [condPMF_apply_toReal]
              exact le_div_self ENNReal.toReal_nonneg hG_pos hpG_le1
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      _ = (1 - ∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x) +
            (∑ x : {x // x ∈ G}, |(νR x).toReal - (πG x).toReal|) + b := by
          have hs1 : ∑ x : {x // x ∈ G}, subStochasticPow P G t (fun z ↦ (μ z).toReal) x.1 =
              ∑ x ∈ G, subStochasticPow P G t (fun z ↦ (μ z).toReal) x :=
            Finset.sum_coe_sort G fun x ↦ subStochasticPow P G t (fun z ↦ (μ z).toReal) x
          have hs2 : ∑ x : {x // x ∈ G}, (π x.1).toReal = ∑ x ∈ G, (π x).toReal :=
            Finset.sum_coe_sort G fun x ↦ (π x).toReal
          rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal νR, hs1,
            Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal πG, hs2]
          linarith
  have hB_part :
      ∑ x ∈ Finset.univ \ G, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal| =
        b := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsupp_real : ∀ z, z ∉ G → (μ z).toReal = 0 := fun z hz ↦ by
      rw [hsupp z hz, ENNReal.toReal_zero]
    rw [subStochasticPow_eq_zero_of_not_mem P G hsupp_real t x (Finset.mem_sdiff.mp hx).2,
      zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
  have htotal :
      ∑ x : S, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal| ≤
        (1 / 2) * M * (t : ℝ) * b + 2 * b +
          Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) * Real.exp (-((t : ℝ) / ρ)) := by
    have hsplit :
        ∑ x : S, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal| =
          (∑ x ∈ G, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal|) +
            ∑ x ∈ Finset.univ \ G,
              |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal| := by
      have h1 := (Finset.sum_add_sum_compl G
        (fun x ↦ |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal|)).symm
      have hcompl : Gᶜ = Finset.univ \ G := by ext x; simp
      rwa [hcompl] at h1
    rw [hsplit, hB_part]
    linarith
  refine htotal.trans ?_
  rcases hb_nn.eq_or_lt with hb0 | hb_pos
  · rw [← hb0]
    have hsqrt_le : Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) ≤ πmin⁻¹ := by
      have h1 : Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) ≤ Real.sqrt πmin⁻¹ :=
        Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt πmin⁻¹ ≤ πmin⁻¹ := by
        rw [Real.sqrt_le_iff]
        have h1le : 1 ≤ πmin⁻¹ := by rw [one_le_inv₀ hπmin_pos]; linarith
        exact ⟨by positivity, by nlinarith⟩
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos (-((t : ℝ) / ρ))).le
    linarith
  · by_cases hMt : 4 ≤ M * (t : ℝ)
    · have hsqrt_le : Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) ≤ πmin⁻¹ := by
        have h1 : Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) ≤ Real.sqrt πmin⁻¹ :=
          Real.sqrt_le_sqrt (by linarith)
        have h2 : Real.sqrt πmin⁻¹ ≤ πmin⁻¹ := by
          rw [Real.sqrt_le_iff]
          have h1le : 1 ≤ πmin⁻¹ := by rw [one_le_inv₀ hπmin_pos]; linarith
          exact ⟨by positivity, by nlinarith⟩
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos (-((t : ℝ) / ρ))).le
      nlinarith
    · push Not at hMt
      have hB_nonempty : (Finset.univ \ G).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hb0 : b = 0 := by
          dsimp only [b]
          rw [hempty, Finset.sum_empty]
        linarith
      obtain ⟨b₀, hb₀⟩ := hB_nonempty
      have hπmin_b : πmin ≤ b :=
        (hπmin b₀).trans (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hb₀)
      have hsmall := small_t_leaky_algebra hb_pos (by linarith) hπmin_pos hπmin_b
        (by linarith) (by rwa [show 1 - b = pG by linarith]) hρ_ge1 ht_pos hMt
      have hsqrt_M : Real.sqrt (Cslib.Probability.PMF.chiSquare μG πG) ≤ Real.sqrt (M - 1) :=
        Real.sqrt_le_sqrt hchi_le_M
      have hmul := mul_le_mul_of_nonneg_right hsqrt_M (Real.exp_pos (-((t : ℝ) / ρ))).le
      linarith

/-! ### Sharpness Counterexample (Laziness Is Necessary) and Non-Vacuity Witness -/

/-- Counterexample showing that Theorem 3.2 fails without laziness:
on the 2-state periodic chain `P(true, false) = P(false, true) = 1` with uniform stationary
distribution `π` and `G = univ` (`B = ∅`), the chain is reversible with canonical-path congestion
`ρ = 1 / 2`, yet from `μ = δ_{true}` (`M = 2`) at `t = 2`,
`‖μ P_G^2 - π‖₁ = 1 > 0 + π_min⁻¹ exp (-2 / (1 / 2)) = 2 e^{-4}`. -/
theorem leaky_markov_chain_nonlazy_counterexample :
    ∃ (P : Cslib.Probability.MarkovChain Bool) (π : PMF Bool) (μ : PMF Bool)
      (hG : 0 < ∑ x ∈ (Finset.univ : Finset Bool), (π x).toReal)
      (Γ : CanonicalPathsOn (reflectedChain P Finset.univ) Finset.univ),
      P.IsReversible π ∧
      (∀ x : Bool, (1 / 2 : ℝ) ≤ (π x).toReal) ∧
      HasPathCongestionOn (reflectedChain P Finset.univ) (condPMF π Finset.univ hG)
        Finset.univ Γ (1 / 2) ∧
      (∀ x ∈ (Finset.univ : Finset Bool), (μ x).toReal ≤ 2 * (π x).toReal) ∧
      (2 : ℝ) * (2 : ℕ) * (∑ b ∈ (Finset.univ : Finset Bool) \ Finset.univ, (π b).toReal) +
        ((1 / 2 : ℝ))⁻¹ * Real.exp (-((2 : ℝ) / (1 / 2))) <
        ∑ x : Bool, |subStochasticPow P Finset.univ 2 (fun z ↦ (μ z).toReal) x - (π x).toReal| := by
  let P : Cslib.Probability.MarkovChain Bool := { step b := PMF.pure (!b) }
  let π : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
  let μ : PMF Bool := PMF.pure true
  have hπ_val : ∀ x : Bool, (π x).toReal = 1 / 2 := fun x ↦ by
    simp [π, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hG : 0 < ∑ x ∈ (Finset.univ : Finset Bool), (π x).toReal := by
    simp [hπ_val]
  have hrev : P.IsReversible π := by
    intro x y
    cases x <;> cases y <;> simp [P, π, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hPR_ne : ∀ x y : {b : Bool // b ∈ (Finset.univ : Finset Bool)},
      x ≠ y → reflectedChain P Finset.univ x y = 1 := by
    intro x y hxy
    rw [reflectedChain_apply_ne P Finset.univ hxy]
    have hxne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    cases hx : x.1 <;> cases hy : y.1 <;> simp_all [P]
  let Γ : CanonicalPathsOn (reflectedChain P Finset.univ) Finset.univ :=
    { path := fun x y ↦ if x = y then [x] else [x, y]
      head_eq := fun x _ y _ ↦ by split_ifs <;> rfl
      last_eq := fun x _ y _ ↦ by
        split_ifs with h
        · subst h; rfl
        · rfl
      mem_sub := fun x _ y _ v _ ↦ Finset.mem_univ v
      adj := fun x _ y _ e he ↦ by
        split_ifs at he with h
        · rw [pathEdges_singleton] at he; exact absurd he List.not_mem_nil
        · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
          subst he
          rw [hPR_ne x y h]; exact one_ne_zero
      nodup := fun x _ y _ ↦ by
        split_ifs with h
        · exact List.nodup_singleton x
        · exact List.nodup_cons.mpr
            ⟨fun hx ↦ h (List.mem_singleton.mp hx), List.nodup_singleton y⟩ }
  have hcong : HasPathCongestionOn (reflectedChain P Finset.univ) (condPMF π Finset.univ hG)
      Finset.univ Γ (1 / 2) := by
    intro u _ v _ huv _
    have hπG : ∀ x : {b : Bool // b ∈ (Finset.univ : Finset Bool)},
        (condPMF π Finset.univ hG x).toReal = 1 / 2 := fun x ↦ by
      rw [condPMF_apply_toReal, hπ_val x.1, Cslib.Probability.PMF.sum_toReal π, div_one]
    rw [hPR_ne u v huv, ENNReal.toReal_one, hπG u]
    refine le_trans (le_of_eq ?_) (by norm_num : (1 / 4 : ℝ) ≤ (1 / 2) * (1 / 2) * 1)
    trans (∑ x ∈ (Finset.univ : Finset {b : Bool // b ∈ (Finset.univ : Finset Bool)}),
      ∑ y ∈ (Finset.univ : Finset {b : Bool // b ∈ (Finset.univ : Finset Bool)}),
        if x = u ∧ y = v then (1 / 4 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y
      · have hnot : ¬(x = u ∧ y = v) := fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans (hxy.trans h2))
        have hpath : Γ.path x y = [x] := ite_eq_left hxy
        rw [hpath, ite_eq_right hnot, ite_eq_right]
        rw [pathEdges_singleton]; exact List.not_mem_nil
      · have hpath : Γ.path x y = [x, y] := ite_eq_right hxy
        rw [hpath, hπG x, hπG y]
        have heq : ((u, v) ∈ pathEdges [x, y]) ↔ (u = x ∧ v = y) := by
          rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton, Prod.mk.injEq]
        by_cases h : u = x ∧ v = y
        · have h' : x = u ∧ y = v := ⟨h.1.symm, h.2.symm⟩
          rw [ite_eq_left (heq.mpr h), ite_eq_left h', pathLen_eq_length,
            pathEdges_cons_cons, pathEdges_singleton, List.length_singleton, Nat.cast_one, mul_one]
          norm_num
        · have h' : ¬(x = u ∧ y = v) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
          rw [ite_eq_right (fun hm ↦ h (heq.mp hm)), ite_eq_right h']
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · exact ite_eq_left ⟨rfl, rfl⟩
        · intro y _ hyv; exact ite_eq_right fun h ↦ hyv h.2
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro x _ hxu
        exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hxu h.1
      · intro hu; exact absurd (Finset.mem_univ u) hu
  refine ⟨P, π, μ, hG, Γ, hrev, fun x ↦ (hπ_val x).ge, hcong, ?_, ?_⟩
  · intro x _
    rw [hπ_val x]
    cases x <;> simp [μ]
  · have hstep1 : subStochasticPow P Finset.univ 1 (fun z ↦ (μ z).toReal) =
        fun z ↦ if z = false then 1 else 0 := by
      funext y
      rw [subStochasticPow_succ, subStochasticPow_zero, subStochasticStep,
        ite_eq_left (Finset.mem_univ y), Fintype.sum_bool]
      cases y <;> simp [P, μ]
    have hstep2 : subStochasticPow P Finset.univ 2 (fun z ↦ (μ z).toReal) =
        fun z ↦ if z = true then 1 else 0 := by
      funext y
      rw [subStochasticPow_succ, hstep1, subStochasticStep,
        ite_eq_left (Finset.mem_univ y), Fintype.sum_bool]
      cases y <;> simp [P]
    rw [hstep2, Finset.sdiff_self, Finset.sum_empty, mul_zero, zero_add]
    have hlhs : ∑ x : Bool, |(if x = true then (1 : ℝ) else 0) - (π x).toReal| = 1 := by
      rw [Fintype.sum_bool, hπ_val true, hπ_val false]
      norm_num
    rw [hlhs]
    have hexp : Real.exp (-((2 : ℝ) / (1 / 2))) < 1 / 4 := by
      have harg : -((2 : ℝ) / (1 / 2)) = -4 := by norm_num
      rw [harg, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
      have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h16 : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h16
      norm_num at h16 ⊢
      linarith
    linarith

/-- Concrete non-vacuity witness for Theorem 3.2 (`leaky_markov_chain_mixing`) on a 3-state lazy
reversible chain (`Fin 3`, `G = {0, 1}`, `B = {2}`, uniform `π = (1/3, 1/3, 1/3)`, `μ` uniform
on `G` with `M = 3/2`, congestion `ρ = 2`). -/
theorem leaky_markov_chain_witness :
    ∃ (P : Cslib.Probability.MarkovChain (Fin 3)) (π μ : PMF (Fin 3)) (G : Finset (Fin 3))
      (hG : 0 < ∑ x ∈ G, (π x).toReal)
      (Γ : CanonicalPathsOn (reflectedChain P G) Finset.univ),
      P.IsReversible π ∧
      (∀ x : Fin 3, (2 : ℝ≥0∞)⁻¹ ≤ P x x) ∧
      2 ≤ G.card ∧
      (Finset.univ \ G).Nonempty ∧
      (∀ x : Fin 3, (1 / 3 : ℝ) ≤ (π x).toReal) ∧
      HasPathCongestionOn (reflectedChain P G) (condPMF π G hG) Finset.univ Γ 2 ∧
      (∀ x, x ∉ G → μ x = 0) ∧
      (∀ x ∈ G, (μ x).toReal ≤ (3 / 2 : ℝ) * (π x).toReal) ∧
      ∀ t : ℕ,
        ∑ x : Fin 3, |subStochasticPow P G t (fun z ↦ (μ z).toReal) x - (π x).toReal| ≤
          (3 / 2 : ℝ) * (t : ℝ) * (∑ b ∈ Finset.univ \ G, (π b).toReal) +
            (1 / 3 : ℝ)⁻¹ * Real.exp (-((t : ℝ) / 2)) := by
  have h12 : (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := one_div 2
  have hsumP : ∀ x : Fin 3,
      ∑ y : Fin 3, (if y = x then (1 / 2 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞)) = 1 := by
    intro x
    have heq : (1 / 2 : ℝ≥0∞) + 1 / 4 + 1 / 4 = 1 := by
      have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rw [h2, h4, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [Fin.sum_univ_three]
    fin_cases x <;> simp_all [add_comm, add_left_comm]
  let P : Cslib.Probability.MarkovChain (Fin 3) :=
    { step x := PMF.ofFintype (fun y : Fin 3 ↦ if y = x then (1 / 2 : ℝ≥0∞) else (1 / 4 : ℝ≥0∞))
        (hsumP x) }
  let π : PMF (Fin 3) := Cslib.Probability.PMF.uniformOfFintype (Fin 3)
  let G : Finset (Fin 3) := {0, 1}
  let μ : PMF (Fin 3) := PMF.ofFintype (fun x : Fin 3 ↦ if x ∈ G then (1 / 2 : ℝ≥0∞) else 0)
    (by rw [Fin.sum_univ_three]; simp [G, ENNReal.inv_two_add_inv_two])
  have hπ_val : ∀ x : Fin 3, (π x).toReal = 1 / 3 := fun x ↦ by
    simp [π, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hG_pos : 0 < ∑ x ∈ G, (π x).toReal := by
    have : ∑ x ∈ G, (π x).toReal = 2 / 3 := by simp [G, hπ_val]; norm_num
    linarith
  have hrev : P.IsReversible π := by
    intro x y
    change π x * PMF.ofFintype _ (hsumP x) y = π y * PMF.ofFintype _ (hsumP y) x
    rw [PMF.ofFintype_apply, PMF.ofFintype_apply]
    simp only [π, Cslib.Probability.PMF.uniformOfFintype_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  have hlazy : ∀ x : Fin 3, (2 : ℝ≥0∞)⁻¹ ≤ P x x := fun x ↦ by
    change (2 : ℝ≥0∞)⁻¹ ≤ PMF.ofFintype _ (hsumP x) x
    rw [PMF.ofFintype_apply, ite_eq_left rfl, h12]
  have hPR_ne : ∀ x y : {z : Fin 3 // z ∈ G}, x ≠ y → reflectedChain P G x y = 1 / 4 := by
    intro x y hxy
    rw [reflectedChain_apply_ne P G hxy]
    change PMF.ofFintype _ (hsumP x.1) y.1 = _
    rw [PMF.ofFintype_apply, ite_eq_right (fun h ↦ hxy (Subtype.ext h.symm))]
  let Γ : CanonicalPathsOn (reflectedChain P G) Finset.univ :=
    { path := fun x y ↦ if x = y then [x] else [x, y]
      head_eq := fun x _ y _ ↦ by split_ifs <;> rfl
      last_eq := fun x _ y _ ↦ by
        split_ifs with h
        · subst h; rfl
        · rfl
      mem_sub := fun x _ y _ v _ ↦ Finset.mem_univ v
      adj := fun x _ y _ e he ↦ by
        split_ifs at he with h
        · rw [pathEdges_singleton] at he; exact absurd he List.not_mem_nil
        · rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he
          subst he
          rw [hPR_ne x y h]; norm_num
      nodup := fun x _ y _ ↦ by
        split_ifs with h
        · exact List.nodup_singleton x
        · exact List.nodup_cons.mpr
            ⟨fun hx ↦ h (List.mem_singleton.mp hx), List.nodup_singleton y⟩ }
  have hcong : HasPathCongestionOn (reflectedChain P G) (condPMF π G hG_pos) Finset.univ Γ 2 := by
    intro u _ v _ huv _
    have hπG : ∀ x : {z : Fin 3 // z ∈ G}, (condPMF π G hG_pos x).toReal = 1 / 2 := fun x ↦ by
      rw [condPMF_apply_toReal, hπ_val x.1]
      have hs : ∑ y ∈ G, (π y).toReal = 2 / 3 := by simp [G, hπ_val]; norm_num
      rw [hs]; norm_num
    rw [hPR_ne u v huv, hπG u]
    have h4 : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by simp
    rw [h4]
    refine le_trans (le_of_eq ?_) (by norm_num : (1 / 4 : ℝ) ≤ 2 * (1 / 2) * (1 / 4))
    trans (∑ x ∈ (Finset.univ : Finset {z : Fin 3 // z ∈ G}),
      ∑ y ∈ (Finset.univ : Finset {z : Fin 3 // z ∈ G}),
        if x = u ∧ y = v then (1 / 4 : ℝ) else 0)
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : x = y
      · have hnot : ¬(x = u ∧ y = v) := fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans (hxy.trans h2))
        have hpath : Γ.path x y = [x] := ite_eq_left hxy
        rw [hpath, ite_eq_right hnot, ite_eq_right]
        rw [pathEdges_singleton]; exact List.not_mem_nil
      · have hpath : Γ.path x y = [x, y] := ite_eq_right hxy
        rw [hpath, hπG x, hπG y]
        have heq : ((u, v) ∈ pathEdges [x, y]) ↔ (u = x ∧ v = y) := by
          rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton, Prod.mk.injEq]
        by_cases h : u = x ∧ v = y
        · have h' : x = u ∧ y = v := ⟨h.1.symm, h.2.symm⟩
          rw [ite_eq_left (heq.mpr h), ite_eq_left h', pathLen_eq_length,
            pathEdges_cons_cons, pathEdges_singleton, List.length_singleton, Nat.cast_one, mul_one]
          norm_num
        · have h' : ¬(x = u ∧ y = v) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
          rw [ite_eq_right (fun hm ↦ h (heq.mp hm)), ite_eq_right h']
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · exact ite_eq_left ⟨rfl, rfl⟩
        · intro y _ hyv; exact ite_eq_right fun h ↦ hyv h.2
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro x _ hxu; exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hxu h.1
      · intro hu; exact absurd (Finset.mem_univ u) hu
  have hsupp : ∀ x, x ∉ G → μ x = 0 := fun x hx ↦ by
    simp [μ, PMF.ofFintype_apply, hx]
  have hM : ∀ x ∈ G, (μ x).toReal ≤ (3 / 2 : ℝ) * (π x).toReal := fun x hx ↦ by
    simp [μ, PMF.ofFintype_apply, hx, hπ_val x]; norm_num
  refine ⟨P, π, μ, G, hG_pos, Γ, hrev, hlazy, by decide,
    ⟨2, by simp [G]⟩, fun x ↦ (hπ_val x).ge, hcong, hsupp, hM, ?_⟩
  intro t
  exact leaky_markov_chain_mixing hrev hlazy (by norm_num) (fun x ↦ (hπ_val x).ge) G
    (by decide) hG_pos (by norm_num) hcong hsupp hM t

end Papers.arxiv_2011_15094
