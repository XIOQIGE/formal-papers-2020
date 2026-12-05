module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guidan Yao, Ahmed M. Bedewy, Ness B.
   Shroff, "Battle between Rate and Error in Minimizing Age of Information", arXiv:2012.09351
   (v1), https://arxiv.org/abs/2012.09351. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# System Model, Continuous-Time AoI, and Controlled Trajectory Measure

This module formalizes the two-rate status update system model, continuous-time Age of Information
(AoI) evolution, and controlled MDP trajectory probability space for Guidan Yao, Ahmed M. Bedewy,
and Ness B. Shroff, *"Battle between Rate and Error in Minimizing Age of Information"*
(`arXiv:2012.09351v1`).

## Main declarations

- `delay`, `errProb`, `meanDelay`: transmission delay $d_u$, error probability $p_u$, and mean
  delay $d / (1 - p)$ for low-rate (`0 : Fin 2`) and high-rate (`1 : Fin 2`) transmissions.
- `AgeState`, `AgeState.ofDelay`, `AgeState.addDelay`, `AgeState.step`, `AgeState.nonneg`,
  `AgeState.finite_le`: countable ordered state space
  $\mathcal{S} = \{l d_1 + v d_2 : l, v \in \mathbb{N}\}$ with sublevel finiteness.
- `deliveryTime`, `sampleAge`, `lastUpdateGenTime`, `ageTrajectory`, `ageTrajectory_eq_on_Ico`,
  `continuousWithinAt_ageTrajectory_Ici`, `intervalIntegral_ageTrajectory`: continuous-time AoI
  process $\Delta(t) = t - U(t)$, right-continuity on $[0, \infty)$, and exact trapezoidal
  integral $\int_0^{D_n} \Delta(t)\,dt = \sum_{i=0}^{n-1} (a_i Y_i + \frac{1}{2} Y_i^2)$.
- `CausalPolicy`, `StationaryPolicy`, `StationaryPolicy.toCausalPolicy`, `constLowPolicy`,
  `constHighPolicy`, `randomPolicy`: causal and stationary transmission selection policies.
- `stepKernel`, `pathMeasure`, `ae_age_le`, `integrable_step_fn`, `integral_init_step`,
  `integral_next_step`, `integral_state_next_step`, `integral_age_le`, `stationaryStepOp`,
  `integral_stationary_state_eq`, `integral_stationary_pair_eq`: Ionescu–Tulcea trajectory measure
  $\mathbb{P}_{\pi, a_0}$ and expectation/integrability API.
- `trajStepDuration`, `trajDeliveryInd`, `trajDeliveryTime`, `trajAgeTrajectory`,
  `ae_sampleAge_traj_eq`, `ae_intervalIntegral_trajAgeTrajectory`,
  `integral_trajDeliveryTime`, `integral_intervalIntegral_trajAgeTrajectory`: sample-path
  realization of $D_n$ and $\Delta(t)$ on `pathMeasure` and exact stage-area expectation identity.

## Source correspondence

- `model.tex` (Section 2 `\label{sec2}`): `delay`, `errProb`,
  `deliveryTime`, `sampleAge`, `lastUpdateGenTime`, `ageTrajectory`, `ageTrajectory_eq_on_Ico`,
  `continuousWithinAt_ageTrajectory_Ici`.
- `optimization_prob.tex` (Section 3 `\label{sec3}`, Section 3.2 `\label{mdp}`) and `appendix0.tex`:
  `intervalIntegral_ageTrajectory`, `AgeState`, `CausalPolicy`, `pathMeasure`,
  `trajDeliveryTime`, `trajAgeTrajectory`, `integral_trajDeliveryTime`,
  `integral_intervalIntegral_trajAgeTrajectory`.
-/

@[expose] public section

namespace Papers.arxiv_2012_09351

open MeasureTheory Filter Topology ProbabilityTheory

section ParametersAndStateSpace

/-- Transmission delay $d_u$ for action $u \in \mathrm{Fin}\,2$
(`0` = low rate, `1` = high rate). -/
def delay (d₁ d₂ : ℝ) (u : Fin 2) : ℝ := if u = 0 then d₁ else d₂
lemma delay_def (d₁ d₂ : ℝ) (u : Fin 2) : delay d₁ d₂ u = if u = 0 then d₁ else d₂ := rfl
@[simp, grind =] lemma delay_zero (d₁ d₂ : ℝ) : delay d₁ d₂ 0 = d₁ := rfl
@[simp, grind =] lemma delay_one (d₁ d₂ : ℝ) : delay d₁ d₂ 1 = d₂ := rfl

/-- Error probability $p_u$ for action $u \in \mathrm{Fin}\,2$ (`0` = low rate, `1` = high rate). -/
def errProb (p₁ p₂ : ℝ) (u : Fin 2) : ℝ := if u = 0 then p₁ else p₂
lemma errProb_def (p₁ p₂ : ℝ) (u : Fin 2) : errProb p₁ p₂ u = if u = 0 then p₁ else p₂ := rfl
@[simp, grind =] lemma errProb_zero (p₁ p₂ : ℝ) : errProb p₁ p₂ 0 = p₁ := rfl
@[simp, grind =] lemma errProb_one (p₁ p₂ : ℝ) : errProb p₁ p₂ 1 = p₂ := rfl

/-- Mean transmission delay $\bar{d} = d / (1 - p)$. -/
noncomputable def meanDelay (d p : ℝ) : ℝ := d / (1 - p)
lemma meanDelay_def (d p : ℝ) : meanDelay d p = d / (1 - p) := rfl

lemma delay_pos {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (u : Fin 2) : 0 < delay d₁ d₂ u := by
  fin_cases u <;> simp [hd₁, hd₂]

lemma delay_nonneg {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (u : Fin 2) : 0 ≤ delay d₁ d₂ u := by
  fin_cases u <;> simp [hd₁, hd₂]

lemma delay_le_left {d₁ d₂ : ℝ} (hd : d₂ ≤ d₁) (u : Fin 2) : delay d₁ d₂ u ≤ d₁ := by
  fin_cases u <;> simp [hd]

lemma right_le_delay {d₁ d₂ : ℝ} (hd : d₂ ≤ d₁) (u : Fin 2) : d₂ ≤ delay d₁ d₂ u := by
  fin_cases u <;> simp [hd]

lemma errProb_nonneg {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (u : Fin 2) :
    0 ≤ errProb p₁ p₂ u := by
  fin_cases u <;> simp [hp₁, hp₂]

lemma errProb_le_one {p₁ p₂ : ℝ} (hp₁ : p₁ ≤ 1) (hp₂ : p₂ ≤ 1) (u : Fin 2) :
    errProb p₁ p₂ u ≤ 1 := by
  fin_cases u <;> simp [hp₁, hp₂]

lemma errProb_le_right {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) (u : Fin 2) : errProb p₁ p₂ u ≤ p₂ := by
  fin_cases u <;> simp [hp]

/-- Discrete age state space $\mathcal{S} = \{l d_1 + v d_2 : l, v \in \mathbb{N}\}$. -/
def AgeState (d₁ d₂ : ℝ) : Type :=
  {a : ℝ // ∃ l v : ℕ, a = (l : ℝ) * d₁ + (v : ℝ) * d₂}

instance (d₁ d₂ : ℝ) : CoeOut (AgeState d₁ d₂) ℝ where coe a := a.1
noncomputable instance (d₁ d₂ : ℝ) : LinearOrder (AgeState d₁ d₂) := Subtype.instLinearOrder _
instance (d₁ d₂ : ℝ) : Zero (AgeState d₁ d₂) where zero := ⟨0, 0, 0, by simp⟩
instance (d₁ d₂ : ℝ) : Inhabited (AgeState d₁ d₂) where default := 0
instance (d₁ d₂ : ℝ) : MeasurableSpace (AgeState d₁ d₂) := Subtype.instMeasurableSpace
instance (d₁ d₂ : ℝ) : MeasurableSingletonClass (AgeState d₁ d₂) :=
  Subtype.instMeasurableSingletonClass

instance (d₁ d₂ : ℝ) : Countable (AgeState d₁ d₂) := by
  classical
  refine Function.Injective.countable
    (f := fun a : AgeState d₁ d₂ ↦ (a.2.choose, a.2.choose_spec.choose)) ?_
  intro a b hab
  exact Subtype.ext (a.2.choose_spec.choose_spec.trans
    ((congrArg (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * d₁ + (q.2 : ℝ) * d₂) hab).trans
      b.2.choose_spec.choose_spec.symm))

@[ext] lemma AgeState.ext {d₁ d₂ : ℝ} {a b : AgeState d₁ d₂} (h : (a : ℝ) = b) : a = b :=
  Subtype.ext h

lemma AgeState.coe_zero (d₁ d₂ : ℝ) : ((0 : AgeState d₁ d₂) : ℝ) = 0 := rfl

@[simp, grind =] lemma AgeState.coe_le_coe {d₁ d₂ : ℝ} {a b : AgeState d₁ d₂} :
    ((a : ℝ) ≤ (b : ℝ)) ↔ a ≤ b := Iff.rfl

@[simp, grind =] lemma AgeState.coe_lt_coe {d₁ d₂ : ℝ} {a b : AgeState d₁ d₂} :
    ((a : ℝ) < (b : ℝ)) ↔ a < b := Iff.rfl

/-- Post-delivery reset age state $d_u \in \mathcal{S}$. -/
def AgeState.ofDelay (d₁ d₂ : ℝ) (u : Fin 2) : AgeState d₁ d₂ :=
  if hu : u = 0 then ⟨d₁, 1, 0, by simp⟩ else ⟨d₂, 0, 1, by simp⟩

@[simp, grind =] lemma AgeState.coe_ofDelay (d₁ d₂ : ℝ) (u : Fin 2) :
    (AgeState.ofDelay d₁ d₂ u : ℝ) = delay d₁ d₂ u := by
  fin_cases u <;> rfl

/-- Post-failure incremented age state $a + d_u \in \mathcal{S}$. -/
def AgeState.addDelay (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) : AgeState d₁ d₂ :=
  ⟨(a : ℝ) + delay d₁ d₂ u, by
    rcases a with ⟨x, l, v, rfl⟩; fin_cases u
    · refine ⟨l + 1, v, ?_⟩; push_cast; simp; ring
    · refine ⟨l, v + 1, ?_⟩; push_cast; simp; ring⟩

@[simp, grind =] lemma AgeState.coe_addDelay (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) :
    (AgeState.addDelay d₁ d₂ a u : ℝ) = (a : ℝ) + delay d₁ d₂ u := rfl

/-- One-step age transition (`true` resets to $d_u$; `false` increments to $a + d_u$). -/
def AgeState.step (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) (succ : Bool) : AgeState d₁ d₂ :=
  if succ then AgeState.ofDelay d₁ d₂ u else AgeState.addDelay d₁ d₂ a u

@[simp, grind =] lemma AgeState.step_true (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) :
    AgeState.step d₁ d₂ a u true = AgeState.ofDelay d₁ d₂ u := rfl

@[simp, grind =] lemma AgeState.step_false (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2) :
    AgeState.step d₁ d₂ a u false = AgeState.addDelay d₁ d₂ a u := rfl

@[simp, grind =] lemma AgeState.coe_step (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) (u : Fin 2)
    (succ : Bool) :
    (AgeState.step d₁ d₂ a u succ : ℝ) =
      if succ then delay d₁ d₂ u else (a : ℝ) + delay d₁ d₂ u := by
  cases succ <;> simp

lemma AgeState.nonneg {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : AgeState d₁ d₂) :
    0 ≤ (a : ℝ) := by
  rcases a with ⟨x, l, v, rfl⟩; positivity

/-- Sublevel sets $\{a \in \mathcal{S} : a \le M\}$ are finite whenever $0 < d_1$ and $0 < d_2$. -/
theorem AgeState.finite_le {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (M : ℝ) :
    Set.Finite {a : AgeState d₁ d₂ | (a : ℝ) ≤ M} := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (M / d₁)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (M / d₂)
  let f : ℕ × ℕ → AgeState d₁ d₂ :=
    fun p ↦ ⟨(p.1 : ℝ) * d₁ + (p.2 : ℝ) * d₂, p.1, p.2, rfl⟩
  refine ((Finset.range N₁ ×ˢ Finset.range N₂).finite_toSet.image f).subset ?_
  rintro ⟨x, l, v, rfl⟩ hx
  have hx' : (l : ℝ) * d₁ + (v : ℝ) * d₂ ≤ M := hx
  have hl_lt : l < N₁ := by
    rw [← @Nat.cast_lt ℝ]; have hv : 0 ≤ (v : ℝ) * d₂ := by positivity
    exact lt_of_le_of_lt ((le_div_iff₀ hd₁).mpr (by linarith)) hN₁
  have hv_lt : v < N₂ := by
    rw [← @Nat.cast_lt ℝ]; have hl : 0 ≤ (l : ℝ) * d₁ := by positivity
    exact lt_of_le_of_lt ((le_div_iff₀ hd₂).mpr (by linarith)) hN₂
  exact ⟨(l, v), Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hl_lt, Finset.mem_range.mpr hv_lt⟩), Subtype.ext rfl⟩

end ParametersAndStateSpace

section ContinuousTimeAoI

/-- Packet delivery epoch $D_n = \sum_{i=0}^{n-1} Y_i$ (with $D_0 = 0$). -/
def deliveryTime (Y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => deliveryTime Y n + Y n

@[simp, grind =] lemma deliveryTime_zero (Y : ℕ → ℝ) : deliveryTime Y 0 = 0 := rfl
@[simp, grind =] lemma deliveryTime_succ (Y : ℕ → ℝ) (n : ℕ) :
    deliveryTime Y (n + 1) = deliveryTime Y n + Y n := rfl

private lemma deliveryTime_strictMono {Y : ℕ → ℝ} (hY : ∀ n, 0 < Y n) :
    StrictMono (deliveryTime Y) :=
  strictMono_nat_of_lt_succ fun n ↦ by simp [hY n]

/-- Discrete sampled age $a_n = \Delta(D_n)$ at delivery epoch $D_n$. -/
def sampleAge (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) : ℕ → ℝ
  | 0 => a₀
  | n + 1 => if ξ n then Y n else sampleAge a₀ Y ξ n + Y n

@[simp, grind =] lemma sampleAge_zero (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) :
    sampleAge a₀ Y ξ 0 = a₀ := rfl
@[simp, grind =] lemma sampleAge_succ (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) (n : ℕ) :
    sampleAge a₀ Y ξ (n + 1) = if ξ n then Y n else sampleAge a₀ Y ξ n + Y n := rfl

private def activeGenTime (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) : ℕ → ℝ
  | 0 => -a₀
  | n + 1 => if ξ n then deliveryTime Y n else activeGenTime a₀ Y ξ n

private lemma deliveryTime_sub_activeGenTime (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) (n : ℕ) :
    deliveryTime Y n - activeGenTime a₀ Y ξ n = sampleAge a₀ Y ξ n := by
  induction n with
  | zero => simp [activeGenTime]
  | succ n ih =>
    cases hξ : ξ n
    · simp [activeGenTime, hξ]; linarith
    · simp [activeGenTime, hξ]

/-- Generation time $U(t)$ of the most recently received update packet at time $t$. -/
noncomputable def lastUpdateGenTime (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) (t : ℝ) : ℝ := by
  classical
  exact
    let S : Set ℕ := {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ t}
    if S.Nonempty then
      if BddAbove S then deliveryTime Y (sSup S)
      else sSup ((fun j ↦ deliveryTime Y j) '' S)
    else -a₀

/-- Continuous-time Age of Information process $\Delta(t) = t - U(t)$. -/
noncomputable def ageTrajectory (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) (t : ℝ) : ℝ :=
  t - lastUpdateGenTime a₀ Y ξ t

lemma ageTrajectory_def (a₀ : ℝ) (Y : ℕ → ℝ) (ξ : ℕ → Bool) (t : ℝ) :
    ageTrajectory a₀ Y ξ t = t - lastUpdateGenTime a₀ Y ξ t := rfl

private lemma lastUpdateGenTime_eq_activeGenTime (a₀ : ℝ) {Y : ℕ → ℝ} (hY : ∀ n, 0 < Y n)
    (ξ : ℕ → Bool) (i : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (deliveryTime Y i) (deliveryTime Y (i + 1))) :
    lastUpdateGenTime a₀ Y ξ t = activeGenTime a₀ Y ξ i := by
  classical
  have hmono := deliveryTime_strictMono hY
  have hS_eq : ∀ {k : ℕ} {s : ℝ}, s ∈ Set.Ico (deliveryTime Y k) (deliveryTime Y (k + 1)) →
      {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ s} =
        {j : ℕ | ξ j = true ∧ j < k} := fun {k s} hs ↦ by
    ext j; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro _
    refine ⟨fun hj ↦ ?_, fun hj ↦ (hmono.monotone (by omega)).trans hs.1⟩
    by_contra! hkj; linarith [hmono.monotone (by omega : k + 1 ≤ j + 1), hs.2]
  induction i generalizing t with
  | zero =>
    have hS : {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ t} = ∅ := by
      rw [hS_eq ht]; ext j; simp
    simp only [lastUpdateGenTime, hS, Set.not_nonempty_empty, ↓reduceIte, activeGenTime]
  | succ i ih =>
    have hS := hS_eq ht
    cases hξ : ξ i
    · have hS' : {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ t} =
          {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ deliveryTime Y i} := by
        rw [hS, hS_eq (Set.left_mem_Ico.mpr (hmono (Nat.lt_succ_self i)))]
        ext j; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hj
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ Nat.lt_succ_of_lt hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
        · exact h1
        · simp [hξ] at hj
      have hlu : lastUpdateGenTime a₀ Y ξ t = lastUpdateGenTime a₀ Y ξ (deliveryTime Y i) := by
        simp only [lastUpdateGenTime]; rw [hS']
      rw [hlu, activeGenTime, ite_eq_right (by simp [hξ])]
      exact ih (Set.left_mem_Ico.mpr (hmono (Nat.lt_succ_self i)))
    · set S : Set ℕ := {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ t}
      have hi_mem : i ∈ S := by rw [hS]; exact ⟨hξ, Nat.lt_succ_self i⟩
      have hne : S.Nonempty := ⟨i, hi_mem⟩
      have hbdd : BddAbove S := ⟨i, fun j hj ↦ by rw [hS] at hj; exact Nat.le_of_lt_succ hj.2⟩
      have hsup : sSup S = i :=
        le_antisymm (csSup_le hne fun j hj ↦ by rw [hS] at hj; exact Nat.le_of_lt_succ hj.2)
          (le_csSup hbdd hi_mem)
      simp only [lastUpdateGenTime, S, hne, ↓reduceIte, hbdd, hsup, activeGenTime, hξ]

/-- On $[D_i, D_{i+1})$, the age process grows linearly with slope `1` from $a_i$:
$\Delta(t) = a_i + (t - D_i)$. -/
theorem ageTrajectory_eq_on_Ico (a₀ : ℝ) {Y : ℕ → ℝ} (hY : ∀ n, 0 < Y n)
    (ξ : ℕ → Bool) (i : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (deliveryTime Y i) (deliveryTime Y (i + 1))) :
    ageTrajectory a₀ Y ξ t = sampleAge a₀ Y ξ i + (t - deliveryTime Y i) := by
  rw [ageTrajectory_def, lastUpdateGenTime_eq_activeGenTime a₀ hY ξ i ht]
  linarith [deliveryTime_sub_activeGenTime a₀ Y ξ i]

/-- The age process $\Delta(t)$ is right-continuous at every $t \ge 0$. -/
theorem continuousWithinAt_ageTrajectory_Ici (a₀ : ℝ) {Y : ℕ → ℝ} (hY : ∀ n, 0 < Y n)
    (ξ : ℕ → Bool) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (ageTrajectory a₀ Y ξ) (Set.Ici t) t := by
  by_cases h_ex : ∃ i : ℕ, t < deliveryTime Y (i + 1)
  · have h_ind : ∀ i : ℕ, t < deliveryTime Y (i + 1) →
        ∃ k : ℕ, t ∈ Set.Ico (deliveryTime Y k) (deliveryTime Y (k + 1)) := fun i ↦ by
      induction i with
      | zero => intro h0; exact ⟨0, by simpa using ht, h0⟩
      | succ i ih =>
        intro hi; by_cases hprev : t < deliveryTime Y (i + 1)
        · exact ih hprev
        · exact ⟨i + 1, not_lt.mp hprev, hi⟩
    obtain ⟨k, hk_mem⟩ := h_ind h_ex.choose h_ex.choose_spec
    have hev : ageTrajectory a₀ Y ξ =ᶠ[nhdsWithin t (Set.Ici t)]
        fun s ↦ sampleAge a₀ Y ξ k + (s - deliveryTime Y k) := by
      filter_upwards [Ico_mem_nhdsGE hk_mem.2] with s hs
      exact ageTrajectory_eq_on_Ico a₀ hY ξ k ⟨hk_mem.1.trans hs.1, hs.2⟩
    exact ContinuousWithinAt.congr_of_eventuallyEq (by fun_prop) hev
      (ageTrajectory_eq_on_Ico a₀ hY ξ k hk_mem)
  · push Not at h_ex
    have hev : ageTrajectory a₀ Y ξ =ᶠ[nhdsWithin t (Set.Ici t)]
        fun s ↦ s - lastUpdateGenTime a₀ Y ξ t := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
      have hS_eq : {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ s} =
          {j : ℕ | ξ j = true ∧ deliveryTime Y (j + 1) ≤ t} := by
        ext j; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
        exact fun _ ↦ ⟨fun _ ↦ h_ex j, fun hj ↦ hj.trans hs⟩
      simp only [ageTrajectory_def, lastUpdateGenTime]; rw [hS_eq]
    exact ContinuousWithinAt.congr_of_eventuallyEq (by fun_prop) hev rfl

/-- Exact trapezoidal decomposition of the cumulative age integral over $[0, D_n]$:
$\int_0^{D_n} \Delta(t)\,dt = \sum_{i=0}^{n-1} \left(a_i Y_i + \frac{1}{2} Y_i^2\right)$. -/
theorem intervalIntegral_ageTrajectory (a₀ : ℝ) {Y : ℕ → ℝ} (hY : ∀ n, 0 < Y n)
    (ξ : ℕ → Bool) (n : ℕ) :
    ∫ t in (0 : ℝ)..deliveryTime Y n, ageTrajectory a₀ Y ξ t =
      ∑ i ∈ Finset.range n, (sampleAge a₀ Y ξ i * Y i + 1 / 2 * Y i ^ 2) := by
  have step_int : ∀ i : ℕ,
      IntervalIntegrable (ageTrajectory a₀ Y ξ) volume
        (deliveryTime Y i) (deliveryTime Y (i + 1)) ∧
      ∫ t in deliveryTime Y i..deliveryTime Y (i + 1), ageTrajectory a₀ Y ξ t =
        sampleAge a₀ Y ξ i * Y i + 1 / 2 * Y i ^ 2 := fun i ↦ by
    set a := deliveryTime Y i; set b := deliveryTime Y (i + 1)
    have hab : a ≤ b := by simp [a, b, (hY i).le]
    let g : ℝ → ℝ := fun t ↦ sampleAge a₀ Y ξ i + (t - a)
    have hg_int : IntervalIntegrable g volume a b :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have h_ne : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ageTrajectory a₀ Y ξ t = g t := by
      filter_upwards [h_ne] with t htb ht_uIoc
      rw [Set.uIoc_of_le hab] at ht_uIoc
      exact ageTrajectory_eq_on_Ico a₀ hY ξ i ⟨ht_uIoc.1.le, lt_of_le_of_ne ht_uIoc.2 htb⟩
    have hae' : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → g t = ageTrajectory a₀ Y ξ t := by
      filter_upwards [hae] with t ht hmem; exact (ht hmem).symm
    have hf_int : IntervalIntegrable (ageTrajectory a₀ Y ξ) volume a b :=
      hg_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae')
    refine ⟨hf_int, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae]
    let G : ℝ → ℝ := fun t ↦ sampleAge a₀ Y ξ i * (t - a) + 1 / 2 * (t - a) ^ 2
    have hG : ∀ t ∈ Set.uIcc a b, HasDerivAt G (g t) t := fun t _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - a) 1 t := (hasDerivAt_id t).sub_const a
      have h1 : HasDerivAt (fun x ↦ sampleAge a₀ Y ξ i * (x - a)) (sampleAge a₀ Y ξ i) t := by
        convert HasDerivAt.mul (hasDerivAt_const t (sampleAge a₀ Y ξ i)) hsub using 1
        simp
      have h2 : HasDerivAt (fun x ↦ 1 / 2 * (x - a) ^ 2) (t - a) t := by
        simp_rw [sq]
        convert HasDerivAt.mul (hasDerivAt_const t (1 / 2 : ℝ)) (HasDerivAt.mul hsub hsub) using 1
        ring
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hg_int]
    have hba : b - a = Y i := by simp [a, b]
    simp only [G, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, sub_zero, hba]
  suffices h : ∀ k : ℕ,
      IntervalIntegrable (ageTrajectory a₀ Y ξ) volume 0 (deliveryTime Y k) ∧
      ∫ t in (0 : ℝ)..deliveryTime Y k, ageTrajectory a₀ Y ξ t =
        ∑ i ∈ Finset.range k, (sampleAge a₀ Y ξ i * Y i + 1 / 2 * Y i ^ 2) from (h n).2
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hk_int, hk_eq⟩ := step_int k
    refine ⟨ih.1.trans hk_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hk_int, ih.2, hk_eq,
      Finset.sum_range_succ]

end ContinuousTimeAoI

section CausalPoliciesAndTrajectoryMeasure

/-- Stationary deterministic transmission selection policy mapping age state `a` to `Fin 2`. -/
abbrev StationaryPolicy (d₁ d₂ : ℝ) : Type := AgeState d₁ d₂ → Fin 2

/-- History-dependent causal transmission selection policy. -/
@[ext]
structure CausalPolicy (d₁ d₂ : ℝ) where
  /-- Initial action distribution at stage `0` given initial state `a₀`. -/
  initRule : AgeState d₁ d₂ → PMF (Fin 2)
  /-- Stage `n + 1` action distribution given trajectory prefix `h` and new state `a'`. -/
  stepRule : (n : ℕ) → (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) →
    AgeState d₁ d₂ → PMF (Fin 2)

/-- Embed a stationary deterministic policy `ζ` as a `CausalPolicy`. -/
noncomputable def StationaryPolicy.toCausalPolicy {d₁ d₂ : ℝ} (ζ : StationaryPolicy d₁ d₂) :
    CausalPolicy d₁ d₂ where
  initRule a := PMF.pure (ζ a)
  stepRule _ _ a := PMF.pure (ζ a)

@[simp, grind =] lemma StationaryPolicy.toCausalPolicy_initRule {d₁ d₂ : ℝ}
    (ζ : StationaryPolicy d₁ d₂) (a : AgeState d₁ d₂) :
    ζ.toCausalPolicy.initRule a = PMF.pure (ζ a) := rfl

@[simp, grind =] lemma StationaryPolicy.toCausalPolicy_stepRule {d₁ d₂ : ℝ}
    (ζ : StationaryPolicy d₁ d₂) (n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) (a : AgeState d₁ d₂) :
    ζ.toCausalPolicy.stepRule n h a = PMF.pure (ζ a) := rfl

/-- Stationary policy always selecting the low-rate transmission (`0 : Fin 2`). -/
noncomputable def constLowPolicy (d₁ d₂ : ℝ) : CausalPolicy d₁ d₂ :=
  StationaryPolicy.toCausalPolicy (fun _ ↦ 0)

noncomputable instance (d₁ d₂ : ℝ) : Inhabited (CausalPolicy d₁ d₂) where
  default := constLowPolicy d₁ d₂

@[simp, grind =] lemma constLowPolicy_initRule (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) :
    (constLowPolicy d₁ d₂).initRule a = PMF.pure 0 := rfl

@[simp, grind =] lemma constLowPolicy_stepRule (d₁ d₂ : ℝ) (n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) (a : AgeState d₁ d₂) :
    (constLowPolicy d₁ d₂).stepRule n h a = PMF.pure 0 := rfl

/-- Stationary policy always selecting the high-rate transmission (`1 : Fin 2`). -/
noncomputable def constHighPolicy (d₁ d₂ : ℝ) : CausalPolicy d₁ d₂ :=
  StationaryPolicy.toCausalPolicy (fun _ ↦ 1)

@[simp, grind =] lemma constHighPolicy_initRule (d₁ d₂ : ℝ) (a : AgeState d₁ d₂) :
    (constHighPolicy d₁ d₂).initRule a = PMF.pure 1 := rfl

@[simp, grind =] lemma constHighPolicy_stepRule (d₁ d₂ : ℝ) (n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) (a : AgeState d₁ d₂) :
    (constHighPolicy d₁ d₂).stepRule n h a = PMF.pure 1 := rfl

/-- Bernoulli `PMF` on `Fin 2` choosing `0` with probability `q`
and `1` with probability `1 - q`. -/
noncomputable def coinFin2PMF (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun u : Fin 2 ↦ if u = 0 then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
    (by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.sum_univ_two]; simp only [↓reduceIte, h10]
      rw [← ENNReal.ofReal_add hq₀ (sub_nonneg.mpr hq₁), add_sub_cancel, ENNReal.ofReal_one])

@[simp, grind =] lemma coinFin2PMF_zero (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    coinFin2PMF q hq₀ hq₁ 0 = ENNReal.ofReal q := rfl
@[simp, grind =] lemma coinFin2PMF_one (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    coinFin2PMF q hq₀ hq₁ 1 = ENNReal.ofReal (1 - q) := rfl

/-- Stationary randomized policy selecting low-rate `0` with probability `q ∈ [0, 1]`. -/
noncomputable def randomPolicy (d₁ d₂ q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    CausalPolicy d₁ d₂ where
  initRule _ := coinFin2PMF q hq₀ hq₁
  stepRule _ _ _ := coinFin2PMF q hq₀ hq₁

@[simp, grind =] lemma randomPolicy_initRule (d₁ d₂ q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (a : AgeState d₁ d₂) :
    (randomPolicy d₁ d₂ q hq₀ hq₁).initRule a = coinFin2PMF q hq₀ hq₁ := rfl

@[simp, grind =] lemma randomPolicy_stepRule (d₁ d₂ q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (n : ℕ) (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) (a : AgeState d₁ d₂) :
    (randomPolicy d₁ d₂ q hq₀ hq₁).stepRule n h a = coinFin2PMF q hq₀ hq₁ := rfl

/-- Bernoulli transmission-success distribution assigning probability `1 - p` to `true` (delivery
success) and `p` to `false` (transmission error). -/
noncomputable def succPMF (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
    (by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp₁) hp₀, sub_add_cancel, ENNReal.ofReal_one])

/-- One-step state-action probability mass function induced by causal policy `π` at stage `n`. -/
noncomputable def stepPMF (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) :
    PMF (AgeState d₁ d₂ × Fin 2) :=
  let cur := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  (succPMF (errProb p₁ p₂ cur.2)
    (errProb_nonneg hp₁₀ hp₂₀ cur.2) (errProb_le_one hp₁₁ hp₂₁ cur.2)).bind
    fun b ↦ let a' := AgeState.step d₁ d₂ cur.1 cur.2 b; (π.stepRule n h a').map fun u' ↦ (a', u')

/-- One-step transition Markov kernel for the controlled chain on `AgeState d₁ d₂ × Fin 2`. -/
noncomputable def stepKernel (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) (AgeState d₁ d₂ × Fin 2) :=
  Kernel.ofFunOfCountable
    fun h ↦ (stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h).toMeasure

instance (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (n : ℕ) :
    IsMarkovKernel (stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

/-- Canonical Ionescu–Tulcea trajectory probability measure $\mathbb{P}_{\pi, a_0}$ on
`Π n : ℕ, AgeState d₁ d₂ × Fin 2` induced by causal policy `π` starting from `a₀`. -/
noncomputable def pathMeasure (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    Measure (Π _ : ℕ, AgeState d₁ d₂ × Fin 2) :=
  Kernel.trajMeasure
    ((π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u)))
    (stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π)

instance (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    IsProbabilityMeasure (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  have hmap : Measurable (fun u : Fin 2 ↦ (a₀, u)) := measurable_const.prodMk measurable_id
  have _ : IsProbabilityMeasure ((π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))) :=
    ⟨by rw [Measure.map_apply hmap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [pathMeasure]; infer_instance

private lemma integral_stepPMF (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2)
    (f : AgeState d₁ d₂ × Fin 2 → ℝ) :
    ∫ y, f y ∂(stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h).toMeasure =
      (1 - errProb p₁ p₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) *
        (∑ u' : Fin 2, ((π.stepRule n h (AgeState.ofDelay d₁ d₂
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)) u').toReal *
          f (AgeState.ofDelay d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2, u')) +
      errProb p₁ p₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 *
        (∑ u' : Fin 2, ((π.stepRule n h (AgeState.addDelay d₁ d₂
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)) u').toReal *
          f (AgeState.addDelay d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
            (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2, u')) := by
  set cur := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  set p := errProb p₁ p₂ cur.2
  have hp₀ := errProb_nonneg hp₁₀ hp₂₀ cur.2
  have hp₁ := errProb_le_one hp₁₁ hp₂₁ cur.2
  set a₁ := AgeState.ofDelay d₁ d₂ cur.2
  set a₂ := AgeState.addDelay d₁ d₂ cur.1 cur.2
  have hmap1 : Measurable (fun u' : Fin 2 ↦ (a₁, u')) := measurable_const.prodMk measurable_id
  have hmap2 : Measurable (fun u' : Fin 2 ↦ (a₂, u')) := measurable_const.prodMk measurable_id
  have _ : IsProbabilityMeasure ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) :=
    ⟨by rw [Measure.map_apply hmap1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) :=
    ⟨by rw [Measure.map_apply hmap2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf₁ : Integrable f ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) := by
    rw [integrable_map_measure (measurable_of_countable f).aestronglyMeasurable hmap1.aemeasurable]
    exact Integrable.of_finite
  have hf₂ : Integrable f ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) := by
    rw [integrable_map_measure (measurable_of_countable f).aestronglyMeasurable hmap2.aemeasurable]
    exact Integrable.of_finite
  have hmeas : (stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h).toMeasure =
      ENNReal.ofReal (1 - p) • ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) +
      ENNReal.ofReal p • ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) := by
    ext s hs
    rw [stepPMF]
    rw [PMF.toMeasure_bind_apply _ _ s hs, tsum_fintype, Fintype.sum_bool]
    simp only [add_apply, smul_apply, smul_eq_mul, succPMF, PMF.ofFintype_apply,
      ↓reduceIte, Bool.false_eq_true, AgeState.step_true, AgeState.step_false, cur, p, a₁, a₂]
    rw [(π.stepRule n h a₁).toMeasure_map _ hmap1, (π.stepRule n h a₂).toMeasure_map _ hmap2]
  rw [hmeas, integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
  change (ENNReal.ofReal (1 - p)).toReal •
      (∫ x, f x ∂((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u')))) +
    (ENNReal.ofReal p).toReal •
      (∫ x, f x ∂((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u')))) = _
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁), ENNReal.toReal_ofReal hp₀,
    integral_map hmap1.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_map hmap2.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul, p, a₁, a₂]

private lemma pathMeasure_map_zero (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀).map (fun ω ↦ ω 0) =
      (π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u)) := by
  let μ₀ := (π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))
  let κ := stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π
  have hg_meas : Measurable
      (fun h : Π i : Finset.Iic 0, (fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) i ↦
        h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hf_meas : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) 0) :=
    Preorder.measurable_frestrictLe 0
  change (Kernel.trajMeasure μ₀ κ).map
    ((fun h : Π i : Finset.Iic 0, (fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) i ↦
        h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) 0) = μ₀
  rw [← Measure.map_map hg_meas hf_meas]
  have hfr : (Kernel.trajMeasure μ₀ κ).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) 0) =
      μ₀.map (MeasurableEquiv.piUnique
        (fun i : Finset.Iic 0 ↦ (fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) i)).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ hf_meas,
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
    simp only [Kernel.id]
    rw [Measure.deterministic_comp_eq_map, Measure.map_id]
  have hpi : Measurable (MeasurableEquiv.piUnique
      (fun i : Finset.Iic 0 ↦ (fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) i)).symm :=
    MeasurableEquiv.measurable _
  rw [hfr, Measure.map_map hg_meas hpi]
  have hid :
      ((fun h : Π i : Finset.Iic 0, (fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) i ↦
        h ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      (MeasurableEquiv.piUnique
        (fun i : Finset.Iic 0 ↦ (fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) i)).symm) = id := by
    ext x : 1; rfl
  rw [hid, Measure.map_id]

private lemma pathMeasure_compProd (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀).map
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) n) ⊗ₘ
      stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n =
    (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀).map
      (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ (Preorder.frestrictLe n ω, ω (n + 1))) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

private lemma ae_pmf_of_forall {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (q : PMF α) {P : α → Prop} (hP : ∀ y, q y ≠ 0 → P y) :
    ∀ᵐ y ∂q.toMeasure, P y := by
  rw [ae_iff, q.toMeasure_apply MeasurableSet.of_discrete, tsum_eq_zero_iff]
  intro y
  by_cases hy : P y
  · simp [hy]
  · rw [Set.indicator_of_mem hy]
    exact not_not.mp (not_imp_not.mpr (hP y) hy)

private lemma stepPMF_apply_ne_zero {d₁ d₂ p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) {y : AgeState d₁ d₂ × Fin 2}
    (hy : stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h y ≠ 0) :
    ∃ (b : Bool) (u' : Fin 2),
      let cur := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
      y = (AgeState.step d₁ d₂ cur.1 cur.2 b, u') ∧
      (π.stepRule n h (AgeState.step d₁ d₂ cur.1 cur.2 b)) u' ≠ 0 := by
  rw [stepPMF, PMF.bind_apply] at hy
  by_contra! hnot
  apply hy
  rw [tsum_eq_zero_iff]
  intro b
  rw [PMF.map_apply]
  have hzero : (∑' u' : Fin 2, if y = (AgeState.step d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
      (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 b, u') then
      (π.stepRule n h (AgeState.step d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 b)) u' else 0) = 0 := by
    rw [tsum_eq_zero_iff]
    intro u'
    by_cases heq : y = (AgeState.step d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 b, u')
    · have hu' : (π.stepRule n h (AgeState.step d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 b)) u' = 0 :=
        not_not.mp fun hne ↦ hnot b u' ⟨heq, hne⟩
      simp [heq, hu']
    · simp [heq]
  exact (mul_eq_zero_of_right _ (by convert hzero)).symm.symm

private lemma ae_pathMeasure_init {d₁ d₂ p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀), (ω 0).1 = a₀ := by
  have hmap : Measurable (fun u : Fin 2 ↦ (a₀, u)) := measurable_const.prodMk measurable_id
  have hm : ∀ᵐ x ∂((π.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))), x.1 = a₀ := by
    rw [ae_map_iff hmap.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  rw [← pathMeasure_map_zero] at hm
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hm

private lemma ae_pathMeasure_step {d₁ d₂ p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ)
    {P : (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) → AgeState d₁ d₂ × Fin 2 → Prop}
    (hP : ∀ h y, stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h y ≠ 0 → P h y) :
    ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀),
      P (Preorder.frestrictLe n ω) (ω (n + 1)) := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  let κ := stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π
  have h_ae_prod : ∀ᵐ p ∂(μ.map (Preorder.frestrictLe n) ⊗ₘ κ n), P p.1 p.2 :=
    Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
      (Filter.Eventually.of_forall fun h ↦ ae_pmf_of_forall _ (hP h))
  rw [pathMeasure_compProd] at h_ae_prod
  have hm : Measurable (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) n ω, ω (n + 1))) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  exact ae_of_ae_map hm.aemeasurable h_ae_prod

/-- Almost surely under `pathMeasure`, the age at stage `n` is at most $a_0 + n d_1$ and at
stage `n + 1` is at least $d_2$. -/
theorem ae_age_le {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 ≤ d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀),
      (∀ n : ℕ, ((ω n).1 : ℝ) ≤ (a₀ : ℝ) + n * d₁) ∧
      (∀ n : ℕ, d₂ ≤ ((ω (n + 1)).1 : ℝ)) := by
  have h0 := ae_pathMeasure_init hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀),
      ((ω (n + 1)).1 : ℝ) ≤ ((ω n).1 : ℝ) + d₁ ∧ d₂ ≤ ((ω (n + 1)).1 : ℝ) := fun n ↦
    ae_pathMeasure_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n
      (P := fun h y ↦ (y.1 : ℝ) ≤ ((h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1 : ℝ) + d₁ ∧ d₂ ≤ (y.1 : ℝ))
      fun h y hy ↦ by
        rcases stepPMF_apply_ne_zero hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h hy with ⟨b, u', rfl, _⟩
        have ha_nn := AgeState.nonneg (hd₂.trans hd₁₂) hd₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
        have hd_le := delay_le_left hd₁₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
        have hd_ge := right_le_delay hd₁₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
        cases b <;> simp <;> constructor <;> linarith
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω0 hωs
  refine ⟨fun n ↦ ?_, fun n ↦ (hωs n).2⟩
  induction n with
  | zero => simp [hω0]
  | succ n ih => have h1 := (hωs n).1; push_cast; linarith

/-- Every function `f : AgeState d₁ d₂ × Fin 2 → ℝ` evaluated at `(ω n)` is `Integrable`. -/
theorem integrable_step_fn {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (n : ℕ) (f : AgeState d₁ d₂ × Fin 2 → ℝ) :
    Integrable (fun ω ↦ f (ω n)) (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  have hmeas : Measurable (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ f (ω n)) :=
    (measurable_of_countable f).comp (measurable_pi_apply n)
  have hfin := AgeState.finite_le (hd₂.trans_le hd₁₂) hd₂ ((a₀ : ℝ) + n * d₁)
  let S : Finset (AgeState d₁ d₂ × Fin 2) := hfin.toFinset ×ˢ Finset.univ
  have ha₀_mem : (a₀, (0 : Fin 2)) ∈ S := by
    refine Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr ?_, Finset.mem_univ _⟩
    have hdn : 0 ≤ (n : ℝ) * d₁ := mul_nonneg (Nat.cast_nonneg n) (hd₂.le.trans hd₁₂)
    change (a₀ : ℝ) ≤ (a₀ : ℝ) + (n : ℝ) * d₁
    linarith
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (S.sup' ⟨(a₀, 0), ha₀_mem⟩ (fun x ↦ ‖f x‖)) ?_
  filter_upwards [ae_age_le hd₂.le hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀] with ω hω
  exact Finset.le_sup' (fun x ↦ ‖f x‖)
    (Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr (hω.1 n), Finset.mem_univ _⟩)

/-- Stage-0 expectation identity under `pathMeasure`. -/
theorem integral_init_step {d₁ d₂ p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (f : AgeState d₁ d₂ × Fin 2 → ℝ) :
    ∫ ω, f (ω 0) ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) =
      ∑ u : Fin 2, ((π.initRule a₀) u).toReal * f (a₀, u) := by
  have hm : AEStronglyMeasurable f
      ((pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀).map (fun ω ↦ ω 0)) :=
    (measurable_of_countable f).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hm, pathMeasure_map_zero]
  have hmap : Measurable (fun u : Fin 2 ↦ (a₀, u)) := measurable_const.prodMk measurable_id
  rw [integral_map hmap.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [smul_eq_mul]

/-- One-step tower expectation identity at stage `n + 1` under `pathMeasure`. -/
theorem integral_next_step {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (n : ℕ) (f : AgeState d₁ d₂ × Fin 2 → ℝ) :
    ∫ ω, f (ω (n + 1)) ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) =
      ∫ ω,
        (1 - errProb p₁ p₂ (ω n).2) *
          (∑ u' : Fin 2,
            ((π.stepRule n (Preorder.frestrictLe n ω)
              (AgeState.ofDelay d₁ d₂ (ω n).2)) u').toReal *
              f (AgeState.ofDelay d₁ d₂ (ω n).2, u')) +
        errProb p₁ p₂ (ω n).2 *
          (∑ u' : Fin 2,
            ((π.stepRule n (Preorder.frestrictLe n ω)
              (AgeState.addDelay d₁ d₂ (ω n).1 (ω n).2)) u').toReal *
              f (AgeState.addDelay d₁ d₂ (ω n).1 (ω n).2, u'))
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  let κ := stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π
  let g : (Π _ : ℕ, AgeState d₁ d₂ × Fin 2) →
      (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) × (AgeState d₁ d₂ × Fin 2) :=
    fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))
  have hg : Measurable g :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hae_prod : AEStronglyMeasurable (fun p :
      (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) × (AgeState d₁ d₂ × Fin 2) ↦ f p.2)
      (μ.map g) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hint_prod : Integrable (fun p :
      (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) × (AgeState d₁ d₂ × Fin 2) ↦ f p.2)
      (μ.map (Preorder.frestrictLe n) ⊗ₘ κ n) := by
    rw [pathMeasure_compProd, integrable_map_measure hae_prod hg.aemeasurable]
    exact integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (n + 1) f
  have h1 : ∫ ω, f (ω (n + 1)) ∂μ =
      ∫ h, (∫ y, f y ∂(κ n h)) ∂(μ.map (Preorder.frestrictLe n)) := by
    rw [← Measure.integral_compProd hint_prod, pathMeasure_compProd,
      integral_map hg.aemeasurable hae_prod]
  have hae2 : AEStronglyMeasurable (fun h ↦ ∫ y, f y ∂(κ n h))
      (μ.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) n)) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [h1, integral_map (Preorder.measurable_frestrictLe n).aemeasurable hae2]
  congr 1 with ω
  exact integral_stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n (Preorder.frestrictLe n ω) f

/-- One-step state-only expectation identity at stage `n + 1` under `pathMeasure`. -/
theorem integral_state_next_step {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (n : ℕ) (g : AgeState d₁ d₂ → ℝ) :
    ∫ ω, g (ω (n + 1)).1 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) =
      ∫ ω,
        (1 - errProb p₁ p₂ (ω n).2) * g (AgeState.ofDelay d₁ d₂ (ω n).2) +
        errProb p₁ p₂ (ω n).2 * g (AgeState.addDelay d₁ d₂ (ω n).1 (ω n).2)
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  rw [integral_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n (fun p ↦ g p.1)]
  congr 1 with ω
  have hsum : ∀ q : PMF (Fin 2), (∑ u' : Fin 2, (q u').toReal) = 1 := fun q ↦ by
    have hts := q.tsum_coe
    rw [tsum_fintype, Fin.sum_univ_two] at hts
    rw [Fin.sum_univ_two, ← ENNReal.toReal_add (PMF.apply_ne_top q 0)
      (PMF.apply_ne_top q 1), hts, ENNReal.toReal_one]
  simp_rw [← Finset.sum_mul, hsum, one_mul]

/-- Uniform upper bound $\mathbb{E}_{\pi, a_0}[a_n] \le a_0 + \frac{d_1}{1 - p_2}$ on expected
age at every stage $n \in \mathbb{N}$ under any causal policy $\pi$. -/
theorem integral_age_le {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    ∫ ω, ((ω n).1 : ℝ) ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) ≤
      (a₀ : ℝ) + d₁ / (1 - p₂) := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hrec : ∀ k : ℕ,
      ∫ ω, ((ω k).1 : ℝ) ∂μ ≤
        p₂ ^ k * (a₀ : ℝ) + d₁ * ∑ i ∈ Finset.range k, p₂ ^ i := fun k ↦ by
    induction k with
    | zero =>
      rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (fun p ↦ (p.1 : ℝ))]
      have hsum : (∑ u : Fin 2, ((π.initRule a₀) u).toReal) = 1 := by
        have hts := (π.initRule a₀).tsum_coe
        rw [tsum_fintype, Fin.sum_univ_two] at hts
        rw [Fin.sum_univ_two, ← ENNReal.toReal_add (PMF.apply_ne_top _ 0)
          (PMF.apply_ne_top _ 1), hts, ENNReal.toReal_one]
      have hsum_eq : ∑ u : Fin 2, ((π.initRule a₀) u).toReal * ((a₀, u).1 : ℝ) = (a₀ : ℝ) := by
        simp_rw [← Finset.sum_mul, hsum, one_mul]
      rw [hsum_eq]
      simp
    | succ k ih =>
      rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ k (fun a ↦ (a : ℝ))]
      have hpt : ∀ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
          (1 - errProb p₁ p₂ (ω k).2) * (AgeState.ofDelay d₁ d₂ (ω k).2 : ℝ) +
          errProb p₁ p₂ (ω k).2 * (AgeState.addDelay d₁ d₂ (ω k).1 (ω k).2 : ℝ) ≤
          d₁ + p₂ * ((ω k).1 : ℝ) := fun ω ↦ by
        simp only [AgeState.coe_ofDelay, AgeState.coe_addDelay]
        have heq : (1 - errProb p₁ p₂ (ω k).2) * delay d₁ d₂ (ω k).2 +
            errProb p₁ p₂ (ω k).2 * (((ω k).1 : ℝ) + delay d₁ d₂ (ω k).2) =
            delay d₁ d₂ (ω k).2 + errProb p₁ p₂ (ω k).2 * ((ω k).1 : ℝ) := by ring
        rw [heq]
        have hd_le := delay_le_left hd₁₂ (ω k).2
        have hp_le := errProb_le_right hp₁₂ (ω k).2
        have ha_nn := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le (ω k).1
        nlinarith
      have hint_lhs := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ k
        (fun p ↦ (1 - errProb p₁ p₂ p.2) * (AgeState.ofDelay d₁ d₂ p.2 : ℝ) +
          errProb p₁ p₂ p.2 * (AgeState.addDelay d₁ d₂ p.1 p.2 : ℝ))
      have hint_age := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ k
        (fun p ↦ (p.1 : ℝ))
      have hint_rhs := (integrable_const d₁).add (hint_age.const_mul p₂)
      have hmono := integral_mono hint_lhs hint_rhs hpt
      have h1 : ∫ _ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, (d₁ : ℝ) ∂μ = d₁ := by simp
      have h2 : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, p₂ * ((ω k).1 : ℝ) ∂μ =
          p₂ * ∫ ω, ((ω k).1 : ℝ) ∂μ :=
        integral_const_mul p₂ (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦ ((ω k).1 : ℝ))
      have hrhs : ∫ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, (d₁ + p₂ * ((ω k).1 : ℝ)) ∂μ =
          d₁ + p₂ * ∫ ω, ((ω k).1 : ℝ) ∂μ := by
        rw [integral_add (integrable_const d₁) (hint_age.const_mul p₂), h1, h2]
      have hmono' : ∫ ω, (1 - errProb p₁ p₂ (ω k).2) * (AgeState.ofDelay d₁ d₂ (ω k).2 : ℝ) +
          errProb p₁ p₂ (ω k).2 * (AgeState.addDelay d₁ d₂ (ω k).1 (ω k).2 : ℝ) ∂μ ≤
          ∫ ω, (d₁ + p₂ * ((ω k).1 : ℝ)) ∂μ := hmono
      rw [hrhs] at hmono'
      have hmul := mul_le_mul_of_nonneg_left ih (hp₁₀.trans hp₁₂)
      have hstep_le : ∫ ω, (1 - errProb p₁ p₂ (ω k).2) * (AgeState.ofDelay d₁ d₂ (ω k).2 : ℝ) +
          errProb p₁ p₂ (ω k).2 * (AgeState.addDelay d₁ d₂ (ω k).1 (ω k).2 : ℝ) ∂μ ≤
          d₁ + p₂ * (p₂ ^ k * (a₀ : ℝ) + d₁ * ∑ i ∈ Finset.range k, p₂ ^ i) := by
        linarith
      refine hstep_le.trans_eq ?_
      have hsum_eq : p₂ * (d₁ * ∑ i ∈ Finset.range k, p₂ ^ i) =
          d₁ * ∑ i ∈ Finset.range k, p₂ ^ (i + 1) := by
        rw [mul_left_comm, Finset.mul_sum]
        refine congrArg (d₁ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [pow_succ']
      calc d₁ + p₂ * (p₂ ^ k * (a₀ : ℝ) + d₁ * ∑ i ∈ Finset.range k, p₂ ^ i)
        _ = p₂ ^ (k + 1) * (a₀ : ℝ) + d₁ * (∑ i ∈ Finset.range k, p₂ ^ (i + 1) + 1) := by
          rw [mul_add, hsum_eq, ← mul_assoc, ← pow_succ']; ring
        _ = p₂ ^ (k + 1) * (a₀ : ℝ) + d₁ * ∑ i ∈ Finset.range (k + 1), p₂ ^ i := by
          rw [Finset.sum_range_succ', pow_zero]
  refine (hrec n).trans ?_
  have hp₂_nn : 0 ≤ p₂ := hp₁₀.trans hp₁₂
  have ha₀_nn := AgeState.nonneg (hd₂.le.trans hd₁₂) hd₂.le a₀
  have hd₁_nn : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have hpow : p₂ ^ n * (a₀ : ℝ) ≤ (a₀ : ℝ) :=
    mul_le_of_le_one_left ha₀_nn (pow_le_one₀ hp₂_nn hp₂_lt.le)
  have hgeom : ∑ i ∈ Finset.range n, p₂ ^ i ≤ 1 / (1 - p₂) := by
    rw [geom_sum_eq hp₂_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hp₂_nn n)) (sub_pos.mpr hp₂_lt).le
  have hmul : d₁ * ∑ i ∈ Finset.range n, p₂ ^ i ≤ d₁ / (1 - p₂) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hgeom hd₁_nn
  linarith

/-- One-step Markov transition operator $(T_\zeta g)(a)$ under a stationary policy $\zeta$. -/
def stationaryStepOp (d₁ d₂ p₁ p₂ : ℝ) (ζ : StationaryPolicy d₁ d₂)
    (g : AgeState d₁ d₂ → ℝ) (a : AgeState d₁ d₂) : ℝ :=
  (1 - errProb p₁ p₂ (ζ a)) * g (AgeState.ofDelay d₁ d₂ (ζ a)) +
    errProb p₁ p₂ (ζ a) * g (AgeState.addDelay d₁ d₂ a (ζ a))

lemma stationaryStepOp_def (d₁ d₂ p₁ p₂ : ℝ) (ζ : StationaryPolicy d₁ d₂)
    (g : AgeState d₁ d₂ → ℝ) (a : AgeState d₁ d₂) :
    stationaryStepOp d₁ d₂ p₁ p₂ ζ g a =
      (1 - errProb p₁ p₂ (ζ a)) * g (AgeState.ofDelay d₁ d₂ (ζ a)) +
        errProb p₁ p₂ (ζ a) * g (AgeState.addDelay d₁ d₂ a (ζ a)) := rfl

/-- Almost surely under a stationary policy $\zeta$, the action at every stage $n$ equals
$\zeta(a_n)$. -/
theorem ae_stationary_action_eq {d₁ d₂ p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (ζ : StationaryPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀),
      ∀ n : ℕ, (ω n).2 = ζ (ω n).1 := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀
  let κ := stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy
  have h0 : ∀ᵐ ω ∂μ, (ω 0).2 = ζ (ω 0).1 := by
    have hmap : Measurable (fun u : Fin 2 ↦ (a₀, u)) := measurable_const.prodMk measurable_id
    have hm : ∀ᵐ x ∂((ζ.toCausalPolicy.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))),
        x.2 = ζ x.1 := by
      change ∀ᵐ x ∂((ζ.toCausalPolicy.initRule a₀).toMeasure.map (fun u ↦ (a₀, u))),
        x.2 = (ζ ∘ Prod.fst) x
      rw [ae_map_iff hmap.aemeasurable
        (measurableSet_eq_fun measurable_snd ((measurable_of_countable ζ).comp measurable_fst))]
      change ∀ᵐ x ∂(ζ.toCausalPolicy.initRule a₀).toMeasure, x = ζ a₀
      refine ae_pmf_of_forall _ fun x hx ↦ ?_
      simp only [StationaryPolicy.toCausalPolicy_initRule, PMF.pure_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx
      exact hx
    rw [← pathMeasure_map_zero] at hm
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hm
  have hsucc : ∀ n : ℕ, ∀ᵐ ω ∂μ, (ω (n + 1)).2 = ζ (ω (n + 1)).1 := fun n ↦ by
    have h_ae_prod : ∀ᵐ p ∂(μ.map (Preorder.frestrictLe n) ⊗ₘ κ n), p.2.2 = ζ p.2.1 := by
      refine Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
        (Filter.Eventually.of_forall fun h ↦ ?_)
      change ∀ᵐ y ∂(stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy n h).toMeasure, _
      refine ae_pmf_of_forall _ fun y hy ↦ ?_
      rcases stepPMF_apply_ne_zero hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy n h hy with
        ⟨b, u', rfl, hu'⟩
      simp only [StationaryPolicy.toCausalPolicy_stepRule, PMF.pure_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hu'
      exact hu'
    rw [pathMeasure_compProd] at h_ae_prod
    have hm : Measurable (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) n ω, ω (n + 1))) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    exact ae_of_ae_map hm.aemeasurable h_ae_prod
  rw [ae_all_iff]
  rintro (_ | n)
  · exact h0
  · exact hsucc n

/-- Under a stationary policy $\zeta$,
$\mathbb{E}_{\zeta, a_0}[g(a_n)] = (T_\zeta^{[n]} g)(a_0)$. -/
theorem integral_stationary_state_eq {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (ζ : StationaryPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (n : ℕ) (g : AgeState d₁ d₂ → ℝ) :
    ∫ ω, g (ω n).1 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀) =
      (stationaryStepOp d₁ d₂ p₁ p₂ ζ)^[n] g a₀ := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀
  induction n generalizing g with
  | zero =>
    rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ (fun p ↦ g p.1)]
    simp only [StationaryPolicy.toCausalPolicy_initRule, PMF.pure_apply, Fin.sum_univ_two,
      Function.iterate_zero, id_eq]
    rcases Fin.exists_fin_two.mp ⟨ζ a₀, rfl⟩ with h | h <;> simp [h]
  | succ n ih =>
    rw [integral_state_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀ n g]
    have hae : (fun ω ↦
        (1 - errProb p₁ p₂ (ω n).2) * g (AgeState.ofDelay d₁ d₂ (ω n).2) +
        errProb p₁ p₂ (ω n).2 * g (AgeState.addDelay d₁ d₂ (ω n).1 (ω n).2)) =ᵐ[μ]
        fun ω ↦ stationaryStepOp d₁ d₂ p₁ p₂ ζ g (ω n).1 := by
      filter_upwards [ae_stationary_action_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀] with ω hω
      simp [stationaryStepOp_def, hω n]
    rw [integral_congr_ae hae, ih (stationaryStepOp d₁ d₂ p₁ p₂ ζ g)]
    exact (congrFun (Function.iterate_succ_apply (stationaryStepOp d₁ d₂ p₁ p₂ ζ) n g) a₀).symm

/-- Under a stationary policy $\zeta$, $\mathbb{E}_{\zeta, a_0}[f(a_n, u_n)] =
\mathbb{E}_{\zeta, a_0}[f(a_n, \zeta(a_n))]$. -/
theorem integral_stationary_pair_eq {d₁ d₂ p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (ζ : StationaryPolicy d₁ d₂) (a₀ : AgeState d₁ d₂)
    (n : ℕ) (f : AgeState d₁ d₂ × Fin 2 → ℝ) :
    ∫ ω, f (ω n) ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀) =
      ∫ ω, f ((ω n).1, ζ (ω n).1)
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ.toCausalPolicy a₀) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_stationary_action_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ ζ a₀] with ω hω
  exact congrArg f (Prod.ext rfl (hω n))

/-- Stage transmission duration $Y_i(\omega) = d_{u_i(\omega)}$ extracted from an MDP sample path
$\omega$. -/
def trajStepDuration (d₁ d₂ : ℝ) (ω : ℕ → AgeState d₁ d₂ × Fin 2) (i : ℕ) : ℝ :=
  delay d₁ d₂ (ω i).2

@[simp, grind =] lemma trajStepDuration_apply (d₁ d₂ : ℝ) (ω : ℕ → AgeState d₁ d₂ × Fin 2)
    (i : ℕ) : trajStepDuration d₁ d₂ ω i = delay d₁ d₂ (ω i).2 := rfl

/-- Delivery indicator $\xi_i(\omega)$ on an MDP sample path $\omega$, recording whether the next
sampled age state resets to $d_{u_i(\omega)}$. -/
noncomputable def trajDeliveryInd (d₁ d₂ : ℝ) (ω : ℕ → AgeState d₁ d₂ × Fin 2) (i : ℕ) : Bool := by
  classical
  exact decide ((ω (i + 1)).1 = AgeState.ofDelay d₁ d₂ (ω i).2)

/-- Cumulative delivery epoch $D_n(\omega) = \sum_{i < n} Y_i(\omega)$ on an MDP sample path
$\omega$. -/
def trajDeliveryTime (d₁ d₂ : ℝ) (ω : ℕ → AgeState d₁ d₂ × Fin 2) (n : ℕ) : ℝ :=
  deliveryTime (trajStepDuration d₁ d₂ ω) n

@[simp, grind =] lemma trajDeliveryTime_zero (d₁ d₂ : ℝ) (ω : ℕ → AgeState d₁ d₂ × Fin 2) :
    trajDeliveryTime d₁ d₂ ω 0 = 0 := rfl

@[simp, grind =] lemma trajDeliveryTime_succ (d₁ d₂ : ℝ) (ω : ℕ → AgeState d₁ d₂ × Fin 2)
    (n : ℕ) :
    trajDeliveryTime d₁ d₂ ω (n + 1) = trajDeliveryTime d₁ d₂ ω n + delay d₁ d₂ (ω n).2 := rfl

/-- Expresses `trajDeliveryTime` as the finite sum $\sum_{i < n} d_{u_i(\omega)}$. -/
lemma trajDeliveryTime_eq_sum (d₁ d₂ : ℝ) (ω : ℕ → AgeState d₁ d₂ × Fin 2) (n : ℕ) :
    trajDeliveryTime d₁ d₂ ω n = ∑ i ∈ Finset.range n, delay d₁ d₂ (ω i).2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [trajDeliveryTime_succ, Finset.sum_range_succ, ih]

/-- Continuous-time Age of Information trajectory $\Delta_\omega(t) = t - U_\omega(t)$ induced by
an MDP sample path $\omega$ from initial age `a₀`. -/
noncomputable def trajAgeTrajectory (d₁ d₂ : ℝ) (a₀ : AgeState d₁ d₂)
    (ω : ℕ → AgeState d₁ d₂ × Fin 2) (t : ℝ) : ℝ :=
  ageTrajectory (a₀ : ℝ) (trajStepDuration d₁ d₂ ω) (trajDeliveryInd d₁ d₂ ω) t

lemma trajAgeTrajectory_def (d₁ d₂ : ℝ) (a₀ : AgeState d₁ d₂)
    (ω : ℕ → AgeState d₁ d₂ × Fin 2) (t : ℝ) :
    trajAgeTrajectory d₁ d₂ a₀ ω t =
      ageTrajectory (a₀ : ℝ) (trajStepDuration d₁ d₂ ω) (trajDeliveryInd d₁ d₂ ω) t := rfl

/-- Almost surely under `pathMeasure`, the continuous-time sampled ages `sampleAge` induced by
`trajStepDuration` and `trajDeliveryInd` coincide with the MDP age states `(ω n).1` at every epoch
$n \in \mathbb{N}$. -/
theorem ae_sampleAge_traj_eq {d₁ d₂ p₁ p₂ : ℝ} (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀),
      ∀ n : ℕ,
        sampleAge (a₀ : ℝ) (trajStepDuration d₁ d₂ ω) (trajDeliveryInd d₁ d₂ ω) n =
          ((ω n).1 : ℝ) := by
  classical
  have h0 := ae_pathMeasure_init hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀),
      (ω (n + 1)).1 = AgeState.ofDelay d₁ d₂ (ω n).2 ∨
      (ω (n + 1)).1 = AgeState.addDelay d₁ d₂ (ω n).1 (ω n).2 := fun n ↦
    ae_pathMeasure_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n
      (P := fun h y ↦ y.1 = AgeState.ofDelay d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 ∨
        y.1 = AgeState.addDelay d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)
      fun h y hy ↦ by
        rcases stepPMF_apply_ne_zero hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h hy with ⟨b, u', rfl, _⟩
        cases b
        · exact Or.inr rfl
        · exact Or.inl rfl
  filter_upwards [h0, ae_all_iff.mpr hstep] with ω hω0 hωs n
  induction n with
  | zero => simp [hω0]
  | succ n ih =>
    rw [sampleAge_succ, trajStepDuration_apply]
    by_cases heq : (ω (n + 1)).1 = AgeState.ofDelay d₁ d₂ (ω n).2
    · have htr : trajDeliveryInd d₁ d₂ ω n = true := by simp [trajDeliveryInd, heq]
      simp [htr, heq]
    · rcases hωs n with h1 | h2
      · exact absurd h1 heq
      · have hfl : trajDeliveryInd d₁ d₂ ω n = false := by simp [trajDeliveryInd, heq]
        simp [hfl, ih, h2]

/-- Almost surely under `pathMeasure`, the continuous-time AoI integral over $[0, D_n(\omega)]$
equals the sum of per-stage geometric areas $a_i d_{u_i} + \frac{1}{2} d_{u_i}^2$. -/
theorem ae_intervalIntegral_trajAgeTrajectory {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) :
    ∀ᵐ ω ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀),
      ∀ n : ℕ,
        (∫ t in (0 : ℝ)..trajDeliveryTime d₁ d₂ ω n, trajAgeTrajectory d₁ d₂ a₀ ω t) =
          ∑ i ∈ Finset.range n,
            (((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2) := by
  filter_upwards [ae_sampleAge_traj_eq hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀] with ω hω n
  have hY : ∀ i : ℕ, 0 < trajStepDuration d₁ d₂ ω i := fun i ↦
    hd₂.trans_le (right_le_delay hd₁₂ (ω i).2)
  change (∫ t in (0 : ℝ)..deliveryTime (trajStepDuration d₁ d₂ ω) n,
      ageTrajectory (a₀ : ℝ) (trajStepDuration d₁ d₂ ω) (trajDeliveryInd d₁ d₂ ω) t) = _
  rw [intervalIntegral_ageTrajectory (a₀ : ℝ) hY]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hω i, trajStepDuration_apply]

/-- Integrability of the cumulative delivery epoch $D_n(\omega)$ under `pathMeasure`. -/
theorem integrable_trajDeliveryTime {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    Integrable (fun ω ↦ trajDeliveryTime d₁ d₂ ω n)
      (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [trajDeliveryTime_succ]
    exact ih.add (integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n
      (fun p ↦ delay d₁ d₂ p.2))

/-- Expected delivery epoch identity $\mathbb{E}[D_n] = \sum_{i=0}^{n-1} \mathbb{E}[d_{u_i}]$. -/
theorem integral_trajDeliveryTime {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    ∫ ω, trajDeliveryTime d₁ d₂ ω n ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) =
      ∑ i ∈ Finset.range n,
        ∫ ω, delay d₁ d₂ (ω i).2 ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [trajDeliveryTime_succ]
    rw [integral_add (integrable_trajDeliveryTime hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n)
      (integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n (fun p ↦ delay d₁ d₂ p.2)),
      Finset.sum_range_succ, ih]

private lemma integrable_sum_stage_area {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range n,
      (((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2))
      (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n
      (fun p ↦ (p.1 : ℝ) * delay d₁ d₂ p.2 + 1 / 2 * (delay d₁ d₂ p.2) ^ 2))

private lemma integral_sum_stage_area {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    (∫ ω, (∑ i ∈ Finset.range n,
        (((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2))
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) =
      ∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_stage_area hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n)
      (integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n
        (fun p ↦ (p.1 : ℝ) * delay d₁ d₂ p.2 + 1 / 2 * (delay d₁ d₂ p.2) ^ 2)), ih]

/-- Integrability of the continuous-time AoI area $\int_0^{D_n(\omega)} \Delta_\omega(t)\,dt$ under
`pathMeasure`. -/
theorem integrable_intervalIntegral_trajAgeTrajectory {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    Integrable (fun ω ↦ ∫ t in (0 : ℝ)..trajDeliveryTime d₁ d₂ ω n, trajAgeTrajectory d₁ d₂ a₀ ω t)
      (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  refine (integrable_sum_stage_area hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n).congr ?_
  filter_upwards [ae_intervalIntegral_trajAgeTrajectory hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀]
    with ω hω
  exact (hω n).symm

/-- Expected continuous-time AoI area identity
$\mathbb{E}[\int_0^{D_n} \Delta(t)\,dt] = \sum_{i=0}^{n-1} \mathbb{E}[a_i d_{u_i} +
\frac{1}{2} d_{u_i}^2]$. -/
theorem integral_intervalIntegral_trajAgeTrajectory {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂)
    (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ) :
    (∫ ω, (∫ t in (0 : ℝ)..trajDeliveryTime d₁ d₂ ω n, trajAgeTrajectory d₁ d₂ a₀ ω t)
        ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀)) =
      ∑ i ∈ Finset.range n,
        ∫ ω, ((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2
          ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  have hae : (fun ω ↦ ∫ t in (0 : ℝ)..trajDeliveryTime d₁ d₂ ω n, trajAgeTrajectory d₁ d₂ a₀ ω t)
      =ᵐ[pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀]
      fun ω ↦ ∑ i ∈ Finset.range n,
        (((ω i).1 : ℝ) * delay d₁ d₂ (ω i).2 + 1 / 2 * (delay d₁ d₂ (ω i).2) ^ 2) := by
    filter_upwards [ae_intervalIntegral_trajAgeTrajectory hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀]
      with ω hω
    exact hω n
  rw [integral_congr_ae hae, integral_sum_stage_area hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ n]

end CausalPoliciesAndTrajectoryMeasure


end Papers.arxiv_2012_09351
