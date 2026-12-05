module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi G. Patel, Indu Manickam, Nathaniel A.
   Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr, "Thermodynamically
   consistent physics-informed neural networks for hyperbolic systems", arXiv:2012.05343,
   https://arxiv.org/abs/2012.05343. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2012_05343.CompleteEOS
public import Papers.arxiv_2012_05343.ControlVolumePINNPenalties
public import Papers.arxiv_2012_05343.SpaceTimeBalance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward Hyperbolic Benchmarks: Burgers, Sod Shock Tube, and Buckley–Leverett (Section 5)

Formalization under standard Lean axioms of Section 5 of Patel, Manickam, Trask, Wood, Lee,
Tomas, and Cyr (*Thermodynamically consistent physics-informed neural networks for hyperbolic
systems*, `arXiv:2012.05343`, 2020-12-09):

1. **Burgers shock/rarefaction benchmarks & Eqn. (25) analysis (Sections 5.1 & 5.5)**: quadratic
   entropy pair `(u², (2/3) u³)`, exact cell conservation and entropy balance of `riemannStepWave`,
   disproof of the printed `(u_L, u_R) = (1, 0)` entropy-violation claim in Eqn. (25) vs. positive
   `entropyPenaltyLoss` for `u_L < u_R` (`(0, 1)`), and global balance/TVD properties of
   `centeredBurgersRarefaction`.
2. **Sod shock tube & Buckley–Leverett benchmarks (Sections 5.2 & 5.3)**: Sod initial state
   `(3, 0, 3)` / `(1, 0, 1)` with `γ = 7/5` hyperbolicity; non-convex Buckley–Leverett flux
   `u² / (u² + (1 - u)² / 2)` and exact `IsEntropyFluxPairOn` verification for Kivva's entropy pair.

(Section 6, Appendices B–C finite-difference solver, and the joint Argon inverse-cvPINN witness
live in `Papers.«arxiv-2012.05343».InverseBenchmarks`.)

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 420–571):
- Section 5.1 & 5.5 (`\label{sec:ent}`, `\label{eq:rareshock}`, `\label{eq:burgers}`):
  `burgersScalarFlux`, `burgersQuadEntropy`, `burgersQuadEntropyFlux`, `riemannStepWave`,
  `cvPINNLoss_burgers_riemannStepWave_eq_zero`, `entropyPenaltyLoss_burgers_laxShock_eq_zero`,
  `entropyPenaltyLoss_burgers_rarefactionShock_pos`, `burgers_eq25_literal_satisfies_entropy`,
  `burgers_eq25_corrected_violates_entropy`, `globalSpaceTimeBalance_centeredBurgersRarefaction`.
- Section 5.2 (`\label{eq:riemann}`): `airGamma`, `sodInitConservative`,
  `sodInitConservative_admissible_hyperbolic`.
- Section 5.3: `buckleyLeverettFlux`, `kivvaEntropy`, `kivvaEntropyFlux`,
  `not_convexOn_buckleyLeverettFlux`, `isEntropyFluxPairOn_kivva`.

## Formalization notes

- Section 5.1, Equation (25) (lines 434, 443–456): Eqn. (25) prints `(u_L, u_R) = (1, 0)`
  while stating `u_L < u_R` for a rarefaction shock violating the entropy inequality; `(1, 0)` is
  the entropy-dissipative Lax shock (`entropyPenaltyLoss = 0`), whereas `(u_L, u_R) = (0, 1)` gives
  a rarefaction shock with `cvPINNLoss = 0` and `0 < entropyPenaltyLoss`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped BigOperators Topology

namespace Papers.arxiv_2012_05343

/-! ### 1. Burgers Equation, Entropy Pair, Riemann Step Waves, and Eqn. (25) -/

section BurgersBenchmarks

/-- 1D scalar Burgers flux $F(u) = u^2 / 2$. -/
def burgersScalarFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ u 0 ^ 2 / 2

lemma burgersScalarFlux_def (u : Fin 1 → ℝ) : burgersScalarFlux u = fun _ ↦ u 0 ^ 2 / 2 := rfl

@[simp, grind =] lemma burgersScalarFlux_apply (u : Fin 1 → ℝ) (p : Fin 1) :
    burgersScalarFlux u p = u 0 ^ 2 / 2 := rfl

/-- Burgers quadratic mathematical entropy $\eta(u) = u^2$. -/
def burgersQuadEntropy (u : Fin 1 → ℝ) : ℝ := u 0 ^ 2

lemma burgersQuadEntropy_def (u : Fin 1 → ℝ) : burgersQuadEntropy u = u 0 ^ 2 := rfl

/-- Burgers quadratic entropy flux $q(u) = \frac{2}{3} u^3$. -/
def burgersQuadEntropyFlux (u : Fin 1 → ℝ) : ℝ := (2 / 3 : ℝ) * u 0 ^ 3

lemma burgersQuadEntropyFlux_def (u : Fin 1 → ℝ) :
    burgersQuadEntropyFlux u = (2 / 3 : ℝ) * u 0 ^ 3 := rfl

/-- `(burgersQuadEntropy, burgersQuadEntropyFlux)` is a genuine `IsEntropyFluxPairOn Set.univ`
for `burgersScalarFlux`. -/
theorem isEntropyFluxPairOn_burgersQuad :
    IsEntropyFluxPairOn Set.univ (fun u (_ : Fin 1) ↦ burgersScalarFlux u)
      burgersQuadEntropy (fun u (_ : Fin 1) ↦ burgersQuadEntropyFlux u) := by
  have hF : (fun u (_ : Fin 1) ↦ burgersScalarFlux u) = burgersBenchmarkFlux := by
    ext u j p; rw [burgersScalarFlux_def, burgersBenchmarkFlux_def]
  have hη : burgersQuadEntropy = burgersBenchmarkEntropy := by
    ext u; rw [burgersQuadEntropy_def, burgersBenchmarkEntropy_def]
  have hq : (fun u (_ : Fin 1) ↦ burgersQuadEntropyFlux u) = burgersBenchmarkEntropyFlux := by
    ext u j; rw [burgersQuadEntropyFlux_def, burgersBenchmarkEntropyFlux_def]
  rw [hF, hη, hq]
  exact isEntropyFluxPairOn_burgersBenchmark

/-- Rankine–Hugoniot shock speed $s = (u_L + u_R) / 2$ for scalar Burgers' equation. -/
def burgersShockSpeed (uL uR : ℝ) : ℝ := (uL + uR) / 2

lemma burgersShockSpeed_def (uL uR : ℝ) : burgersShockSpeed uL uR = (uL + uR) / 2 := rfl

/-- Riemann initial condition `u_0(x) = u_L` for `x < 0` and `u_R` for `x ≥ 0`. -/
def riemannInit (uL uR x : ℝ) : Fin 1 → ℝ := fun _ ↦ if x < 0 then uL else uR

lemma riemannInit_def (uL uR x : ℝ) :
    riemannInit uL uR x = fun _ ↦ if x < 0 then uL else uR := rfl

/-- Traveling Riemann jump profile `u(t, x) = u_L` for `x < s * t` and `u_R` for `x ≥ s * t`. -/
def riemannStepWave (uL uR s t x : ℝ) : Fin 1 → ℝ := fun _ ↦ if x < s * t then uL else uR

lemma riemannStepWave_def (uL uR s t x : ℝ) :
    riemannStepWave uL uR s t x = fun _ ↦ if x < s * t then uL else uR := rfl

@[simp] lemma riemannStepWave_zero (uL uR s x : ℝ) :
    riemannStepWave uL uR s 0 x = riemannInit uL uR x := by
  simp [riemannStepWave_def, riemannInit_def]

private lemma intervalIntegral_lt_const {a b c : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, (if x < c then (1 : ℝ) else 0) = min b c - min a c := by
  have hint : ∫ x in a..b, (if x < c then (1 : ℝ) else 0) =
      ∫ x in a..b, (Set.Iio c).indicator (fun _ ↦ (1 : ℝ)) x :=
    intervalIntegral.integral_congr fun x _ ↦ by by_cases hx : x < c <;> simp [hx]
  rw [hint, intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
  by_cases hca : c ≤ a
  · have hmt : Ioc a b ∩ Iio c = ∅ :=
      Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ by linarith [(mem_Ioc.mp h1).1, mem_Iio.mp h2], False.elim⟩
    rw [hmt]; simp [min_eq_right hca, min_eq_right (hca.trans hab)]
  · push Not at hca
    by_cases hcb : c ≤ b
    · have heq : Ioc a b ∩ Iio c = Ioo a c := Set.ext fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hcb⟩, h2⟩⟩
      rw [heq, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hca.le), min_eq_left hca.le,
        min_eq_right hcb]
    · push Not at hcb
      have heq : Ioc a b ∩ Iio c = Ioc a b := Set.ext fun x ↦ ⟨fun ⟨h1, _⟩ ↦ h1,
        fun h1 ↦ ⟨h1, h1.2.trans_lt hcb⟩⟩
      rw [heq, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab),
        min_eq_left hca.le, min_eq_left hcb.le]

private lemma intervalIntegral_const_lt_mul {a b x s : ℝ} (hab : a ≤ b) :
    s * ∫ t in a..b, (if x < s * t then (1 : ℝ) else 0) = max (s * b) x - max (s * a) x := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have heq : (fun t : ℝ ↦ if x < s * t then (1 : ℝ) else 0) =
        fun t ↦ if t < x / s then (1 : ℝ) else 0 := funext fun t ↦ by
      have hiff : x < s * t ↔ t < x / s := by rw [mul_comm s t, lt_div_iff_of_neg hs]
      simp [hiff]
    rw [heq, intervalIntegral_lt_const hab, mul_sub]
    have h1 : s * min b (x / s) = max (s * b) x := by
      rcases le_total b (x / s) with h | h
      · have hxb : x ≤ s * b := by linarith [(le_div_iff_of_neg hs).mp h]
        rw [min_eq_left h, max_eq_left hxb]
      · have hbx : s * b ≤ x := by linarith [(div_le_iff_of_neg hs).mp h]
        rw [min_eq_right h, mul_div_cancel₀ _ hs.ne, max_eq_right hbx]
    have h2 : s * min a (x / s) = max (s * a) x := by
      rcases le_total a (x / s) with h | h
      · have hxa : x ≤ s * a := by linarith [(le_div_iff_of_neg hs).mp h]
        rw [min_eq_left h, max_eq_left hxa]
      · have hax : s * a ≤ x := by linarith [(div_le_iff_of_neg hs).mp h]
        rw [min_eq_right h, mul_div_cancel₀ _ hs.ne, max_eq_right hax]
    rw [h1, h2]
  · simp
  · have hae : (fun t : ℝ ↦ if x < s * t then (1 : ℝ) else 0) =ᵐ[volume]
        fun t ↦ 1 - (if t < x / s then (1 : ℝ) else 0) := by
      refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_) (Real.volume_singleton (a := x / s)))
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ¬ (x < s * t) := by
          nlinarith [mul_lt_mul_of_pos_left hlt hs, mul_div_cancel₀ x hs.ne']
        exact ht (by simp [hlt, h1])
      · have h1 : x < s * t := by
          nlinarith [mul_lt_mul_of_pos_left hgt hs, mul_div_cancel₀ x hs.ne']
        exact ht (by simp [hgt.not_gt, h1])
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ if t < x / s then (1 : ℝ) else 0) volume a b :=
      Antitone.intervalIntegrable fun t₁ t₂ h ↦ by
        split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; linarith
    rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h),
      intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, intervalIntegral_lt_const hab, mul_sub]
    have h1 : s * (b - min b (x / s)) = max (s * b) x - x := by
      rcases le_total b (x / s) with h | h
      · have hbx : s * b ≤ x :=
          (mul_le_mul_of_nonneg_left h hs.le).trans_eq (mul_div_cancel₀ x hs.ne')
        rw [min_eq_left h, sub_self, mul_zero, max_eq_right hbx, sub_self]
      · have hxb : x ≤ s * b :=
          (mul_div_cancel₀ x hs.ne').symm.trans_le (mul_le_mul_of_nonneg_left h hs.le)
        rw [min_eq_right h, mul_sub, mul_div_cancel₀ _ hs.ne', max_eq_left hxb]
    have h2 : s * (a - min a (x / s)) = max (s * a) x - x := by
      rcases le_total a (x / s) with h | h
      · have hax : s * a ≤ x :=
          (mul_le_mul_of_nonneg_left h hs.le).trans_eq (mul_div_cancel₀ x hs.ne')
        rw [min_eq_left h, sub_self, mul_zero, max_eq_right hax, sub_self]
      · have hxa : x ≤ s * a :=
          (mul_div_cancel₀ x hs.ne').symm.trans_le (mul_le_mul_of_nonneg_left h hs.le)
        rw [min_eq_right h, mul_sub, mul_div_cancel₀ _ hs.ne', max_eq_left hxa]
    calc s * (b - a) - s * (min b (x / s) - min a (x / s))
        = s * (b - min b (x / s)) - s * (a - min a (x / s)) := by ring
      _ = (max (s * b) x - x) - (max (s * a) x - x) := by rw [h1, h2]
      _ = max (s * b) x - max (s * a) x := by ring

/-- Exact space-time rectangle identity for the step indicator `1_{x < s * t}` over
`[t₀, t₁] × [a, b]`. -/
theorem intervalIntegral_lt_mul_sub_eq {a b t₀ t₁ : ℝ} (hab : a ≤ b) (ht : t₀ ≤ t₁) (s : ℝ) :
    (∫ x in a..b, (if x < s * t₁ then (1 : ℝ) else 0)) -
        (∫ x in a..b, (if x < s * t₀ then (1 : ℝ) else 0)) =
      s * ((∫ t in t₀..t₁, (if a < s * t then (1 : ℝ) else 0)) -
        (∫ t in t₀..t₁, (if b < s * t then (1 : ℝ) else 0))) := by
  rw [intervalIntegral_lt_const hab, intervalIntegral_lt_const hab, mul_sub,
    intervalIntegral_const_lt_mul ht, intervalIntegral_const_lt_mul ht]
  have hmm : ∀ u v : ℝ, max v u = u + v - min u v := fun u v ↦ by
    linarith [min_add_max u v, max_comm u v]
  rw [hmm a (s * t₁), hmm a (s * t₀), hmm b (s * t₁), hmm b (s * t₀)]
  ring

private lemma intervalIntegral_step_eval_x {a b c yL yR : ℝ} :
    ∫ x in a..b, (if x < c then yL else yR) =
      yR * (b - a) + (yL - yR) * ∫ x in a..b, (if x < c then (1 : ℝ) else 0) := by
  have hfun : (fun x : ℝ ↦ if x < c then yL else yR) =
      fun x ↦ yR + (yL - yR) * (if x < c then (1 : ℝ) else 0) := funext fun x ↦ by
    split_ifs <;> ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ yR) volume a b := intervalIntegrable_const
  have hint_ind : IntervalIntegrable (fun x : ℝ ↦ if x < c then (1 : ℝ) else 0) volume a b :=
    Antitone.intervalIntegrable fun x₁ x₂ h ↦ by
      split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; linarith
  have hint2 := hint_ind.const_mul (yL - yR)
  rw [hfun, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (b - a) yR, intervalIntegral.integral_const_mul]

private lemma intervalIntegral_step_eval_t {a b x s yL yR : ℝ} :
    ∫ t in a..b, (if x < s * t then yL else yR) =
      yR * (b - a) + (yL - yR) * ∫ t in a..b, (if x < s * t then (1 : ℝ) else 0) := by
  have hfun : (fun t : ℝ ↦ if x < s * t then yL else yR) =
      fun t ↦ yR + (yL - yR) * (if x < s * t then (1 : ℝ) else 0) := funext fun t ↦ by
    split_ifs <;> ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ yR) volume a b := intervalIntegrable_const
  have hint_ind : IntervalIntegrable (fun t : ℝ ↦ if x < s * t then (1 : ℝ) else 0)
      volume a b := by
    rcases le_total 0 s with hs | hs
    · exact Monotone.intervalIntegrable fun t₁ t₂ h ↦ by
        have := mul_le_mul_of_nonneg_left h hs
        split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; linarith
    · exact Antitone.intervalIntegrable fun t₁ t₂ h ↦ by
        have := mul_le_mul_of_nonpos_left h hs
        split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; linarith
  have hint2 := hint_ind.const_mul (yL - yR)
  rw [hfun, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (b - a) yR, intervalIntegral.integral_const_mul]

private lemma cartesianCellQuad_riemannStep_eq (m : CartesianSpaceTimeMesh)
    (s ηL ηR qL qR : ℝ) (eastUpwind westUpwind : Bool)
    (gE gW : ℝ → ℝ)
    (hgE : eastUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T, gE t = if m.xb < s * t then qL else qR)
    (hgW : westUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      gW t = -(if m.xa < s * t then qL else qR))
    (i : Fin m.Nx) (n : Fin m.Nt) :
    cartesianCellQuad m (fun f a b ↦ ∫ r in a..b, f r)
        (fun t x ↦ if x < s * t then ηL else ηR) (fun x ↦ if x < 0 then ηL else ηR)
        eastUpwind westUpwind (fun t x ↦ if x < s * t then qL else qR) gE gW i n =
      (s * (ηL - ηR) - (qL - qR)) *
        ((∫ t in (m.tFace n)..(m.tFace (n + 1)), (if m.xFace i < s * t then (1 : ℝ) else 0)) -
         (∫ t in (m.tFace n)..(m.tFace (n + 1)),
           (if m.xFace (i + 1) < s * t then (1 : ℝ) else 0))) := by
  have hx : m.xFace i ≤ m.xFace (i + 1) := (m.xFace_strictMono (Nat.lt_succ_self _)).le
  have ht : m.tFace n ≤ m.tFace (n + 1) := (m.tFace_strictMono (Nat.lt_succ_self _)).le
  rw [cartesianCellQuad_def]
  have hS_eq : (if n.val = 0 then ∫ x in (m.xFace i)..(m.xFace (i + 1)), if x < 0 then ηL else ηR
      else ∫ x in (m.xFace i)..(m.xFace (i + 1)), if x < s * m.tFace n then ηL else ηR) =
      ∫ x in (m.xFace i)..(m.xFace (i + 1)), if x < s * m.tFace n then ηL else ηR := by
    by_cases hn0 : n.val = 0
    · simp only [hn0, ↓reduceIte, CartesianSpaceTimeMesh.tFace_zero, mul_zero]
    · simp only [hn0, ↓reduceIte]
  have hE_eq : (if i.val + 1 = m.Nx ∧ eastUpwind then
        ∫ t in (m.tFace n)..(m.tFace (n + 1)), gE t
      else ∫ t in (m.tFace n)..(m.tFace (n + 1)),
        if m.xFace (i + 1) < s * t then qL else qR) =
      ∫ t in (m.tFace n)..(m.tFace (n + 1)), if m.xFace (i + 1) < s * t then qL else qR := by
    split_ifs with h
    · refine intervalIntegral.integral_congr fun t ht' ↦ ?_
      rw [Set.uIcc_of_le ht] at ht'
      have hxN : m.xFace (i + 1) = m.xb := by rw [h.1, m.xFace_Nx]
      have htm : t ∈ Icc (m.tFace 0) m.T :=
        ⟨(m.tFace_strictMono.monotone (Nat.zero_le n)).trans ht'.1,
          ht'.2.trans (m.tFace_mem_Icc n.isLt).2⟩
      rw [hxN, hgE h.2 t htm]
    · rfl
  have hW_eq : (if i.val = 0 ∧ westUpwind then ∫ t in (m.tFace n)..(m.tFace (n + 1)), gW t
      else -(∫ t in (m.tFace n)..(m.tFace (n + 1)),
        if m.xFace i < s * t then qL else qR)) =
      -(∫ t in (m.tFace n)..(m.tFace (n + 1)), if m.xFace i < s * t then qL else qR) := by
    split_ifs with h
    · rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht' ↦ ?_
      rw [Set.uIcc_of_le ht] at ht'
      have hx0 : m.xFace i = m.xa := by rw [h.1, m.xFace_zero]
      have htm : t ∈ Icc (m.tFace 0) m.T :=
        ⟨(m.tFace_strictMono.monotone (Nat.zero_le n)).trans ht'.1,
          ht'.2.trans (m.tFace_mem_Icc n.isLt).2⟩
      rw [hx0, hgW h.2 t htm]
    · rfl
  have hsN := intervalIntegral_step_eval_x (a := m.xFace i) (b := m.xFace (i + 1))
    (c := s * m.tFace (n + 1)) (yL := ηL) (yR := ηR)
  have hsS := intervalIntegral_step_eval_x (a := m.xFace i) (b := m.xFace (i + 1))
    (c := s * m.tFace n) (yL := ηL) (yR := ηR)
  have hsE := intervalIntegral_step_eval_t (a := m.tFace n) (b := m.tFace (n + 1))
    (x := m.xFace (i + 1)) (s := s) (yL := qL) (yR := qR)
  have hsW := intervalIntegral_step_eval_t (a := m.tFace n) (b := m.tFace (n + 1))
    (x := m.xFace i) (s := s) (yL := qL) (yR := qR)
  rw [hS_eq, hE_eq, hW_eq, hsN, hsS, hsE, hsW]
  have hrect := intervalIntegral_lt_mul_sub_eq hx ht s
  calc (ηR * (m.xFace (i + 1) - m.xFace i) +
          (ηL - ηR) * ∫ x in (m.xFace i)..(m.xFace (i + 1)),
            if x < s * m.tFace (n + 1) then 1 else 0) -
        (ηR * (m.xFace (i + 1) - m.xFace i) +
          (ηL - ηR) * ∫ x in (m.xFace i)..(m.xFace (i + 1)),
            if x < s * m.tFace n then 1 else 0) +
        (qR * (m.tFace (n + 1) - m.tFace n) +
          (qL - qR) * ∫ t in (m.tFace n)..(m.tFace (n + 1)),
            if m.xFace (i + 1) < s * t then 1 else 0) +
        -(qR * (m.tFace (n + 1) - m.tFace n) +
          (qL - qR) * ∫ t in (m.tFace n)..(m.tFace (n + 1)),
            if m.xFace i < s * t then 1 else 0)
      = (ηL - ηR) * ((∫ x in (m.xFace i)..(m.xFace (i + 1)),
            if x < s * m.tFace (n + 1) then 1 else 0) -
          (∫ x in (m.xFace i)..(m.xFace (i + 1)), if x < s * m.tFace n then 1 else 0)) -
        (qL - qR) * ((∫ t in (m.tFace n)..(m.tFace (n + 1)), if m.xFace i < s * t then 1 else 0) -
          (∫ t in (m.tFace n)..(m.tFace (n + 1)), if m.xFace (i + 1) < s * t then 1 else 0)) := by
        ring
    _ = _ := by rw [hrect]; ring

/-- Exact cell conservation residual of `riemannStepWave uL uR s` for Burgers' equation. -/
theorem cartesianCellResidual_burgers_riemannStepWave (m : CartesianSpaceTimeMesh)
    (uL uR s : ℝ) (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin 1 → ℝ)
    (hgE : eastUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      gEast t 0 = burgersScalarFlux (riemannStepWave uL uR s t m.xb) 0)
    (hgW : westUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      gWest t 0 = -burgersScalarFlux (riemannStepWave uL uR s t m.xa) 0)
    (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin 1) :
    cartesianCellResidual m burgersScalarFlux (riemannInit uL uR) eastUpwind westUpwind
        gEast gWest (riemannStepWave uL uR s) i n p =
      (s * (uL - uR) - (uL ^ 2 / 2 - uR ^ 2 / 2)) *
        ((∫ t in (m.tFace n)..(m.tFace (n + 1)), (if m.xFace i < s * t then (1 : ℝ) else 0)) -
         (∫ t in (m.tFace n)..(m.tFace (n + 1)),
           (if m.xFace (i + 1) < s * t then (1 : ℝ) else 0))) := by
  obtain rfl : p = 0 := Fin.eq_zero p
  have hL : ∀ t x : ℝ, (riemannStepWave uL uR s t x 0 : ℝ) = if x < s * t then uL else uR :=
    fun _ _ ↦ rfl
  have h0 : ∀ x : ℝ, (riemannInit uL uR x 0 : ℝ) = if x < 0 then uL else uR := fun _ ↦ rfl
  have hF : ∀ t x : ℝ, burgersScalarFlux (riemannStepWave uL uR s t x) 0 =
      if x < s * t then uL ^ 2 / 2 else uR ^ 2 / 2 := fun t x ↦ by
    simp only [burgersScalarFlux_apply, riemannStepWave_def]; split_ifs <;> rfl
  have hres : cartesianCellResidual m burgersScalarFlux (riemannInit uL uR) eastUpwind westUpwind
      gEast gWest (riemannStepWave uL uR s) i n 0 =
    cartesianCellQuad m (fun f a b ↦ ∫ r in a..b, f r)
      (fun t x ↦ if x < s * t then uL else uR) (fun x ↦ if x < 0 then uL else uR)
      eastUpwind westUpwind (fun t x ↦ if x < s * t then uL ^ 2 / 2 else uR ^ 2 / 2)
      (fun t ↦ gEast t 0) (fun t ↦ gWest t 0) i n := by
    simp only [cartesianCellResidual_def, cartesianCellQuad_def, hL, h0, hF]
  rw [hres]
  exact cartesianCellQuad_riemannStep_eq m s uL uR (uL ^ 2 / 2) (uR ^ 2 / 2)
    eastUpwind westUpwind (fun t ↦ gEast t 0) (fun t ↦ gWest t 0)
    (fun h t ht ↦ by rw [hgE h t ht, hF])
    (fun h t ht ↦ by rw [hgW h t ht, hF]) i n

/-- Exact Rankine–Hugoniot cancellation: `riemannStepWave uL uR ((uL + uR) / 2)` achieves zero
`cvPINNLoss` on **every** `CartesianSpaceTimeMesh` (with matching boundary fluxes). -/
theorem cvPINNLoss_burgers_riemannStepWave_eq_zero (m : CartesianSpaceTimeMesh)
    (uL uR : ℝ) (eastUpwind westUpwind : Bool) (gEast gWest : ℝ → Fin 1 → ℝ)
    (hgE : eastUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      gEast t 0 = burgersScalarFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xb) 0)
    (hgW : westUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      gWest t 0 = -burgersScalarFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xa) 0) :
    cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellResidual m burgersScalarFlux (riemannInit uL uR) eastUpwind westUpwind
        gEast gWest (riemannStepWave uL uR (burgersShockSpeed uL uR)) c.1 c.2) = 0 := by
  rw [cvPINNLoss_eq_zero_iff]
  intro c p
  rw [cartesianCellResidual_burgers_riemannStepWave m uL uR (burgersShockSpeed uL uR)
    eastUpwind westUpwind gEast gWest hgE hgW c.1 c.2 p, burgersShockSpeed_def]
  have hrh : (uL + uR) / 2 * (uL - uR) - (uL ^ 2 / 2 - uR ^ 2 / 2) = 0 := by ring
  rw [hrh, zero_mul]

/-- Upwind specialization: for `m.xa < 0` and `0 ≤ uL + uR`, inflow `gWest = -F(u_L)` yields
zero `cvPINNLoss` automatically. -/
theorem cvPINNLoss_burgers_riemannStepWave_upwind_eq_zero (m : CartesianSpaceTimeMesh)
    {uL uR : ℝ} (hxa : m.xa < 0) (hs : 0 ≤ uL + uR) :
    cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellResidual m burgersScalarFlux (riemannInit uL uR) false true
        (fun _ _ ↦ 0) (fun _ _ ↦ -(uL ^ 2 / 2))
        (riemannStepWave uL uR (burgersShockSpeed uL uR)) c.1 c.2) = 0 := by
  refine cvPINNLoss_burgers_riemannStepWave_eq_zero m uL uR false true _ _ (fun h ↦ by cases h)
    (fun _ t ht ↦ ?_)
  have ht0 : 0 ≤ t := by simpa [CartesianSpaceTimeMesh.tFace_def] using ht.1
  have hlt : m.xa < burgersShockSpeed uL uR * t := by
    rw [burgersShockSpeed_def]; exact hxa.trans_le (mul_nonneg (by linarith) ht0)
  simp [burgersScalarFlux_apply, riemannStepWave_def, hlt]

/-- Exact cell boundary entropy integral for Burgers' quadratic entropy pair on `riemannStepWave`:
$\int_{\partial c_{i,n}} \hat{\bm{q}}\cdot d\bm{A} =
-\frac{(u_L - u_R)^3}{6}\int_{t_n}^{t_{n+1}} \mathbf{1}_{x_i < s t \le x_{i+1}}\,dt$. -/
theorem cartesianCellEntropyIntegral_burgers_riemannStepWave (m : CartesianSpaceTimeMesh)
    (uL uR : ℝ) (eastUpwind westUpwind : Bool) (qEast qWest : ℝ → ℝ)
    (hqE : eastUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      qEast t = burgersQuadEntropyFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xb))
    (hqW : westUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      qWest t = -burgersQuadEntropyFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xa))
    (i : Fin m.Nx) (n : Fin m.Nt) :
    let s := burgersShockSpeed uL uR
    cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
        (riemannInit uL uR) eastUpwind westUpwind qEast qWest (riemannStepWave uL uR s) i n =
      -((uL - uR) ^ 3 / 6) *
        ((∫ t in (m.tFace n)..(m.tFace (n + 1)), (if m.xFace i < s * t then (1 : ℝ) else 0)) -
         (∫ t in (m.tFace n)..(m.tFace (n + 1)),
           (if m.xFace (i + 1) < s * t then (1 : ℝ) else 0))) := by
  intro s
  have hη : ∀ t x : ℝ, burgersQuadEntropy (riemannStepWave uL uR s t x) =
      if x < s * t then uL ^ 2 else uR ^ 2 := fun t x ↦ by
    simp only [burgersQuadEntropy_def, riemannStepWave_def]; split_ifs <;> rfl
  have hη0 : ∀ x : ℝ, burgersQuadEntropy (riemannInit uL uR x) =
      if x < 0 then uL ^ 2 else uR ^ 2 := fun x ↦ by
    simp only [burgersQuadEntropy_def, riemannInit_def]; split_ifs <;> rfl
  have hq : ∀ t x : ℝ, burgersQuadEntropyFlux (riemannStepWave uL uR s t x) =
      if x < s * t then (2 / 3 : ℝ) * uL ^ 3 else (2 / 3 : ℝ) * uR ^ 3 := fun t x ↦ by
    simp only [burgersQuadEntropyFlux_def, riemannStepWave_def]; split_ifs <;> rfl
  have hres : cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
      (riemannInit uL uR) eastUpwind westUpwind qEast qWest (riemannStepWave uL uR s) i n =
    cartesianCellQuad m (fun f a b ↦ ∫ r in a..b, f r)
      (fun t x ↦ if x < s * t then uL ^ 2 else uR ^ 2)
      (fun x ↦ if x < 0 then uL ^ 2 else uR ^ 2)
      eastUpwind westUpwind
      (fun t x ↦ if x < s * t then (2 / 3 : ℝ) * uL ^ 3 else (2 / 3 : ℝ) * uR ^ 3)
      qEast qWest i n := by
    simp only [cartesianCellEntropyIntegral_def, cartesianCellQuad_def, hη, hη0, hq]
  have hquad := cartesianCellQuad_riemannStep_eq m s (uL ^ 2) (uR ^ 2)
    ((2 / 3 : ℝ) * uL ^ 3) ((2 / 3 : ℝ) * uR ^ 3) eastUpwind westUpwind qEast qWest
    (fun h t ht ↦ by rw [hqE h t ht, hq])
    (fun h t ht ↦ by rw [hqW h t ht, hq]) i n
  rw [hres, hquad, show s * (uL ^ 2 - uR ^ 2) - ((2 / 3 : ℝ) * uL ^ 3 - (2 / 3 : ℝ) * uR ^ 3) =
      -((uL - uR) ^ 3 / 6) by dsimp [s]; rw [burgersShockSpeed_def]; ring]

private lemma shockCrossingInt_nonneg (m : CartesianSpaceTimeMesh) (s : ℝ) (i : Fin m.Nx)
    (n : Fin m.Nt) :
    0 ≤ (∫ t in (m.tFace n)..(m.tFace (n + 1)), (if m.xFace i < s * t then (1 : ℝ) else 0)) -
      (∫ t in (m.tFace n)..(m.tFace (n + 1)),
        (if m.xFace (i + 1) < s * t then (1 : ℝ) else 0)) := by
  have ht : m.tFace n ≤ m.tFace (n + 1) := (m.tFace_strictMono (Nat.lt_succ_self _)).le
  have hx : m.xFace i ≤ m.xFace (i + 1) := (m.xFace_strictMono (Nat.lt_succ_self _)).le
  have hint : ∀ x₀ : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ if x₀ < s * t then (1 : ℝ) else 0) volume (m.tFace n) (m.tFace (n + 1)) :=
    fun x₀ ↦ by
      rcases le_total 0 s with hs | hs
      · exact Monotone.intervalIntegrable fun t₁ t₂ h ↦ by
          have := mul_le_mul_of_nonneg_left h hs
          split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; linarith
      · exact Antitone.intervalIntegrable fun t₁ t₂ h ↦ by
          have := mul_le_mul_of_nonpos_left h hs
          split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; linarith
  rw [sub_nonneg]
  exact intervalIntegral.integral_mono_on ht (hint _) (hint _) fun t _ ↦ by
    by_cases h1 : m.xFace (i + 1) < s * t
    · have h0 : m.xFace i < s * t := hx.trans_lt h1; simp [h0, h1]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num

/-- **Lax shock entropy satisfaction (`u_L ≥ u_R`)**: `entropyPenaltyLoss = 0` on every mesh. -/
theorem entropyPenaltyLoss_burgers_laxShock_eq_zero (m : CartesianSpaceTimeMesh)
    {uL uR : ℝ} (hlax : uR ≤ uL) (eastUpwind westUpwind : Bool) (qEast qWest : ℝ → ℝ)
    (hqE : eastUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      qEast t = burgersQuadEntropyFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xb))
    (hqW : westUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      qWest t = -burgersQuadEntropyFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xa)) :
    entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
        (riemannInit uL uR) eastUpwind westUpwind qEast qWest
        (riemannStepWave uL uR (burgersShockSpeed uL uR)) c.1 c.2) = 0 := by
  rw [entropyPenaltyLoss_eq_zero_iff]
  rintro ⟨i, n⟩
  rw [cartesianCellEntropyIntegral_burgers_riemannStepWave m uL uR eastUpwind westUpwind
    qEast qWest hqE hqW i n]
  have h1 : -((uL - uR) ^ 3 / 6) ≤ 0 := by
    have : 0 ≤ (uL - uR) ^ 3 := pow_nonneg (sub_nonneg.mpr hlax) 3; linarith
  exact mul_nonpos_of_nonpos_of_nonneg h1 (shockCrossingInt_nonneg m _ i n)

/-- **Rarefaction-shock entropy violation (`u_L < u_R`)**: on any mesh whose cell `(i, n)` spans
`(t₀, t₁)` with `x_i < s * t` and `s * t < x_{i+1}` on a positive subinterval,
`entropyPenaltyLoss > 0` strictly even though `cvPINNLoss = 0`. -/
theorem entropyPenaltyLoss_burgers_rarefactionShock_pos (m : CartesianSpaceTimeMesh)
    {uL uR : ℝ} (hrare : uL < uR) (eastUpwind westUpwind : Bool) (qEast qWest : ℝ → ℝ)
    (hqE : eastUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      qEast t = burgersQuadEntropyFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xb))
    (hqW : westUpwind = true → ∀ t ∈ Icc (m.tFace 0) m.T,
      qWest t = -burgersQuadEntropyFlux (riemannStepWave uL uR (burgersShockSpeed uL uR) t m.xa))
    {i : Fin m.Nx} {n : Fin m.Nt}
    (hs_cross : 0 < (∫ t in (m.tFace n)..(m.tFace (n + 1)),
        (if m.xFace i < burgersShockSpeed uL uR * t then (1 : ℝ) else 0)) -
      (∫ t in (m.tFace n)..(m.tFace (n + 1)),
        (if m.xFace (i + 1) < burgersShockSpeed uL uR * t then (1 : ℝ) else 0))) :
    0 < cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
        (riemannInit uL uR) eastUpwind westUpwind qEast qWest
        (riemannStepWave uL uR (burgersShockSpeed uL uR)) i n ∧
      0 < entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
          (riemannInit uL uR) eastUpwind westUpwind qEast qWest
          (riemannStepWave uL uR (burgersShockSpeed uL uR)) c.1 c.2) := by
  have hcell : 0 < cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
      (riemannInit uL uR) eastUpwind westUpwind qEast qWest
      (riemannStepWave uL uR (burgersShockSpeed uL uR)) i n := by
    rw [cartesianCellEntropyIntegral_burgers_riemannStepWave m uL uR eastUpwind westUpwind
      qEast qWest hqE hqW i n]
    have hcoeff : 0 < -((uL - uR) ^ 3 / 6) := by
      have hneg : (uL - uR) ^ 3 < 0 := Odd.pow_neg (by decide) (sub_neg.mpr hrare); linarith
    exact mul_pos hcoeff hs_cross
  refine ⟨hcell, lt_of_le_of_ne (entropyPenaltyLoss_nonneg _) ?_⟩
  intro hzero
  have hle := (entropyPenaltyLoss_eq_zero_iff _).mp hzero.symm (i, n)
  linarith

/-- Symmetric `2 × 1` mesh on `[-1, 1] × [0, 1]` used for the Section 5.1 Burgers shock test. -/
def symTwoByOneMesh : CartesianSpaceTimeMesh :=
  ⟨-1, 1, by norm_num, 1, zero_lt_one, 2, 1, by norm_num, by norm_num⟩

lemma symTwoByOneMesh_def : symTwoByOneMesh =
    ⟨-1, 1, by norm_num, 1, zero_lt_one, 2, 1, by norm_num, by norm_num⟩ := rfl

/-- **Disproof for Section 5.1 Eqn. (25) as printed**: the wave `u_L = 1` (`x < t/2`), `u_R = 0`
(`x ≥ t/2`) satisfies `u_R < u_L` (a physical Lax shock, not a rarefaction shock) and achieves
both `cvPINNLoss = 0` and `entropyPenaltyLoss = 0` (every cell boundary entropy integral is `≤ 0`).
-/
theorem burgers_eq25_literal_satisfies_entropy :
    let m := symTwoByOneMesh
    let uL : ℝ := 1; let uR : ℝ := 0
    let s := burgersShockSpeed uL uR
    s = 1 / 2 ∧ uR < uL ∧
      cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m burgersScalarFlux (riemannInit uL uR) false true
          (fun _ _ ↦ 0) (fun _ _ ↦ -(uL ^ 2 / 2)) (riemannStepWave uL uR s) c.1 c.2) = 0 ∧
      entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
          (riemannInit uL uR) false true (fun _ ↦ 0) (fun _ ↦ -((2 / 3 : ℝ) * uL ^ 3))
          (riemannStepWave uL uR s) c.1 c.2) = 0 := by
  intro m uL uR s
  have hs : s = 1 / 2 := by simp [s, burgersShockSpeed_def, uL, uR]
  have hcv := cvPINNLoss_burgers_riemannStepWave_upwind_eq_zero m (uL := uL) (uR := uR)
    (by simp [m, symTwoByOneMesh]) (by norm_num [uL, uR])
  have hent := entropyPenaltyLoss_burgers_laxShock_eq_zero m (uL := uL) (uR := uR)
    (by norm_num [uL, uR]) false true (fun _ ↦ 0) (fun _ ↦ -((2 / 3 : ℝ) * uL ^ 3))
    (fun h ↦ by cases h) (fun _ t ht ↦ by
      have ht0 : 0 ≤ t := by simpa [CartesianSpaceTimeMesh.tFace_def] using ht.1
      have hs' : burgersShockSpeed uL uR = 1 / 2 := hs
      have hlt : m.xa < burgersShockSpeed uL uR * t := by
        rw [hs']; have hxa : m.xa = -1 := rfl; linarith
      simp [burgersQuadEntropyFlux_def, riemannStepWave_def, hlt])
  exact ⟨hs, by norm_num [uL, uR], hcv, hent⟩

/-- **Corrected Section 5.1 rarefaction shock `(u_L, u_R) = (0, 1)`**: satisfies `u_L < u_R` and
achieves exact `cvPINNLoss = 0` on `symTwoByOneMesh`, yet violates the integral entropy inequality
on the shock cell `(1, 0)` with `entropyPenaltyLoss = (1 / 6) ^ 2 > 0`. -/
theorem burgers_eq25_corrected_violates_entropy :
    let m := symTwoByOneMesh
    let uL : ℝ := 0; let uR : ℝ := 1
    let s := burgersShockSpeed uL uR
    s = 1 / 2 ∧ uL < uR ∧
      cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m burgersScalarFlux (riemannInit uL uR) false true
          (fun _ _ ↦ 0) (fun _ _ ↦ -(uL ^ 2 / 2)) (riemannStepWave uL uR s) c.1 c.2) = 0 ∧
      cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
        (riemannInit uL uR) false true (fun _ ↦ 0) (fun _ ↦ -((2 / 3 : ℝ) * uL ^ 3))
        (riemannStepWave uL uR s) ⟨1, by norm_num [m, symTwoByOneMesh]⟩
        ⟨0, by norm_num [m, symTwoByOneMesh]⟩ = 1 / 6 ∧
      0 < entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
          (riemannInit uL uR) false true (fun _ ↦ 0) (fun _ ↦ -((2 / 3 : ℝ) * uL ^ 3))
          (riemannStepWave uL uR s) c.1 c.2) := by
  intro m uL uR s
  have hs : s = 1 / 2 := by simp [s, burgersShockSpeed_def, uL, uR]
  have hcv := cvPINNLoss_burgers_riemannStepWave_upwind_eq_zero m (uL := uL) (uR := uR)
    (by simp [m, symTwoByOneMesh]) (by norm_num [uL, uR])
  have hcross : (∫ t in (m.tFace 0)..(m.tFace 1), (if m.xFace 1 < s * t then (1 : ℝ) else 0)) -
      (∫ t in (m.tFace 0)..(m.tFace 1), (if m.xFace 2 < s * t then (1 : ℝ) else 0)) = 1 := by
    have ht0 : m.tFace 0 = 0 := m.tFace_zero
    have ht1 : m.tFace 1 = 1 := by simp [m, symTwoByOneMesh, CartesianSpaceTimeMesh.tFace_def,
      CartesianSpaceTimeMesh.dt_def]
    have hx1 : m.xFace 1 = 0 := by simp [m, symTwoByOneMesh, CartesianSpaceTimeMesh.xFace_def,
      CartesianSpaceTimeMesh.dx_def]
    have hx2 : m.xFace 2 = 1 := by
      simp [m, symTwoByOneMesh, CartesianSpaceTimeMesh.xFace_def, CartesianSpaceTimeMesh.dx_def]
      norm_num
    rw [ht0, ht1, hx1, hx2, hs]
    have h1 : ∫ t in (0 : ℝ)..1, (if (0 : ℝ) < (1 / 2 : ℝ) * t then (1 : ℝ) else 0) = 1 := by
      have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
          (if (0 : ℝ) < (1 / 2 : ℝ) * t then (1 : ℝ) else 0) = 1 := ae_of_all _ fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        split_ifs with h
        · rfl
        · exfalso; exact h (mul_pos (by norm_num) ht.1)
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    have h2 : ∫ t in (0 : ℝ)..1, (if (1 : ℝ) < (1 / 2 : ℝ) * t then (1 : ℝ) else 0) = 0 := by
      have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
          (if (1 : ℝ) < (1 / 2 : ℝ) * t then (1 : ℝ) else 0) = 0 := ae_of_all _ fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        split_ifs with h
        · exfalso; linarith [ht.2]
        · rfl
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    rw [h1, h2, sub_zero]
  have hs' : burgersShockSpeed uL uR = 1 / 2 := hs
  have hent_val : cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
      (riemannInit uL uR) false true (fun _ ↦ 0) (fun _ ↦ -((2 / 3 : ℝ) * uL ^ 3))
      (riemannStepWave uL uR s) ⟨1, by norm_num [m, symTwoByOneMesh]⟩
      ⟨0, by norm_num [m, symTwoByOneMesh]⟩ = 1 / 6 := by
    rw [cartesianCellEntropyIntegral_burgers_riemannStepWave m uL uR false true _ _
      (fun h ↦ by cases h) (fun _ t ht ↦ by
        have ht0 : 0 ≤ t := by simpa [CartesianSpaceTimeMesh.tFace_def] using ht.1
        have hlt : m.xa < burgersShockSpeed uL uR * t := by
          rw [hs']; have hxa : m.xa = -1 := rfl; linarith
        simp [burgersQuadEntropyFlux_def, riemannStepWave_def, hlt])]
    change -((uL - uR) ^ 3 / 6) *
      ((∫ t in (m.tFace 0)..(m.tFace 1), (if m.xFace 1 < s * t then (1 : ℝ) else 0)) -
       (∫ t in (m.tFace 0)..(m.tFace 1), (if m.xFace 2 < s * t then (1 : ℝ) else 0))) = 1 / 6
    rw [hcross]; norm_num [uL, uR]
  have hent_pos : 0 < entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellEntropyIntegral m burgersQuadEntropy burgersQuadEntropyFlux
        (riemannInit uL uR) false true (fun _ ↦ 0) (fun _ ↦ -((2 / 3 : ℝ) * uL ^ 3))
        (riemannStepWave uL uR s) c.1 c.2) := by
    refine (entropyPenaltyLoss_burgers_rarefactionShock_pos m (uL := uL) (uR := uR)
      (by norm_num [uL, uR]) false true (fun _ ↦ 0) (fun _ ↦ -((2 / 3 : ℝ) * uL ^ 3))
      (fun h ↦ by cases h) (fun _ t ht ↦ by
        have ht0 : 0 ≤ t := by simpa [CartesianSpaceTimeMesh.tFace_def] using ht.1
        have hlt : m.xa < burgersShockSpeed uL uR * t := by
          rw [hs']; have hxa : m.xa = -1 := rfl; linarith
        simp [burgersQuadEntropyFlux_def, riemannStepWave_def, hlt])
      (i := ⟨1, by norm_num [m, symTwoByOneMesh]⟩)
      (n := ⟨0, by norm_num [m, symTwoByOneMesh]⟩) ?_).2
    change 0 < (∫ t in (m.tFace 0)..(m.tFace 1), if m.xFace 1 < s * t then (1 : ℝ) else 0) -
      ∫ t in (m.tFace 0)..(m.tFace 1), if m.xFace 2 < s * t then (1 : ℝ) else 0
    rw [hcross]; exact zero_lt_one
  exact ⟨hs, by norm_num [uL, uR], hcv, hent_val, hent_pos⟩

/-- Centered rarefaction wave profile for scalar Burgers' equation:
`u(t, x) = u_L` for `x ≤ u_L * t`, `x / t` for `u_L * t < x ≤ u_R * t`, and `u_R` for
`u_R * t < x`. -/
def centeredBurgersRarefaction (uL uR t x : ℝ) : ℝ :=
  if x ≤ uL * t then uL else if x ≤ uR * t then x / t else uR

lemma centeredBurgersRarefaction_def (uL uR t x : ℝ) :
    centeredBurgersRarefaction uL uR t x =
      if x ≤ uL * t then uL else if x ≤ uR * t then x / t else uR := rfl

lemma centeredBurgersRarefaction_of_le {uL uR t x : ℝ} (hx : x ≤ uL * t) :
    centeredBurgersRarefaction uL uR t x = uL := by
  simp [centeredBurgersRarefaction_def, hx]

lemma centeredBurgersRarefaction_of_mem {uL uR t x : ℝ} (h1 : uL * t < x) (h2 : x ≤ uR * t) :
    centeredBurgersRarefaction uL uR t x = x / t := by
  simp [centeredBurgersRarefaction_def, h1.not_ge, h2]

lemma centeredBurgersRarefaction_of_le_ge {uL uR t x : ℝ} (hu : uL ≤ uR) (ht : 0 < t)
    (hx : uR * t ≤ x) : centeredBurgersRarefaction uL uR t x = uR := by
  rw [centeredBurgersRarefaction_def]
  by_cases h1 : x ≤ uL * t
  · have hmul : uR * t ≤ uL * t := hx.trans h1
    have hle : uR ≤ uL := le_of_mul_le_mul_right hmul ht
    have heq : uL = uR := le_antisymm hu hle
    rw [ite_eq_left h1, heq]
  · by_cases h2 : x ≤ uR * t
    · have heq : x = uR * t := le_antisymm h2 hx
      rw [ite_eq_right h1, ite_eq_left h2, heq, mul_div_cancel_right₀ _ ht.ne']
    · rw [ite_eq_right h1, ite_eq_right h2]

private lemma intervalIntegral_centeredBurgersRarefaction {uL uR T xa xb : ℝ}
    (hu : uL ≤ uR) (hT : 0 < T) (hxa : xa ≤ uL * T) (hxb : uR * T ≤ xb) :
    ∫ x in xa..xb, centeredBurgersRarefaction uL uR T x =
      -uL * xa + uR * xb + ((uL ^ 2 - uR ^ 2) / 2) * T := by
  set f := centeredBurgersRarefaction uL uR T
  have huT : uL * T ≤ uR * T := mul_le_mul_of_nonneg_right hu hT.le
  have hint_fan : IntervalIntegrable (fun x : ℝ ↦ x / T) volume (uL * T) (uR * T) :=
    (continuous_id.div_const T).intervalIntegrable _ _
  have h1 : IntervalIntegrable f volume xa (uL * T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxa]
    refine (integrableOn_const (C := uL) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x hx ↦ (centeredBurgersRarefaction_of_le hx.2).symm) measurableSet_Ioc
  have h2 : IntervalIntegrable f volume (uL * T) (uR * T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huT]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le huT).mp hint_fan).congr_fun
      (fun x hx ↦ (centeredBurgersRarefaction_of_mem hx.1 hx.2).symm)
      measurableSet_Ioc
  have h3 : IntervalIntegrable f volume (uR * T) xb := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxb]
    refine (integrableOn_const (C := uR) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x hx ↦ (centeredBurgersRarefaction_of_le_ge hu hT hx.1.le).symm)
      measurableSet_Ioc
  have hs1 : ∫ x in xa..(uL * T), f x = uL * (uL * T - xa) := by
    have heq : ∫ x in xa..(uL * T), f x = ∫ _ in xa..(uL * T), uL :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hxa] at hx
        exact centeredBurgersRarefaction_of_le hx.2
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hs2 : ∫ x in (uL * T)..(uR * T), f x = (uR ^ 2 - uL ^ 2) * T / 2 := by
    have heq : ∫ x in (uL * T)..(uR * T), f x = ∫ x in (uL * T)..(uR * T), x / T := by
      rw [intervalIntegral.integral_of_le huT, intervalIntegral.integral_of_le huT]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        centeredBurgersRarefaction_of_mem hx.1 hx.2
    rw [heq, intervalIntegral.integral_div]
    have hsq : ∫ x in (uL * T)..(uR * T), x = ((uR * T) ^ 2 - (uL * T) ^ 2) / 2 := by
      have hd : ∀ x ∈ uIcc (uL * T) (uR * T), HasDerivAt (fun t : ℝ ↦ t * t / 2) x x :=
        fun x _ ↦ by
          have hid := hasDerivAt_id' x; convert (hid.mul hid).div_const 2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable _ _)]
      ring
    rw [hsq]; field_simp [hT.ne']
  have hs3 : ∫ x in (uR * T)..xb, f x = uR * (xb - uR * T) := by
    have heq : ∫ x in (uR * T)..xb, f x = ∫ _ in (uR * T)..xb, uR :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hxb] at hx
        exact centeredBurgersRarefaction_of_le_ge hu hT hx.1
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 (h2.trans h3),
    ← intervalIntegral.integral_add_adjacent_intervals h2 h3, hs1, hs2, hs3]
  ring

private lemma intervalIntegral_sq_centeredBurgersRarefaction {uL uR T xa xb : ℝ}
    (hu : uL ≤ uR) (hT : 0 < T) (hxa : xa ≤ uL * T) (hxb : uR * T ≤ xb) :
    ∫ x in xa..xb, centeredBurgersRarefaction uL uR T x ^ 2 =
      -uL ^ 2 * xa + uR ^ 2 * xb + ((2 / 3 : ℝ) * (uL ^ 3 - uR ^ 3)) * T := by
  set f := fun x ↦ centeredBurgersRarefaction uL uR T x ^ 2
  have huT : uL * T ≤ uR * T := mul_le_mul_of_nonneg_right hu hT.le
  have hint_fan : IntervalIntegrable (fun x : ℝ ↦ (x / T) ^ 2) volume (uL * T) (uR * T) :=
    ((continuous_id.div_const T).pow 2).intervalIntegrable _ _
  have h1 : IntervalIntegrable f volume xa (uL * T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxa]
    refine (integrableOn_const (C := uL ^ 2) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x hx ↦ by simp [f, centeredBurgersRarefaction_of_le hx.2])
      measurableSet_Ioc
  have h2 : IntervalIntegrable f volume (uL * T) (uR * T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huT]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le huT).mp hint_fan).congr_fun
      (fun x hx ↦ by simp [f, centeredBurgersRarefaction_of_mem hx.1 hx.2])
      measurableSet_Ioc
  have h3 : IntervalIntegrable f volume (uR * T) xb := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxb]
    refine (integrableOn_const (C := uR ^ 2) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x hx ↦ by simp [f, centeredBurgersRarefaction_of_le_ge hu hT hx.1.le])
      measurableSet_Ioc
  have hs1 : ∫ x in xa..(uL * T), f x = uL ^ 2 * (uL * T - xa) := by
    have heq : ∫ x in xa..(uL * T), f x = ∫ _ in xa..(uL * T), uL ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hxa] at hx
        simp [f, centeredBurgersRarefaction_of_le hx.2]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hs2 : ∫ x in (uL * T)..(uR * T), f x = (uR ^ 3 - uL ^ 3) * T / 3 := by
    have heq : ∫ x in (uL * T)..(uR * T), f x = ∫ x in (uL * T)..(uR * T), x ^ 2 / T ^ 2 := by
      rw [intervalIntegral.integral_of_le huT, intervalIntegral.integral_of_le huT]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        simp [f, centeredBurgersRarefaction_of_mem hx.1 hx.2, div_pow]
    rw [heq, intervalIntegral.integral_div]
    have hcu : ∫ x in (uL * T)..(uR * T), x ^ 2 = ((uR * T) ^ 3 - (uL * T) ^ 3) / 3 := by
      have hd : ∀ x ∈ uIcc (uL * T) (uR * T), HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
        fun x _ ↦ ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.pow 2).intervalIntegrable _ _)]
      ring
    rw [hcu]; field_simp [hT.ne']
  have hs3 : ∫ x in (uR * T)..xb, f x = uR ^ 2 * (xb - uR * T) := by
    have heq : ∫ x in (uR * T)..xb, f x = ∫ _ in (uR * T)..xb, uR ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hxb] at hx
        simp [f, centeredBurgersRarefaction_of_le_ge hu hT hx.1]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 (h2.trans h3),
    ← intervalIntegral.integral_add_adjacent_intervals h2 h3, hs1, hs2, hs3]
  ring

/-- **Physical entropy-conserving rarefaction wave (`centeredBurgersRarefaction`)**:
for `uL < uR` and any mesh covering the rarefaction fan on `[0, T]`, `centeredBurgersRarefaction`
satisfies exact global conservation balance (`globalSpaceTimeBalance = 0`), exact global quadratic
entropy conservation (`globalEntropyBalance = 0`), and discrete TVD constancy (`tvdPenaltyLoss = 0`
on positive time meshes). -/
theorem globalSpaceTimeBalance_centeredBurgersRarefaction (m : CartesianSpaceTimeMesh)
    {uL uR : ℝ} (hu : uL ≤ uR) (hxa0 : m.xa ≤ 0) (hxb0 : 0 ≤ m.xb)
    (hxaL : m.xa ≤ uL * m.T) (hxbR : uR * m.T ≤ m.xb) :
    let u : ℝ → ℝ → Fin 1 → ℝ :=
      fun t x _ ↦ centeredBurgersRarefaction uL uR t x
    globalSpaceTimeBalance m burgersScalarFlux (riemannInit uL uR) false false
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) u 0 = 0 ∧
      ((∫ x in m.xa..m.xb, burgersQuadEntropy (u m.T x)) -
        (∫ x in m.xa..m.xb, burgersQuadEntropy (riemannInit uL uR x)) +
        (∫ t in (0 : ℝ)..m.T, burgersQuadEntropyFlux (u t m.xb)) -
        (∫ t in (0 : ℝ)..m.T, burgersQuadEntropyFlux (u t m.xa))) = 0 ∧
      ∀ {Nt Nx : ℕ} (t : Fin (Nt + 1) → ℝ) (x : Fin (Nx + 1) → ℝ),
        (∀ n, 0 < t n) → Monotone x →
        (∀ n, x 0 ≤ uL * t n ∧ uR * t n ≤ x (Fin.last Nx)) →
        tvdPenaltyLoss (fun n i (_ : Fin 1) ↦
          centeredBurgersRarefaction uL uR (t n) (x i)) = 0 := by
  intro u
  have hxa_all : ∀ t ∈ Icc (0 : ℝ) m.T, m.xa ≤ uL * t := fun t ht ↦ by
    rcases le_total uL 0 with hL | hL
    · calc m.xa ≤ uL * m.T := hxaL
        _ ≤ uL * t := mul_le_mul_of_nonpos_left ht.2 hL
    · exact hxa0.trans (mul_nonneg hL ht.1)
  have hxb_all : ∀ t ∈ Icc (0 : ℝ) m.T, uR * t ≤ m.xb := fun t ht ↦ by
    rcases le_total 0 uR with hR | hR
    · exact (mul_le_mul_of_nonneg_left ht.2 hR).trans hxbR
    · exact (mul_nonpos_of_nonpos_of_nonneg hR ht.1).trans hxb0
  have huT_int : ∫ x in m.xa..m.xb, u m.T x 0 =
      -uL * m.xa + uR * m.xb + ((uL ^ 2 - uR ^ 2) / 2) * m.T :=
    intervalIntegral_centeredBurgersRarefaction hu m.hT hxaL hxbR
  have hu0_int : ∫ x in m.xa..m.xb, riemannInit uL uR x 0 = -uL * m.xa + uR * m.xb := by
    have h0 : ∀ x : ℝ, (riemannInit uL uR x 0 : ℝ) = if x < 0 then uL else uR := fun _ ↦ rfl
    simp_rw [h0]
    rw [intervalIntegral_step_eval_x, intervalIntegral_lt_const m.hab.le,
      min_eq_right hxb0, min_eq_left hxa0]
    ring
  have hf_xb : ∫ t in (0 : ℝ)..m.T, burgersScalarFlux (u t m.xb) 0 = (uR ^ 2 / 2) * m.T := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) m.T →
        burgersScalarFlux (u t m.xb) 0 = uR ^ 2 / 2 := ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le m.hT.le] at ht
      simp [u, burgersScalarFlux_apply,
        centeredBurgersRarefaction_of_le_ge hu ht.1 (hxb_all t ⟨ht.1.le, ht.2⟩)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm m.T]
  have hf_xa : ∫ t in (0 : ℝ)..m.T, burgersScalarFlux (u t m.xa) 0 = (uL ^ 2 / 2) * m.T := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) m.T →
        burgersScalarFlux (u t m.xa) 0 = uL ^ 2 / 2 := ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le m.hT.le] at ht
      simp [u, burgersScalarFlux_apply,
        centeredBurgersRarefaction_of_le (hxa_all t ⟨ht.1.le, ht.2⟩)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm m.T]
  have hbal : globalSpaceTimeBalance m burgersScalarFlux (riemannInit uL uR) false false
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) u 0 = 0 := by
    rw [globalSpaceTimeBalance_def]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [huT_int, hu0_int, hf_xb, hf_xa]; ring
  have hηT : ∫ x in m.xa..m.xb, burgersQuadEntropy (u m.T x) =
      -uL ^ 2 * m.xa + uR ^ 2 * m.xb + ((2 / 3 : ℝ) * (uL ^ 3 - uR ^ 3)) * m.T := by
    simpa only [burgersQuadEntropy_def] using
      intervalIntegral_sq_centeredBurgersRarefaction hu m.hT hxaL hxbR
  have hη0 : ∫ x in m.xa..m.xb, burgersQuadEntropy (riemannInit uL uR x) =
      -uL ^ 2 * m.xa + uR ^ 2 * m.xb := by
    have h0 : ∀ x : ℝ, burgersQuadEntropy (riemannInit uL uR x) =
        if x < 0 then uL ^ 2 else uR ^ 2 := fun _ ↦ by
      simp only [burgersQuadEntropy_def, riemannInit_def]; split_ifs <;> rfl
    simp_rw [h0]
    rw [intervalIntegral_step_eval_x, intervalIntegral_lt_const m.hab.le,
      min_eq_right hxb0, min_eq_left hxa0]
    ring
  have hq_xb : ∫ t in (0 : ℝ)..m.T, burgersQuadEntropyFlux (u t m.xb) =
      (2 / 3 : ℝ) * uR ^ 3 * m.T := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) m.T →
        burgersQuadEntropyFlux (u t m.xb) = (2 / 3 : ℝ) * uR ^ 3 := ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le m.hT.le] at ht
      simp [u, burgersQuadEntropyFlux_def,
        centeredBurgersRarefaction_of_le_ge hu ht.1 (hxb_all t ⟨ht.1.le, ht.2⟩)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm m.T]
  have hq_xa : ∫ t in (0 : ℝ)..m.T, burgersQuadEntropyFlux (u t m.xa) =
      (2 / 3 : ℝ) * uL ^ 3 * m.T := by
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) m.T →
        burgersQuadEntropyFlux (u t m.xa) = (2 / 3 : ℝ) * uL ^ 3 := ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le m.hT.le] at ht
      simp [u, burgersQuadEntropyFlux_def,
        centeredBurgersRarefaction_of_le (hxa_all t ⟨ht.1.le, ht.2⟩)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_comm m.T]
  have hent_bal : (∫ x in m.xa..m.xb, burgersQuadEntropy (u m.T x)) -
      (∫ x in m.xa..m.xb, burgersQuadEntropy (riemannInit uL uR x)) +
      (∫ t in (0 : ℝ)..m.T, burgersQuadEntropyFlux (u t m.xb)) -
      (∫ t in (0 : ℝ)..m.T, burgersQuadEntropyFlux (u t m.xa)) = 0 := by
    rw [hηT, hη0, hq_xb, hq_xa]; ring
  refine ⟨hbal, hent_bal, fun {Nt Nx} t x ht hx hbd ↦ ?_⟩
  have hmono_t : ∀ τ : ℝ, 0 < τ → Monotone (centeredBurgersRarefaction uL uR τ) := by
    intro τ hτ a b hab
    rw [centeredBurgersRarefaction_def, centeredBurgersRarefaction_def]
    by_cases ha1 : a ≤ uL * τ
    · simp only [ha1, ↓reduceIte]
      by_cases hb1 : b ≤ uL * τ
      · simp [hb1]
      · by_cases hb2 : b ≤ uR * τ
        · simp only [hb1, hb2, ↓reduceIte]
          exact (le_div_iff₀ hτ).mpr (lt_of_not_ge hb1).le
        · simp [hb1, hb2, hu]
    · by_cases ha2 : a ≤ uR * τ
      · have hb1 : ¬ b ≤ uL * τ := fun h ↦ ha1 (hab.trans h)
        by_cases hb2 : b ≤ uR * τ
        · simp only [ha1, ha2, hb1, hb2, ↓reduceIte]
          exact div_le_div_of_nonneg_right hab hτ.le
        · simp only [ha1, ha2, hb1, hb2, ↓reduceIte]
          exact (div_le_iff₀ hτ).mpr ha2
      · have hb1 : ¬ b ≤ uL * τ := fun h ↦ ha1 (hab.trans h)
        have hb2 : ¬ b ≤ uR * τ := fun h ↦ ha2 (hab.trans h)
        simp [ha1, ha2, hb1, hb2]
  rw [tvdPenaltyLoss_eq_zero_iff]
  intro n p; fin_cases p
  have hm1 : Monotone (fun i ↦ centeredBurgersRarefaction uL uR (t n.succ) (x i)) :=
    (hmono_t _ (ht n.succ)).comp hx
  have hm0 : Monotone (fun i ↦
      centeredBurgersRarefaction uL uR (t n.castSucc) (x i)) :=
    (hmono_t _ (ht n.castSucc)).comp hx
  rw [discreteTV1D_monotone hm1, discreteTV1D_monotone hm0,
    centeredBurgersRarefaction_of_le (hbd n.succ).1,
    centeredBurgersRarefaction_of_le_ge hu (ht n.succ) (hbd n.succ).2,
    centeredBurgersRarefaction_of_le (hbd n.castSucc).1,
    centeredBurgersRarefaction_of_le_ge hu (ht n.castSucc) (hbd n.castSucc).2]

end BurgersBenchmarks

/-! ### 2. Sod Shock Tube (Section 5.2) and Buckley–Leverett / Kivva Pair (Section 5.3) -/

section SodAndBuckleyLeverett

/-- Calorically perfect gas ratio of specific heats $\gamma = 1.4 = 7/5$ for air (Section 5.2). -/
def airGamma : ℝ := 7 / 5

lemma airGamma_def : airGamma = 7 / 5 := rfl

/-- Sod shock tube initial primitive variables `(\rho, v, p)` from Equation (26):
`(3, 0, 3)` for `x < 0` and `(1, 0, 1)` for `x ≥ 0`. -/
def sodInitPrim (x : ℝ) : ℝ × ℝ × ℝ := if x < 0 then (3, 0, 3) else (1, 0, 1)

lemma sodInitPrim_def (x : ℝ) :
    sodInitPrim x = if x < 0 then (3, 0, 3) else (1, 0, 1) := rfl

/-- Sod shock tube initial conservative 1D Euler state `(\rho, M, E)` for `airGamma = 7/5`,
where $e = p / ((\gamma - 1)\rho) = 5/2$. -/
def sodInitConservative (x : ℝ) : Fin 3 → ℝ :=
  let (ρ, v, p) := sodInitPrim x
  eulerStateOfPrim ρ v (p / ((airGamma - 1) * ρ))

lemma sodInitConservative_def (x : ℝ) : sodInitConservative x =
    let (ρ, v, p) := sodInitPrim x
    eulerStateOfPrim ρ v (p / ((airGamma - 1) * ρ)) := rfl

/-- **Sod shock tube admissibility and strict hyperbolicity**: every initial state lies in
`eulerPosDomain`, recovers the exact Equation (26) pressure `(3, 0, 3)` / `(1, 0, 1)`, satisfies
`IsThermoAdmissibleAt`, `Thermodynamics.IsConvexThermoState`, constant sound speed squared
$c^2 = 7/5 > 0$, and three distinct real Euler eigenvalues $-\sqrt{7/5} < 0 < \sqrt{7/5}$. -/
theorem sodInitConservative_admissible_hyperbolic (x : ℝ) :
    let U := sodInitConservative x
    let s := perfectGasEntropy airGamma
    U ∈ eulerPosDomain ∧
      eulerVelocity U = 0 ∧
      eulerEOSPressure s U = (sodInitPrim x).2.2 ∧
      IsThermoAdmissibleAt s (U 0) (eulerSpecInternalEnergy U) ∧
      Thermodynamics.IsConvexThermoState s (U 0) (eulerSpecInternalEnergy U) ∧
      eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) = 7 / 5 ∧
      (eulerFluxJacobian s U).charpoly.IsRoot (-Real.sqrt (7 / 5)) ∧
      (eulerFluxJacobian s U).charpoly.IsRoot 0 ∧
      (eulerFluxJacobian s U).charpoly.IsRoot (Real.sqrt (7 / 5)) := by
  intro U s
  have hρ_pos : 0 < U 0 := by
    rw [show U = sodInitConservative x from rfl, sodInitConservative_def, sodInitPrim_def]
    split_ifs <;> simp [eulerStateOfPrim_def]
  have he_eq : eulerSpecInternalEnergy U = 5 / 2 := by
    rw [show U = sodInitConservative x from rfl, sodInitConservative_def, sodInitPrim_def]
    split_ifs <;> simp [eulerStateOfPrim_def, airGamma_def] <;> norm_num
  have hu_eq : eulerVelocity U = 0 := by
    rw [show U = sodInitConservative x from rfl, sodInitConservative_def, sodInitPrim_def]
    split_ifs <;> simp [eulerStateOfPrim_def, eulerVelocity_def]
  have he_pos : 0 < eulerSpecInternalEnergy U := by rw [he_eq]; norm_num
  obtain ⟨_, _, _, _, _, _, _, hp, hc2⟩ :=
    perfectGasEntropy_partials (γ := airGamma) (ρ := U 0) (e := eulerSpecInternalEnergy U)
      (by norm_num [airGamma_def]) hρ_pos he_pos
  have hp_eq : eulerEOSPressure s U = (sodInitPrim x).2.2 := by
    rw [eulerEOSPressure_def, hp, airGamma_def, he_eq, show U = sodInitConservative x from rfl,
      sodInitConservative_def, sodInitPrim_def]
    split_ifs <;> simp [eulerStateOfPrim_def] <;> norm_num
  have hc2_eq : eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) = 7 / 5 := by
    rw [hc2, airGamma_def, he_eq]; norm_num
  have hhyp := eulerFluxJacobian_hyperbolic_of_soundSpeedSq_pos (s := s) hρ_pos.ne'
    (by rw [hc2_eq]; norm_num)
  refine ⟨⟨hρ_pos, he_pos⟩, hu_eq, hp_eq,
    (isThermoAdmissibleAt_perfectGasEntropy_iff hρ_pos he_pos).mpr (by norm_num [airGamma_def]),
    isConvexThermoState_perfectGasEntropy (by norm_num [airGamma_def]) hρ_pos he_pos, hc2_eq,
    ?_, ?_, ?_⟩
  · simpa [hu_eq, hc2_eq] using hhyp.2.1.1
  · simpa [hu_eq] using hhyp.2.1.2.1
  · simpa [hu_eq, hc2_eq] using hhyp.2.1.2.2

/-- Buckley–Leverett quadratic polynomial $P(u) = 1 - 2u + 3u^2$. -/
def buckleyLeverettPoly (u : ℝ) : ℝ := 1 - 2 * u + 3 * u ^ 2

lemma buckleyLeverettPoly_def (u : ℝ) : buckleyLeverettPoly u = 1 - 2 * u + 3 * u ^ 2 := rfl

/-- Strict uniform lower bound $P(u) \ge 2/3 > 0$ for all $u \in \mathbb{R}$. -/
theorem buckleyLeverettPoly_ge_two_thirds (u : ℝ) : 2 / 3 ≤ buckleyLeverettPoly u := by
  rw [buckleyLeverettPoly_def]
  nlinarith [sq_nonneg (3 * u - 1)]

/-- Strict positivity `1 - 2u + 3u^2 > 0` for all real `u`. -/
theorem buckleyLeverettPoly_pos (u : ℝ) : 0 < buckleyLeverettPoly u := by
  linarith [buckleyLeverettPoly_ge_two_thirds u]

/-- Non-convex Buckley–Leverett scalar flux
$f(u) = \frac{u^2}{u^2 + \frac{1}{2}(1 - u)^2}$ (Section 5.3). -/
def buckleyLeverettFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ u 0 ^ 2 / (u 0 ^ 2 + (1 / 2 : ℝ) * (1 - u 0) ^ 2)

lemma buckleyLeverettFlux_def (u : Fin 1 → ℝ) :
    buckleyLeverettFlux u = fun _ ↦ u 0 ^ 2 / (u 0 ^ 2 + (1 / 2 : ℝ) * (1 - u 0) ^ 2) := rfl

/-- Polynomial denominator form $f(u) = 2u^2 / (1 - 2u + 3u^2)$ of the Buckley–Leverett flux. -/
lemma buckleyLeverettFlux_eq_poly (u : ℝ) :
    buckleyLeverettFlux ![u] 0 = 2 * u ^ 2 / buckleyLeverettPoly u := by
  rw [buckleyLeverettFlux_def, buckleyLeverettPoly_def]
  have hden : (u ^ 2 + (1 / 2 : ℝ) * (1 - u) ^ 2) * 2 = 1 - 2 * u + 3 * u ^ 2 := by ring
  rw [← hden, div_mul_eq_div_div_swap]; simp [mul_comm]

/-- Exact first derivative of the Buckley–Leverett flux:
$f'(u) = \frac{4 u (1 - u)}{(1 - 2u + 3u^2)^2}$. -/
theorem hasDerivAt_buckleyLeverettFlux (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ buckleyLeverettFlux ![t] 0)
      (4 * u * (1 - u) / buckleyLeverettPoly u ^ 2) u := by
  have heq : (fun t : ℝ ↦ buckleyLeverettFlux ![t] 0) =
      fun t ↦ 2 * t ^ 2 / buckleyLeverettPoly t := funext buckleyLeverettFlux_eq_poly
  rw [heq]
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * u) u := by
    have hp := (hasDerivAt_pow 2 u).const_mul (2 : ℝ)
    convert hp using 1; norm_num; ring
  have hden : HasDerivAt buckleyLeverettPoly (-2 + 6 * u) u := by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul 2)).add
      ((hasDerivAt_pow 2 u).const_mul (3 : ℝ))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [buckleyLeverettPoly_def]; rfl
    · simp; ring
  refine (hnum.div hden (buckleyLeverettPoly_pos u).ne').congr_deriv ?_
  rw [buckleyLeverettPoly_def]; ring

/-- Non-convexity / non-concavity of the Buckley–Leverett flux on $[0, 1]$ (Section 5.3):
$f(1/2) = 2/3 > \frac{1}{2}(f(0) + f(1)) = 1/2$ and
$f(1/4) = 2/11 < \frac{1}{2}(f(0) + f(1/2)) = 1/3$. -/
theorem not_convexOn_buckleyLeverettFlux :
    let f : ℝ → ℝ := fun t ↦ buckleyLeverettFlux ![t] 0
    ¬ ConvexOn ℝ (Icc 0 1) f ∧ ¬ ConcaveOn ℝ (Icc 0 1) f := by
  intro f
  have hf0 : f 0 = 0 := by simp [f, buckleyLeverettFlux_def]
  have hf1 : f 1 = 1 := by simp [f, buckleyLeverettFlux_def]
  have hf_half : f (1 / 2) = 2 / 3 := by simp [f, buckleyLeverettFlux_def]; norm_num
  have hf_quart : f (1 / 4) = 2 / 11 := by simp [f, buckleyLeverettFlux_def]; norm_num
  refine ⟨fun hconv ↦ ?_, fun hconc ↦ ?_⟩
  · have hineq := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hineq
    linarith [hf0, hf1, hf_half]
  · have hineq := hconc.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add] at hineq
    have hmid : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
    rw [hmid, hf0, hf_half, hf_quart] at hineq
    norm_num at hineq

/-- Kivva's quadratic mathematical entropy $\eta(u) = \frac{1}{2} u^2$ for Buckley–Leverett
(Section 5.3). -/
def kivvaEntropy (u : Fin 1 → ℝ) : ℝ := (1 / 2 : ℝ) * u 0 ^ 2

lemma kivvaEntropy_def (u : Fin 1 → ℝ) : kivvaEntropy u = (1 / 2 : ℝ) * u 0 ^ 2 := rfl

/-- Kivva's entropy flux for the Buckley–Leverett equation (Section 5.3):
$q(u) = \frac{2}{9}\left(\frac{u - 2}{1 - 2u + 3u^2} +
\frac{1}{\sqrt{2}}\arctan\left(\frac{-1 + 3u}{\sqrt{2}}\right) - \log(1 - 2u + 3u^2)\right)$. -/
def kivvaEntropyFlux (u : Fin 1 → ℝ) : ℝ :=
  (2 / 9 : ℝ) * ((u 0 - 2) / buckleyLeverettPoly (u 0) +
    (1 / Real.sqrt 2) * Real.arctan ((-1 + 3 * u 0) / Real.sqrt 2) -
    Real.log (buckleyLeverettPoly (u 0)))

lemma kivvaEntropyFlux_def (u : Fin 1 → ℝ) :
    kivvaEntropyFlux u = (2 / 9 : ℝ) * ((u 0 - 2) / buckleyLeverettPoly (u 0) +
      (1 / Real.sqrt 2) * Real.arctan ((-1 + 3 * u 0) / Real.sqrt 2) -
      Real.log (buckleyLeverettPoly (u 0))) := rfl

/-- Exact scalar derivative identity $q'(u) = \frac{4 u^2 (1 - u)}{(1 - 2u + 3u^2)^2} =
\eta'(u)\, f'(u)$ on all of $\mathbb{R}$. -/
theorem hasDerivAt_kivvaEntropyFlux (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ kivvaEntropyFlux ![t])
      (4 * u ^ 2 * (1 - u) / buckleyLeverettPoly u ^ 2) u := by
  have hPpos : 0 < buckleyLeverettPoly u := buckleyLeverettPoly_pos u
  have hP' : HasDerivAt buckleyLeverettPoly (-2 + 6 * u) u := by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul 2)).add
      ((hasDerivAt_pow 2 u).const_mul (3 : ℝ))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · rw [buckleyLeverettPoly_def]; rfl
    · simp; ring
  have hT1 : HasDerivAt (fun t : ℝ ↦ (t - 2) / buckleyLeverettPoly t)
      ((buckleyLeverettPoly u - (u - 2) * (-2 + 6 * u)) / buckleyLeverettPoly u ^ 2) u :=
    (((hasDerivAt_id' u).sub_const 2).div hP' hPpos.ne').congr_deriv (by ring)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have harg : HasDerivAt (fun t : ℝ ↦ (-1 + 3 * t) / Real.sqrt 2) (3 / Real.sqrt 2) u := by
    have h1 := (((hasDerivAt_id' u).const_mul 3).const_add (-1 : ℝ)).div_const (Real.sqrt 2)
    simpa using h1
  have hT2 : HasDerivAt (fun t : ℝ ↦ (1 / Real.sqrt 2) * Real.arctan ((-1 + 3 * t) / Real.sqrt 2))
      (1 / buckleyLeverettPoly u) u := by
    have harctan := (Real.hasDerivAt_arctan ((-1 + 3 * u) / Real.sqrt 2)).comp u harg
    refine (harctan.const_mul (1 / Real.sqrt 2)).congr_deriv ?_
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_lt_two.le
    have hid : 1 + ((-1 + 3 * u) / Real.sqrt 2) ^ 2 = (3 / 2 : ℝ) * buckleyLeverettPoly u := by
      rw [div_pow, hsq2, buckleyLeverettPoly_def]; ring
    rw [hid, buckleyLeverettPoly_def]; field_simp [hs2, hPpos.ne']; rw [hsq2]
  have hT3 : HasDerivAt (fun t : ℝ ↦ Real.log (buckleyLeverettPoly t))
      ((-2 + 6 * u) / buckleyLeverettPoly u) u := hP'.log hPpos.ne'
  have hcomb := (((hT1.add hT2).sub hT3).const_mul (2 / 9 : ℝ))
  have heq : (fun t : ℝ ↦ kivvaEntropyFlux ![t]) = fun t : ℝ ↦ (2 / 9 : ℝ) *
      ((t - 2) / buckleyLeverettPoly t +
        (1 / Real.sqrt 2) * Real.arctan ((-1 + 3 * t) / Real.sqrt 2) -
        Real.log (buckleyLeverettPoly t)) := funext fun t ↦ by simp [kivvaEntropyFlux_def]
  rw [heq]
  refine hcomb.congr_deriv ?_
  rw [buckleyLeverettPoly_def]; field_simp [hPpos.ne']; ring

/-- **Kivva's Buckley–Leverett entropy-flux pair**: `(kivvaEntropy, kivvaEntropyFlux)` satisfies
`IsEntropyFluxPairOn Set.univ` for `buckleyLeverettFlux` on all of $\mathbb{R}$. -/
theorem isEntropyFluxPairOn_kivva :
    IsEntropyFluxPairOn Set.univ (fun u (_ : Fin 1) ↦ buckleyLeverettFlux u)
      kivvaEntropy (fun u (_ : Fin 1) ↦ kivvaEntropyFlux u) := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  refine ⟨convex_univ, ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩, ?_, ?_⟩
  · have hsq : 0 ≤ (a * b / 2) * (u 0 - v 0) ^ 2 := by positivity
    simp only [kivvaEntropy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [show a = 1 - b by linarith]
  · intro u _
    have hη_d : DifferentiableAt ℝ kivvaEntropy u :=
      ((contDiff_const (c := (1 / 2 : ℝ))).mul (p0.contDiff.pow 2)).differentiable one_ne_zero u
    have hf_d : DifferentiableAt ℝ (fun v : Fin 1 → ℝ ↦ buckleyLeverettFlux v 0) u := by
      have hf1 : HasDerivAt (fun t : ℝ ↦ buckleyLeverettFlux ![t] 0)
          (4 * u 0 * (1 - u 0) / buckleyLeverettPoly (u 0) ^ 2) (u 0) :=
        hasDerivAt_buckleyLeverettFlux (u 0)
      have hcomp := hf1.hasFDerivAt.comp u p0.hasFDerivAt
      exact hcomp.differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by simp [p0, buckleyLeverettFlux_def])
    have hF_d : DifferentiableAt ℝ (fun v (_ : Fin 1) ↦ buckleyLeverettFlux v) u :=
      differentiableAt_pi.mpr fun _ ↦ differentiableAt_pi.mpr fun p ↦ by fin_cases p; exact hf_d
    have hq1_d : DifferentiableAt ℝ (fun v : Fin 1 → ℝ ↦ kivvaEntropyFlux v) u := by
      have hqd := (hasDerivAt_kivvaEntropyFlux (u 0)).hasFDerivAt.comp u p0.hasFDerivAt
      exact hqd.differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by simp [p0, kivvaEntropyFlux_def])
    exact ⟨hη_d, hF_d, differentiableAt_pi.mpr fun _ ↦ hq1_d⟩
  · intro u _ j w
    fin_cases j
    have hη_f : HasFDerivAt kivvaEntropy (u 0 • p0) u := by
      convert (p0.hasFDerivAt.mul p0.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
      · ext v; simp [kivvaEntropy_def, p0, sq]
      · ext v; simp [p0]; ring
    have hF_f : HasFDerivAt (fun v ↦ buckleyLeverettFlux v)
        (ContinuousLinearMap.pi fun _ ↦
          (4 * u 0 * (1 - u 0) / buckleyLeverettPoly (u 0) ^ 2) • p0) u := by
      rw [hasFDerivAt_pi]; intro _
      have hcomp := (hasDerivAt_buckleyLeverettFlux (u 0)).hasFDerivAt.comp u p0.hasFDerivAt
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
        simp [p0, buckleyLeverettFlux_def]) |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [p0, mul_comm]
    have hq_f : HasFDerivAt (fun v ↦ kivvaEntropyFlux v)
        ((4 * u 0 ^ 2 * (1 - u 0) / buckleyLeverettPoly (u 0) ^ 2) • p0) u := by
      have hcomp := (hasDerivAt_kivvaEntropyFlux (u 0)).hasFDerivAt.comp u p0.hasFDerivAt
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
        simp [p0, kivvaEntropyFlux_def]) |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [p0, mul_comm]
    rw [hη_f.fderiv, hF_f.fderiv, hq_f.fderiv]; simp [p0]; ring

end SodAndBuckleyLeverett

end Papers.arxiv_2012_05343
