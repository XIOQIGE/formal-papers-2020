module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Andrew W. Singletary,
   Gabor Orosz, Aaron D. Ames, "Safety-Critical Control of Compartmental Epidemiological Models
   with Measurement Delays", arXiv:2009.10262 (v2), https://arxiv.org/abs/2009.10262, DOI:
   https://doi.org/10.1109/LCSYS.2020.3040948. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Compartmental Epidemiological Models and Safe Sets

Formalizes the generalized compartmental control system (Eq. (1)), the disturbed closed-loop
system (Eq. (31)), barrier safe sets (Eq. (5)), individual multiplicative and outlet compartment
barriers (Eqs. (7) and (15)), and the SIR (Example 1, Eq. (2)), SEIR (Example 2, Eq. (3)), and
SIHRD (Example 3, Eq. (4)) epidemiological models with population conservation laws.

## Main declarations

* `Papers.arxiv_2009_10262.CompartmentalSystem`: generalized `(n + m)`-compartment model
  $\dot{w} = f(w) + g(w) u$, $\dot{z} = q(w) + r(z)$.
* `Papers.arxiv_2009_10262.CompartmentalSystem.closedLoopField`,
  `Papers.arxiv_2009_10262.CompartmentalSystem.disturbedField`: nominal and disturbed vector
  fields.
* `Papers.arxiv_2009_10262.safeSet`, `Papers.arxiv_2009_10262.multiplicativeBarrier`,
  `Papers.arxiv_2009_10262.outletBarrier`: barrier safe sets and upper-limit barrier functions.
* `Papers.arxiv_2009_10262.sirSystem`, `Papers.arxiv_2009_10262.seirSystem`,
  `Papers.arxiv_2009_10262.sihrdSystem`: SIR, SEIR, and SIHRD models and conservation laws.

## Source correspondence

- `arXiv:2009.10262v2` (`lcss_acc.tex`), Section II: Eq. (1), Example 1 (Eq. (2)),
  Example 2 (Eq. (3)), Example 3 (Eq. (4)).
- `arXiv:2009.10262v2` (`lcss_acc.tex`), Section III: Eqs. (5), (7), and (15).
- `arXiv:2009.10262v2` (`lcss_acc.tex`), Section IV: Eq. (31).
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2009_10262

/-! ## 1. Generalized Compartmental Model and Barrier Safe Sets -/

/-- A generalized compartmental epidemiological model with `n` multiplicative compartments
`w : Fin n → ℝ` governed by $\dot{w} = f(w) + g(w) u$ and `m` outlet compartments
`z : Fin m → ℝ` governed by $\dot{z} = q(w) + r(z)$ (Eq. (1)). -/
@[ext]
structure CompartmentalSystem (n m : ℕ) where
  /-- Autonomous drift vector field `f` of the multiplicative compartments. -/
  f : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Control-input vector field `g` of the multiplicative compartments. -/
  g : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Coupling map `q` from multiplicative compartments into outlet compartments. -/
  q : (Fin n → ℝ) → (Fin m → ℝ)
  /-- Internal drift map `r` of the outlet compartments. -/
  r : (Fin m → ℝ) → (Fin m → ℝ)

namespace CompartmentalSystem

variable {n m : ℕ} (sys : CompartmentalSystem n m)

/-- Open-loop vector field `(w, z) ↦ (f w + u • g w, q w + r z)` for constant input `u : ℝ`. -/
def openLoopField (u : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) :=
  (sys.f x.1 + u • sys.g x.1, sys.q x.1 + sys.r x.2)

/-- Closed-loop vector field `(w, z) ↦ (f w + A (w, z) • g w, q w + r z)` under state-feedback
controller `A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ`. -/
def closedLoopField (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  (sys.f x.1 + A x • sys.g x.1, sys.q x.1 + sys.r x.2)

/-- Time-dependent disturbed closed-loop vector field
`(t, (w, z)) ↦ (f w + (u t + d t) • g w, q w + r z)` (Eq. (31)). -/
def disturbedField (u d : ℝ → ℝ) (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  (sys.f x.1 + (u t + d t) • sys.g x.1, sys.q x.1 + sys.r x.2)

theorem openLoopField_def (u : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    sys.openLoopField u x = (sys.f x.1 + u • sys.g x.1, sys.q x.1 + sys.r x.2) := rfl

@[simp]
theorem openLoopField_fst (u : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (sys.openLoopField u x).1 = sys.f x.1 + u • sys.g x.1 := rfl

@[simp]
theorem openLoopField_snd (u : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (sys.openLoopField u x).2 = sys.q x.1 + sys.r x.2 := rfl

theorem closedLoopField_def (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    sys.closedLoopField A x = (sys.f x.1 + A x • sys.g x.1, sys.q x.1 + sys.r x.2) := rfl

@[simp]
theorem closedLoopField_fst (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (sys.closedLoopField A x).1 = sys.f x.1 + A x • sys.g x.1 := rfl

@[simp]
theorem closedLoopField_snd (A : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (sys.closedLoopField A x).2 = sys.q x.1 + sys.r x.2 := rfl

theorem disturbedField_def (u d : ℝ → ℝ) (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    sys.disturbedField u d t x =
      (sys.f x.1 + (u t + d t) • sys.g x.1, sys.q x.1 + sys.r x.2) := rfl

@[simp]
theorem disturbedField_fst (u d : ℝ → ℝ) (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (sys.disturbedField u d t x).1 = sys.f x.1 + (u t + d t) • sys.g x.1 := rfl

@[simp]
theorem disturbedField_snd (u d : ℝ → ℝ) (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    (sys.disturbedField u d t x).2 = sys.q x.1 + sys.r x.2 := rfl

end CompartmentalSystem

/-- The 0-superlevel safe set `{x | 0 ≤ h x}` associated to a barrier function `h : E → ℝ`
(Eq. (5)). -/
def safeSet {E : Type*} (h : E → ℝ) : Set E :=
  {x | 0 ≤ h x}

theorem safeSet_def {E : Type*} (h : E → ℝ) : safeSet h = {x | 0 ≤ h x} := rfl

@[simp]
theorem mem_safeSet_iff {E : Type*} {h : E → ℝ} {x : E} : x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl

/-- Safe set `{x | 0 ≤ h x}` equals `ODE.barrierSafeSet` for the single inequality `-h ≤ 0`. -/
theorem safeSet_eq_barrierSafeSet {E : Type*} (h : E → ℝ) :
    safeSet h = ODE.barrierSafeSet (fun _ : Unit ↦ fun x ↦ -h x) (fun _ : Empty ↦ fun _ ↦ 0) := by
  ext x
  simp

/-- Barrier function `h(w, z) = C - w_i` keeping the `i`-th multiplicative compartment below `C`
(Eq. (7)). -/
def multiplicativeBarrier {n m : ℕ} (i : Fin n) (C : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  C - x.1 i

theorem multiplicativeBarrier_def {n m : ℕ} (i : Fin n) (C : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    multiplicativeBarrier i C x = C - x.1 i := rfl

@[simp]
theorem multiplicativeBarrier_apply {n m : ℕ} (i : Fin n) (C : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    multiplicativeBarrier i C x = C - x.1 i := rfl

/-- Barrier function `h(w, z) = C - z_j` keeping the `j`-th outlet compartment below `C`
(Eq. (15)). -/
def outletBarrier {n m : ℕ} (j : Fin m) (C : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  C - x.2 j

theorem outletBarrier_def {n m : ℕ} (j : Fin m) (C : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    outletBarrier j C x = C - x.2 j := rfl

@[simp]
theorem outletBarrier_apply {n m : ℕ} (j : Fin m) (C : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    outletBarrier j C x = C - x.2 j := rfl

/-! ## 2. SIR, SEIR, and SIHRD Compartmental Models -/

/-- Parameters for the SIR model (Example 1): transmission rate `β₀ > 0`, recovery rate
`γ > 0`, and positive population scale `N > 0`. -/
structure SIRParams where
  /-- Baseline transmission rate `β₀ > 0`. -/
  β₀ : ℝ
  /-- Recovery rate `γ > 0`. -/
  γ : ℝ
  /-- Population scale `N > 0`. -/
  N : ℝ
  /-- Positivity of `β₀`. -/
  hβ₀ : 0 < β₀
  /-- Positivity of `γ`. -/
  hγ : 0 < γ
  /-- Positivity of `N`. -/
  hN : 0 < N

/-- SIR compartmental model (`n = 2` multiplicative compartments `w = (S, I)`, `m = 1` outlet
compartment `z = (R)`) (Example 1, Eq. (2)). -/
noncomputable def sirSystem (p : SIRParams) : CompartmentalSystem 2 1 where
  f w := ![-(p.β₀ / p.N) * w 0 * w 1, (p.β₀ / p.N) * w 0 * w 1 - p.γ * w 1]
  g w := ![(p.β₀ / p.N) * w 0 * w 1, -(p.β₀ / p.N) * w 0 * w 1]
  q w := ![p.γ * w 1]
  r _ := ![0]

@[simp]
theorem sirSystem_f_zero (p : SIRParams) (w : Fin 2 → ℝ) :
    (sirSystem p).f w 0 = -(p.β₀ / p.N) * w 0 * w 1 := rfl

@[simp]
theorem sirSystem_f_one (p : SIRParams) (w : Fin 2 → ℝ) :
    (sirSystem p).f w 1 = (p.β₀ / p.N) * w 0 * w 1 - p.γ * w 1 := rfl

@[simp]
theorem sirSystem_g_zero (p : SIRParams) (w : Fin 2 → ℝ) :
    (sirSystem p).g w 0 = (p.β₀ / p.N) * w 0 * w 1 := rfl

@[simp]
theorem sirSystem_g_one (p : SIRParams) (w : Fin 2 → ℝ) :
    (sirSystem p).g w 1 = -(p.β₀ / p.N) * w 0 * w 1 := rfl

@[simp]
theorem sirSystem_q_zero (p : SIRParams) (w : Fin 2 → ℝ) :
    (sirSystem p).q w 0 = p.γ * w 1 := rfl

@[simp]
theorem sirSystem_r_zero (p : SIRParams) (z : Fin 1 → ℝ) :
    (sirSystem p).r z 0 = 0 := rfl

/-- Total population `S + I + R` of the SIR state `(w, z)`. -/
def sirTotalPop (x : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  x.1 0 + x.1 1 + x.2 0

private lemma hasDerivWithinAt_coord_fst {n m : ℕ}
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).1 i) ((v (x s)).1 i) (Ici s) s :=
  (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)))

private lemma hasDerivWithinAt_coord_snd {n m : ℕ}
    {v : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ))}
    {Ω : Set ((Fin n → ℝ) × (Fin m → ℝ))} {x₀ : (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℝ → (Fin n → ℝ) × (Fin m → ℝ)}
    (hx : ODE.IsGlobalForwardODESol v Ω x₀ x) (j : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ (x τ).2 j) ((v (x s)).2 j) (Ici s) s :=
  (((ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    ((hx.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)))

/-- Along any closed-loop solution of the SIR model, `S(t) + I(t) + R(t)` has zero forward
derivative on `[0, ∞)` and is therefore constant in time. -/
theorem sir_closedLoop_totalPop_const (p : SIRParams)
    (A : (Fin 2 → ℝ) × (Fin 1 → ℝ) → ℝ) {Ω : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ))}
    {x₀ : (Fin 2 → ℝ) × (Fin 1 → ℝ)} {x : ℝ → (Fin 2 → ℝ) × (Fin 1 → ℝ)}
    (hx : ODE.IsGlobalForwardODESol ((sirSystem p).closedLoopField A) Ω x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    sirTotalPop (x t) = sirTotalPop x₀ := by
  have hd : ∀ s, 0 ≤ s →
      HasDerivWithinAt (sirTotalPop ∘ x) (-0 * sirTotalPop (x s)) (Ici s) s := by
    intro s hs
    convert ((hasDerivWithinAt_coord_fst hx 0 hs).add (hasDerivWithinAt_coord_fst hx 1 hs)).add
      (hasDerivWithinAt_coord_snd hx 0 hs) using 1
    · rfl
    · rw [CompartmentalSystem.closedLoopField_fst, CompartmentalSystem.closedLoopField_snd]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sirSystem_f_zero, sirSystem_f_one,
        sirSystem_g_zero, sirSystem_g_one, sirSystem_q_zero, sirSystem_r_zero]
      ring
  have hcont : Continuous sirTotalPop :=
    (((continuous_apply (0 : Fin 2)).comp continuous_fst).add
      ((continuous_apply (1 : Fin 2)).comp continuous_fst)).add
      ((continuous_apply (0 : Fin 1)).comp continuous_snd)
  have heq := (ODE.eqBarrier_eq_mul_exp_of_hasDerivWithinAt (h := sirTotalPop) (α := 0)
    (hcont.comp_continuousOn hx.continuousOn) hd ht).1
  simpa only [hx.apply_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] using heq

/-- Parameters for the SEIR model (Example 2): transmission rate `β₀ > 0`, latency rate
`σ > 0`, recovery rate `γ > 0`, and positive population scale `N > 0`. -/
structure SEIRParams where
  /-- Baseline transmission rate `β₀ > 0`. -/
  β₀ : ℝ
  /-- Latency transition rate `σ > 0`. -/
  σ : ℝ
  /-- Recovery rate `γ > 0`. -/
  γ : ℝ
  /-- Population scale `N > 0`. -/
  N : ℝ
  /-- Positivity of `β₀`. -/
  hβ₀ : 0 < β₀
  /-- Positivity of `σ`. -/
  hσ : 0 < σ
  /-- Positivity of `γ`. -/
  hγ : 0 < γ
  /-- Positivity of `N`. -/
  hN : 0 < N

/-- SEIR compartmental model (`n = 3` multiplicative compartments `w = (S, E, I)`, `m = 1` outlet
compartment `z = (R)`) (Example 2, Eq. (3)). -/
noncomputable def seirSystem (p : SEIRParams) : CompartmentalSystem 3 1 where
  f w := ![-(p.β₀ / p.N) * w 0 * w 2,
           (p.β₀ / p.N) * w 0 * w 2 - p.σ * w 1,
           p.σ * w 1 - p.γ * w 2]
  g w := ![(p.β₀ / p.N) * w 0 * w 2, -(p.β₀ / p.N) * w 0 * w 2, 0]
  q w := ![p.γ * w 2]
  r _ := ![0]

@[simp]
theorem seirSystem_f_zero (p : SEIRParams) (w : Fin 3 → ℝ) :
    (seirSystem p).f w 0 = -(p.β₀ / p.N) * w 0 * w 2 := rfl

@[simp]
theorem seirSystem_f_one (p : SEIRParams) (w : Fin 3 → ℝ) :
    (seirSystem p).f w 1 = (p.β₀ / p.N) * w 0 * w 2 - p.σ * w 1 := rfl

@[simp]
theorem seirSystem_f_two (p : SEIRParams) (w : Fin 3 → ℝ) :
    (seirSystem p).f w 2 = p.σ * w 1 - p.γ * w 2 := rfl

@[simp]
theorem seirSystem_g_zero (p : SEIRParams) (w : Fin 3 → ℝ) :
    (seirSystem p).g w 0 = (p.β₀ / p.N) * w 0 * w 2 := rfl

@[simp]
theorem seirSystem_g_one (p : SEIRParams) (w : Fin 3 → ℝ) :
    (seirSystem p).g w 1 = -(p.β₀ / p.N) * w 0 * w 2 := rfl

@[simp]
theorem seirSystem_g_two (p : SEIRParams) (w : Fin 3 → ℝ) :
    (seirSystem p).g w 2 = 0 := rfl

@[simp]
theorem seirSystem_q_zero (p : SEIRParams) (w : Fin 3 → ℝ) :
    (seirSystem p).q w 0 = p.γ * w 2 := rfl

@[simp]
theorem seirSystem_r_zero (p : SEIRParams) (z : Fin 1 → ℝ) :
    (seirSystem p).r z 0 = 0 := rfl

/-- Total population `S + E + I + R` of the SEIR state `(w, z)`. -/
def seirTotalPop (x : (Fin 3 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  x.1 0 + x.1 1 + x.1 2 + x.2 0

/-- Along any closed-loop solution of the SEIR model, `S(t) + E(t) + I(t) + R(t)` is constant
in time. -/
theorem seir_closedLoop_totalPop_const (p : SEIRParams)
    (A : (Fin 3 → ℝ) × (Fin 1 → ℝ) → ℝ) {Ω : Set ((Fin 3 → ℝ) × (Fin 1 → ℝ))}
    {x₀ : (Fin 3 → ℝ) × (Fin 1 → ℝ)} {x : ℝ → (Fin 3 → ℝ) × (Fin 1 → ℝ)}
    (hx : ODE.IsGlobalForwardODESol ((seirSystem p).closedLoopField A) Ω x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    seirTotalPop (x t) = seirTotalPop x₀ := by
  have hd : ∀ s, 0 ≤ s →
      HasDerivWithinAt (seirTotalPop ∘ x) (-0 * seirTotalPop (x s)) (Ici s) s := by
    intro s hs
    convert (((hasDerivWithinAt_coord_fst hx 0 hs).add (hasDerivWithinAt_coord_fst hx 1 hs)).add
      (hasDerivWithinAt_coord_fst hx 2 hs)).add (hasDerivWithinAt_coord_snd hx 0 hs) using 1
    · rfl
    · rw [CompartmentalSystem.closedLoopField_fst, CompartmentalSystem.closedLoopField_snd]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, seirSystem_f_zero, seirSystem_f_one,
        seirSystem_f_two, seirSystem_g_zero, seirSystem_g_one, seirSystem_g_two,
        seirSystem_q_zero, seirSystem_r_zero]
      ring
  have hcont : Continuous seirTotalPop :=
    ((((continuous_apply (0 : Fin 3)).comp continuous_fst).add
      ((continuous_apply (1 : Fin 3)).comp continuous_fst)).add
      ((continuous_apply (2 : Fin 3)).comp continuous_fst)).add
      ((continuous_apply (0 : Fin 1)).comp continuous_snd)
  have heq := (ODE.eqBarrier_eq_mul_exp_of_hasDerivWithinAt (h := seirTotalPop) (α := 0)
    (hcont.comp_continuousOn hx.continuousOn) hd ht).1
  simpa only [hx.apply_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] using heq

/-- Parameters for the SIHRD model (Example 3): transmission rate `β₀ > 0`, recovery
rate `γ > 0`, hospitalization rate `lam > 0`, hospital recovery rate `ν > 0`, death rate `μ > 0`,
and positive population scale `N > 0`. -/
structure SIHRDParams where
  /-- Baseline transmission rate `β₀ > 0`. -/
  β₀ : ℝ
  /-- Community recovery rate `γ > 0`. -/
  γ : ℝ
  /-- Hospitalization rate `lam > 0`. -/
  lam : ℝ
  /-- Hospital recovery rate `ν > 0`. -/
  ν : ℝ
  /-- Mortality rate `μ > 0`. -/
  μ : ℝ
  /-- Population scale `N > 0`. -/
  N : ℝ
  /-- Positivity of `β₀`. -/
  hβ₀ : 0 < β₀
  /-- Positivity of `γ`. -/
  hγ : 0 < γ
  /-- Positivity of `lam`. -/
  hlam : 0 < lam
  /-- Positivity of `ν`. -/
  hν : 0 < ν
  /-- Positivity of `μ`. -/
  hμ : 0 < μ
  /-- Positivity of `N`. -/
  hN : 0 < N

/-- SIHRD compartmental model (`n = 2` multiplicative compartments `w = (S, I)`, `m = 3` outlet
compartments `z = (H, R, D)`) (Example 3, Eq. (4)). -/
noncomputable def sihrdSystem (p : SIHRDParams) : CompartmentalSystem 2 3 where
  f w := ![-(p.β₀ / p.N) * w 0 * w 1,
           (p.β₀ / p.N) * w 0 * w 1 - (p.γ + p.lam + p.μ) * w 1]
  g w := ![(p.β₀ / p.N) * w 0 * w 1, -(p.β₀ / p.N) * w 0 * w 1]
  q w := ![p.lam * w 1, p.γ * w 1, p.μ * w 1]
  r z := ![-p.ν * z 0, p.ν * z 0, 0]

@[simp]
theorem sihrdSystem_f_zero (p : SIHRDParams) (w : Fin 2 → ℝ) :
    (sihrdSystem p).f w 0 = -(p.β₀ / p.N) * w 0 * w 1 := rfl

@[simp]
theorem sihrdSystem_f_one (p : SIHRDParams) (w : Fin 2 → ℝ) :
    (sihrdSystem p).f w 1 = (p.β₀ / p.N) * w 0 * w 1 - (p.γ + p.lam + p.μ) * w 1 := rfl

@[simp]
theorem sihrdSystem_g_zero (p : SIHRDParams) (w : Fin 2 → ℝ) :
    (sihrdSystem p).g w 0 = (p.β₀ / p.N) * w 0 * w 1 := rfl

@[simp]
theorem sihrdSystem_g_one (p : SIHRDParams) (w : Fin 2 → ℝ) :
    (sihrdSystem p).g w 1 = -(p.β₀ / p.N) * w 0 * w 1 := rfl

@[simp]
theorem sihrdSystem_q_zero (p : SIHRDParams) (w : Fin 2 → ℝ) :
    (sihrdSystem p).q w 0 = p.lam * w 1 := rfl

@[simp]
theorem sihrdSystem_q_one (p : SIHRDParams) (w : Fin 2 → ℝ) :
    (sihrdSystem p).q w 1 = p.γ * w 1 := rfl

@[simp]
theorem sihrdSystem_q_two (p : SIHRDParams) (w : Fin 2 → ℝ) :
    (sihrdSystem p).q w 2 = p.μ * w 1 := rfl

@[simp]
theorem sihrdSystem_r_zero (p : SIHRDParams) (z : Fin 3 → ℝ) :
    (sihrdSystem p).r z 0 = -p.ν * z 0 := rfl

@[simp]
theorem sihrdSystem_r_one (p : SIHRDParams) (z : Fin 3 → ℝ) :
    (sihrdSystem p).r z 1 = p.ν * z 0 := rfl

@[simp]
theorem sihrdSystem_r_two (p : SIHRDParams) (z : Fin 3 → ℝ) :
    (sihrdSystem p).r z 2 = 0 := rfl

/-- Total population `S + I + H + R + D` of the SIHRD state `(w, z)`. -/
def sihrdTotalPop (x : (Fin 2 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  x.1 0 + x.1 1 + x.2 0 + x.2 1 + x.2 2

/-- Along any closed-loop solution of the SIHRD model, `S(t) + I(t) + H(t) + R(t) + D(t)` is
constant in time. -/
theorem sihrd_closedLoop_totalPop_const (p : SIHRDParams)
    (A : (Fin 2 → ℝ) × (Fin 3 → ℝ) → ℝ) {Ω : Set ((Fin 2 → ℝ) × (Fin 3 → ℝ))}
    {x₀ : (Fin 2 → ℝ) × (Fin 3 → ℝ)} {x : ℝ → (Fin 2 → ℝ) × (Fin 3 → ℝ)}
    (hx : ODE.IsGlobalForwardODESol ((sihrdSystem p).closedLoopField A) Ω x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    sihrdTotalPop (x t) = sihrdTotalPop x₀ := by
  have hd : ∀ s, 0 ≤ s →
      HasDerivWithinAt (sihrdTotalPop ∘ x) (-0 * sihrdTotalPop (x s)) (Ici s) s := by
    intro s hs
    convert ((((hasDerivWithinAt_coord_fst hx 0 hs).add (hasDerivWithinAt_coord_fst hx 1 hs)).add
      (hasDerivWithinAt_coord_snd hx 0 hs)).add (hasDerivWithinAt_coord_snd hx 1 hs)).add
      (hasDerivWithinAt_coord_snd hx 2 hs) using 1
    · rfl
    · rw [CompartmentalSystem.closedLoopField_fst, CompartmentalSystem.closedLoopField_snd]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sihrdSystem_f_zero, sihrdSystem_f_one,
        sihrdSystem_g_zero, sihrdSystem_g_one, sihrdSystem_q_zero, sihrdSystem_q_one,
        sihrdSystem_q_two, sihrdSystem_r_zero, sihrdSystem_r_one, sihrdSystem_r_two]
      ring
  have hcont : Continuous sihrdTotalPop :=
    (((((continuous_apply (0 : Fin 2)).comp continuous_fst).add
      ((continuous_apply (1 : Fin 2)).comp continuous_fst)).add
      ((continuous_apply (0 : Fin 3)).comp continuous_snd)).add
      ((continuous_apply (1 : Fin 3)).comp continuous_snd)).add
      ((continuous_apply (2 : Fin 3)).comp continuous_snd)
  have heq := (ODE.eqBarrier_eq_mul_exp_of_hasDerivWithinAt (h := sihrdTotalPop) (α := 0)
    (hcont.comp_continuousOn hx.continuousOn) hd ht).1
  simpa only [hx.apply_zero, neg_zero, zero_mul, Real.exp_zero, mul_one] using heq

/-- Fitted US COVID-19 SIR parameters from Section II: $\beta_0 = 0.33\ \mathrm{day}^{-1}$,
$\gamma = 0.2\ \mathrm{day}^{-1}$, $N = 33 \times 10^6$. -/
noncomputable def usCovidSIRParams : SIRParams where
  β₀ := 33 / 100
  γ := 1 / 5
  N := 33 * 10 ^ 6
  hβ₀ := by norm_num
  hγ := by norm_num
  hN := by norm_num

/-- Fitted US COVID-19 SIHRD parameters from Section III-C: $\beta_0 = 0.53\ \mathrm{day}^{-1}$,
$\gamma = 0.14\ \mathrm{day}^{-1}$, $\lambda = 0.03\ \mathrm{day}^{-1}$,
$\nu = 0.14\ \mathrm{day}^{-1}$, $\mu = 0.01\ \mathrm{day}^{-1}$, $N = 15 \times 10^6$. -/
noncomputable def usCovidSIHRDParams : SIHRDParams where
  β₀ := 53 / 100
  γ := 14 / 100
  lam := 3 / 100
  ν := 14 / 100
  μ := 1 / 100
  N := 15 * 10 ^ 6
  hβ₀ := by norm_num
  hγ := by norm_num
  hlam := by norm_num
  hν := by norm_num
  hμ := by norm_num
  hN := by norm_num

end Papers.arxiv_2009_10262
