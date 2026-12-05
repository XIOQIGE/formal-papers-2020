module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Core Definitions and Theta-Kernel Identities (`arXiv:2002.01536`, Sections 1–2)

Formalizes the foundational definitions and analytical identities of Mohamed Salman,
*"The utilization of total mass to determine the switching points in the symmetric boundary
control of a diffusion problem"*, `arXiv:2002.01536`:

- Eigenvalues $\lambda_k = k\pi$ and odd eigenvalues $\lambda_{2k+1} = (2k+1)\pi$.
- Jacobi theta function $\theta(x, t)$ (`eq:2.3`) and its relation to Mathlib's `jacobiTheta₂`.
- Spatial derivative kernel $\partial_x\theta(x - 1, s) - \partial_x\theta(x, s)$ (`eq:2.2`),
  the repaired solution representation $u(x, t)$ (`eq:2.2`), and the total mass series
  $\mu(t)$ (`eq:2.4` and `eq:2.5`).
- The steady-state series identity $8 \sum_{k=0}^\infty \lambda_{2k+1}^{-2} = 1$.
- The switching boundary control $\phi(t)$ (`eq:1.2`).
-/

public section

namespace Papers.arxiv_2002_01536

open scoped BigOperators
open MeasureTheory Set Filter

/-- Eigenvalues $\lambda_k = k\pi$ for $k \in \mathbb{N}$. -/
noncomputable def eigenval (k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi

/-- Odd eigenvalues $\lambda_{2k+1} = (2k+1)\pi$ for $k \in \mathbb{N}$. -/
noncomputable def oddEigenval (k : ℕ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) * Real.pi

lemma eigenval_def (k : ℕ) : eigenval k = (k : ℝ) * Real.pi := by
  unfold eigenval; rfl

lemma oddEigenval_def (k : ℕ) : oddEigenval k = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
  unfold oddEigenval; rfl

lemma oddEigenval_eq_eigenval (k : ℕ) : oddEigenval k = eigenval (2 * k + 1) := by
  unfold oddEigenval eigenval; rfl

@[simp]
lemma oddEigenval_zero : oddEigenval 0 = Real.pi := by
  simp [oddEigenval]

lemma oddEigenval_pos (k : ℕ) : 0 < oddEigenval k := by
  unfold oddEigenval
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) Real.pi_pos

lemma oddEigenval_ne_zero (k : ℕ) : oddEigenval k ≠ 0 :=
  (oddEigenval_pos k).ne'

lemma oddEigenval_sq_pos (k : ℕ) : 0 < (oddEigenval k) ^ 2 :=
  sq_pos_of_pos (oddEigenval_pos k)

lemma oddEigenval_strictMono : StrictMono oddEigenval := by
  intro a b hab
  unfold oddEigenval
  gcongr

lemma oddEigenval_sq_strictMono : StrictMono (fun k => (oddEigenval k) ^ 2) := by
  intro a b hab
  exact sq_lt_sq.mpr (by
    rw [abs_of_pos (oddEigenval_pos a), abs_of_pos (oddEigenval_pos b)]
    exact oddEigenval_strictMono hab)

lemma oddEigenval_sq_ge_pi_sq (k : ℕ) : Real.pi ^ 2 ≤ (oddEigenval k) ^ 2 := by
  simpa using (oddEigenval_sq_strictMono.monotone (Nat.zero_le k))

/-- Jacobi theta function $\theta(x, t) = \frac{1}{2} + \sum_{n=1}^\infty e^{-n^2 \pi^2 t}
\cos(n \pi x)$ (`eq:2.3`). -/
noncomputable def theta (x t : ℝ) : ℝ :=
  1 / 2 + ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) *
    Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)

lemma theta_def (x t : ℝ) :
    theta x t = 1 / 2 + ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
  unfold theta; rfl

lemma theta_neg_one (t : ℝ) : theta (-1) t = theta 1 t := by
  unfold theta
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  have h : ((n + 1 : ℕ) : ℝ) * Real.pi * (-1) = -(((n + 1 : ℕ) : ℝ) * Real.pi * 1) := by ring
  rw [h, Real.cos_neg]

/-- Spatial derivative difference kernel
$\partial_x \theta(x - 1, s) - \partial_x \theta(x, s)
= 2 \sum_{k=0}^\infty \lambda_{2k+1} e^{-\lambda_{2k+1}^2 s} \sin(\lambda_{2k+1} x)$. -/
noncomputable def thetaDerivKernel (x s : ℝ) : ℝ :=
  2 * ∑' k : ℕ, oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * Real.sin (oddEigenval k * x)

lemma thetaDerivKernel_def (x s : ℝ) :
    thetaDerivKernel x s = 2 * ∑' k : ℕ,
      oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * Real.sin (oddEigenval k * x) := by
  unfold thetaDerivKernel; rfl

/-- Total mass kernel $8 \sum_{k=0}^\infty e^{-\lambda_{2k+1}^2 s}$ (`eq:2.5`). -/
noncomputable def massKernel (s : ℝ) : ℝ :=
  8 * ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * s)

lemma massKernel_def (s : ℝ) :
    massKernel s = 8 * ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * s) := by
  unfold massKernel; rfl

/-- Total mass $\mu(t) = 8 \int_0^t \phi(\tau) \sum_{k=0}^\infty e^{-\lambda_{2k+1}^2 (t - \tau)}
\,d\tau$ (`eq:2.5`). -/
noncomputable def totalMass (ϕ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, massKernel (t - τ) * ϕ τ

lemma totalMass_def (ϕ : ℝ → ℝ) (t : ℝ) :
    totalMass ϕ t = ∫ τ in (0 : ℝ)..t, massKernel (t - τ) * ϕ τ := by
  unfold totalMass; rfl

@[simp]
lemma totalMass_zero (ϕ : ℝ → ℝ) : totalMass ϕ 0 = 0 := by
  simp [totalMass]

/-- Repaired Cannon theta-integral representation (`eq:2.2` with boundary factor $2$) for
$u_t = u_{xx}$ on $(0, 1)$ with $u(x, 0) = 0$ and $u(0, t) = u(1, t) = \phi(t)$. -/
noncomputable def heatSolution (ϕ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  2 * ∫ τ in (0 : ℝ)..t, thetaDerivKernel x (t - τ) * ϕ τ

lemma heatSolution_def (ϕ : ℝ → ℝ) (x t : ℝ) :
    heatSolution ϕ x t = 2 * ∫ τ in (0 : ℝ)..t, thetaDerivKernel x (t - τ) * ϕ τ := by
  unfold heatSolution; rfl

@[simp]
lemma heatSolution_zero (ϕ : ℝ → ℝ) (x : ℝ) : heatSolution ϕ x 0 = 0 := by
  simp [heatSolution]

/-- Uncorrected integral in Equation (2.2) of `arXiv:2002.01536v1` (missing the factor $2$); see
`README.md` (`## Formalization Notes`). -/
noncomputable def rawEq22Solution (ϕ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, thetaDerivKernel x (t - τ) * ϕ τ

lemma rawEq22Solution_def (ϕ : ℝ → ℝ) (x t : ℝ) :
    rawEq22Solution ϕ x t = ∫ τ in (0 : ℝ)..t, thetaDerivKernel x (t - τ) * ϕ τ := by
  unfold rawEq22Solution; rfl

lemma heatSolution_eq_two_mul_rawEq22Solution (ϕ : ℝ → ℝ) (x t : ℝ) :
    heatSolution ϕ x t = 2 * rawEq22Solution ϕ x t := by
  unfold heatSolution rawEq22Solution; rfl

/-- Symmetric boundary control $\phi(t)$ (`eq:1.2`) taking value $u_0$ on $[t_{2n}, t_{2n+1})$
and $0$ on $[t_{2n+1}, t_{2n+2})$. -/
noncomputable def switchingControl (u₀ : ℝ) (t : ℕ → ℝ) (τ : ℝ) : ℝ :=
  by
    classical
    exact if ∃ n : ℕ, t (2 * n) ≤ τ ∧ τ < t (2 * n + 1) then u₀ else 0

/-- Normalized ($u_0 = 1$) switching boundary control. -/
noncomputable def unitSwitchingControl (t : ℕ → ℝ) : ℝ → ℝ :=
  switchingControl 1 t

lemma switchingControl_eq_u₀_mul_unit (u₀ : ℝ) (t : ℕ → ℝ) (τ : ℝ) :
    switchingControl u₀ t τ = u₀ * unitSwitchingControl t τ := by
  classical
  simp only [unitSwitchingControl, switchingControl]
  split_ifs <;> ring

lemma switchingControl_of_even_stage {u₀ : ℝ} {t : ℕ → ℝ}
    {n : ℕ} {τ : ℝ} (h1 : t (2 * n) ≤ τ) (h2 : τ < t (2 * n + 1)) :
    switchingControl u₀ t τ = u₀ := by
  classical
  simp only [switchingControl, ite_eq_left_iff]
  intro h
  exact False.elim (h ⟨n, h1, h2⟩)

lemma switchingControl_of_odd_stage {u₀ : ℝ} {t : ℕ → ℝ} (ht : StrictMono t)
    {n : ℕ} {τ : ℝ} (h1 : t (2 * n + 1) ≤ τ) (h2 : τ < t (2 * n + 2)) :
    switchingControl u₀ t τ = 0 := by
  classical
  have hmono : Monotone t := ht.monotone
  simp only [switchingControl, ite_eq_right_iff]
  rintro ⟨m, hm1, hm2⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have hle : 2 * m + 1 ≤ 2 * n + 1 := by omega
    linarith [hmono hle]
  · linarith
  · have hle : 2 * n + 2 ≤ 2 * m := by omega
    linarith [hmono hle]

lemma switchingControl_of_lt_zero {u₀ : ℝ} {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : Monotone t)
    {τ : ℝ} (hτ : τ < 0) :
    switchingControl u₀ t τ = 0 := by
  classical
  simp only [switchingControl, ite_eq_right_iff]
  rintro ⟨n, hn1, _⟩
  have h0 : 0 ≤ t (2 * n) := ht0 ▸ ht (Nat.zero_le _)
  linarith

private lemma summable_exp_neg_nat_mul {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
  have h : (fun n : ℕ => Real.exp (-c * (n : ℝ))) = fun n : ℕ => (Real.exp (-c)) ^ n := by
    ext n
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [h]
  refine summable_geometric_of_lt_one (Real.exp_nonneg _) ?_
  rw [Real.exp_lt_one_iff]
  linarith

private lemma nat_le_oddEigenval_sq_div_pi_sq (k : ℕ) :
    (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
  exact_mod_cast (show k ≤ (2 * k + 1) ^ 2 by nlinarith)

private lemma nat_le_succ_sq (n : ℕ) :
    (n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) := by
  exact_mod_cast (show n ≤ (n + 1) ^ 2 by nlinarith)

lemma summable_oddExp {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ => Real.exp (-(oddEigenval k) ^ 2 * s)) := by
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun k => ?_)
    (summable_exp_neg_nat_mul (mul_pos (sq_pos_of_pos Real.pi_pos) hs))
  rw [Real.exp_le_exp]
  have h1 : (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 := nat_le_oddEigenval_sq_div_pi_sq k
  have h2 : Real.pi ^ 2 * s * (k : ℝ) ≤ Real.pi ^ 2 * s * (((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) hs.le)
  unfold oddEigenval
  nlinarith

lemma summable_theta_term (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
  refine Summable.of_norm_bounded
    (summable_exp_neg_nat_mul (mul_pos (sq_pos_of_pos Real.pi_pos) ht)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) *
        |Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)|
      ≤ Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
    _ = Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) := mul_one _
    _ ≤ Real.exp (-(Real.pi ^ 2 * t) * (n : ℝ)) := by
        rw [Real.exp_le_exp]
        have h1 : (n : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) := nat_le_succ_sq n
        have h2 : Real.pi ^ 2 * t * (n : ℝ) ≤ Real.pi ^ 2 * t * (((n + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg _) ht.le)
        linarith

private lemma nonneg_le_exp_half_sq {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x ≤ (1 + 2 / s) * Real.exp (x ^ 2 * (s / 2)) := by
  have hy : 0 ≤ x ^ 2 * (s / 2) := by positivity
  have hexp1 : 1 ≤ Real.exp (x ^ 2 * (s / 2)) := Real.one_le_exp hy
  have hexp2 : x ^ 2 * (s / 2) + 1 ≤ Real.exp (x ^ 2 * (s / 2)) := Real.add_one_le_exp _
  have hxsq : x ≤ 1 + x ^ 2 := by nlinarith
  have hmul : (s / 2) * x ≤ (s / 2 + 1) * Real.exp (x ^ 2 * (s / 2)) := by
    have h1 : (s / 2) * x ≤ (s / 2) * (1 + x ^ 2) :=
      mul_le_mul_of_nonneg_left hxsq (by positivity)
    have h2 : (s / 2) * (1 + x ^ 2) = (s / 2) * 1 + (x ^ 2 * (s / 2)) := by ring
    have h3 : (s / 2) * 1 ≤ (s / 2) * Real.exp (x ^ 2 * (s / 2)) :=
      mul_le_mul_of_nonneg_left hexp1 (by positivity)
    linarith
  calc
    x = (2 / s) * ((s / 2) * x) := by field_simp
    _ ≤ (2 / s) * ((s / 2 + 1) * Real.exp (x ^ 2 * (s / 2))) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 + 2 / s) * Real.exp (x ^ 2 * (s / 2)) := by field_simp

lemma summable_oddEigenval_mul_oddExp {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ => oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s)) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (oddEigenval_pos k).le (Real.exp_nonneg _)) (fun k => ?_)
    ((summable_oddExp (half_pos hs)).mul_left (1 + 2 / s))
  calc
    oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s)
      ≤ ((1 + 2 / s) * Real.exp ((oddEigenval k) ^ 2 * (s / 2))) *
          Real.exp (-(oddEigenval k) ^ 2 * s) :=
        mul_le_mul_of_nonneg_right
          (nonneg_le_exp_half_sq hs (oddEigenval_pos k).le) (Real.exp_nonneg _)
    _ = (1 + 2 / s) * Real.exp (-(oddEigenval k) ^ 2 * (s / 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

lemma summable_thetaDerivKernel (x : ℝ) {s : ℝ} (hs : 0 < s) :
    Summable (fun k : ℕ =>
      oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * Real.sin (oddEigenval k * x)) := by
  refine Summable.of_norm_bounded (summable_oddEigenval_mul_oddExp hs) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (oddEigenval_pos k),
    abs_of_pos (Real.exp_pos _)]
  calc
    oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * |Real.sin (oddEigenval k * x)|
      ≤ oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (mul_nonneg (oddEigenval_pos k).le (Real.exp_nonneg _))
    _ = oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) := mul_one _

/-- Equation (`eq:2.4`) equals equation (`eq:2.5`):
$4(\theta(0, s) - \theta(1, s)) = 8 \sum_{k=0}^\infty e^{-\lambda_{2k+1}^2 s}$. -/
theorem four_mul_theta_zero_sub_one {s : ℝ} (hs : 0 < s) :
    4 * (theta 0 s - theta 1 s) = massKernel s := by
  unfold theta massKernel
  have hs0 := summable_theta_term 0 hs
  have hs1 := summable_theta_term 1 hs
  let f : ℕ → ℝ := fun n => Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * s) *
    (1 - Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi))
  have hf_eq : (fun n : ℕ =>
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * s) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * 0) -
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * s) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * 1)) = f := by
    ext n
    dsimp [f]
    simp only [mul_zero, Real.cos_zero, mul_one]
    ring
  have hf_sum : Summable f := by
    rw [← hf_eq]
    exact hs0.sub hs1
  have heven : (fun k : ℕ => f (2 * k)) =
      fun k : ℕ => 2 * Real.exp (-(oddEigenval k) ^ 2 * s) := by
    ext k
    dsimp [f]
    have hcos : Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
      have harg : ((2 * k + 1 : ℕ) : ℝ) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    rw [hcos]
    unfold oddEigenval
    ring_nf
  have hodd : (fun k : ℕ => f (2 * k + 1)) = fun _ => 0 := by
    ext k
    dsimp [f]
    have hcos : Real.cos (((2 * k + 1 + 1 : ℕ) : ℝ) * Real.pi) = 1 := by
      have harg : ((2 * k + 1 + 1 : ℕ) : ℝ) * Real.pi = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg]
      simpa using Real.cos_nat_mul_two_pi (k + 1)
    rw [hcos]
    ring
  have hsplit : ∑' k : ℕ, f (2 * k) + ∑' k : ℕ, f (2 * k + 1) = ∑' n : ℕ, f n :=
    tsum_even_add_odd
      (hf_sum.comp_injective (fun a b h => by omega))
      (hf_sum.comp_injective (fun a b h => by omega))
  have hcancel :
      (1 / 2 + ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * s) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * 0)) -
        (1 / 2 + ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * s) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * 1)) =
      (∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * s) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * 0)) -
        (∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * s) *
          Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * 1)) := by ring
  rw [hcancel, ← hs0.tsum_sub hs1, hf_eq, ← hsplit, heven, hodd, tsum_zero, add_zero, tsum_mul_left]
  ring

lemma summable_inv_oddEigenval_sq :
    Summable (fun k : ℕ => 1 / (oddEigenval k) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable)
  unfold oddEigenval
  have hpi : 1 ≤ Real.pi ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hk : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ (((2 * k + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 := by
    have hk0 : ((k + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k + 1 ≤ 2 * k + 1 by omega)
    nlinarith
  have hpos : 0 < (((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
  rw [mul_pow]
  exact one_div_le_one_div_of_le hpos hk

theorem eight_mul_tsum_inv_oddEigenval_sq :
    8 * ∑' k : ℕ, 1 / (oddEigenval k) ^ 2 = 1 := by
  have hz_sum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have heven_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2) :=
    hz_sum.comp_injective (fun _ _ h => Nat.mul_left_cancel two_pos h)
  have hodd_sum : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hz_sum.comp_injective (fun _ _ h => by omega)
  have heven_eq : ∑' k : ℕ, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 =
      (1 / 4 : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    push_cast
    rw [mul_pow, one_div_mul_one_div]
    congr 1
    ring
  have hsplit : ∑' k : ℕ, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 +
      ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
    tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) heven_sum hodd_sum
  have hodd_eq : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 =
      (3 / 4 : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    calc
      ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2
        = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 - ∑' k : ℕ, (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 :=
          eq_sub_of_add_eq' hsplit
      _ = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 - (1 / 4 : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [heven_eq]
      _ = (3 / 4 : ℝ) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by ring
  have hscaled : ∑' k : ℕ, 1 / (oddEigenval k) ^ 2 =
      (1 / Real.pi ^ 2) * ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold oddEigenval
    push_cast
    rw [mul_pow, one_div_mul_one_div]
    congr 1
    ring
  have hprod : 8 * ∑' k : ℕ, 1 / (oddEigenval k) ^ 2 =
      (6 / Real.pi ^ 2) * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
    rw [hscaled, hodd_eq]
    ring
  rw [hprod, hasSum_zeta_two.tsum_eq, div_mul_div_comm, mul_comm (6 : ℝ),
    div_self (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by norm_num : (6 : ℝ) ≠ 0))]

theorem hasSum_inv_oddEigenval_sq :
    HasSum (fun k : ℕ => 1 / (oddEigenval k) ^ 2) (1 / 8) := by
  have h := summable_inv_oddEigenval_sq.hasSum
  rwa [show ∑' k : ℕ, 1 / (oddEigenval k) ^ 2 = 1 / 8 by
    linarith [eight_mul_tsum_inv_oddEigenval_sq]] at h

private lemma jacobiTheta₂_term_pos_re (x t : ℝ) (n : ℕ) :
    (jacobiTheta₂_term (n + 1 : ℕ) (x / 2) (Complex.I * Real.pi * t)).re =
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
  unfold jacobiTheta₂_term
  have harg : (2 : ℂ) * Real.pi * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) * ((x : ℂ) / 2) +
      Real.pi * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) ^ 2 * (Complex.I * Real.pi * t) =
      (((((n + 1 : ℕ) : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I) +
        ((-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t : ℝ) : ℂ) := by
    simp only [Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    linear_combination (Real.pi ^ 2 * ((n + 1 : ℕ) : ℂ) ^ 2 * t) * Complex.I_sq
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  ring

private lemma jacobiTheta₂_term_neg_re (x t : ℝ) (n : ℕ) :
    (jacobiTheta₂_term (-(n + 1 : ℕ)) (x / 2) (Complex.I * Real.pi * t)).re =
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x) := by
  unfold jacobiTheta₂_term
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((-(n + 1 : ℕ) : ℤ) : ℂ) * ((x : ℂ) / 2) +
      Real.pi * Complex.I * ((-(n + 1 : ℕ) : ℤ) : ℂ) ^ 2 * (Complex.I * Real.pi * t) =
      (((-(((n + 1 : ℕ) : ℝ) * Real.pi * x) : ℝ) : ℂ) * Complex.I) +
        ((-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t : ℝ) : ℂ) := by
    simp only [Int.cast_neg, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    linear_combination (Real.pi ^ 2 * ((n + 1 : ℕ) : ℂ) ^ 2 * t) * Complex.I_sq
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Real.cos_neg]
  ring

/-- Connection between $\theta(x, t)$ (`eq:2.3`) and Mathlib's two-variable Jacobi theta function
`jacobiTheta₂`. -/
theorem two_mul_theta_eq_jacobiTheta₂ (x : ℝ) {t : ℝ} (ht : 0 < t) :
    2 * theta x t = (jacobiTheta₂ (x / 2) (Complex.I * Real.pi * t)).re := by
  unfold jacobiTheta₂ theta
  have him : 0 < (Complex.I * (Real.pi : ℂ) * (t : ℂ)).im := by
    have h1 : (Complex.I * (Real.pi : ℂ) * (t : ℂ)).im = Real.pi * t := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h1]
    exact mul_pos Real.pi_pos ht
  have hsum_int : Summable (fun n : ℤ => jacobiTheta₂_term n (x / 2) (Complex.I * Real.pi * t)) :=
    (summable_jacobiTheta₂_term_iff (x / 2) (Complex.I * Real.pi * t)).mpr him
  have hinj0 : Function.Injective (fun n : ℕ => (n : ℤ)) := fun _ _ h => Int.ofNat.inj h
  have hinj1 : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) := fun a b h =>
    Nat.succ.inj (Int.ofNat.inj h)
  have hinj2 : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h =>
    Int.ofNat.inj (add_right_cancel (neg_inj.mp h))
  have hs0 : Summable (fun n : ℕ =>
      jacobiTheta₂_term (n : ℤ) (x / 2) (Complex.I * Real.pi * t)) :=
    hsum_int.comp_injective hinj0
  have hs1 : Summable (fun n : ℕ =>
      jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) (x / 2) (Complex.I * Real.pi * t)) :=
    hsum_int.comp_injective hinj1
  have hs2 : Summable (fun n : ℕ =>
      jacobiTheta₂_term (-((n : ℤ) + 1)) (x / 2) (Complex.I * Real.pi * t)) :=
    hsum_int.comp_injective hinj2
  have hs2_nat : Summable (fun n : ℕ =>
      jacobiTheta₂_term (-((n + 1 : ℕ) : ℤ)) (x / 2) (Complex.I * Real.pi * t)) :=
    hsum_int.comp_injective (fun a b h => Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h)))
  have hsplit : ∑' n : ℤ, jacobiTheta₂_term n (x / 2) (Complex.I * Real.pi * t) =
      ∑' n : ℕ, jacobiTheta₂_term (n : ℤ) (x / 2) (Complex.I * Real.pi * t) +
        ∑' n : ℕ, jacobiTheta₂_term (-((n : ℤ) + 1)) (x / 2) (Complex.I * Real.pi * t) := by
    rw [tsum_of_nat_of_neg_add_one hs0 hs2_nat]
  rw [hsplit, hs0.tsum_eq_zero_add, Complex.add_re, Complex.add_re]
  have h0 : (jacobiTheta₂_term 0 (x / 2) (Complex.I * Real.pi * t)).re = 1 := by
    simp [jacobiTheta₂_term]
  have hre1 : Summable (fun n : ℕ =>
      (jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) (x / 2) (Complex.I * Real.pi * t)).re) :=
    Complex.reCLM.summable hs1
  have hre2 : Summable (fun n : ℕ =>
      (jacobiTheta₂_term (-((n : ℤ) + 1)) (x / 2) (Complex.I * Real.pi * t)).re) :=
    Complex.reCLM.summable hs2
  rw [Nat.cast_zero, h0, Complex.re_tsum hs1, Complex.re_tsum hs2, add_assoc,
    ← hre1.tsum_add hre2]
  have hterm : (fun n : ℕ =>
      (jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) (x / 2) (Complex.I * Real.pi * t)).re +
        (jacobiTheta₂_term (-((n : ℤ) + 1)) (x / 2) (Complex.I * Real.pi * t)).re) =
      fun n : ℕ => 2 * (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 * t) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
    ext n
    have hneg_eq : (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hneg_eq, jacobiTheta₂_term_pos_re, jacobiTheta₂_term_neg_re]
    ring
  rw [hterm, tsum_mul_left]
  ring

private lemma integral_oddEigenval_sin {s : ℝ} (k : ℕ) :
    ∫ x in (0 : ℝ)..1,
      oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * Real.sin (oddEigenval k * x) =
    2 * Real.exp (-(oddEigenval k) ^ 2 * s) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => -Real.exp (-(oddEigenval k) ^ 2 * s) * Real.cos (oddEigenval k * y))
        (oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * Real.sin (oddEigenval k * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y => oddEigenval k * y) (oddEigenval k * 1) x :=
      (hasDerivAt_id x).const_mul (oddEigenval k)
    have h2 : HasDerivAt (fun y => Real.cos (oddEigenval k * y))
        (-Real.sin (oddEigenval k * x) * (oddEigenval k * 1)) x :=
      (Real.hasDerivAt_cos (oddEigenval k * x)).comp x h1
    convert h2.const_mul (-Real.exp (-(oddEigenval k) ^ 2 * s)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hcos1 : Real.cos (oddEigenval k * 1) = -1 := by
    unfold oddEigenval
    have harg : ((2 * k + 1 : ℕ) : ℝ) * Real.pi * 1 = Real.pi + (k : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  simp only [mul_zero, Real.cos_zero, hcos1]
  ring

/-- Spatial integral of the theta derivative kernel over $[0, 1]$ (`eq:2.2` $\to$ `eq:2.5`). -/
theorem integral_thetaDerivKernel {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, thetaDerivKernel x s =
      4 * ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * s) := by
  unfold thetaDerivKernel
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
  let F : ℕ → ℝ → ℝ := fun k x =>
    oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * Real.sin (oddEigenval k * x)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioc (0 : ℝ) 1)) := fun k =>
    (Continuous.intervalIntegrable (by fun_prop) 0 1).1
  have hsum_norm : Summable (fun k : ℕ => ∫ x in Ioc (0 : ℝ) 1, ‖F k x‖) := by
    refine Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (summable_oddEigenval_mul_oddExp hs)
    have hle : ∫ x in Ioc (0 : ℝ) 1, ‖F k x‖ ≤
        ∫ _x in Ioc (0 : ℝ) 1, oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrableOn_const (by simp)) (ae_of_all _ fun x => ?_)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (oddEigenval_pos k),
        abs_of_pos (Real.exp_pos _)]
      calc
        oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * |Real.sin (oddEigenval k * x)|
          ≤ oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
              (mul_nonneg (oddEigenval_pos k).le (Real.exp_nonneg _))
        _ = oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * s) := mul_one _
    simpa [Real.volume_Ioc] using hle
  rw [← (hasSum_integral_of_summable_integral_norm hF_int hsum_norm).tsum_eq]
  have hterm : (fun k : ℕ => ∫ x in Ioc (0 : ℝ) 1, F k x) =
      fun k : ℕ => 2 * Real.exp (-(oddEigenval k) ^ 2 * s) := by
    ext k
    dsimp only [F]
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact integral_oddEigenval_sin k
  rw [hterm, tsum_mul_left]
  ring

end Papers.arxiv_2002_01536
