module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "New cosmological
   solutions in hybrid metric-Palatini gravity from dynamical symmetries", arXiv:2011.05615
   (v1), https://arxiv.org/abs/2011.05615, DOI: https://doi.org/10.1142/S0217732321501005.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05615.HybridGravity
public import Papers.arxiv_2011_05615.SolutionsA
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact and Analytic Cosmological Solutions for Potential $V_B$

This module formalizes Section 4.2 of *New cosmological solutions in hybrid metric-Palatini gravity
from dynamical symmetries* (`arXiv:2011.05615v1`), under standard Lean axioms.

## Main contents

1. **Flat-coordinate reduction**: `lagrangianB`, pullback via `cartesianToHybrid`, `eulerLagrangeB`,
   `constraintB`, and equivalence with `separatedOdeB`.
2. **Exact Jacobi elliptic and degenerate branches**: `jacobiCn_quartic_ode`,
   `jacobiInvCn_quartic_ode`, `jacobiSnOneAddCn_quartic_ode`, `jacobi_coupledB_neg_pos_sol`, and
   repaired `h_1 = 0` (`h1_zero_exact_sol`, `h1_zero_conformal_metric`) and `V_0 = 0`
   (`v0_zero_exact_sol`) exact solutions.
3. **ARS singularity analysis**: `hasLeadingOrderBalance_separatedOdeB` (`p = -1`, `V_0 = 6/a_0^2`),
   `isARSResonance_separatedOdeB` (`s = -1`), `aB_laurent2`, `isARSConsistentUpTo_aB_laurent2`,
   and convergent analytic `1 / a` via `exists_analytic_inv_sol_separatedOdeB`.
-/

public section

namespace Papers.arxiv_2011_05615

open Filter Topology ContinuousLinearMap Set TauCeti.Real

private theorem deriv_mul_sq_add (a b x : ℝ) : deriv (fun u ↦ a * u ^ 2 + b) x = 2 * a * x :=
  ((((hasDerivAt_id x).fun_pow 2).const_mul a).add_const b).congr_deriv
    (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring) |>.deriv

private theorem deriv_mul_pow4_add (a b x : ℝ) :
    deriv (fun u ↦ a * u ^ 4 + b) x = 4 * a * x ^ 3 :=
  ((((hasDerivAt_id x).fun_pow 4).const_mul a).add_const b).congr_deriv
    (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring) |>.deriv

private theorem tendsto_add_rpow_eq_zero_iff {c d e : ℝ} (he : 0 < e) :
    Tendsto (fun τ : ℝ ↦ c + d * τ ^ e) (𝓝[>] 0) (𝓝 0) ↔ c = 0 := by
  have hlim : Tendsto (fun τ : ℝ ↦ c + d * τ ^ e) (𝓝[>] 0) (𝓝 c) := by
    have hp := (Real.continuousAt_rpow_const (0 : ℝ) e (Or.inr he.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow he.ne'] at hp
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hp)
  exact ⟨fun h ↦ tendsto_nhds_unique hlim h, fun h ↦ h ▸ hlim⟩

private theorem rpow_prod_eq_one {τ a b c : ℝ} (hτ : 0 < τ) (n : ℕ)
    (h : a + (n : ℝ) * b + c = 0) : τ ^ a * ((τ ^ b) ^ n * τ ^ c) = 1 := by
  rw [← Real.rpow_natCast (τ ^ b) n, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ,
    ← Real.rpow_add hτ, show a + (b * (n : ℝ) + c) = 0 by linarith, Real.rpow_zero]

private theorem eventually_abs_le_of_continuous {Q : ℝ → ℝ} (hQ : Continuous Q) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), |Q τ| ≤ |Q 0| + 1 := by
  have hb := ((hQ.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))) (Metric.ball_mem_nhds (Q 0) zero_lt_one)
  filter_upwards [hb] with τ hτ
  change |Q τ - Q 0| < 1 at hτ
  linarith [(abs_sub_abs_le_abs_sub (Q τ) (Q 0)).trans hτ.le]

/-! ### 4. Potential $V_B(\phi) = V_0 + V_1 \phi^2$ (Section 4.2) -/

/-- Point-like flat-coordinate Lagrangian `Eq. (41)` for `V_B`:
`L(a, a', ψ, ψ') = 6 (a'^2 + ψ'^2) + V_0 a^4 + V_1 ψ^4`. -/
noncomputable def lagrangianB (V₀ V₁ a a' ψ ψ' : ℝ) : ℝ :=
  6 * (a' ^ 2 + ψ' ^ 2) + V₀ * a ^ 4 + V₁ * ψ ^ 4

/-- Definitional formula for `lagrangianB`. -/
theorem lagrangianB_def (V₀ V₁ a a' ψ ψ' : ℝ) :
    lagrangianB V₀ V₁ a a' ψ ψ' = 6 * (a' ^ 2 + ψ' ^ 2) + V₀ * a ^ 4 + V₁ * ψ ^ 4 := by rfl

@[simp] theorem lagrangianB_apply (V₀ V₁ a a' ψ ψ' : ℝ) :
    lagrangianB V₀ V₁ a a' ψ ψ' = 6 * (a' ^ 2 + ψ' ^ 2) + V₀ * a ^ 4 + V₁ * ψ ^ 4 := by rfl

private theorem hasFDerivAt_cartesianToHybrid {a ψ : ℝ} (ha : a ≠ 0) :
    HasFDerivAt cartesianToHybrid
      ((proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight (Pi.single 0 1) +
        (((2 * (ψ / a) / a) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
          (2 * ψ ^ 2 / a ^ 3) • proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (Pi.single 1 1)))
      ![a, ψ] := by
  have hp0 := (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := ![a, ψ])
  have hp1 := (proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := ![a, ψ])
  have hsq := (hasDerivAt_pow 2 (ψ * a⁻¹)).comp_hasFDerivAt ![a, ψ]
    (hp1.fun_mul ((hasDerivAt_inv ha).comp_hasFDerivAt ![a, ψ] hp0))
  refine ((hp0.smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).fun_add
    (hsq.smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ ?_) |>.congr_fderiv ?_
  · ext i; fin_cases i <;> simp [cartesianToHybrid_zero, cartesianToHybrid_one, div_eq_mul_inv]
  · ext v i; fin_cases i
    · simp
    · simp; field_simp [ha]; ring

/-- Pullback of `hybridGaugeLagrangian` for `V_B(φ) = V_0 + V_1 φ^2` under `cartesianToHybrid`
equals `lagrangianB` on `hybridDomain` (`0 < a`, `0 < ψ`). -/
theorem hybridGaugeLagrangian_pullback_cartesianToHybrid (V₀ V₁ : ℝ) {a a' ψ ψ' : ℝ}
    (ha : 0 < a) (hψ : 0 < ψ) :
    hybridGaugeLagrangian (fun φ ↦ V₀ + V₁ * φ ^ 2)
        (cartesianToHybrid ![a, ψ], fderiv ℝ cartesianToHybrid ![a, ψ] ![a', ψ']) =
      lagrangianB V₀ V₁ a a' ψ ψ' := by
  rw [(hasFDerivAt_cartesianToHybrid ha.ne').fderiv]
  simp only [hybridGaugeLagrangian_apply, TauCeti.kineticLagrangian_apply,
    hybridMinisuperspaceMetric_apply, hybridEffPotential_apply, cartesianToHybrid_zero,
    cartesianToHybrid_one, Pi.add_apply, Pi.smul_apply, add_apply, smulRight_apply, sub_apply,
    smul_apply, proj_apply, smul_eq_mul, Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_true,
    ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, lagrangianB_apply]
  field_simp [ha.ne', hψ.ne']; ring

/-- Euler–Lagrange equations for `V_B`: `a'' - (V_0 / 3) a^3 = 0` and
`ψ'' - (V_1 / 3) ψ^3 = 0`. -/
def eulerLagrangeB (V₀ V₁ a a'' ψ ψ'' : ℝ) : Prop :=
  a'' - V₀ / 3 * a ^ 3 = 0 ∧ ψ'' - V₁ / 3 * ψ ^ 3 = 0

@[simp] theorem eulerLagrangeB_iff (V₀ V₁ a a'' ψ ψ'' : ℝ) :
    eulerLagrangeB V₀ V₁ a a'' ψ ψ'' ↔
      a'' - V₀ / 3 * a ^ 3 = 0 ∧ ψ'' - V₁ / 3 * ψ ^ 3 = 0 := by rfl

/-- Hamiltonian constraint (Sec. 4.2, following `Eq. (42)`) for `V_B`:
`6 (a'^2 + ψ'^2) - V_0 a^4 - V_1 ψ^4 = 0`. -/
def constraintB (V₀ V₁ a a' ψ ψ' : ℝ) : Prop :=
  6 * (a' ^ 2 + ψ' ^ 2) - V₀ * a ^ 4 - V₁ * ψ ^ 4 = 0

@[simp] theorem constraintB_iff (V₀ V₁ a a' ψ ψ' : ℝ) :
    constraintB V₀ V₁ a a' ψ ψ' ↔ 6 * (a' ^ 2 + ψ' ^ 2) - V₀ * a ^ 4 - V₁ * ψ ^ 4 = 0 := by rfl

/-- Quartic first-order ODE expression `6 a'^2 - V_0 a^4 - h_1`. -/
noncomputable def separatedOdeBExpr (V₀ h₁ a a' : ℝ) : ℝ := 6 * a' ^ 2 - V₀ * a ^ 4 - h₁

/-- Definitional formula for `separatedOdeBExpr`. -/
theorem separatedOdeBExpr_def (V₀ h₁ a a' : ℝ) :
    separatedOdeBExpr V₀ h₁ a a' = 6 * a' ^ 2 - V₀ * a ^ 4 - h₁ := by rfl

@[simp] theorem separatedOdeBExpr_apply (V₀ h₁ a a' : ℝ) :
    separatedOdeBExpr V₀ h₁ a a' = 6 * a' ^ 2 - V₀ * a ^ 4 - h₁ := by rfl

/-- Separated first-order system `Eq. (43)`: `6 a'^2 - V_0 a^4 = h_1` and
`6 ψ'^2 - V_1 ψ^4 = -h_1`. -/
def separatedOdeB (V₀ V₁ h₁ a a' ψ ψ' : ℝ) : Prop :=
  6 * a' ^ 2 - V₀ * a ^ 4 = h₁ ∧ 6 * ψ' ^ 2 - V₁ * ψ ^ 4 = -h₁

@[simp] theorem separatedOdeB_iff (V₀ V₁ h₁ a a' ψ ψ' : ℝ) :
    separatedOdeB V₀ V₁ h₁ a a' ψ ψ' ↔
      6 * a' ^ 2 - V₀ * a ^ 4 = h₁ ∧ 6 * ψ' ^ 2 - V₁ * ψ ^ 4 = -h₁ := by rfl

/-- Equivalence of the Euler–Lagrange equations of `lagrangianB` with `eulerLagrangeB`. -/
theorem lagrangianB_el_iff (V₀ V₁ : ℝ) {a a' a'' ψ ψ' ψ'' : ℝ → ℝ} {t : ℝ}
    (ha' : HasDerivAt a' (a'' t) t) (hψ' : HasDerivAt ψ' (ψ'' t) t) :
    (HasDerivAt (fun s ↦ deriv (fun u ↦ lagrangianB V₀ V₁ (a s) u (ψ s) (ψ' s)) (a' s))
        (deriv (fun u ↦ lagrangianB V₀ V₁ u (a' t) (ψ t) (ψ' t)) (a t)) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ lagrangianB V₀ V₁ (a s) (a' s) (ψ s) u) (ψ' s))
        (deriv (fun u ↦ lagrangianB V₀ V₁ (a t) (a' t) u (ψ' t)) (ψ t)) t) ↔
      eulerLagrangeB V₀ V₁ (a t) (a'' t) (ψ t) (ψ'' t) := by
  simp_rw [lagrangianB_apply]
  have hm_a (s : ℝ) :
      deriv (fun u ↦ 6 * (u ^ 2 + ψ' s ^ 2) + V₀ * a s ^ 4 + V₁ * ψ s ^ 4) (a' s) =
        12 * a' s := by
    rw [show (fun u ↦ 6 * (u ^ 2 + ψ' s ^ 2) + V₀ * a s ^ 4 + V₁ * ψ s ^ 4) =
      fun u ↦ 6 * u ^ 2 + (6 * ψ' s ^ 2 + V₀ * a s ^ 4 + V₁ * ψ s ^ 4) by funext u; ring,
      deriv_mul_sq_add]; ring
  have hd_a :
      deriv (fun u ↦ 6 * (a' t ^ 2 + ψ' t ^ 2) + V₀ * u ^ 4 + V₁ * ψ t ^ 4) (a t) =
        4 * V₀ * a t ^ 3 := by
    rw [show (fun u ↦ 6 * (a' t ^ 2 + ψ' t ^ 2) + V₀ * u ^ 4 + V₁ * ψ t ^ 4) =
      fun u ↦ V₀ * u ^ 4 + (6 * (a' t ^ 2 + ψ' t ^ 2) + V₁ * ψ t ^ 4) by funext u; ring,
      deriv_mul_pow4_add]
  have hm_ψ (s : ℝ) :
      deriv (fun u ↦ 6 * (a' s ^ 2 + u ^ 2) + V₀ * a s ^ 4 + V₁ * ψ s ^ 4) (ψ' s) =
        12 * ψ' s := by
    rw [show (fun u ↦ 6 * (a' s ^ 2 + u ^ 2) + V₀ * a s ^ 4 + V₁ * ψ s ^ 4) =
      fun u ↦ 6 * u ^ 2 + (6 * a' s ^ 2 + V₀ * a s ^ 4 + V₁ * ψ s ^ 4) by funext u; ring,
      deriv_mul_sq_add]; ring
  have hd_ψ :
      deriv (fun u ↦ 6 * (a' t ^ 2 + ψ' t ^ 2) + V₀ * a t ^ 4 + V₁ * u ^ 4) (ψ t) =
        4 * V₁ * ψ t ^ 3 := by
    rw [show (fun u ↦ 6 * (a' t ^ 2 + ψ' t ^ 2) + V₀ * a t ^ 4 + V₁ * u ^ 4) =
      fun u ↦ V₁ * u ^ 4 + (6 * (a' t ^ 2 + ψ' t ^ 2) + V₀ * a t ^ 4) by funext u; ring,
      deriv_mul_pow4_add]
  have hda' := ha'.const_mul 12; have hdψ' := hψ'.const_mul 12
  simp_rw [hm_a, hm_ψ]; rw [hd_a, hd_ψ, eulerLagrangeB_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [hda'.unique h1], by linarith [hdψ'.unique h2]⟩,
    fun ⟨e1, e2⟩ ↦ ⟨(by linarith : 12 * a'' t = 4 * V₀ * a t ^ 3) ▸ hda',
      (by linarith : 12 * ψ'' t = 4 * V₁ * ψ t ^ 3) ▸ hdψ'⟩⟩

/-- Solutions of `eulerLagrangeB` + `constraintB` on `(t₁, t₂)` satisfy `separatedOdeB`. -/
theorem separatedOdeB_of_eulerLagrangeB (V₀ V₁ : ℝ) {a a' a'' ψ ψ' ψ'' : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hsol : ∀ t ∈ Ioo t₁ t₂,
      HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t ∧
      eulerLagrangeB V₀ V₁ (a t) (a'' t) (ψ t) (ψ'' t) ∧
      constraintB V₀ V₁ (a t) (a' t) (ψ t) (ψ' t)) (htne : (Ioo t₁ t₂).Nonempty) :
    ∃ h₁ : ℝ, ∀ t ∈ Ioo t₁ t₂, separatedOdeB V₀ V₁ h₁ (a t) (a' t) (ψ t) (ψ' t) := by
  obtain ⟨t₀, ht₀⟩ := htne
  refine ⟨6 * a' t₀ ^ 2 - V₀ * a t₀ ^ 4, fun t ht ↦ ?_⟩
  have hder : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun u ↦ 6 * a' u ^ 2 - V₀ * a u ^ 4) 0 s :=
    fun s hs ↦ by
      obtain ⟨ha, ha', hel, _⟩ := hsol s (ordConnected_Ioo.uIcc_subset ht₀ ht hs)
      refine (((ha'.fun_pow 2).const_mul 6).fun_sub ((ha.fun_pow 4).const_mul V₀)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; rw [show a'' s = V₀ / 3 * a s ^ 3 by linarith [hel.1]]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hcon := (constraintB_iff V₀ V₁ (a t) (a' t) (ψ t) (ψ' t)).mp (hsol t ht).2.2.2
  rw [separatedOdeB_iff]; exact ⟨by linarith, by linarith⟩

/-- Conversely, local solutions of `separatedOdeB` with `a' ≠ 0, ψ' ≠ 0` satisfy `eulerLagrangeB`
and `constraintB`. -/
theorem eulerLagrangeB_of_separatedOdeB (V₀ V₁ h₁ : ℝ) {a a' a'' ψ ψ' ψ'' : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (hψ : HasDerivAt ψ (ψ' t) t) (hψ' : HasDerivAt ψ' (ψ'' t) t)
    (hsep : ∀ᶠ s in 𝓝 t, separatedOdeB V₀ V₁ h₁ (a s) (a' s) (ψ s) (ψ' s))
    (ha'0 : a' t ≠ 0) (hψ'0 : ψ' t ≠ 0) :
    eulerLagrangeB V₀ V₁ (a t) (a'' t) (ψ t) (ψ'' t) ∧
      constraintB V₀ V₁ (a t) (a' t) (ψ t) (ψ' t) := by
  have hda := (((ha'.fun_pow 2).const_mul 6).fun_sub ((ha.fun_pow 4).const_mul V₀)).congr_deriv
    (by simp only [Nat.cast_ofNat]; ring : _ = 12 * a' t * (a'' t - V₀ / 3 * a t ^ 3))
  have hdψ := (((hψ'.fun_pow 2).const_mul 6).fun_sub ((hψ.fun_pow 4).const_mul V₁)).congr_deriv
    (by simp only [Nat.cast_ofNat]; ring : _ = 12 * ψ' t * (ψ'' t - V₁ / 3 * ψ t ^ 3))
  have ht := (separatedOdeB_iff V₀ V₁ h₁ (a t) (a' t) (ψ t) (ψ' t)).mp hsep.self_of_nhds
  rw [eulerLagrangeB_iff, constraintB_iff]
  exact ⟨⟨(mul_eq_zero.mp (hda.unique ((hasDerivAt_const t h₁).congr_of_eventuallyEq
      (hsep.mono fun _ h ↦ h.1)))).resolve_left (mul_ne_zero (by norm_num) ha'0),
    (mul_eq_zero.mp (hdψ.unique ((hasDerivAt_const t (-h₁)).congr_of_eventuallyEq
      (hsep.mono fun _ h ↦ h.2)))).resolve_left (mul_ne_zero (by norm_num) hψ'0)⟩,
    by linarith [ht.1, ht.2]⟩

private theorem k_half_sq : ((1 : ℝ) / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private theorem k_half_sq_lt_one : ((1 : ℝ) / Real.sqrt 2) ^ 2 < 1 := by rw [k_half_sq]; norm_num

private theorem jacobiDn_half_sq (u : ℝ) :
    jacobiDn (1 / Real.sqrt 2) u ^ 2 = (1 + jacobiCn (1 / Real.sqrt 2) u ^ 2) / 2 := by
  rw [jacobiDn_sq k_half_sq_lt_one.le, k_half_sq]
  linarith [jacobiSn_sq_add_jacobiCn_sq (1 / Real.sqrt 2) u]

private theorem hasDerivAt_jacobi_scaled (Ω t₀ s : ℝ) :
    let k := (1 : ℝ) / Real.sqrt 2
    HasDerivAt (fun x ↦ jacobiSn k (Ω * (x - t₀)))
        (jacobiCn k (Ω * (s - t₀)) * jacobiDn k (Ω * (s - t₀)) * Ω) s ∧
      HasDerivAt (fun x ↦ jacobiCn k (Ω * (x - t₀)))
        (-jacobiSn k (Ω * (s - t₀)) * jacobiDn k (Ω * (s - t₀)) * Ω) s ∧
      HasDerivAt (fun x ↦ jacobiDn k (Ω * (x - t₀)))
        (-k ^ 2 * jacobiSn k (Ω * (s - t₀)) * jacobiCn k (Ω * (s - t₀)) * Ω) s := by
  intro k
  have hu : HasDerivAt (fun x ↦ Ω * (x - t₀)) Ω s :=
    (((hasDerivAt_id s).sub_const t₀).const_mul Ω).congr_deriv (by simp)
  exact ⟨(hasDerivAt_jacobiSn k_half_sq_lt_one (Ω * (s - t₀))).comp s hu,
    (hasDerivAt_jacobiCn k_half_sq_lt_one (Ω * (s - t₀))).comp s hu,
    (hasDerivAt_jacobiDn k_half_sq_lt_one (Ω * (s - t₀))).comp s hu⟩

/-- Exact Jacobi `cn` solution of `6 a'^2 - V_0 a^4 = h_1` and `a'' - (V_0 / 3) a^3 = 0` at
`k = 1 / √2` for `V_0 = -3 Ω^2 / A^2 < 0`, `h_1 = 3 A^2 Ω^2 > 0`. -/
theorem jacobiCn_quartic_ode {A : ℝ} (hA : A ≠ 0) (Ω t₀ t : ℝ) :
    let k : ℝ := 1 / Real.sqrt 2
    let a : ℝ → ℝ := fun s ↦ A * jacobiCn k (Ω * (s - t₀))
    let V₀ : ℝ := -3 * Ω ^ 2 / A ^ 2
    let h₁ : ℝ := 3 * A ^ 2 * Ω ^ 2
    HasDerivAt a (-A * Ω * jacobiSn k (Ω * (t - t₀)) * jacobiDn k (Ω * (t - t₀))) t ∧
      6 * (deriv a t) ^ 2 - V₀ * (a t) ^ 4 = h₁ ∧
      deriv (deriv a) t - V₀ / 3 * (a t) ^ 3 = 0 := by
  intro k a V₀ h₁
  have hda (s : ℝ) : HasDerivAt a
      (-A * Ω * jacobiSn k (Ω * (s - t₀)) * jacobiDn k (Ω * (s - t₀))) s :=
    ((hasDerivAt_jacobi_scaled Ω t₀ s).2.1.const_mul A).congr_deriv (by ring)
  obtain ⟨hsn, _, hdn⟩ := hasDerivAt_jacobi_scaled Ω t₀ t
  have hdda : HasDerivAt (deriv a) (-A * Ω ^ 2 * jacobiCn k (Ω * (t - t₀)) *
      (jacobiDn k (Ω * (t - t₀)) ^ 2 - k ^ 2 * jacobiSn k (Ω * (t - t₀)) ^ 2)) t :=
    (((hsn.fun_mul hdn).const_mul (-A * Ω)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by rw [(hda s).deriv]; dsimp only [k]; ring)).congr_deriv
      (by dsimp only [k]; ring)
  have hsn2 : jacobiSn k (Ω * (t - t₀)) ^ 2 = 1 - jacobiCn k (Ω * (t - t₀)) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k (Ω * (t - t₀))]
  have hdn2 := jacobiDn_half_sq (Ω * (t - t₀))
  refine ⟨hda t, ?_, ?_⟩
  · rw [(hda t).deriv]; dsimp only [a, V₀, h₁]; rw [mul_pow, mul_pow, mul_pow, hsn2, hdn2]
    field_simp [hA]; ring
  · rw [hdda.deriv]; dsimp only [a, V₀, k]; rw [k_half_sq, hsn2, hdn2]; field_simp [hA]; ring

/-- Exact Jacobi `1 / cn` solution of `6 a'^2 - V_0 a^4 = h_1` and `a'' - (V_0 / 3) a^3 = 0` at
`k = 1 / √2` for `V_0 = 3 Ω^2 / A^2 > 0`, `h_1 = -3 A^2 Ω^2 < 0` when `cn ≠ 0`. -/
theorem jacobiInvCn_quartic_ode {A : ℝ} (hA : A ≠ 0) (Ω t₀ t : ℝ)
    (hcn : jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) ≠ 0) :
    let k : ℝ := 1 / Real.sqrt 2
    let a : ℝ → ℝ := fun s ↦ A / jacobiCn k (Ω * (s - t₀))
    let V₀ : ℝ := 3 * Ω ^ 2 / A ^ 2
    let h₁ : ℝ := -3 * A ^ 2 * Ω ^ 2
    HasDerivAt a (A * Ω * jacobiSn k (Ω * (t - t₀)) * jacobiDn k (Ω * (t - t₀)) /
        jacobiCn k (Ω * (t - t₀)) ^ 2) t ∧
      6 * (deriv a t) ^ 2 - V₀ * (a t) ^ 4 = h₁ ∧
      deriv (deriv a) t - V₀ / 3 * (a t) ^ 3 = 0 := by
  intro k a V₀ h₁
  let c : ℝ → ℝ := fun s ↦ jacobiCn k (Ω * (s - t₀))
  have hc_ne : ∀ᶠ s in 𝓝 t, c s ≠ 0 :=
    ((continuous_jacobiCn k).comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.eventually_ne hcn
  have hda_of (s : ℝ) (hcs : c s ≠ 0) : HasDerivAt a
      (A * Ω * jacobiSn k (Ω * (s - t₀)) * jacobiDn k (Ω * (s - t₀)) / c s ^ 2) s :=
    ((hasDerivAt_const s A).fun_div (hasDerivAt_jacobi_scaled Ω t₀ s).2.1 hcs).congr_deriv
      (by ring)
  have hda := hda_of t hcn
  obtain ⟨hsn, hcn_d, hdn⟩ := hasDerivAt_jacobi_scaled Ω t₀ t
  have hnum : HasDerivAt (fun s ↦ A * Ω * jacobiSn k (Ω * (s - t₀)) * jacobiDn k (Ω * (s - t₀)))
      (A * Ω ^ 2 * c t * (jacobiDn k (Ω * (t - t₀)) ^ 2 -
        k ^ 2 * jacobiSn k (Ω * (t - t₀)) ^ 2)) t :=
    (((hsn.fun_mul hdn).const_mul (A * Ω)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only [k]; ring)).congr_deriv
      (by dsimp only [k, c]; ring)
  have hden : HasDerivAt (fun s ↦ c s ^ 2)
      (-2 * Ω * c t * jacobiSn k (Ω * (t - t₀)) * jacobiDn k (Ω * (t - t₀))) t :=
    (hcn_d.fun_pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, c, k]; ring)
  have hdda : HasDerivAt (deriv a)
      ((A * Ω ^ 2 * c t * (jacobiDn k (Ω * (t - t₀)) ^ 2 -
          k ^ 2 * jacobiSn k (Ω * (t - t₀)) ^ 2) * c t ^ 2 +
        2 * A * Ω ^ 2 * c t * jacobiSn k (Ω * (t - t₀)) ^ 2 *
          jacobiDn k (Ω * (t - t₀)) ^ 2) / c t ^ 4) t :=
    ((hnum.fun_div hden (pow_ne_zero 2 hcn)).congr_of_eventuallyEq
      (hc_ne.mono fun s hs ↦ (hda_of s hs).deriv)).congr_deriv (by ring)
  have hsn2 : jacobiSn k (Ω * (t - t₀)) ^ 2 = 1 - c t ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k (Ω * (t - t₀))]
  have hdn2 : jacobiDn k (Ω * (t - t₀)) ^ 2 = (1 + c t ^ 2) / 2 := jacobiDn_half_sq (Ω * (t - t₀))
  refine ⟨hda, ?_, ?_⟩
  · rw [hda.deriv]; dsimp only [a, V₀, h₁, c, k] at hcn hsn2 hdn2 ⊢
    generalize Ω * (t - t₀) = u at hcn hsn2 hdn2 ⊢
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsn2, hdn2]; field_simp [hA, hcn]; ring
  · rw [hdda.deriv, show k ^ 2 = 1 / 2 from k_half_sq]
    dsimp only [a, V₀, c, k] at hcn hsn2 hdn2 ⊢
    generalize Ω * (t - t₀) = u at hcn hsn2 hdn2 ⊢
    rw [hdn2, hsn2]; field_simp [hA, hcn]; ring

/-- Exact Jacobi `sn / (1 + cn)` solution of `6 a'^2 - V_0 a^4 = h_1` and
`a'' - (V_0 / 3) a^3 = 0` at `k = 1 / √2` for `V_0 = 3 Ω^2 / (2 A^2) > 0`,
`h_1 = 3 A^2 Ω^2 / 2 > 0` when `1 + cn ≠ 0`. -/
theorem jacobiSnOneAddCn_quartic_ode {A : ℝ} (hA : A ≠ 0) (Ω t₀ t : ℝ)
    (hden : 1 + jacobiCn (1 / Real.sqrt 2) (Ω * (t - t₀)) ≠ 0) :
    let k : ℝ := 1 / Real.sqrt 2
    let a : ℝ → ℝ := fun s ↦ A * jacobiSn k (Ω * (s - t₀)) / (1 + jacobiCn k (Ω * (s - t₀)))
    let V₀ : ℝ := 3 * Ω ^ 2 / (2 * A ^ 2)
    let h₁ : ℝ := 3 * A ^ 2 * Ω ^ 2 / 2
    HasDerivAt a (A * Ω * jacobiDn k (Ω * (t - t₀)) / (1 + jacobiCn k (Ω * (t - t₀)))) t ∧
      6 * (deriv a t) ^ 2 - V₀ * (a t) ^ 4 = h₁ ∧
      deriv (deriv a) t - V₀ / 3 * (a t) ^ 3 = 0 := by
  intro k a V₀ h₁
  let d : ℝ → ℝ := fun s ↦ 1 + jacobiCn k (Ω * (s - t₀))
  have hd_ne : ∀ᶠ s in 𝓝 t, d s ≠ 0 := (continuous_const.add ((continuous_jacobiCn k).comp
    (continuous_const.mul (continuous_id.sub continuous_const)))).continuousAt.eventually_ne hden
  have hda_of (s : ℝ) (hds : d s ≠ 0) :
      HasDerivAt a (A * Ω * jacobiDn k (Ω * (s - t₀)) / d s) s := by
    obtain ⟨hsn_s, hcn_s, _⟩ := hasDerivAt_jacobi_scaled Ω t₀ s
    have hpy := jacobiSn_sq_add_jacobiCn_sq k (Ω * (s - t₀))
    have hnum : (A * (jacobiCn k (Ω * (s - t₀)) * jacobiDn k (Ω * (s - t₀)) * Ω)) *
          (1 + jacobiCn k (Ω * (s - t₀))) - (A * jacobiSn k (Ω * (s - t₀))) *
          (-jacobiSn k (Ω * (s - t₀)) * jacobiDn k (Ω * (s - t₀)) * Ω) =
        A * Ω * jacobiDn k (Ω * (s - t₀)) * (1 + jacobiCn k (Ω * (s - t₀))) := by
      linear_combination A * Ω * jacobiDn k (Ω * (s - t₀)) * hpy
    refine ((hsn_s.const_mul A).fun_div (hcn_s.const_add 1) hds).congr_deriv ?_
    dsimp only [d, k] at hds hnum ⊢; rw [hnum]; field_simp [hds]
  have hda := hda_of t hden
  obtain ⟨_, hcn_d, hdn⟩ := hasDerivAt_jacobi_scaled Ω t₀ t
  have hdda : HasDerivAt (deriv a)
      (A * Ω ^ 2 * jacobiSn k (Ω * (t - t₀)) * (jacobiDn k (Ω * (t - t₀)) ^ 2 -
        k ^ 2 * jacobiCn k (Ω * (t - t₀)) * (1 + jacobiCn k (Ω * (t - t₀)))) / d t ^ 2) t :=
    (((hdn.const_mul (A * Ω)).fun_div (hcn_d.const_add 1) hden).congr_of_eventuallyEq
      (hd_ne.mono fun s hs ↦ (hda_of s hs).deriv)).congr_deriv (by simp only [k, d]; ring)
  have hsn2 : jacobiSn k (Ω * (t - t₀)) ^ 2 = 1 - jacobiCn k (Ω * (t - t₀)) ^ 2 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq k (Ω * (t - t₀))]
  have hdn2 := jacobiDn_half_sq (Ω * (t - t₀))
  refine ⟨hda, ?_, ?_⟩
  · rw [hda.deriv]; dsimp only [a, V₀, h₁, d, k] at hden hsn2 hdn2 ⊢
    generalize Ω * (t - t₀) = u at hden hsn2 hdn2 ⊢
    have hs4 : jacobiSn (1 / Real.sqrt 2) u ^ 4 = (1 - jacobiCn (1 / Real.sqrt 2) u ^ 2) ^ 2 := by
      rw [show jacobiSn (1 / Real.sqrt 2) u ^ 4 = (jacobiSn (1 / Real.sqrt 2) u ^ 2) ^ 2 by ring,
        hsn2]
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, hdn2, hs4]; field_simp [hA, hden]; ring
  · rw [hdda.deriv, show k ^ 2 = 1 / 2 from k_half_sq]
    dsimp only [a, V₀, d, k] at hden hsn2 hdn2 ⊢
    generalize Ω * (t - t₀) = u at hden hsn2 hdn2 ⊢
    have hs3 : jacobiSn (1 / Real.sqrt 2) u ^ 3 =
        jacobiSn (1 / Real.sqrt 2) u * (1 - jacobiCn (1 / Real.sqrt 2) u ^ 2) := by
      rw [show jacobiSn (1 / Real.sqrt 2) u ^ 3 =
        jacobiSn (1 / Real.sqrt 2) u * jacobiSn (1 / Real.sqrt 2) u ^ 2 by ring, hsn2]
    rw [hdn2, div_pow, mul_pow, hs3]; field_simp [hA, hden]; ring

/-- Coupled exact cosmological solution `(a, ψ)` for `V_B` when `V_0 < 0` and `0 < V_1`:
`a(t) = A cn(Ω_a (t - t_0), 1/√2)` and `ψ(t) = B / cn(Ω_ψ (t - t_1), 1/√2)` solve
`eulerLagrangeB` and `constraintB` whenever `cn(Ω_ψ (t - t_1), 1/√2) ≠ 0`. -/
theorem jacobi_coupledB_neg_pos_sol {A B Ωa Ωψ : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hmatch : A ^ 2 * Ωa ^ 2 = B ^ 2 * Ωψ ^ 2) (t₀ t₁ t : ℝ)
    (hcn : jacobiCn (1 / Real.sqrt 2) (Ωψ * (t - t₁)) ≠ 0) :
    let k : ℝ := 1 / Real.sqrt 2
    let a : ℝ → ℝ := fun s ↦ A * jacobiCn k (Ωa * (s - t₀))
    let ψ : ℝ → ℝ := fun s ↦ B / jacobiCn k (Ωψ * (s - t₁))
    let V₀ : ℝ := -3 * Ωa ^ 2 / A ^ 2
    let V₁ : ℝ := 3 * Ωψ ^ 2 / B ^ 2
    eulerLagrangeB V₀ V₁ (a t) (deriv (deriv a) t) (ψ t) (deriv (deriv ψ) t) ∧
      constraintB V₀ V₁ (a t) (deriv a t) (ψ t) (deriv ψ t) := by
  have ha := jacobiCn_quartic_ode hA Ωa t₀ t
  have hψ := jacobiInvCn_quartic_ode hB Ωψ t₁ t hcn
  refine ⟨⟨ha.2.2, hψ.2.2⟩, ?_⟩
  rw [constraintB_iff]; linarith [ha.2.1, hψ.2.1, hmatch]

/-- Repaired exact `h_1 = 0` solution (Sec. 4.2 text after `Eq. (43)` writes
`24 / V_0 * (t - t_0)^{-2}`): for `0 < V_0`, `σ^2 = 1`, `t ≠ t_0`,
`a(t) = σ √(6 / V_0) (t - t_0)⁻¹` solves both `6 a'^2 - V_0 a^4 = 0` and
`a'' - (V_0 / 3) a^3 = 0`. -/
theorem h1_zero_exact_sol {V₀ σ : ℝ} (hV₀ : 0 < V₀) (hσ : σ ^ 2 = 1) (t₀ : ℝ) {t : ℝ}
    (ht : t ≠ t₀) :
    let a : ℝ → ℝ := fun s ↦ σ * Real.sqrt (6 / V₀) * (s - t₀)⁻¹
    HasDerivAt a (-σ * Real.sqrt (6 / V₀) * ((t - t₀) ^ 2)⁻¹) t ∧
      6 * (deriv a t) ^ 2 - V₀ * (a t) ^ 4 = 0 ∧
      deriv (deriv a) t - V₀ / 3 * (a t) ^ 3 = 0 := by
  intro a
  have hda (s) (hs : s ≠ t₀) : HasDerivAt a (-σ * Real.sqrt (6 / V₀) * ((s - t₀) ^ 2)⁻¹) s :=
    (((hasDerivAt_inv (sub_ne_zero.mpr hs)).comp s ((hasDerivAt_id s).sub_const t₀)).const_mul
      (σ * Real.sqrt (6 / V₀))).congr_deriv (by ring)
  have hp : HasDerivAt (fun s ↦ ((s - t₀) ^ 2)⁻¹) (-2 * ((t - t₀) ^ 3)⁻¹) t :=
    ((((hasDerivAt_id t).sub_const t₀).fun_pow 2).inv
      (pow_ne_zero 2 (sub_ne_zero.mpr ht))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq]
          field_simp [sub_ne_zero.mpr ht])
  have hdda : HasDerivAt (deriv a) (2 * σ * Real.sqrt (6 / V₀) * ((t - t₀) ^ 3)⁻¹) t := by
    refine ((hp.const_mul (-σ * Real.sqrt (6 / V₀))).congr_of_eventuallyEq ?_).congr_deriv
      (by ring)
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs; exact (hda s hs).deriv
  have hsq : Real.sqrt (6 / V₀) ^ 2 = 6 / V₀ := Real.sq_sqrt (div_nonneg (by norm_num) hV₀.le)
  have h4 : Real.sqrt (6 / V₀) ^ 4 = (6 / V₀) ^ 2 := by
    rw [show Real.sqrt (6 / V₀) ^ 4 = (Real.sqrt (6 / V₀) ^ 2) ^ 2 by ring, hsq]
  have h3 : Real.sqrt (6 / V₀) ^ 3 = (6 / V₀) * Real.sqrt (6 / V₀) := by
    rw [show Real.sqrt (6 / V₀) ^ 3 = Real.sqrt (6 / V₀) ^ 2 * Real.sqrt (6 / V₀) by ring, hsq]
  have hσ4 : σ ^ 4 = 1 := by rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ, one_pow]
  have hσ3 : σ ^ 3 = σ := by rw [show σ ^ 3 = σ ^ 2 * σ by ring, hσ, one_mul]
  refine ⟨hda t ht, ?_, ?_⟩
  · rw [(hda t ht).deriv]; dsimp only [a]
    simp only [mul_pow, neg_sq, hσ, hsq, hσ4, h4]; field_simp [hV₀.ne', sub_ne_zero.mpr ht]; ring
  · rw [hdda.deriv]; dsimp only [a]
    simp only [mul_pow, hσ3, h3]; field_simp [hV₀.ne', sub_ne_zero.mpr ht]; ring

/-- Repaired exact `V_0 = 0` solution (Sec. 4.2 text after `Eq. (45)` writes
`a(t) = h_1 (t - t_0)`): for `0 ≤ h_1`, `σ^2 = 1`, `a(t) = a_0 + σ √(h_1 / 6) (t - t_0)` solves
`6 a'^2 - 0 · a^4 = h_1` and `a'' - 0 / 3 * a^3 = 0`. -/
theorem v0_zero_exact_sol (a₀ : ℝ) {h₁ σ : ℝ} (hh₁ : 0 ≤ h₁) (hσ : σ ^ 2 = 1) (t₀ t : ℝ) :
    let a : ℝ → ℝ := fun s ↦ a₀ + σ * Real.sqrt (h₁ / 6) * (s - t₀)
    HasDerivAt a (σ * Real.sqrt (h₁ / 6)) t ∧
      6 * (deriv a t) ^ 2 - 0 * (a t) ^ 4 = h₁ ∧
      deriv (deriv a) t - 0 / 3 * (a t) ^ 3 = 0 := by
  intro a
  have hda (s) : HasDerivAt a (σ * Real.sqrt (h₁ / 6)) s :=
    ((((hasDerivAt_id s).sub_const t₀).const_mul (σ * Real.sqrt (h₁ / 6))).const_add a₀
      ).congr_deriv (by simp)
  have hdda : deriv (deriv a) t = 0 := by
    rw [show deriv a = fun _ ↦ σ * Real.sqrt (h₁ / 6) from funext fun s ↦ (hda s).deriv,
      deriv_const]
  refine ⟨hda t, ?_, ?_⟩
  · rw [(hda t).deriv, mul_pow, hσ, one_mul, Real.sq_sqrt (div_nonneg hh₁ (by norm_num))]; ring
  · rw [hdda]; ring

/-- Repaired conformal-time metric line element for the `h_1 = 0`, `0 < V_0` de Sitter solution
`a(t) = N(t) = σ √(6 / V_0) (t - t_0)⁻¹` (`x 0 ≠ t_0`). -/
theorem h1_zero_conformal_metric {V₀ σ : ℝ} (hV₀ : 0 < V₀) (hσ : σ ^ 2 = 1) (t₀ : ℝ)
    {x : Fin 4 → ℝ} (hx : x 0 ≠ t₀) :
    let a : ℝ → ℝ := fun s ↦ σ * Real.sqrt (6 / V₀) * (s - t₀)⁻¹
    a (x 0) ≠ 0 ∧ flrwMetric a a x =
      (6 / V₀ * ((x 0 - t₀) ^ 2)⁻¹) • Matrix.diagonal ![-1, 1, 1, 1] := by
  intro a
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ; norm_num at hσ
  have ha_ne : a (x 0) ≠ 0 := mul_ne_zero
    (mul_ne_zero hσ_ne (Real.sqrt_pos.mpr (div_pos (by norm_num) hV₀)).ne')
    (inv_ne_zero (sub_ne_zero.mpr hx))
  have hsq : (a (x 0)) ^ 2 = 6 / V₀ * ((x 0 - t₀) ^ 2)⁻¹ := by
    dsimp only [a]
    rw [mul_pow, mul_pow, hσ, one_mul, Real.sq_sqrt (div_nonneg (by norm_num) hV₀.le), inv_pow]
  refine ⟨ha_ne, ?_⟩
  rw [flrwMetric_def]; ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [hsq]

/-- Repaired leading-order balance for `6 a'^2 - V_0 a^4 = h_1` at `p = -1`, `q = -4`:
holds iff `V_0 = 6 / a_0^2`. -/
theorem hasLeadingOrderBalance_separatedOdeB (V₀ h₁ : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    HasLeadingOrderBalance (separatedOdeBExpr V₀ h₁) a₀ (-1) (-4) ↔ V₀ = 6 / a₀ ^ 2 := by
  rw [hasLeadingOrderBalance_iff]
  have hev : (fun τ : ℝ ↦ τ ^ (-(-4 : ℝ)) *
      separatedOdeBExpr V₀ h₁ (a₀ * τ ^ (-1 : ℝ)) (a₀ * (-1 : ℝ) * τ ^ ((-1 : ℝ) - 1))) =ᶠ[𝓝[>] 0]
      (fun τ : ℝ ↦ (6 * a₀ ^ 2 - V₀ * a₀ ^ 4) + (-h₁) * τ ^ (4 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    simp only [separatedOdeBExpr_apply, neg_neg, show (-1 : ℝ) - 1 = -2 by norm_num]
    rw [Real.rpow_neg hτ.le, Real.rpow_neg hτ.le, Real.rpow_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hτ.ne']; ring
  rw [tendsto_congr' hev, tendsto_add_rpow_eq_zero_iff (by norm_num : (0 : ℝ) < 4)]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨ha₀, by rw [h]; field_simp [ha₀]; ring⟩⟩
  have h2 := (mul_eq_zero.mp (by linarith : a₀ ^ 2 * (6 - V₀ * a₀ ^ 2) = 0)).resolve_left
    (pow_ne_zero 2 ha₀)
  field_simp [ha₀]; linarith

/-- Repaired ARS resonance for `6 a'^2 - V_0 a^4 = h_1` around `a_0 τ⁻¹` (`V_0 = 6 / a_0^2`):
holds iff `s = -1`. -/
theorem isARSResonance_separatedOdeB (h₁ : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (s : ℝ) :
    IsARSResonance (separatedOdeBExpr (6 / a₀ ^ 2) h₁) a₀ (-1) (-4) s ↔ s = -1 := by
  rw [isARSResonance_iff, hasLeadingOrderBalance_separatedOdeB (6 / a₀ ^ 2) h₁ ha₀]
  have hev : (fun τ : ℝ ↦ τ ^ (-((-4 : ℝ) + s)) *
      arsLinearizedCoeff (separatedOdeBExpr (6 / a₀ ^ 2) h₁) a₀ (-1) s τ) =ᶠ[𝓝[>] 0]
      (fun _ : ℝ ↦ -12 * a₀ * (s + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hF : separatedOdeBExpr (6 / a₀ ^ 2) h₁ =
        fun r r' ↦ 6 * r' ^ 2 + 0 / (4 * r ^ 2) + (-(6 / a₀ ^ 2)) * r ^ 4 + (-h₁) := by
      ext r r'; simp only [separatedOdeBExpr_apply]; ring
    rw [hF, arsLinearizedCoeff_quartic 6 0 (-(6 / a₀ ^ 2)) (-h₁) a₀ (-1) s τ ha₀ hτ]
    have ha1 := rpow_prod_eq_one hτ 1 (b := (-1 : ℝ) - 1) (by ring : -((-4 : ℝ) + s) +
      (1 : ℕ) * ((-1 : ℝ) - 1) + ((-1 : ℝ) + s - 1) = 0)
    have ha2 := rpow_prod_eq_one hτ 3 (b := (-1 : ℝ)) (by ring : -((-4 : ℝ) + s) +
      (3 : ℕ) * (-1 : ℝ) + ((-1 : ℝ) + s) = 0)
    simp only [pow_one] at ha1
    calc _ = -12 * a₀ * ((-1 : ℝ) + s) * (τ ^ (-((-4 : ℝ) + s)) *
            (τ ^ ((-1 : ℝ) - 1) * τ ^ ((-1 : ℝ) + s - 1))) -
          24 * a₀ * (τ ^ (-((-4 : ℝ) + s)) * ((τ ^ (-1 : ℝ)) ^ 3 * τ ^ ((-1 : ℝ) + s))) := by
          rw [mul_pow]; field_simp [ha₀]; ring
      _ = _ := by rw [ha1, ha2]; ring
  rw [tendsto_congr' hev, tendsto_const_nhds_iff]
  constructor
  · rintro ⟨_, h⟩; linarith [(mul_eq_zero.mp (by linarith : a₀ * (s + 1) = 0)).resolve_left ha₀]
  · rintro rfl; exact ⟨rfl, by ring⟩

/-- Repaired step-4 Laurent expansion for `6 a'^2 - (6 / a_0^2) a^4 = h_1`:
`a(τ) = a_0 τ⁻¹ + (-h_1 / (60 a_0)) τ^3`. -/
noncomputable def aB_laurent2 (a₀ h₁ τ : ℝ) : ℝ := a₀ * τ⁻¹ + (-h₁ / (60 * a₀)) * τ ^ 3

/-- Formal derivative of `aB_laurent2`. -/
noncomputable def aB_laurent2_deriv (a₀ h₁ τ : ℝ) : ℝ :=
  -a₀ * τ ^ (-2 : ℤ) + 3 * (-h₁ / (60 * a₀)) * τ ^ 2

/-- Definitional formula for `aB_laurent2`. -/
theorem aB_laurent2_def (a₀ h₁ τ : ℝ) :
    aB_laurent2 a₀ h₁ τ = a₀ * τ⁻¹ + (-h₁ / (60 * a₀)) * τ ^ 3 := by rfl

@[simp] theorem aB_laurent2_apply (a₀ h₁ τ : ℝ) :
    aB_laurent2 a₀ h₁ τ = a₀ * τ⁻¹ + (-h₁ / (60 * a₀)) * τ ^ 3 := by rfl

/-- Derivative relation `HasDerivAt (aB_laurent2 a₀ h₁) (aB_laurent2_deriv a₀ h₁ τ) τ`. -/
theorem hasDerivAt_aB_laurent2 (a₀ h₁ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (aB_laurent2 a₀ h₁) (aB_laurent2_deriv a₀ h₁ τ) τ := by
  refine (((hasDerivAt_inv hτ).const_mul a₀).fun_add
    (((hasDerivAt_id τ).fun_pow 3).const_mul (-h₁ / (60 * a₀)))).congr_deriv ?_
  simp only [aB_laurent2_deriv, id_eq, Nat.cast_ofNat, mul_one, zpow_neg, zpow_ofNat]; ring

/-- Exact polynomial residual for `aB_laurent2`: `τ^{-4}` and `τ^0` terms cancel identically,
leaving `O(τ^4)`. -/
theorem aB_laurent2_residual_poly (h₁ : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    ∃ Q : ℝ → ℝ, Continuous Q ∧ ∀ τ : ℝ, τ ≠ 0 →
      separatedOdeBExpr (6 / a₀ ^ 2) h₁ (aB_laurent2 a₀ h₁ τ) (aB_laurent2_deriv a₀ h₁ τ) =
        τ ^ 4 * Q τ := by
  let a₄ := -h₁ / (60 * a₀)
  refine ⟨fun u ↦ 54 * a₄ ^ 2 - (6 / a₀ ^ 2) *
      (6 * a₀ ^ 2 * a₄ ^ 2 + 4 * a₀ * a₄ ^ 3 * u ^ 4 + a₄ ^ 4 * u ^ 8),
    by fun_prop, fun τ hτ ↦ ?_⟩
  simp only [aB_laurent2, aB_laurent2_deriv, separatedOdeBExpr_apply, zpow_neg, zpow_ofNat]
  field_simp [ha₀, hτ]; simp only [a₄]; field_simp [ha₀]; ring

/-- Step 3 ARS consistency for `aB_laurent2`: residual is `O(τ^4)` as `τ → 0⁺`. -/
theorem isARSConsistentUpTo_aB_laurent2 (h₁ : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    IsARSConsistentUpTo (separatedOdeBExpr (6 / a₀ ^ 2) h₁)
      (aB_laurent2 a₀ h₁) (aB_laurent2_deriv a₀ h₁) 4 := by
  obtain ⟨Q, hQ, hpoly⟩ := aB_laurent2_residual_poly h₁ ha₀
  rw [isARSConsistentUpTo_iff]
  refine ⟨|Q 0| + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_abs_le_of_continuous hQ] with τ (hτ : 0 < τ) hQb
  rw [hpoly τ hτ.ne', abs_mul, abs_of_pos (pow_pos hτ 4),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm (τ ^ 4)]
  exact mul_le_mul_of_nonneg_right hQb (pow_nonneg hτ.le 4)

/-- Genuine convergent Laurent solution of `6 a'^2 - V_0 a^4 = h_1` (`V_0 = 6 / a_0^2`) via
Cauchy majorants (`ODE.exists_analyticAt_autonomous_ode_cauchy`): `w = 1 / a` is
real-analytic near `0` with `w(0) = 0`, `w'(0) = a_0⁻¹`, and `a(t) = 1 / w(t - t_0)` solves
`separatedOdeBExpr` near `t_0`. -/
theorem exists_analytic_inv_sol_separatedOdeB (h₁ t₀ : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    ∃ δ > 0, ∃ w : ℝ → ℝ, w 0 = 0 ∧ deriv w 0 = a₀⁻¹ ∧ AnalyticOnNhd ℝ w (Ioo (-δ) δ) ∧
      (∀ t ∈ Ioo (t₀ - δ) (t₀ + δ) \ {t₀},
        let a : ℝ → ℝ := fun s ↦ (w (s - t₀))⁻¹
        DifferentiableAt ℝ a t ∧ separatedOdeBExpr (6 / a₀ ^ 2) h₁ (a t) (deriv a t) = 0) ∧
      Tendsto (fun t ↦ (t - t₀) * (w (t - t₀))⁻¹) (𝓝[≠] t₀) (𝓝 a₀) := by
  obtain ⟨δ, hδ, w, hw0, hdw0, hw_an, hw_sol, htend⟩ := exists_analytic_inv_ode_sol ha₀
    (analyticAt_const.mul (analyticAt_id.pow 4) : AnalyticAt ℝ (fun y ↦ (h₁ / 6) * y ^ 4) 0)
    (by simp) t₀
  refine ⟨δ, hδ, w, hw0, hdw0, hw_an, fun t ht ↦ ?_, htend⟩
  obtain ⟨hd, hne, hsq⟩ := hw_sol t ht
  refine ⟨hd, ?_⟩
  dsimp only; rw [separatedOdeBExpr_apply, hsq]; simp only [Pi.mul_apply]; field_simp [ha₀, hne]
  ring

end Papers.arxiv_2011_05615
