module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, "Localised time-periodic
   solutions of discrete nonlinear Klein-Gordon systems with convex on-site potentials",
   arXiv:2011.09738 (v1), https://arxiv.org/abs/2011.09738v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# On-Site Convex Potentials, Lattice Equations, and Hamiltonian Energy

This module formalizes the physical setup, potential assumptions (**A**), discrete nonlinear
Klein-Gordon lattice equations (`eq:system`, `eq:ref1`), and conserved Hamiltonian energy
(`eq:Ham`) from Dirk Hennig, *Localised time-periodic solutions of discrete nonlinear
Klein-Gordon systems with convex on-site potentials* (`arXiv:2011.09738v1`, lines 49–106,
160–166).

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology ENNReal

noncomputable section

public section

/-- Remainder potential `W(x) = V(x) - (1 / 2) * x ^ 2` (`eq:Af`). -/
@[expose] def remainderPotential (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  V x - (1 / 2 : ℝ) * x ^ 2

@[simp]
lemma remainderPotential_apply (V : ℝ → ℝ) (x : ℝ) :
    remainderPotential V x = V x - (1 / 2 : ℝ) * x ^ 2 := rfl

lemma potential_eq_half_sq_add_remainder (V : ℝ → ℝ) (x : ℝ) :
    V x = (1 / 2 : ℝ) * x ^ 2 + remainderPotential V x := by
  simp [remainderPotential]

/-- Discrete 1D nearest-neighbor Laplacian `(Δ_disc u)_n = u_{n+1} - 2 u_n + u_{n-1}`. -/
@[expose] def discreteLaplacian (u : ℤ → ℝ) (n : ℤ) : ℝ :=
  u (n + 1) - 2 * u n + u (n - 1)

@[simp]
lemma discreteLaplacian_apply (u : ℤ → ℝ) (n : ℤ) :
    discreteLaplacian u n = u (n + 1) - 2 * u n + u (n - 1) := rfl

lemma discreteLaplacian_zero (n : ℤ) :
    discreteLaplacian (fun _ => 0) n = 0 := by
  simp [discreteLaplacian]

lemma discreteLaplacian_add (u v : ℤ → ℝ) (n : ℤ) :
    discreteLaplacian (fun m => u m + v m) n =
      discreteLaplacian u n + discreteLaplacian v n := by
  simp [discreteLaplacian]
  ring

lemma discreteLaplacian_smul (c : ℝ) (u : ℤ → ℝ) (n : ℤ) :
    discreteLaplacian (fun m => c * u m) n = c * discreteLaplacian u n := by
  simp [discreteLaplacian]
  ring

/-- Formal Hamiltonian energy (`eq:Ham`):
`H(q, p) = ∑' n : ℤ, ((1 / 2) * p_n ^ 2 + V(q_n) + (κ / 2) * (q_{n+1} - q_n) ^ 2)`. -/
@[expose] def hamiltonianEnergy (V : ℝ → ℝ) (κ : ℝ) (q p : ℤ → ℝ) : ℝ :=
  ∑' n : ℤ, ((1 / 2 : ℝ) * (p n) ^ 2 + V (q n) + (κ / 2 : ℝ) * (q (n + 1) - q n) ^ 2)

lemma hamiltonianEnergy_def (V : ℝ → ℝ) (κ : ℝ) (q p : ℤ → ℝ) :
    hamiltonianEnergy V κ q p =
      ∑' n : ℤ, ((1 / 2 : ℝ) * (p n) ^ 2 + V (q n) + (κ / 2 : ℝ) * (q (n + 1) - q n) ^ 2) := rfl

lemma hamiltonianEnergy_time_reversal (V : ℝ → ℝ) (κ : ℝ) (q p : ℤ → ℝ) :
    hamiltonianEnergy V κ q (fun n => -p n) = hamiltonianEnergy V κ q p := by
  simp [hamiltonianEnergy_def]

/-- Condition **A** (`main.tex:75-105`) with explicit uniform convexity bounds `K_low` and `K_high`:
`V : ℝ → ℝ` is even, non-negative, `C^2`, normalized by `V(0) = V'(0) = 0` and `V''(0) = 1`,
and satisfies `0 < K_low < K_high` with `K_low ≤ V''(x) ≤ K_high` for all `x ∈ ℝ`. -/
def PotentialConditionAWith (V : ℝ → ℝ) (K_low K_high : ℝ) : Prop :=
  0 < K_low ∧
  K_low < K_high ∧
  (∀ x : ℝ, V (-x) = V x) ∧
  (∀ x : ℝ, 0 ≤ V x) ∧
  ContDiff ℝ 2 V ∧
  (∀ x : ℝ, K_low ≤ deriv (deriv V) x ∧ deriv (deriv V) x ≤ K_high) ∧
  V 0 = 0 ∧
  deriv V 0 = 0 ∧
  deriv (deriv V) 0 = 1

lemma potentialConditionAWith_iff (V : ℝ → ℝ) (K_low K_high : ℝ) :
    PotentialConditionAWith V K_low K_high ↔
      0 < K_low ∧
      K_low < K_high ∧
      (∀ x : ℝ, V (-x) = V x) ∧
      (∀ x : ℝ, 0 ≤ V x) ∧
      ContDiff ℝ 2 V ∧
      (∀ x : ℝ, K_low ≤ deriv (deriv V) x ∧ deriv (deriv V) x ≤ K_high) ∧
      V 0 = 0 ∧
      deriv V 0 = 0 ∧
      deriv (deriv V) 0 = 1 :=
  Iff.rfl

/-- Condition **A** (`main.tex:75-105`): existence of `0 < K_low < K_high` satisfying
`PotentialConditionAWith V K_low K_high`. -/
def PotentialConditionA (V : ℝ → ℝ) : Prop :=
  ∃ K_low K_high : ℝ, PotentialConditionAWith V K_low K_high

lemma potentialConditionA_iff (V : ℝ → ℝ) :
    PotentialConditionA V ↔ ∃ K_low K_high : ℝ, PotentialConditionAWith V K_low K_high :=
  Iff.rfl

lemma PotentialConditionA.exists_with {V : ℝ → ℝ} (h : PotentialConditionA V) :
    ∃ K_low K_high : ℝ, PotentialConditionAWith V K_low K_high :=
  h

namespace PotentialConditionAWith

variable {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)

include hA

lemma K_low_pos : 0 < K_low := hA.1
lemma K_low_lt_K_high : K_low < K_high := hA.2.1
lemma even (x : ℝ) : V (-x) = V x := hA.2.2.1 x
lemma nonneg (x : ℝ) : 0 ≤ V x := hA.2.2.2.1 x
lemma contDiff : ContDiff ℝ 2 V := hA.2.2.2.2.1
lemma second_deriv_bounds (x : ℝ) :
    K_low ≤ deriv (deriv V) x ∧ deriv (deriv V) x ≤ K_high := hA.2.2.2.2.2.1 x
lemma zero_val : V 0 = 0 := hA.2.2.2.2.2.2.1
lemma zero_deriv : deriv V 0 = 0 := hA.2.2.2.2.2.2.2.1
lemma zero_second_deriv : deriv (deriv V) 0 = 1 := hA.2.2.2.2.2.2.2.2

lemma toConditionA : PotentialConditionA V :=
  ⟨K_low, K_high, hA⟩

lemma K_low_le_one : K_low ≤ 1 := by
  have h0 := (hA.second_deriv_bounds 0).1
  rwa [hA.zero_second_deriv] at h0

lemma one_le_K_high : 1 ≤ K_high := by
  have h0 := (hA.second_deriv_bounds 0).2
  rwa [hA.zero_second_deriv] at h0

lemma differentiable_V : Differentiable ℝ V :=
  hA.contDiff.differentiable (by norm_num)

lemma differentiable_deriv_V : Differentiable ℝ (deriv V) :=
  (ContDiff.deriv' (n := 1) hA.contDiff).differentiable (by norm_num)

lemma deriv_odd (x : ℝ) : deriv V (-x) = -deriv V x := by
  have h1 : HasDerivAt (V ∘ Neg.neg) (deriv V (-x) * (-1)) x :=
    (hA.differentiable_V.differentiableAt.hasDerivAt).comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (V ∘ Neg.neg) (deriv V x) x := by
    have heq : (V ∘ Neg.neg) = V := funext hA.even
    rw [heq]
    exact hA.differentiable_V.differentiableAt.hasDerivAt
  have h3 := h1.unique h2
  linarith

lemma deriv_bounds_nonneg {x : ℝ} (hx : 0 ≤ x) :
    K_low * x ≤ deriv V x ∧ deriv V x ≤ K_high * x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [hA.zero_deriv]
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (deriv V) (deriv (deriv V)) hpos
      hA.differentiable_deriv_V.continuous.continuousOn
      (fun y _ => hA.differentiable_deriv_V.differentiableAt.hasDerivAt)
    rw [hA.zero_deriv, sub_zero, sub_zero] at hc
    obtain ⟨hl, hu⟩ := hA.second_deriv_bounds c
    rw [hc] at hl hu
    have hmul1 := (mul_le_mul_iff_of_pos_right hpos).mpr hl
    have hmul2 := (mul_le_mul_iff_of_pos_right hpos).mpr hu
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul1 hmul2
    exact ⟨hmul1, hmul2⟩

lemma deriv_abs_bounds (x : ℝ) :
    K_low * |x| ≤ |deriv V x| ∧ |deriv V x| ≤ K_high * |x| := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨hl, hu⟩ := hA.deriv_bounds_nonneg hx
    have hdn : 0 ≤ deriv V x := le_trans (mul_nonneg hA.K_low_pos.le hx) hl
    rw [abs_of_nonneg hx, abs_of_nonneg hdn]
    exact ⟨hl, hu⟩
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    obtain ⟨hl, hu⟩ := hA.deriv_bounds_nonneg hnx
    rw [hA.deriv_odd] at hl hu
    have hdn : deriv V x ≤ 0 := by
      have : 0 ≤ K_low * (-x) := mul_nonneg hA.K_low_pos.le hnx
      linarith
    rw [abs_of_nonpos hx, abs_of_nonpos hdn]
    exact ⟨by linarith, by linarith⟩

lemma deriv_mul_self_bounds (x : ℝ) :
    K_low * x ^ 2 ≤ x * deriv V x ∧ x * deriv V x ≤ K_high * x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨hl, hu⟩ := hA.deriv_bounds_nonneg hx
    exact ⟨by nlinarith, by nlinarith⟩
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    obtain ⟨hl, hu⟩ := hA.deriv_bounds_nonneg hnx
    rw [hA.deriv_odd] at hl hu
    exact ⟨by nlinarith, by nlinarith⟩

/-- Quadratic upper and lower bounds on `V(x)` (`eq:assumptions1`, line 87):
`(1 / 2) * K_low * x ^ 2 ≤ V(x) ≤ (1 / 2) * K_high * x ^ 2`. -/
lemma potential_bounds (x : ℝ) :
    (1 / 2 : ℝ) * K_low * x ^ 2 ≤ V x ∧ V x ≤ (1 / 2 : ℝ) * K_high * x ^ 2 := by
  suffices hpos_case : ∀ y : ℝ, 0 ≤ y →
      (1 / 2 : ℝ) * K_low * y ^ 2 ≤ V y ∧ V y ≤ (1 / 2 : ℝ) * K_high * y ^ 2 by
    rcases le_total 0 x with hx | hx
    · exact hpos_case x hx
    · have h := hpos_case (-x) (neg_nonneg.mpr hx)
      simpa [hA.even x] using h
  intro y hy
  rcases eq_or_lt_of_le hy with rfl | ypos
  · simp [hA.zero_val]
  · let g₁ : ℝ → ℝ := fun t => V t - (1 / 2 : ℝ) * K_low * t ^ 2
    let g₂ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * K_high * t ^ 2 - V t
    have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (deriv V t - K_low * t) t := by
      intro t
      convert (hA.differentiable_V.differentiableAt.hasDerivAt).sub
        (((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * K_low))) using 1
      ring
    have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ (K_high * t - deriv V t) t := by
      intro t
      convert (((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * K_high))).sub
        (hA.differentiable_V.differentiableAt.hasDerivAt) using 1
      ring
    obtain ⟨c₁, hc₁_mem, hc₁⟩ := exists_hasDerivAt_eq_slope g₁
      (fun t => deriv V t - K_low * t) ypos
      (hA.differentiable_V.continuous.sub (by fun_prop)).continuousOn
      (fun t _ => hg₁_deriv t)
    obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_hasDerivAt_eq_slope g₂
      (fun t => K_high * t - deriv V t) ypos
      ((by fun_prop : Continuous fun t : ℝ => (1 / 2 : ℝ) * K_high * t ^ 2).sub
        hA.differentiable_V.continuous).continuousOn
      (fun t _ => hg₂_deriv t)
    have h₁_nonneg : 0 ≤ deriv V c₁ - K_low * c₁ :=
      sub_nonneg.mpr (hA.deriv_bounds_nonneg hc₁_mem.1.le).1
    have h₂_nonneg : 0 ≤ K_high * c₂ - deriv V c₂ :=
      sub_nonneg.mpr (hA.deriv_bounds_nonneg hc₂_mem.1.le).2
    rw [hc₁] at h₁_nonneg
    rw [hc₂] at h₂_nonneg
    have hnum₁ : 0 ≤ g₁ y - g₁ 0 :=
      ((div_nonneg_iff.mp h₁_nonneg).resolve_right (fun h => by linarith [h.2])).1
    have hnum₂ : 0 ≤ g₂ y - g₂ 0 :=
      ((div_nonneg_iff.mp h₂_nonneg).resolve_right (fun h => by linarith [h.2])).1
    have hg₁0 : g₁ 0 = 0 := by simp [g₁, hA.zero_val]
    have hg₂0 : g₂ 0 = 0 := by simp [g₂, hA.zero_val]
    rw [hg₁0, sub_zero] at hnum₁
    rw [hg₂0, sub_zero] at hnum₂
    exact ⟨sub_nonneg.mp hnum₁, sub_nonneg.mp hnum₂⟩

lemma remainder_contDiff : ContDiff ℝ 2 (remainderPotential V) :=
  hA.contDiff.sub (by fun_prop)

lemma remainder_zero_val : remainderPotential V 0 = 0 := by
  simp [remainderPotential, hA.zero_val]

lemma deriv_remainder_eq (x : ℝ) :
    deriv (remainderPotential V) x = deriv V x - x := by
  have h1 : HasDerivAt (remainderPotential V) (deriv V x - x) x := by
    unfold remainderPotential
    convert (hA.differentiable_V.differentiableAt.hasDerivAt).sub
      (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))) using 1
    ring
  exact h1.deriv

lemma remainder_zero_deriv : deriv (remainderPotential V) 0 = 0 := by
  simp [hA.deriv_remainder_eq, hA.zero_deriv]

lemma second_deriv_remainder_eq (x : ℝ) :
    deriv (deriv (remainderPotential V)) x = deriv (deriv V) x - 1 := by
  have hfn : deriv (remainderPotential V) = fun y => deriv V y - y :=
    funext hA.deriv_remainder_eq
  rw [hfn]
  have h1 : HasDerivAt (fun y => deriv V y - y) (deriv (deriv V) x - 1) x :=
    (hA.differentiable_deriv_V.differentiableAt.hasDerivAt).sub (hasDerivAt_id x)
  exact h1.deriv

/-- Uniform bound on `|W''(x)|` (`eq:Frechet`, lines 280–285):
`|W''(x)| ≤ √(1 + K_high ^ 2)`. -/
lemma second_deriv_remainder_abs_bound (x : ℝ) :
    |deriv (deriv (remainderPotential V)) x| ≤ Real.sqrt (1 + K_high ^ 2) := by
  rw [hA.second_deriv_remainder_eq]
  obtain ⟨hl, hu⟩ := hA.second_deriv_bounds x
  have hpos : 0 < deriv (deriv V) x := lt_of_lt_of_le hA.K_low_pos hl
  have hsq : (deriv (deriv V) x - 1) ^ 2 ≤ 1 + K_high ^ 2 := by
    have h1 : (deriv (deriv V) x) ^ 2 ≤ K_high ^ 2 := by nlinarith
    nlinarith
  calc
    |deriv (deriv V) x - 1| = Real.sqrt ((deriv (deriv V) x - 1) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 + K_high ^ 2) := Real.sqrt_le_sqrt hsq

/-- Global Lipschitz bound for `W'` (`eq:Frechet`, line 285):
`|W'(x) - W'(y)| ≤ √(1 + K_high ^ 2) * |x - y|`. -/
lemma deriv_remainder_lipschitz :
    LipschitzWith (Real.toNNReal (Real.sqrt (1 + K_high ^ 2)))
      (deriv (remainderPotential V)) := by
  have hrem : ContDiff ℝ 2 (remainderPotential V) := hA.remainder_contDiff
  have hdiff : Differentiable ℝ (deriv (remainderPotential V)) :=
    (ContDiff.deriv' (n := 1) hrem).differentiable (by norm_num)
  refine lipschitzWith_of_nnNorm_deriv_le hdiff (fun x => ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact hA.second_deriv_remainder_abs_bound x

/-- Linear growth bound for `W'` (`eq:rangeN`, line 295):
`|W'(x)| ≤ √(1 + K_high ^ 2) * |x|`. -/
lemma deriv_remainder_abs_bound (x : ℝ) :
    |deriv (remainderPotential V) x| ≤ Real.sqrt (1 + K_high ^ 2) * |x| := by
  have h := hA.deriv_remainder_lipschitz.dist_le_mul x 0
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h
  simpa [Real.dist_eq, hA.remainder_zero_deriv] using h

/-- Hardened monotonicity / sign condition (`main.tex:101`): when `1 ≤ K_low`,
`W(x) ≥ 0` and `V'(x) * W'(x) ≥ 0` for all `x ∈ ℝ`. -/
lemma remainder_nonneg_and_same_sign_of_one_le_K_low (h1 : 1 ≤ K_low) (x : ℝ) :
    0 ≤ remainderPotential V x ∧ 0 ≤ deriv V x * deriv (remainderPotential V) x := by
  have hV : (1 / 2 : ℝ) * K_low * x ^ 2 ≤ V x := (hA.potential_bounds x).1
  have hW : 0 ≤ remainderPotential V x := by
    rw [remainderPotential_apply]
    nlinarith [sq_nonneg x]
  have hmul : K_low * x ^ 2 ≤ x * deriv V x := (hA.deriv_mul_self_bounds x).1
  rw [hA.deriv_remainder_eq]
  constructor
  · exact hW
  · have hsq : 0 ≤ (deriv V x - x) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg x]

end PotentialConditionAWith

/-- Classical `C^2` solution to the infinite-lattice discrete nonlinear Klein-Gordon system
(`eq:system`, lines 52–55). -/
def IsClassicalLatticeSolution (V : ℝ → ℝ) (κ : ℝ) (q : ℤ → ℝ → ℝ) : Prop :=
  ∀ n : ℤ, ContDiff ℝ 2 (q n) ∧
    ∀ t : ℝ, deriv (deriv (q n)) t =
      κ * discreteLaplacian (fun m => q m t) n - deriv V (q n t)

lemma isClassicalLatticeSolution_iff (V : ℝ → ℝ) (κ : ℝ) (q : ℤ → ℝ → ℝ) :
    IsClassicalLatticeSolution V κ q ↔
      ∀ n : ℤ, ContDiff ℝ 2 (q n) ∧
        ∀ t : ℝ, deriv (deriv (q n)) t =
          κ * discreteLaplacian (fun m => q m t) n - deriv V (q n t) :=
  Iff.rfl

/-- Equivalence between `eq:system` (`main.tex:53`) and the rewritten semilinear form `eq:ref1`
(`main.tex:162`): `q̈_n + q_n - κ (q_{n+1} - 2 q_n + q_{n-1}) = -W'(q_n)`. -/
theorem isClassicalLatticeSolution_iff_semilinear
    {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)
    (κ : ℝ) (q : ℤ → ℝ → ℝ) :
    IsClassicalLatticeSolution V κ q ↔
      ∀ n : ℤ, ContDiff ℝ 2 (q n) ∧
        ∀ t : ℝ, deriv (deriv (q n)) t + q n t -
          κ * discreteLaplacian (fun m => q m t) n =
          -deriv (remainderPotential V) (q n t) := by
  refine forall_congr' fun n => and_congr_right fun _ => forall_congr' fun t => ?_
  rw [hA.deriv_remainder_eq]
  constructor <;> intro h <;> linarith

/-- Coercivity of the Hamiltonian energy (`main.tex:320`): when `0 ≤ κ` and `V` satisfies
Condition **A**, every `q, p : lp (fun _ : ℤ => ℝ) 2` obeys
`(1 / 2) * K_low * ‖q‖ ^ 2 ≤ hamiltonianEnergy V κ q p`. -/
theorem hamiltonianEnergy_coercive
    {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)
    {κ : ℝ} (hκ : 0 ≤ κ) (q p : lp (fun _ : ℤ => ℝ) 2) :
    (1 / 2 : ℝ) * K_low * ‖q‖ ^ 2 ≤ hamiltonianEnergy V κ (fun n => q n) (fun n => p n) := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hq_sum : Summable (fun n : ℤ => (q n) ^ 2) := by
    have h := (lp.memℓp q).summable hp2
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hp_sum : Summable (fun n : ℤ => (p n) ^ 2) := by
    have h := (lp.memℓp p).summable hp2
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hq_shift : Summable (fun n : ℤ => (q (n + 1)) ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hq_sum
  have hdiff_sum : Summable (fun n : ℤ => (q (n + 1) - q n) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      ((hq_shift.add hq_sum).mul_left 2)
    nlinarith [sq_nonneg (q (n + 1) + q n)]
  have hV_sum : Summable (fun n : ℤ => V (q n)) := by
    refine Summable.of_nonneg_of_le (fun n => hA.nonneg _)
      (fun n => (hA.potential_bounds (q n)).2) (hq_sum.mul_left ((1 / 2 : ℝ) * K_high))
  have htot_sum : Summable (fun n : ℤ =>
      (1 / 2 : ℝ) * (p n) ^ 2 + V (q n) + (κ / 2 : ℝ) * (q (n + 1) - q n) ^ 2) :=
    ((hp_sum.mul_left (1 / 2 : ℝ)).add hV_sum).add (hdiff_sum.mul_left (κ / 2 : ℝ))
  have hnorm_sq : ‖q‖ ^ 2 = ∑' n : ℤ, (q n) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp2 q
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [hnorm_sq, hamiltonianEnergy_def, ← tsum_mul_left]
  refine (hq_sum.mul_left ((1 / 2 : ℝ) * K_low)).tsum_le_tsum (fun n => ?_) htot_sum
  have hp_nn : 0 ≤ (1 / 2 : ℝ) * (p n) ^ 2 := by positivity
  have hκ_nn : 0 ≤ (κ / 2 : ℝ) * (q (n + 1) - q n) ^ 2 := by positivity
  linarith [(hA.potential_bounds (q n)).1]

private lemma tendsto_Icc_neg_atTop :
    Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup Int.natAbs, fun N hN n hn => ?_⟩
  rw [Finset.mem_Icc]
  have hle : n.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hn
  have hleN : (n.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr (hle.trans hN)
  have h1 : -(n.natAbs : ℤ) ≤ n := by
    have hneg : -n ≤ ((-n).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at hneg
    omega
  have h2 : n ≤ (n.natAbs : ℤ) := Int.le_natAbs
  omega

private lemma sum_Icc_sub_pred (F : ℤ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (F n - F (n - 1))) =
      F (N : ℤ) - F (-((N : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    set A := Finset.Icc (-(k : ℤ)) (k : ℤ)
    have hhi_not : ((k : ℤ) + 1) ∉ A := by simp [A]
    have hlo_not : -((k : ℤ) + 1) ∉ insert ((k : ℤ) + 1) A := by
      simp only [Finset.mem_insert, A, Finset.mem_Icc]
      omega
    have hIcc : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) A) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, A]
      push_cast
      omega
    rw [hIcc, Finset.sum_insert hlo_not, Finset.sum_insert hhi_not, ih]
    push_cast
    have heq : (-((k : ℤ) + 1) - 1) = -((k : ℤ) + 1 + 1) := by ring
    have heq2 : ((k : ℤ) + 1 - 1) = (k : ℤ) := by ring
    rw [heq, heq2]
    ring

/-- Conservation of Hamiltonian energy (`main.tex:61, 319`): along any classical solution `q` of
`eq:system` with square-summable `(q, q̇)` at endpoints `a ≤ b` and square-summable time-integrated
norms on `[a, b]`, `hamiltonianEnergy V κ (fun n => q n b) (fun n => deriv (q n) b) =
hamiltonianEnergy V κ (fun n => q n a) (fun n => deriv (q n) a)`. -/
theorem hamiltonianEnergy_const
    {V : ℝ → ℝ} {K_low K_high : ℝ} (hA : PotentialConditionAWith V K_low K_high)
    {κ a b : ℝ} (hab : a ≤ b) {q : ℤ → ℝ → ℝ}
    (hq_sol : IsClassicalLatticeSolution V κ q)
    (hqa : Summable (fun n : ℤ => (q n a) ^ 2))
    (hqb : Summable (fun n : ℤ => (q n b) ^ 2))
    (hpa : Summable (fun n : ℤ => (deriv (q n) a) ^ 2))
    (hpb : Summable (fun n : ℤ => (deriv (q n) b) ^ 2))
    (hq_int : Summable (fun n : ℤ => ∫ s in a..b, (q n s) ^ 2))
    (hp_int : Summable (fun n : ℤ => ∫ s in a..b, (deriv (q n) s) ^ 2)) :
    hamiltonianEnergy V κ (fun n => q n b) (fun n => deriv (q n) b) =
      hamiltonianEnergy V κ (fun n => q n a) (fun n => deriv (q n) a) := by
  let e : ℤ → ℝ → ℝ := fun n s =>
    (1 / 2 : ℝ) * (deriv (q n) s) ^ 2 + V (q n s) + (κ / 2 : ℝ) * (q (n + 1) s - q n s) ^ 2
  let J : ℤ → ℝ → ℝ := fun n s => κ * (q (n + 1) s - q n s) * deriv (q (n + 1)) s
  let F : ℤ → ℝ := fun n => ∫ s in a..b, J n s
  have hc2 : ∀ n : ℤ, ContDiff ℝ 2 (q n) := fun n => (hq_sol n).1
  have hdiff : ∀ n : ℤ, Differentiable ℝ (q n) := fun n => (hc2 n).differentiable (by norm_num)
  have hc1' : ∀ n : ℤ, ContDiff ℝ 1 (deriv (q n)) := fun n => ContDiff.deriv' (n := 1) (hc2 n)
  have hdiff' : ∀ n : ℤ, Differentiable ℝ (deriv (q n)) :=
    fun n => (hc1' n).differentiable (by norm_num)
  have hJ_cont : ∀ n : ℤ, Continuous (J n) := fun n =>
    (continuous_const.mul ((hdiff (n + 1)).continuous.sub (hdiff n).continuous)).mul
      (hdiff' (n + 1)).continuous
  have hderiv_e : ∀ (n : ℤ) (s : ℝ), HasDerivAt (e n) (J n s - J (n - 1) s) s := by
    intro n s
    have hd1 : HasDerivAt (fun x => (1 / 2 : ℝ) * (deriv (q n) x) ^ 2)
        ((1 / 2 : ℝ) * (2 * deriv (q n) s ^ 1 * deriv (deriv (q n)) s)) s :=
      ((hasDerivAt_pow 2 (deriv (q n) s)).comp s
        (hdiff' n).differentiableAt.hasDerivAt).const_mul (1 / 2 : ℝ)
    have hdV : HasDerivAt (fun x => V (q n x)) (deriv V (q n s) * deriv (q n) s) s :=
      (hA.differentiable_V.differentiableAt.hasDerivAt).comp s
        (hdiff n).differentiableAt.hasDerivAt
    have hd_diff : HasDerivAt (fun x => (κ / 2 : ℝ) * (q (n + 1) x - q n x) ^ 2)
        ((κ / 2 : ℝ) * (2 * (q (n + 1) s - q n s) ^ 1 *
          (deriv (q (n + 1)) s - deriv (q n) s))) s :=
      ((hasDerivAt_pow 2 (q (n + 1) s - q n s)).comp s
        ((hdiff (n + 1)).differentiableAt.hasDerivAt.sub
          (hdiff n).differentiableAt.hasDerivAt)).const_mul (κ / 2 : ℝ)
    convert (hd1.add hdV).add hd_diff using 1
    have hode := (hq_sol n).2 s
    rw [discreteLaplacian_apply] at hode
    have hsub1 : (n - 1 + 1 : ℤ) = n := by omega
    simp only [J, hsub1, pow_one, hode]
    ring
  have he_sub : ∀ n : ℤ, e n b - e n a = F n - F (n - 1) := by
    intro n
    have hint : IntervalIntegrable (fun s => J n s - J (n - 1) s) MeasureTheory.volume a b :=
      ((hJ_cont n).sub (hJ_cont (n - 1))).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_e n s) hint
    rw [intervalIntegral.integral_sub ((hJ_cont n).intervalIntegrable a b)
      ((hJ_cont (n - 1)).intervalIntegrable a b)] at hftc
    exact hftc.symm
  have he_sum : ∀ {s : ℝ}, Summable (fun n : ℤ => (q n s) ^ 2) →
      Summable (fun n : ℤ => (deriv (q n) s) ^ 2) → Summable (fun n : ℤ => e n s) := by
    intro s hqs hps
    have hqs1 : Summable (fun n : ℤ => (q (n + 1) s) ^ 2) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr hqs
    have hbd : Summable (fun n : ℤ =>
        (1 / 2 : ℝ) * (deriv (q n) s) ^ 2 + (1 / 2 : ℝ) * K_high * (q n s) ^ 2 +
          |κ| * ((q (n + 1) s) ^ 2 + (q n s) ^ 2)) :=
      ((hps.mul_left (1 / 2 : ℝ)).add (hqs.mul_left ((1 / 2 : ℝ) * K_high))).add
        ((hqs1.add hqs).mul_left |κ|)
    refine hbd.of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs]
    have hV_nn : 0 ≤ V (q n s) := hA.nonneg _
    have hV_ub : V (q n s) ≤ (1 / 2 : ℝ) * K_high * (q n s) ^ 2 := (hA.potential_bounds _).2
    have hsq : (q (n + 1) s - q n s) ^ 2 ≤ 2 * ((q (n + 1) s) ^ 2 + (q n s) ^ 2) := by
      nlinarith [sq_nonneg (q (n + 1) s + q n s)]
    have htri : |e n s| ≤ |(1 / 2 : ℝ) * (deriv (q n) s) ^ 2| + |V (q n s)| +
        |(κ / 2 : ℝ) * (q (n + 1) s - q n s) ^ 2| := by
      dsimp only [e]
      linarith [abs_add_le ((1 / 2 : ℝ) * (deriv (q n) s) ^ 2 + V (q n s))
          ((κ / 2 : ℝ) * (q (n + 1) s - q n s) ^ 2),
        abs_add_le ((1 / 2 : ℝ) * (deriv (q n) s) ^ 2) (V (q n s))]
    calc
      |e n s| ≤ |(1 / 2 : ℝ) * (deriv (q n) s) ^ 2| + |V (q n s)| +
          |(κ / 2 : ℝ) * (q (n + 1) s - q n s) ^ 2| := htri
      _ = (1 / 2 : ℝ) * (deriv (q n) s) ^ 2 + V (q n s) +
          (|κ| / 2) * (q (n + 1) s - q n s) ^ 2 := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg hV_nn, abs_mul,
          abs_of_nonneg (sq_nonneg (q (n + 1) s - q n s)), abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (1 / 2 : ℝ) * (deriv (q n) s) ^ 2 + (1 / 2 : ℝ) * K_high * (q n s) ^ 2 +
          (|κ| / 2) * (2 * ((q (n + 1) s) ^ 2 + (q n s) ^ 2)) := by gcongr
      _ = (1 / 2 : ℝ) * (deriv (q n) s) ^ 2 + (1 / 2 : ℝ) * K_high * (q n s) ^ 2 +
          |κ| * ((q (n + 1) s) ^ 2 + (q n s) ^ 2) := by ring
  have hea_sum : Summable (fun n : ℤ => e n a) := he_sum hqa hpa
  have heb_sum : Summable (fun n : ℤ => e n b) := he_sum hqb hpb
  have hF_sum : Summable F := by
    have hq1_int : Summable (fun n : ℤ => ∫ s in a..b, (q (n + 1) s) ^ 2) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr hq_int
    have hp1_int : Summable (fun n : ℤ => ∫ s in a..b, (deriv (q (n + 1)) s) ^ 2) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr hp_int
    have hbd : Summable (fun n : ℤ => |κ| *
        ((∫ s in a..b, (q (n + 1) s) ^ 2) + (∫ s in a..b, (q n s) ^ 2) +
          (1 / 2 : ℝ) * (∫ s in a..b, (deriv (q (n + 1)) s) ^ 2))) :=
      ((hq1_int.add hq_int).add (hp1_int.mul_left (1 / 2 : ℝ))).mul_left |κ|
    refine hbd.of_norm_bounded fun n => ?_
    have hint_J : IntervalIntegrable (J n) MeasureTheory.volume a b :=
      (hJ_cont n).intervalIntegrable a b
    have hint_rhs : IntervalIntegrable (fun s => |κ| *
        ((q (n + 1) s) ^ 2 + (q n s) ^ 2 + (1 / 2 : ℝ) * (deriv (q (n + 1)) s) ^ 2))
        MeasureTheory.volume a b := by
      have hc_rhs : Continuous (fun s => |κ| *
          ((q (n + 1) s) ^ 2 + (q n s) ^ 2 + (1 / 2 : ℝ) * (deriv (q (n + 1)) s) ^ 2)) := by
        fun_prop
      exact hc_rhs.intervalIntegrable a b
    have hmono := intervalIntegral.integral_mono_on hab hint_J.abs hint_rhs fun s _ => by
      dsimp only [J]
      rw [abs_mul, abs_mul]
      have hsq : |(q (n + 1) s - q n s)| * |deriv (q (n + 1)) s| ≤
          (q (n + 1) s) ^ 2 + (q n s) ^ 2 + (1 / 2 : ℝ) * (deriv (q (n + 1)) s) ^ 2 := by
        have h1 : 2 * |(q (n + 1) s - q n s)| * |deriv (q (n + 1)) s| ≤
            (q (n + 1) s - q n s) ^ 2 + (deriv (q (n + 1)) s) ^ 2 := by
          nlinarith [sq_nonneg (|q (n + 1) s - q n s| - |deriv (q (n + 1)) s|),
            sq_abs (q (n + 1) s - q n s), sq_abs (deriv (q (n + 1)) s)]
        have h2 : (q (n + 1) s - q n s) ^ 2 ≤ 2 * ((q (n + 1) s) ^ 2 + (q n s) ^ 2) := by
          nlinarith [sq_nonneg (q (n + 1) s + q n s)]
        linarith
      calc
        |κ| * |q (n + 1) s - q n s| * |deriv (q (n + 1)) s|
            = |κ| * (|q (n + 1) s - q n s| * |deriv (q (n + 1)) s|) := by ring
        _ ≤ |κ| * ((q (n + 1) s) ^ 2 + (q n s) ^ 2 + (1 / 2 : ℝ) * (deriv (q (n + 1)) s) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg κ)
    have hint1 : IntervalIntegrable (fun s => (q (n + 1) s) ^ 2) MeasureTheory.volume a b :=
      ((hdiff (n + 1)).continuous.pow 2).intervalIntegrable a b
    have hint2 : IntervalIntegrable (fun s => (q n s) ^ 2) MeasureTheory.volume a b :=
      ((hdiff n).continuous.pow 2).intervalIntegrable a b
    have hint3 : IntervalIntegrable (fun s => (1 / 2 : ℝ) * (deriv (q (n + 1)) s) ^ 2)
        MeasureTheory.volume a b :=
      (((hdiff' (n + 1)).continuous.pow 2).const_mul (1 / 2 : ℝ)).intervalIntegrable a b
    have hrhs_eq :
        ∫ s in a..b, |κ| *
            ((q (n + 1) s) ^ 2 + (q n s) ^ 2 + (1 / 2 : ℝ) * (deriv (q (n + 1)) s) ^ 2) =
          |κ| * ((∫ s in a..b, (q (n + 1) s) ^ 2) + (∫ s in a..b, (q n s) ^ 2) +
            (1 / 2 : ℝ) * (∫ s in a..b, (deriv (q (n + 1)) s) ^ 2)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint1.add hint2) hint3,
        intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul]
    calc
      ‖F n‖ = |∫ s in a..b, J n s| := Real.norm_eq_abs _
      _ ≤ ∫ s in a..b, |J n s| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ _ := hmono
      _ = _ := hrhs_eq
  have hF_cof := hF_sum.tendsto_cofinite_zero
  have htend_seq : ∀ (f : ℕ → ℤ), Function.Injective f →
      Filter.Tendsto (fun N : ℕ => F (f N)) Filter.atTop (𝓝 0) := by
    intro f hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfin : {n : ℤ | F n ∉ Metric.ball 0 ε}.Finite :=
      Filter.eventually_cofinite.mp (hF_cof (Metric.ball_mem_nhds 0 hε))
    obtain ⟨N, hN⟩ := (hfin.preimage hf.injOn).bddAbove
    refine ⟨N + 1, fun k hk => ?_⟩
    by_contra hnot
    have hk_le : k ≤ N := hN hnot
    omega
  have hF_pos : Filter.Tendsto (fun N : ℕ => F (N : ℤ)) Filter.atTop (𝓝 0) :=
    htend_seq (fun N : ℕ => (N : ℤ)) (fun N₁ N₂ h => Nat.cast_injective h)
  have hF_neg : Filter.Tendsto (fun N : ℕ => F (-((N : ℤ) + 1))) Filter.atTop (𝓝 0) :=
    htend_seq (fun N : ℕ => -((N : ℤ) + 1))
      (fun N₁ N₂ h => Nat.cast_injective (by linarith : (N₁ : ℤ) = N₂))
  have hdiff_lim : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (e n b - e n a)) Filter.atTop (𝓝 0) := by
    have hfun : (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (e n b - e n a)) =
        fun N : ℕ => F (N : ℤ) - F (-((N : ℤ) + 1)) := by
      ext N
      simp_rw [he_sub]
      exact sum_Icc_sub_pred F N
    rw [hfun]
    simpa using hF_pos.sub hF_neg
  have ha_lim := hea_sum.hasSum.comp tendsto_Icc_neg_atTop
  have hb_lim := heb_sum.hasSum.comp tendsto_Icc_neg_atTop
  have hdiff_lim2 : Filter.Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (e n b - e n a))
      Filter.atTop (𝓝 ((∑' n : ℤ, e n b) - ∑' n : ℤ, e n a)) := by
    have hfun : (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (e n b - e n a)) =
        fun N : ℕ => (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), e n b) -
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), e n a := by
      ext N; rw [Finset.sum_sub_distrib]
    rw [hfun]
    exact hb_lim.sub ha_lim
  have heq_tsum := sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim2 hdiff_lim)
  simpa [hamiltonianEnergy_def, e] using heq_tsum

/-- Harmonic on-site potential `V(x) = (1 / 2) * x ^ 2` (`W ≡ 0`), which satisfies Condition **A**
with `K_low = 1 / 2` and `K_high = 2`. -/
@[expose] def harmonicPotential (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2

lemma harmonicPotential_conditionAWith :
    PotentialConditionAWith harmonicPotential (1 / 2) 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [harmonicPotential]
  · intro x; unfold harmonicPotential; positivity
  · unfold harmonicPotential; fun_prop
  · intro x
    have h1 : deriv harmonicPotential = fun y => y := by
      ext y
      unfold harmonicPotential
      convert ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)).deriv using 1
      ring
    have h2 : deriv (deriv harmonicPotential) = fun _ => (1 : ℝ) := by
      rw [h1]
      ext y
      exact (hasDerivAt_id y).deriv
    rw [h2]
    norm_num
  · simp [harmonicPotential]
  · unfold harmonicPotential
    convert ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).deriv using 1
    ring
  · have h1 : deriv harmonicPotential = fun y => y := by
      ext y
      unfold harmonicPotential
      convert ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)).deriv using 1
      ring
    rw [h1]
    exact (hasDerivAt_id (0 : ℝ)).deriv

lemma harmonicPotential_conditionA : PotentialConditionA harmonicPotential :=
  harmonicPotential_conditionAWith.toConditionA

/-- Strictly nonlinear smooth convex on-site potential
`V(x) = x ^ 2 + (1 / 2) * log (1 + x ^ 2) - x * arctan x`,
whose derivatives are `V'(x) = 2 * x - arctan x` and `V''(x) = 1 + x ^ 2 / (1 + x ^ 2)`.
It satisfies Condition **A** with `K_low = 1` and `K_high = 2` and `W' ≢ 0`. -/
def saturableConvexPotential (x : ℝ) : ℝ :=
  x ^ 2 + (1 / 2 : ℝ) * Real.log (1 + x ^ 2) - x * Real.arctan x

lemma deriv_saturableConvexPotential (x : ℝ) :
    deriv saturableConvexPotential x = 2 * x - Real.arctan x := by
  have h1 : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have hlog : HasDerivAt (fun y => (1 / 2 : ℝ) * Real.log (1 + y ^ 2))
      ((1 / 2 : ℝ) * ((2 * x) / (1 + x ^ 2))) x := by
    have inner : HasDerivAt (fun y => 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    simpa [div_eq_mul_inv] using (inner.log h1x).const_mul (1 / 2 : ℝ)
  have hatan : HasDerivAt (fun y => y * Real.arctan y)
      (1 * Real.arctan x + x * (1 / (1 + x ^ 2))) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_arctan x)
  have htot : HasDerivAt saturableConvexPotential (2 * x - Real.arctan x) x := by
    unfold saturableConvexPotential
    convert (h1.add hlog).sub hatan using 1
    field_simp
    ring
  exact htot.deriv

lemma second_deriv_saturableConvexPotential (x : ℝ) :
    deriv (deriv saturableConvexPotential) x = 1 + x ^ 2 / (1 + x ^ 2) := by
  rw [funext deriv_saturableConvexPotential]
  have h1 : HasDerivAt (fun y : ℝ => 2 * y - Real.arctan y) (2 - 1 / (1 + x ^ 2)) x := by
    have hmul : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    convert hmul.sub (Real.hasDerivAt_arctan x) using 1
    ring
  rw [h1.deriv]
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | xpos
  · simp
  · have hdiff : Differentiable ℝ (fun y : ℝ => y - Real.arctan y) :=
      differentiable_id.sub Real.differentiable_arctan
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y - Real.arctan y)
      (fun y : ℝ => 1 - 1 / (1 + y ^ 2)) xpos hdiff.continuous.continuousOn
      (fun y _ => (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y))
    simp only [sub_zero, Real.arctan_zero] at hc
    have h1c : 0 < 1 + c ^ 2 := by positivity
    have hderiv_nn : 0 ≤ 1 - 1 / (1 + c ^ 2) := by
      rw [sub_nonneg, div_le_one h1c]
      linarith [sq_nonneg c]
    rw [hc] at hderiv_nn
    have hnum : 0 ≤ x - Real.arctan x :=
      ((div_nonneg_iff.mp hderiv_nn).resolve_right (fun h => by linarith [h.2])).1
    linarith

lemma saturableConvexPotential_conditionAWith :
    PotentialConditionAWith saturableConvexPotential 1 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold saturableConvexPotential
    simp [Real.arctan_neg]
  · intro x
    have hlog : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg x])
    have hatan_le : x * Real.arctan x ≤ x ^ 2 := by
      rcases le_total 0 x with hx | hx
      · nlinarith [arctan_le_self_of_nonneg hx]
      · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
        have h1 : (-x) * Real.arctan (-x) ≤ (-x) ^ 2 := by
          nlinarith [arctan_le_self_of_nonneg hnx]
        simpa [Real.arctan_neg] using h1
    unfold saturableConvexPotential
    linarith
  · unfold saturableConvexPotential
    refine ((contDiff_id.pow 2).add (contDiff_const.mul ?_)).sub
      (contDiff_id.mul Real.contDiff_arctan)
    exact (contDiff_const.add (contDiff_id.pow 2)).log (fun x => by positivity)
  · intro x
    rw [second_deriv_saturableConvexPotential]
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hnn : 0 ≤ x ^ 2 / (1 + x ^ 2) := div_nonneg (sq_nonneg x) h1x.le
    have hle1 : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one h1x]
      linarith
    exact ⟨by linarith, by linarith⟩
  · simp [saturableConvexPotential]
  · simp [deriv_saturableConvexPotential]
  · simp [second_deriv_saturableConvexPotential]

lemma saturableConvexPotential_conditionA : PotentialConditionA saturableConvexPotential :=
  saturableConvexPotential_conditionAWith.toConditionA

lemma deriv_remainder_saturableConvexPotential (x : ℝ) :
    deriv (remainderPotential saturableConvexPotential) x = x - Real.arctan x := by
  rw [saturableConvexPotential_conditionAWith.deriv_remainder_eq,
    deriv_saturableConvexPotential]
  ring

lemma deriv_remainder_saturableConvexPotential_one_ne_zero :
    deriv (remainderPotential saturableConvexPotential) 1 ≠ 0 := by
  rw [deriv_remainder_saturableConvexPotential, Real.arctan_one]
  linarith [Real.pi_lt_four]

end

end

end Papers.arxiv_2011_09738
