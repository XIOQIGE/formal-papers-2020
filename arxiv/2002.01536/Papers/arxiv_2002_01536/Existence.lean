module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2002_01536.Defs

/-!
# Existence and Uniqueness of Switching Points (`arXiv:2002.01536`, Section 2)

Formalizes the existence, uniqueness, and total-mass invariance results of Mohamed Salman,
*"The utilization of total mass to determine the switching points in the symmetric boundary
control of a diffusion problem"*, `arXiv:2002.01536`, Section 2:

- Alternating exponential sums $E_n(k) = \sum_{j=0}^{2n} (-1)^j e^{\lambda_{2k+1}^2 t_j}$ and
  $O_n(k) = \sum_{j=0}^{2n+1} (-1)^{j+1} e^{\lambda_{2k+1}^2 t_j}$, their positivity, and their
  sharp exponential upper bounds.
- Closed-form series representations of the total mass $\mu(t)$ on even stages
  $[t_{2n}, t_{2n+1})$ and odd stages $[t_{2n+1}, t_{2n+2})$.
- Continuity, strict monotonicity/antitonicity, and asymptotic limits ($1$ and $0$) of the stage
  total-mass functions.
- Inductive existence and uniqueness of the strictly increasing switching sequence
  $0 = t_0 < t_1 < t_2 < \dots$, invariance $m \le \mu(t) \le M$ for all $t \ge t_1$, and
  uniqueness of the associated heat solution.
-/

public section

namespace Papers.arxiv_2002_01536

open scoped BigOperators ENNReal
open MeasureTheory Set Filter

/-! ### Alternating Exponential Sums -/

/-- Alternating exponential sum $\sum_{j=0}^{2n} (-1)^j e^{\lambda_{2k+1}^2 t_j}$ appearing in the
even-stage total mass formula. -/
noncomputable def evenAltExpSum (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 * n + 1), ((-1 : ℝ) ^ j) * Real.exp ((oddEigenval k) ^ 2 * t j)

/-- Alternating exponential sum $\sum_{j=0}^{2n+1} (-1)^{j+1} e^{\lambda_{2k+1}^2 t_j}$ appearing
in the odd-stage total mass formula. -/
noncomputable def oddAltExpSum (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 * n + 2), ((-1 : ℝ) ^ (j + 1)) * Real.exp ((oddEigenval k) ^ 2 * t j)

lemma evenAltExpSum_def (t : ℕ → ℝ) (n k : ℕ) :
    evenAltExpSum t n k =
      ∑ j ∈ Finset.range (2 * n + 1), ((-1 : ℝ) ^ j) * Real.exp ((oddEigenval k) ^ 2 * t j) := by
  unfold evenAltExpSum; rfl

lemma oddAltExpSum_def (t : ℕ → ℝ) (n k : ℕ) :
    oddAltExpSum t n k =
      ∑ j ∈ Finset.range (2 * n + 2),
        ((-1 : ℝ) ^ (j + 1)) * Real.exp ((oddEigenval k) ^ 2 * t j) := by
  unfold oddAltExpSum; rfl

@[simp]
lemma evenAltExpSum_zero (t : ℕ → ℝ) (k : ℕ) :
    evenAltExpSum t 0 k = Real.exp ((oddEigenval k) ^ 2 * t 0) := by
  simp [evenAltExpSum]

lemma oddAltExpSum_eq_sub (t : ℕ → ℝ) (n k : ℕ) :
    oddAltExpSum t n k =
      Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) - evenAltExpSum t n k := by
  unfold oddAltExpSum evenAltExpSum
  rw [Finset.sum_range_succ]
  have hneg : ∑ x ∈ Finset.range (2 * n + 1),
      ((-1 : ℝ) ^ (x + 1)) * Real.exp ((oddEigenval k) ^ 2 * t x) =
      -∑ x ∈ Finset.range (2 * n + 1),
        ((-1 : ℝ) ^ x) * Real.exp ((oddEigenval k) ^ 2 * t x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
  have hsign : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]; norm_num
  rw [hneg, hsign]
  ring

lemma evenAltExpSum_succ (t : ℕ → ℝ) (n k : ℕ) :
    evenAltExpSum t (n + 1) k =
      Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) - oddAltExpSum t n k := by
  unfold evenAltExpSum oddAltExpSum
  have hrange : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
  rw [hrange, Finset.sum_range_succ]
  have hneg : ∑ x ∈ Finset.range (2 * n + 2),
      ((-1 : ℝ) ^ x) * Real.exp ((oddEigenval k) ^ 2 * t x) =
      -∑ x ∈ Finset.range (2 * n + 2),
        ((-1 : ℝ) ^ (x + 1)) * Real.exp ((oddEigenval k) ^ 2 * t x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring
  have hsign : (-1 : ℝ) ^ (2 * n + 2) = 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num
  rw [hneg, hsign]
  linarith

lemma evenAltExpSum_succ_eq_add (t : ℕ → ℝ) (n k : ℕ) :
    evenAltExpSum t (n + 1) k =
      evenAltExpSum t n k +
        (Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) -
          Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1))) := by
  rw [evenAltExpSum_succ, oddAltExpSum_eq_sub]; ring

lemma oddAltExpSum_succ_eq_add (t : ℕ → ℝ) (n k : ℕ) :
    oddAltExpSum t (n + 1) k =
      oddAltExpSum t n k +
        (Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 3)) -
          Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2))) := by
  rw [oddAltExpSum_eq_sub, evenAltExpSum_succ, show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  ring

/-- For a strictly increasing sequence with $t_0 = 0$, $E_n(k) \ge 1$. -/
theorem one_le_evenAltExpSum {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n k : ℕ) :
    1 ≤ evenAltExpSum t n k := by
  induction n with
  | zero => simp [ht0]
  | succ n ih =>
    rw [evenAltExpSum_succ_eq_add]
    have hlt : t (2 * n + 1) < t (2 * n + 2) := ht (by omega)
    have hexp : Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) <
        Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt (oddEigenval_sq_pos k))
    linarith

/-- Positivity of the even alternating exponential sum $E_n(k) > 0$. -/
theorem evenAltExpSum_pos {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n k : ℕ) :
    0 < evenAltExpSum t n k :=
  lt_of_lt_of_le zero_lt_one (one_le_evenAltExpSum ht0 ht n k)

/-- Positivity of the odd alternating exponential sum $O_n(k) > 0$. -/
theorem oddAltExpSum_pos {t : ℕ → ℝ} (ht : StrictMono t) (n k : ℕ) :
    0 < oddAltExpSum t n k := by
  induction n with
  | zero =>
    rw [oddAltExpSum_eq_sub, evenAltExpSum_zero]
    have hlt : t 0 < t (2 * 0 + 1) := ht (by omega)
    have hexp : Real.exp ((oddEigenval k) ^ 2 * t 0) <
        Real.exp ((oddEigenval k) ^ 2 * t (2 * 0 + 1)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt (oddEigenval_sq_pos k))
    linarith
  | succ n ih =>
    rw [oddAltExpSum_succ_eq_add]
    have hlt : t (2 * n + 2) < t (2 * n + 3) := ht (by omega)
    have hexp : Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) <
        Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 3)) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt (oddEigenval_sq_pos k))
    linarith

/-- Upper bound $E_n(k) \le e^{\lambda_{2k+1}^2 t_{2n}}$. -/
theorem evenAltExpSum_le_exp {t : ℕ → ℝ} (ht : StrictMono t) (n k : ℕ) :
    evenAltExpSum t n k ≤ Real.exp ((oddEigenval k) ^ 2 * t (2 * n)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [evenAltExpSum_succ, show 2 * (n + 1) = 2 * n + 2 by ring]
    linarith [oddAltExpSum_pos ht n k]

/-- Upper bound $O_n(k) \le e^{\lambda_{2k+1}^2 t_{2n+1}}$. -/
theorem oddAltExpSum_le_exp {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n k : ℕ) :
    oddAltExpSum t n k ≤ Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) := by
  rw [oddAltExpSum_eq_sub]
  linarith [evenAltExpSum_pos ht0 ht n k]

lemma evenAltExpSum_congr {t₁ t₂ : ℕ → ℝ} {n : ℕ} (h : ∀ j ≤ 2 * n, t₁ j = t₂ j) (k : ℕ) :
    evenAltExpSum t₁ n k = evenAltExpSum t₂ n k := by
  unfold evenAltExpSum
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

lemma oddAltExpSum_congr {t₁ t₂ : ℕ → ℝ} {n : ℕ} (h : ∀ j ≤ 2 * n + 1, t₁ j = t₂ j) (k : ℕ) :
    oddAltExpSum t₁ n k = oddAltExpSum t₂ n k := by
  unfold oddAltExpSum
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-! ### Closed-Form Stage Total Mass Formulas -/

/-- Closed-form series expression for the normalized total mass on the $n$-th active stage
$[t_{2n}, t_{2n+1}]$. -/
noncomputable def evenStageMass (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  8 * ∑' k : ℕ, (1 / (oddEigenval k) ^ 2) *
    (1 - Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k)

/-- Closed-form series expression for the normalized total mass on the $n$-th inactive stage
$[t_{2n+1}, t_{2n+2}]$. -/
noncomputable def oddStageMass (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  8 * ∑' k : ℕ, (Real.exp (-(oddEigenval k) ^ 2 * τ) / (oddEigenval k) ^ 2) *
    oddAltExpSum t n k

lemma evenStageMass_def (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    evenStageMass t n τ = 8 * ∑' k : ℕ, (1 / (oddEigenval k) ^ 2) *
      (1 - Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k) := by
  unfold evenStageMass; rfl

lemma oddStageMass_def (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) :
    oddStageMass t n τ =
      8 * ∑' k : ℕ, (Real.exp (-(oddEigenval k) ^ 2 * τ) / (oddEigenval k) ^ 2) *
        oddAltExpSum t n k := by
  unfold oddStageMass; rfl

lemma evenStageMass_congr {t₁ t₂ : ℕ → ℝ} {n : ℕ} (h : ∀ j ≤ 2 * n, t₁ j = t₂ j) (τ : ℝ) :
    evenStageMass t₁ n τ = evenStageMass t₂ n τ := by
  unfold evenStageMass
  congr 1
  exact tsum_congr fun k => by rw [evenAltExpSum_congr h k]

lemma oddStageMass_congr {t₁ t₂ : ℕ → ℝ} {n : ℕ} (h : ∀ j ≤ 2 * n + 1, t₁ j = t₂ j) (τ : ℝ) :
    oddStageMass t₁ n τ = oddStageMass t₂ n τ := by
  unfold oddStageMass
  congr 1
  exact tsum_congr fun k => by rw [oddAltExpSum_congr h k]

lemma evenStageMass_zero_at_zero {t : ℕ → ℝ} (ht0 : t 0 = 0) :
    evenStageMass t 0 (t 0) = 0 := by
  unfold evenStageMass
  simp [ht0]

lemma oddStageMass_eq_evenStageMass_at_odd (t : ℕ → ℝ) (n : ℕ) :
    oddStageMass t n (t (2 * n + 1)) = evenStageMass t n (t (2 * n + 1)) := by
  unfold oddStageMass evenStageMass
  congr 1
  refine tsum_congr fun k => ?_
  rw [oddAltExpSum_eq_sub]
  have hexp : Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 1)) *
      Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 1)) / (oddEigenval k) ^ 2 *
        (Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) - evenAltExpSum t n k)
      = (1 / (oddEigenval k) ^ 2) *
          (Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 1)) *
            Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) -
          Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 1)) * evenAltExpSum t n k) := by ring
    _ = (1 / (oddEigenval k) ^ 2) *
          (1 - Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 1)) * evenAltExpSum t n k) := by
        rw [hexp]

lemma evenStageMass_succ_eq_oddStageMass_at_even (t : ℕ → ℝ) (n : ℕ) :
    evenStageMass t (n + 1) (t (2 * n + 2)) = oddStageMass t n (t (2 * n + 2)) := by
  unfold evenStageMass oddStageMass
  congr 1
  refine tsum_congr fun k => ?_
  rw [evenAltExpSum_succ]
  have hexp : Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 2)) *
      Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    (1 / (oddEigenval k) ^ 2) *
        (1 - Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 2)) *
          (Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) - oddAltExpSum t n k))
      = (1 / (oddEigenval k) ^ 2) *
          (1 - Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 2)) *
            Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) +
          Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 2)) * oddAltExpSum t n k) := by ring
    _ = (Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 2)) / (oddEigenval k) ^ 2) *
          oddAltExpSum t n k := by
        rw [hexp]; ring

private lemma integral_exp_oddEigenval_sub {a b τ : ℝ} (k : ℕ) :
    ∫ s in a..b, Real.exp (-(oddEigenval k) ^ 2 * (τ - s)) =
      (1 / (oddEigenval k) ^ 2) *
        (Real.exp (-(oddEigenval k) ^ 2 * (τ - b)) -
          Real.exp (-(oddEigenval k) ^ 2 * (τ - a))) := by
  have hne : (oddEigenval k) ^ 2 ≠ 0 := (oddEigenval_sq_pos k).ne'
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt
        (fun y => (1 / (oddEigenval k) ^ 2) * Real.exp (-(oddEigenval k) ^ 2 * (τ - y)))
        (Real.exp (-(oddEigenval k) ^ 2 * (τ - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun y => -(oddEigenval k) ^ 2 * (τ - y))
        ((oddEigenval k) ^ 2) s := by
      have hlin : HasDerivAt (fun y => -(oddEigenval k) ^ 2 * τ + (oddEigenval k) ^ 2 * y)
          (0 + (oddEigenval k) ^ 2 * 1) s :=
        (hasDerivAt_const s _).add ((hasDerivAt_id s).const_mul _)
      convert hlin using 1
      · ext y; ring
      · ring
    have h2 : HasDerivAt (fun y => Real.exp (-(oddEigenval k) ^ 2 * (τ - y)))
        (Real.exp (-(oddEigenval k) ^ 2 * (τ - s)) * (oddEigenval k) ^ 2) s :=
      (Real.hasDerivAt_exp _).comp s h1
    convert h2.const_mul (1 / (oddEigenval k) ^ 2) using 1
    field_simp
    exact (div_self (oddEigenval_ne_zero k)).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private lemma summable_norm_exp_oddEigenval_sub {a b τ : ℝ} (hab : a ≤ b) (hbτ : b ≤ τ) :
    Summable (fun k : ℕ => ∫ s in Ioc a b, ‖Real.exp (-(oddEigenval k) ^ 2 * (τ - s))‖) := by
  refine Summable.of_nonneg_of_le
    (fun k => integral_nonneg fun _ => norm_nonneg _)
    (fun k => ?_) summable_inv_oddEigenval_sq
  have hnorm_eq : ∫ s in Ioc a b, ‖Real.exp (-(oddEigenval k) ^ 2 * (τ - s))‖ =
      ∫ s in a..b, Real.exp (-(oddEigenval k) ^ 2 * (τ - s)) := by
    rw [intervalIntegral.integral_of_le hab]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hnorm_eq, integral_exp_oddEigenval_sub k]
  have hexp_le : Real.exp (-(oddEigenval k) ^ 2 * (τ - b)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [oddEigenval_sq_pos k]
  have hexp_nonneg : 0 ≤ Real.exp (-(oddEigenval k) ^ 2 * (τ - a)) := Real.exp_nonneg _
  have hinv_nonneg : 0 ≤ 1 / (oddEigenval k) ^ 2 := by positivity
  nlinarith

private lemma hasSum_integral_exp_oddEigenval_sub {a b τ : ℝ} (hab : a ≤ b) (hbτ : b ≤ τ) :
    HasSum
      (fun k : ℕ => ∫ s in Ioc a b, Real.exp (-(oddEigenval k) ^ 2 * (τ - s)))
      (∫ s in Ioc a b, ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (τ - s))) :=
  hasSum_integral_of_summable_integral_norm
    (fun _ => (Continuous.intervalIntegrable (by fun_prop) a b).1)
    (summable_norm_exp_oddEigenval_sub hab hbτ)

private lemma Ioc_ae_eq_Ioo_real (a b : ℝ) : (Ioc a b : Set ℝ) =ᵐ[volume] Ioo a b := by
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun s ⟨h1, h2⟩ => ?_) (measure_singleton b)
    simp only [mem_Ioc, mem_Ioo, not_and_or, not_lt] at h1 h2
    rcases h2 with h | h
    · linarith
    · exact le_antisymm h1.2 h
  · exact measure_mono_null (fun s ⟨h1, h2⟩ => absurd (Ioo_subset_Ioc_self h1) h2)
      (measure_singleton b)

private lemma integrableOn_massKernel_sub {a b τ : ℝ} (hab : a ≤ b) (hbτ : b ≤ τ) :
    IntegrableOn (fun s => massKernel (τ - s)) (Ioc a b) := by
  unfold IntegrableOn
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Ioo_real a b)]
  have hmeas : Measurable (fun s => ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (τ - s))) :=
    Measurable.tsum fun _ => by fun_prop
  have hfin : HasFiniteIntegral (fun s => ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (τ - s)))
      (volume.restrict (Ioo a b)) := by
    unfold HasFiniteIntegral
    have hnorm : ∀ᵐ s ∂(volume.restrict (Ioo a b)),
        ‖∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (τ - s))‖ₑ =
          ∑' k : ℕ, ‖Real.exp (-(oddEigenval k) ^ 2 * (τ - s))‖ₑ := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_)
      have hpos : 0 < τ - s := sub_pos.mpr (lt_of_lt_of_le hs.2 hbτ)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) (summable_oddExp hpos)]
      exact tsum_congr fun k => by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [lintegral_congr_ae hnorm,
      lintegral_tsum fun _ => (by fun_prop : Measurable _).eNorm.aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ s in Ioo a b, ‖Real.exp (-(oddEigenval k) ^ 2 * (τ - s))‖ₑ =
          ENNReal.ofReal (∫ s in Ioc a b, ‖Real.exp (-(oddEigenval k) ^ 2 * (τ - s))‖) := by
      intro k
      rw [Measure.restrict_congr_set (Ioc_ae_eq_Ioo_real a b).symm]
      exact lintegral_coe_eq_integral _ (Continuous.intervalIntegrable (by fun_prop) a b).1.norm
    rw [funext hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (summable_norm_exp_oddEigenval_sub hab hbτ)]
    exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun s => 8 * ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (τ - s)))
      (Ioo a b) :=
    Integrable.const_mul ⟨hmeas.aestronglyMeasurable, hfin⟩ 8
  refine hint.congr_fun (fun s _ => ?_) measurableSet_Ioo
  rw [massKernel_def]

private lemma integral_massKernel_sub {a b τ : ℝ} (hab : a ≤ b) (hbτ : b ≤ τ) :
    ∫ s in a..b, massKernel (τ - s) =
      8 * ∑' k : ℕ, (1 / (oddEigenval k) ^ 2) *
        (Real.exp (-(oddEigenval k) ^ 2 * (τ - b)) -
          Real.exp (-(oddEigenval k) ^ 2 * (τ - a))) := by
  rw [intervalIntegral.integral_of_le hab]
  have hcongr : ∫ s in Ioc a b, massKernel (τ - s) =
      ∫ s in Ioc a b, 8 * ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (τ - s)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [massKernel_def]
  rw [hcongr, integral_const_mul, ← (hasSum_integral_exp_oddEigenval_sub hab hbτ).tsum_eq]
  congr 1
  refine tsum_congr fun k => ?_
  rw [← intervalIntegral.integral_of_le hab, integral_exp_oddEigenval_sub k]

private lemma ae_mem_Ico_of_Ioc (a b : ℝ) :
    ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ico a b := by
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  have hnull : volume ({b} : Set ℝ) = 0 := measure_singleton b
  filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs hmem
  exact ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩

private lemma intervalIntegrable_of_unit_eq_one {t : ℕ → ℝ} {a b τ : ℝ}
    (hab : a ≤ b) (hbτ : b ≤ τ) (hctrl : ∀ s ∈ Ico a b, unitSwitchingControl t s = 1) :
    IntervalIntegrable (fun s => massKernel (τ - s) * unitSwitchingControl t s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_massKernel_sub hab hbτ).congr ?_
  filter_upwards [ae_mem_Ico_of_Ioc a b] with s hs
  rw [hctrl s hs, mul_one]

private lemma intervalIntegrable_of_unit_eq_zero {t : ℕ → ℝ} {a b τ : ℝ}
    (hab : a ≤ b) (hctrl : ∀ s ∈ Ico a b, unitSwitchingControl t s = 0) :
    IntervalIntegrable (fun s => massKernel (τ - s) * unitSwitchingControl t s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc a b) volume).congr ?_
  filter_upwards [ae_mem_Ico_of_Ioc a b] with s hs
  rw [hctrl s hs, mul_zero]

private lemma integral_of_unit_eq_one {t : ℕ → ℝ} {a b τ : ℝ}
    (hab : a ≤ b) (hctrl : ∀ s ∈ Ico a b, unitSwitchingControl t s = 1) :
    ∫ s in a..b, massKernel (τ - s) * unitSwitchingControl t s =
      ∫ s in a..b, massKernel (τ - s) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_mem_Ico_of_Ioc a b)] with s hs hmem
  rw [hctrl s (hs hmem), mul_one]

private lemma integral_of_unit_eq_zero {t : ℕ → ℝ} {a b τ : ℝ}
    (hab : a ≤ b) (hctrl : ∀ s ∈ Ico a b, unitSwitchingControl t s = 0) :
    ∫ s in a..b, massKernel (τ - s) * unitSwitchingControl t s = 0 := by
  have hzero : ∫ _s in Ioc a b, (0 : ℝ) = 0 := by
    simp only [integral_const, smul_eq_mul, mul_zero]
  rw [intervalIntegral.integral_of_le hab, ← hzero]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_mem_Ico_of_Ioc a b)] with s hs hmem
  rw [hctrl s (hs hmem), mul_zero]

private lemma unitSwitchingControl_eq (t : ℕ → ℝ) (s : ℝ) :
    unitSwitchingControl t s = switchingControl 1 t s := by
  rw [← one_mul (unitSwitchingControl t s), ← switchingControl_eq_u₀_mul_unit]

private lemma unitSwitchingControl_of_even_stage {t : ℕ → ℝ} {n : ℕ} {s : ℝ}
    (h1 : t (2 * n) ≤ s) (h2 : s < t (2 * n + 1)) :
    unitSwitchingControl t s = 1 := by
  rw [unitSwitchingControl_eq]
  exact switchingControl_of_even_stage h1 h2

private lemma unitSwitchingControl_of_odd_stage {t : ℕ → ℝ} (ht : StrictMono t)
    {n : ℕ} {s : ℝ} (h1 : t (2 * n + 1) ≤ s) (h2 : s < t (2 * n + 2)) :
    unitSwitchingControl t s = 0 := by
  rw [unitSwitchingControl_eq]
  exact switchingControl_of_odd_stage ht h1 h2

private lemma intervalIntegrable_massKernel_unit_to_odd {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht : StrictMono t) (n : ℕ) {τ : ℝ} (hτ : t (2 * n + 1) ≤ τ) :
    IntervalIntegrable
      (fun s => massKernel (τ - s) * unitSwitchingControl t s) volume 0 (t (2 * n + 1)) := by
  induction n with
  | zero =>
    have ht1 : (0 : ℝ) ≤ t 1 := ht0 ▸ ht.monotone (Nat.zero_le 1)
    simpa using intervalIntegrable_of_unit_eq_one ht1 hτ
      (fun s hs => unitSwitchingControl_of_even_stage (n := 0) (ht0.symm ▸ hs.1) hs.2)
  | succ n ih =>
    have h2n1_le_2n2 : t (2 * n + 1) ≤ t (2 * n + 2) := ht.monotone (by omega)
    have h2n2_le_2n3 : t (2 * n + 2) ≤ t (2 * (n + 1) + 1) := ht.monotone (by omega)
    have h2n1_le_τ : t (2 * n + 1) ≤ τ := le_trans (le_trans h2n1_le_2n2 h2n2_le_2n3) hτ
    refine (ih h2n1_le_τ).trans ((intervalIntegrable_of_unit_eq_zero h2n1_le_2n2
      (fun s hs => unitSwitchingControl_of_odd_stage ht hs.1 hs.2)).trans
      (intervalIntegrable_of_unit_eq_one h2n2_le_2n3 hτ (fun s hs => ?_)))
    have heq : 2 * (n + 1) = 2 * n + 2 := by ring
    exact unitSwitchingControl_of_even_stage (heq ▸ hs.1) hs.2

private lemma summable_oddStage_mul {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {τ : ℝ} (hτ : t (2 * n + 1) ≤ τ) :
    Summable (fun k : ℕ =>
      (Real.exp (-(oddEigenval k) ^ 2 * τ) / (oddEigenval k) ^ 2) * oddAltExpSum t n k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (div_nonneg (Real.exp_nonneg _)
    (sq_nonneg _)) (oddAltExpSum_pos ht n k).le) (fun k => ?_) summable_inv_oddEigenval_sq
  have hle := oddAltExpSum_le_exp ht0 ht n k
  have hexp_le : Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) ≤
      Real.exp ((oddEigenval k) ^ 2 * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ (sq_nonneg _))
  have hprod : Real.exp (-(oddEigenval k) ^ 2 * τ) * oddAltExpSum t n k ≤ 1 := by
    calc Real.exp (-(oddEigenval k) ^ 2 * τ) * oddAltExpSum t n k
        ≤ Real.exp (-(oddEigenval k) ^ 2 * τ) * Real.exp ((oddEigenval k) ^ 2 * τ) :=
          mul_le_mul_of_nonneg_left (le_trans hle hexp_le) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-(oddEigenval k) ^ 2 * τ) / (oddEigenval k) ^ 2 * oddAltExpSum t n k
      = (1 / (oddEigenval k) ^ 2) *
          (Real.exp (-(oddEigenval k) ^ 2 * τ) * oddAltExpSum t n k) := by ring
    _ ≤ (1 / (oddEigenval k) ^ 2) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 1 / (oddEigenval k) ^ 2 := mul_one _

private lemma integral_massKernel_unit_to_odd {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {τ : ℝ} (hτ : t (2 * n + 1) ≤ τ) :
    ∫ s in (0 : ℝ)..(t (2 * n + 1)), massKernel (τ - s) * unitSwitchingControl t s =
      oddStageMass t n τ := by
  induction n with
  | zero =>
    have ht1 : t 0 ≤ t 1 := ht.monotone (Nat.zero_le 1)
    have hcongr : ∫ s in (0 : ℝ)..(t 1), massKernel (τ - s) * unitSwitchingControl t s =
        ∫ s in (0 : ℝ)..(t 1), massKernel (τ - s) :=
      integral_of_unit_eq_one (ht0 ▸ ht1)
        (fun s hs => unitSwitchingControl_of_even_stage (n := 0) (ht0.symm ▸ hs.1) hs.2)
    simp only [Nat.mul_zero, Nat.zero_add] at hcongr ⊢
    rw [hcongr, integral_massKernel_sub (ht0 ▸ ht1) hτ, oddStageMass_def]
    congr 1
    refine tsum_congr fun k => ?_
    rw [oddAltExpSum_eq_sub, evenAltExpSum_zero, ht0]
    have h1 : Real.exp (-(oddEigenval k) ^ 2 * (τ - t 1)) =
        Real.exp (-(oddEigenval k) ^ 2 * τ) * Real.exp ((oddEigenval k) ^ 2 * t 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have h0 : Real.exp (-(oddEigenval k) ^ 2 * (τ - 0)) =
        Real.exp (-(oddEigenval k) ^ 2 * τ) * Real.exp ((oddEigenval k) ^ 2 * 0) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h0]; ring
  | succ n ih =>
    have h2n1_le_2n2 : t (2 * n + 1) ≤ t (2 * n + 2) := ht.monotone (by omega)
    have h2n2_le_2n3 : t (2 * n + 2) ≤ t (2 * (n + 1) + 1) := ht.monotone (by omega)
    have h2n1_le_τ : t (2 * n + 1) ≤ τ := le_trans (le_trans h2n1_le_2n2 h2n2_le_2n3) hτ
    have hint1 := intervalIntegrable_massKernel_unit_to_odd ht0 ht n h2n1_le_τ
    have hint2 := intervalIntegrable_of_unit_eq_zero (t := t) (τ := τ) h2n1_le_2n2
      (fun s hs => unitSwitchingControl_of_odd_stage ht hs.1 hs.2)
    have hint3 : IntervalIntegrable
        (fun s => massKernel (τ - s) * unitSwitchingControl t s) volume
        (t (2 * n + 2)) (t (2 * (n + 1) + 1)) := by
      refine intervalIntegrable_of_unit_eq_one h2n2_le_2n3 hτ fun s hs => ?_
      have heq : 2 * (n + 1) = 2 * n + 2 := by ring
      exact unitSwitchingControl_of_even_stage (heq ▸ hs.1) hs.2
    have hsplit1 : ∫ s in (0 : ℝ)..(t (2 * (n + 1) + 1)),
        massKernel (τ - s) * unitSwitchingControl t s =
        (∫ s in (0 : ℝ)..(t (2 * n + 1)), massKernel (τ - s) * unitSwitchingControl t s) +
          ∫ s in (t (2 * n + 1))..(t (2 * (n + 1) + 1)),
            massKernel (τ - s) * unitSwitchingControl t s :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 (hint2.trans hint3)).symm
    have hsplit2 : ∫ s in (t (2 * n + 1))..(t (2 * (n + 1) + 1)),
        massKernel (τ - s) * unitSwitchingControl t s =
        (∫ s in (t (2 * n + 1))..(t (2 * n + 2)),
          massKernel (τ - s) * unitSwitchingControl t s) +
        ∫ s in (t (2 * n + 2))..(t (2 * (n + 1) + 1)),
          massKernel (τ - s) * unitSwitchingControl t s :=
      (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
    have hodd_zero : ∫ s in (t (2 * n + 1))..(t (2 * n + 2)),
        massKernel (τ - s) * unitSwitchingControl t s = 0 :=
      integral_of_unit_eq_zero h2n1_le_2n2
        (fun s hs => unitSwitchingControl_of_odd_stage ht hs.1 hs.2)
    have heven_one : ∫ s in (t (2 * n + 2))..(t (2 * (n + 1) + 1)),
        massKernel (τ - s) * unitSwitchingControl t s =
        ∫ s in (t (2 * n + 2))..(t (2 * (n + 1) + 1)), massKernel (τ - s) := by
      refine integral_of_unit_eq_one h2n2_le_2n3 fun s hs => ?_
      have heq : 2 * (n + 1) = 2 * n + 2 := by ring
      exact unitSwitchingControl_of_even_stage (heq ▸ hs.1) hs.2
    rw [hsplit1, hsplit2, ih h2n1_le_τ, hodd_zero, zero_add, heven_one,
      integral_massKernel_sub h2n2_le_2n3 hτ, oddStageMass_def, oddStageMass_def,
      ← mul_add, ← (Summable.tsum_add (summable_oddStage_mul ht0 ht n h2n1_le_τ) ?_)]
    · congr 1; refine tsum_congr fun k => ?_
      rw [oddAltExpSum_succ_eq_add]
      have ha : Real.exp (-(oddEigenval k) ^ 2 * (τ - t (2 * (n + 1) + 1))) =
          Real.exp (-(oddEigenval k) ^ 2 * τ) *
            Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 3)) := by
        rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, ← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-(oddEigenval k) ^ 2 * (τ - t (2 * n + 2))) =
          Real.exp (-(oddEigenval k) ^ 2 * τ) *
            Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [ha, hb]; ring
    · refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_inv_oddEigenval_sq
      · exact mul_nonneg (by positivity) (sub_nonneg.mpr
          (Real.exp_le_exp.mpr (by nlinarith [oddEigenval_sq_pos k])))
      · have hexp_le : Real.exp (-(oddEigenval k) ^ 2 * (τ - t (2 * (n + 1) + 1))) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [oddEigenval_sq_pos k]
        have hexp_nonneg : 0 ≤ Real.exp (-(oddEigenval k) ^ 2 * (τ - t (2 * n + 2))) :=
          Real.exp_nonneg _
        have hinv : 0 ≤ 1 / (oddEigenval k) ^ 2 := by positivity
        nlinarith

/-- Total mass under the normalized switching control on an active stage $[t_{2n}, \tau]$ where
$\phi \equiv 1$ on $[t_{2n}, \tau)$. -/
theorem totalMass_unit_eq_evenStageMass {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {τ : ℝ} (hτ : t (2 * n) ≤ τ)
    (hctrl : ∀ s ∈ Ico (t (2 * n)) τ, unitSwitchingControl t s = 1) :
    totalMass (unitSwitchingControl t) τ = evenStageMass t n τ := by
  rw [totalMass_def]
  have htail := integral_of_unit_eq_one (t := t) (τ := τ) hτ hctrl
  cases n with
  | zero =>
    have ht_zero : t (2 * 0) = 0 := by simpa using ht0
    rw [ht_zero] at htail hτ
    rw [htail, integral_massKernel_sub hτ le_rfl, evenStageMass_def]
    congr 1; refine tsum_congr fun k => ?_
    have h0 : evenAltExpSum t 0 k = 1 := by
      rw [evenAltExpSum_zero, ht0, mul_zero, Real.exp_zero]
    simp only [sub_zero, sub_self, mul_zero, Real.exp_zero, h0, mul_one]
  | succ m =>
    have h2m1_le_2m2 : t (2 * m + 1) ≤ t (2 * (m + 1)) := ht.monotone (by omega)
    have h2m1_le_τ : t (2 * m + 1) ≤ τ := le_trans h2m1_le_2m2 hτ
    have hint1 := intervalIntegrable_massKernel_unit_to_odd ht0 ht m h2m1_le_τ
    have hint2 := intervalIntegrable_of_unit_eq_zero (t := t) (τ := τ) h2m1_le_2m2
      (fun s hs => unitSwitchingControl_of_odd_stage ht hs.1 hs.2)
    have hint3 := intervalIntegrable_of_unit_eq_one hτ le_rfl hctrl
    have hsplit1 : ∫ s in (0 : ℝ)..τ, massKernel (τ - s) * unitSwitchingControl t s =
        (∫ s in (0 : ℝ)..(t (2 * m + 1)), massKernel (τ - s) * unitSwitchingControl t s) +
          ∫ s in (t (2 * m + 1))..τ, massKernel (τ - s) * unitSwitchingControl t s :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 (hint2.trans hint3)).symm
    have hsplit2 : ∫ s in (t (2 * m + 1))..τ, massKernel (τ - s) * unitSwitchingControl t s =
        (∫ s in (t (2 * m + 1))..(t (2 * (m + 1))),
          massKernel (τ - s) * unitSwitchingControl t s) +
        ∫ s in (t (2 * (m + 1)))..τ, massKernel (τ - s) * unitSwitchingControl t s :=
      (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
    have hodd_zero : ∫ s in (t (2 * m + 1))..(t (2 * (m + 1))),
        massKernel (τ - s) * unitSwitchingControl t s = 0 :=
      integral_of_unit_eq_zero h2m1_le_2m2
        (fun s hs => unitSwitchingControl_of_odd_stage ht hs.1 hs.2)
    rw [hsplit1, hsplit2, integral_massKernel_unit_to_odd ht0 ht m h2m1_le_τ,
      hodd_zero, zero_add, htail, integral_massKernel_sub hτ le_rfl,
      oddStageMass_def, evenStageMass_def, ← mul_add,
      ← (Summable.tsum_add (summable_oddStage_mul ht0 ht m h2m1_le_τ) ?_)]
    · congr 1; refine tsum_congr fun k => ?_
      rw [evenAltExpSum_succ]
      have ha : Real.exp (-(oddEigenval k) ^ 2 * (τ - τ)) = 1 := by simp
      have hb : Real.exp (-(oddEigenval k) ^ 2 * (τ - t (2 * (m + 1)))) =
          Real.exp (-(oddEigenval k) ^ 2 * τ) *
            Real.exp ((oddEigenval k) ^ 2 * t (2 * m + 2)) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, ← Real.exp_add]; congr 1; ring
      rw [ha, hb]; ring
    · refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_inv_oddEigenval_sq
      · simp only [sub_self, mul_zero, Real.exp_zero]
        have hexp_le : Real.exp (-(oddEigenval k) ^ 2 * (τ - t (2 * (m + 1)))) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [oddEigenval_sq_pos k]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hexp_le)
      · simp only [sub_self, mul_zero, Real.exp_zero]
        have hexp_nonneg : 0 ≤ Real.exp (-(oddEigenval k) ^ 2 * (τ - t (2 * (m + 1)))) :=
          Real.exp_nonneg _
        have hinv : 0 ≤ 1 / (oddEigenval k) ^ 2 := by positivity
        nlinarith

/-- Total mass under the normalized switching control on an inactive stage $[t_{2n+1}, \tau]$
where $\phi \equiv 0$ on $[t_{2n+1}, \tau)$. -/
theorem totalMass_unit_eq_oddStageMass {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {τ : ℝ} (hτ : t (2 * n + 1) ≤ τ)
    (hctrl : ∀ s ∈ Ico (t (2 * n + 1)) τ, unitSwitchingControl t s = 0) :
    totalMass (unitSwitchingControl t) τ = oddStageMass t n τ := by
  rw [totalMass_def]
  have hint1 := intervalIntegrable_massKernel_unit_to_odd ht0 ht n hτ
  have hint2 := intervalIntegrable_of_unit_eq_zero (τ := τ) hτ hctrl
  have hsplit : ∫ s in (0 : ℝ)..τ, massKernel (τ - s) * unitSwitchingControl t s =
      (∫ s in (0 : ℝ)..(t (2 * n + 1)), massKernel (τ - s) * unitSwitchingControl t s) +
        ∫ s in (t (2 * n + 1))..τ, massKernel (τ - s) * unitSwitchingControl t s :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rw [hsplit, integral_massKernel_unit_to_odd ht0 ht n hτ, integral_of_unit_eq_zero hτ hctrl,
    add_zero]

/-- Linearity of total mass with respect to the boundary amplitude $u_0$. -/
theorem totalMass_switchingControl_eq_mul (u₀ : ℝ) (t : ℕ → ℝ) (τ : ℝ) :
    totalMass (switchingControl u₀ t) τ = u₀ * totalMass (unitSwitchingControl t) τ := by
  rw [totalMass_def, totalMass_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [switchingControl_eq_u₀_mul_unit]; ring

/-! ### Continuity, Monotonicity, and Asymptotics of Stage Mass Functions -/

private noncomputable def evenStageTerm (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  (1 / (oddEigenval k) ^ 2) * (1 - Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k)

private noncomputable def oddStageTerm (t : ℕ → ℝ) (n : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  (Real.exp (-(oddEigenval k) ^ 2 * τ) / (oddEigenval k) ^ 2) * oddAltExpSum t n k

private lemma evenStageTerm_nonneg {t : ℕ → ℝ} (ht : StrictMono t) (n : ℕ)
    {τ : ℝ} (hτ : t (2 * n) ≤ τ) (k : ℕ) :
    0 ≤ evenStageTerm t n τ k := by
  unfold evenStageTerm
  have hle := evenAltExpSum_le_exp ht n k
  have hexp_le : Real.exp ((oddEigenval k) ^ 2 * t (2 * n)) ≤
      Real.exp ((oddEigenval k) ^ 2 * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ (sq_nonneg _))
  have hprod : Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k ≤ 1 := by
    calc
      Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k
        ≤ Real.exp (-(oddEigenval k) ^ 2 * τ) * Real.exp ((oddEigenval k) ^ 2 * τ) :=
          mul_le_mul_of_nonneg_left (le_trans hle hexp_le) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hprod)

private lemma evenStageTerm_le_inv_sq {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) (τ : ℝ) (k : ℕ) :
    evenStageTerm t n τ k ≤ 1 / (oddEigenval k) ^ 2 := by
  unfold evenStageTerm
  have hpos := evenAltExpSum_pos ht0 ht n k
  have hprod : 0 ≤ Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k :=
    mul_nonneg (Real.exp_nonneg _) hpos.le
  have hsub : 1 - Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k ≤ 1 := by linarith
  calc
    (1 / (oddEigenval k) ^ 2) *
        (1 - Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k)
      ≤ (1 / (oddEigenval k) ^ 2) * 1 := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 1 / (oddEigenval k) ^ 2 := mul_one _

private lemma summable_evenStageTerm {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {τ : ℝ} (hτ : t (2 * n) ≤ τ) :
    Summable (evenStageTerm t n τ) :=
  Summable.of_nonneg_of_le (evenStageTerm_nonneg ht n hτ)
    (evenStageTerm_le_inv_sq ht0 ht n τ) summable_inv_oddEigenval_sq

private lemma oddStageTerm_nonneg {t : ℕ → ℝ} (ht : StrictMono t) (n : ℕ) (τ : ℝ) (k : ℕ) :
    0 ≤ oddStageTerm t n τ k := by
  unfold oddStageTerm
  exact mul_nonneg (div_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (oddAltExpSum_pos ht n k).le

private lemma oddStageTerm_le_inv_sq {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {τ : ℝ} (hτ : t (2 * n + 1) ≤ τ) (k : ℕ) :
    oddStageTerm t n τ k ≤ 1 / (oddEigenval k) ^ 2 := by
  unfold oddStageTerm
  have hle := oddAltExpSum_le_exp ht0 ht n k
  have hexp_le : Real.exp ((oddEigenval k) ^ 2 * t (2 * n + 1)) ≤
      Real.exp ((oddEigenval k) ^ 2 * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ (sq_nonneg _))
  have hprod : Real.exp (-(oddEigenval k) ^ 2 * τ) * oddAltExpSum t n k ≤ 1 := by
    calc
      Real.exp (-(oddEigenval k) ^ 2 * τ) * oddAltExpSum t n k
        ≤ Real.exp (-(oddEigenval k) ^ 2 * τ) * Real.exp ((oddEigenval k) ^ 2 * τ) :=
          mul_le_mul_of_nonneg_left (le_trans hle hexp_le) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  calc
    Real.exp (-(oddEigenval k) ^ 2 * τ) / (oddEigenval k) ^ 2 * oddAltExpSum t n k
      = (1 / (oddEigenval k) ^ 2) *
          (Real.exp (-(oddEigenval k) ^ 2 * τ) * oddAltExpSum t n k) := by ring
    _ ≤ (1 / (oddEigenval k) ^ 2) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 1 / (oddEigenval k) ^ 2 := mul_one _

private lemma summable_oddStageTerm {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {τ : ℝ} (hτ : t (2 * n + 1) ≤ τ) :
    Summable (oddStageTerm t n τ) :=
  Summable.of_nonneg_of_le (oddStageTerm_nonneg ht n τ)
    (oddStageTerm_le_inv_sq ht0 ht n hτ) summable_inv_oddEigenval_sq

private lemma tendsto_tsum_of_dominated {α : Type*} {l : Filter α} [NeBot l]
    {f : α → ℕ → ℝ} {g : ℕ → ℝ} {u : ℕ → ℝ} (hu : Summable u)
    (hlim : ∀ k : ℕ, Tendsto (fun x => f x k) l (nhds (g k)))
    (hbound : ∀ᶠ x in l, ∀ k : ℕ, ‖f x k‖ ≤ u k) :
    Tendsto (fun x => ∑' k : ℕ, f x k) l (nhds (∑' k : ℕ, g k)) := by
  let s : Set α := {x | ∀ k : ℕ, ‖f x k‖ ≤ u k}
  have hg_le : ∀ k : ℕ, ‖g k‖ ≤ u k := fun k =>
    le_of_tendsto (hlim k).norm (hbound.mono fun _ hx => hx k)
  have hg_sum : Summable g := Summable.of_norm_bounded hu hg_le
  have hunif := tendstoUniformlyOn_tsum hu (fun k x (hx : x ∈ s) => hx k)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ F : Finset ℕ in atTop, ∀ x ∈ s,
      dist (∑' k, f x k) (∑ k ∈ F, f x k) < ε / 3 :=
    Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)
  have h2 : ∀ᶠ F : Finset ℕ in atTop, dist (∑ k ∈ F, g k) (∑' k, g k) < ε / 3 :=
    Metric.tendsto_nhds.mp hg_sum.hasSum (ε / 3) (by positivity)
  obtain ⟨F, hF1, hF2⟩ := (h1.and h2).exists
  have hfin_lim : Tendsto (fun x => ∑ k ∈ F, f x k) l (nhds (∑ k ∈ F, g k)) := by
    clear h1 h2 hF1 hF2
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hlim a).add ih
  have hfin : ∀ᶠ x in l, dist (∑ k ∈ F, f x k) (∑ k ∈ F, g k) < ε / 3 :=
    Metric.tendsto_nhds.mp hfin_lim (ε / 3) (by positivity)
  filter_upwards [hbound, hfin] with x hx hxf
  linarith [dist_triangle4 (∑' k, f x k) (∑ k ∈ F, f x k) (∑ k ∈ F, g k) (∑' k, g k),
    hF1 x hx, hxf, hF2]

/-- Continuity of `evenStageMass t n` on $[t_{2n}, \infty)$. -/
theorem evenStageMass_continuousOn {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    ContinuousOn (evenStageMass t n) (Set.Ici (t (2 * n))) := by
  have heq : evenStageMass t n = fun τ => 8 * ∑' k : ℕ, evenStageTerm t n τ k := rfl
  rw [heq]
  refine continuousOn_const.mul (continuousOn_tsum ?_ summable_inv_oddEigenval_sq ?_)
  · intro k; unfold evenStageTerm; fun_prop
  · intro k τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (evenStageTerm_nonneg ht n hτ k)]
    exact evenStageTerm_le_inv_sq ht0 ht n τ k

/-- Continuity of `oddStageMass t n` on $[t_{2n+1}, \infty)$. -/
theorem oddStageMass_continuousOn {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    ContinuousOn (oddStageMass t n) (Set.Ici (t (2 * n + 1))) := by
  have heq : oddStageMass t n = fun τ => 8 * ∑' k : ℕ, oddStageTerm t n τ k := rfl
  rw [heq]
  refine continuousOn_const.mul (continuousOn_tsum ?_ summable_inv_oddEigenval_sq ?_)
  · intro k; unfold oddStageTerm; fun_prop
  · intro k τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (oddStageTerm_nonneg ht n τ k)]
    exact oddStageTerm_le_inv_sq ht0 ht n hτ k

/-- Strict monotonicity of `evenStageMass t n` on $[t_{2n}, \infty)$. -/
theorem evenStageMass_strictMonoOn {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    StrictMonoOn (evenStageMass t n) (Set.Ici (t (2 * n))) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have heq1 : evenStageMass t n τ₁ = 8 * ∑' k : ℕ, evenStageTerm t n τ₁ k := rfl
  have heq2 : evenStageMass t n τ₂ = 8 * ∑' k : ℕ, evenStageTerm t n τ₂ k := rfl
  rw [heq1, heq2]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  refine (summable_evenStageTerm ht0 ht n hτ₁).tsum_lt_tsum
    (fun k => ?_) (i := 0) ?_ (summable_evenStageTerm ht0 ht n hτ₂)
  · unfold evenStageTerm
    have hpos := evenAltExpSum_pos ht0 ht n k
    have hexp : Real.exp (-(oddEigenval k) ^ 2 * τ₂) ≤
        Real.exp (-(oddEigenval k) ^ 2 * τ₁) :=
      Real.exp_le_exp.mpr (by nlinarith [oddEigenval_sq_pos k])
    have hmul := mul_le_mul_of_nonneg_right hexp hpos.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · unfold evenStageTerm
    have hpos := evenAltExpSum_pos ht0 ht n 0
    have hexp : Real.exp (-(oddEigenval 0) ^ 2 * τ₂) <
        Real.exp (-(oddEigenval 0) ^ 2 * τ₁) :=
      Real.exp_lt_exp.mpr (by nlinarith [oddEigenval_sq_pos 0])
    have hmul := mul_lt_mul_of_pos_right hexp hpos
    have hsq := oddEigenval_sq_pos 0
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Strict antitonicity of `oddStageMass t n` on $[t_{2n+1}, \infty)$. -/
theorem oddStageMass_strictAntiOn {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    StrictAntiOn (oddStageMass t n) (Set.Ici (t (2 * n + 1))) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have heq1 : oddStageMass t n τ₁ = 8 * ∑' k : ℕ, oddStageTerm t n τ₁ k := rfl
  have heq2 : oddStageMass t n τ₂ = 8 * ∑' k : ℕ, oddStageTerm t n τ₂ k := rfl
  rw [heq1, heq2]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  refine (summable_oddStageTerm ht0 ht n hτ₂).tsum_lt_tsum
    (fun k => ?_) (i := 0) ?_ (summable_oddStageTerm ht0 ht n hτ₁)
  · unfold oddStageTerm
    have hpos := oddAltExpSum_pos ht n k
    have hexp : Real.exp (-(oddEigenval k) ^ 2 * τ₂) ≤
        Real.exp (-(oddEigenval k) ^ 2 * τ₁) :=
      Real.exp_le_exp.mpr (by nlinarith [oddEigenval_sq_pos k])
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp (sq_nonneg _)) hpos.le
  · unfold oddStageTerm
    have hpos := oddAltExpSum_pos ht n 0
    have hexp : Real.exp (-(oddEigenval 0) ^ 2 * τ₂) <
        Real.exp (-(oddEigenval 0) ^ 2 * τ₁) :=
      Real.exp_lt_exp.mpr (by nlinarith [oddEigenval_sq_pos 0])
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right hexp (oddEigenval_sq_pos 0)) hpos

/-- Asymptotic limit $\lim_{\tau \to \infty} \mathrm{evenStageMass}(t, n, \tau) = 1$. -/
theorem tendsto_evenStageMass_atTop {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    Tendsto (evenStageMass t n) atTop (nhds 1) := by
  have heq : evenStageMass t n = fun τ => 8 * ∑' k : ℕ, evenStageTerm t n τ k := rfl
  rw [heq, ← eight_mul_tsum_inv_oddEigenval_sq]
  refine tendsto_const_nhds.mul ?_
  refine tendsto_tsum_of_dominated summable_inv_oddEigenval_sq (fun k => ?_) ?_
  · unfold evenStageTerm
    have hlim1 : Tendsto (fun τ : ℝ => -(oddEigenval k) ^ 2 * τ) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by nlinarith [oddEigenval_sq_pos k]) tendsto_id
    have hlim2 : Tendsto (fun τ : ℝ => Real.exp (-(oddEigenval k) ^ 2 * τ)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlim1
    have hlim3 : Tendsto (fun τ : ℝ =>
        (1 / (oddEigenval k) ^ 2) *
          (1 - Real.exp (-(oddEigenval k) ^ 2 * τ) * evenAltExpSum t n k))
        atTop (nhds ((1 / (oddEigenval k) ^ 2) * (1 - 0 * evenAltExpSum t n k))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hlim2.mul tendsto_const_nhds))
    simpa using hlim3
  · refine eventually_atTop.mpr ⟨t (2 * n), fun τ hτ k => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (evenStageTerm_nonneg ht n hτ k)]
    exact evenStageTerm_le_inv_sq ht0 ht n τ k

/-- Asymptotic limit $\lim_{\tau \to \infty} \mathrm{oddStageMass}(t, n, \tau) = 0$. -/
theorem tendsto_oddStageMass_atTop {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    Tendsto (oddStageMass t n) atTop (nhds 0) := by
  have heq : oddStageMass t n = fun τ => 8 * ∑' k : ℕ, oddStageTerm t n τ k := rfl
  have hzero : (0 : ℝ) = 8 * ∑' _k : ℕ, (0 : ℝ) := by simp
  rw [heq, hzero]
  refine tendsto_const_nhds.mul ?_
  refine tendsto_tsum_of_dominated summable_inv_oddEigenval_sq (fun k => ?_) ?_
  · unfold oddStageTerm
    have hlim1 : Tendsto (fun τ : ℝ => -(oddEigenval k) ^ 2 * τ) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by nlinarith [oddEigenval_sq_pos k]) tendsto_id
    have hlim2 : Tendsto (fun τ : ℝ => Real.exp (-(oddEigenval k) ^ 2 * τ)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlim1
    have hlim3 : Tendsto (fun τ : ℝ =>
        (Real.exp (-(oddEigenval k) ^ 2 * τ) / (oddEigenval k) ^ 2) * oddAltExpSum t n k)
        atTop (nhds ((0 / (oddEigenval k) ^ 2) * oddAltExpSum t n k)) :=
      (hlim2.div_const _).mul tendsto_const_nhds
    simpa using hlim3
  · refine eventually_atTop.mpr ⟨t (2 * n + 1), fun τ hτ k => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (oddStageTerm_nonneg ht n τ k)]
    exact oddStageTerm_le_inv_sq ht0 ht n hτ k

/-! ### Existence, Uniqueness, and Mass Invariance of Switching Sequences -/

/-- Specification of a switching time sequence $\{t_n\}_{n \ge 0}$ for boundary amplitude $u_0$
and mass thresholds $0 < m < M < u_0$. -/
def IsSwitchingSequence (u₀ M m : ℝ) (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧
    (∀ n : ℕ, totalMass (switchingControl u₀ t) (t (2 * n + 1)) = M) ∧
    (∀ n : ℕ, totalMass (switchingControl u₀ t) (t (2 * n + 2)) = m)

lemma isSwitchingSequence_def (u₀ M m : ℝ) (t : ℕ → ℝ) :
    IsSwitchingSequence u₀ M m t ↔
      t 0 = 0 ∧ StrictMono t ∧
        (∀ n : ℕ, totalMass (switchingControl u₀ t) (t (2 * n + 1)) = M) ∧
        (∀ n : ℕ, totalMass (switchingControl u₀ t) (t (2 * n + 2)) = m) :=
  Iff.rfl

private lemma isSwitchingSequence_iff_unit {u₀ M m : ℝ} (hu₀ : 0 < u₀) (t : ℕ → ℝ) :
    IsSwitchingSequence u₀ M m t ↔ IsSwitchingSequence 1 (M / u₀) (m / u₀) t := by
  have hu₀_ne : u₀ ≠ 0 := hu₀.ne'
  constructor
  · rintro ⟨ht0, ht, hM, hm⟩
    refine ⟨ht0, ht, fun n => ?_, fun n => ?_⟩
    · rw [totalMass_switchingControl_eq_mul, one_mul, ← hM n,
        totalMass_switchingControl_eq_mul, mul_div_cancel_left₀ _ hu₀_ne]
    · rw [totalMass_switchingControl_eq_mul, one_mul, ← hm n,
        totalMass_switchingControl_eq_mul, mul_div_cancel_left₀ _ hu₀_ne]
  · rintro ⟨ht0, ht, hM, hm⟩
    refine ⟨ht0, ht, fun n => ?_, fun n => ?_⟩
    · have h := hM n
      rw [totalMass_switchingControl_eq_mul, one_mul] at h
      rw [totalMass_switchingControl_eq_mul, h, mul_div_cancel₀ _ hu₀_ne]
    · have h := hm n
      rw [totalMass_switchingControl_eq_mul, one_mul] at h
      rw [totalMass_switchingControl_eq_mul, h, mul_div_cancel₀ _ hu₀_ne]

private def extendPrefix {k : ℕ} (f : Fin (k + 1) → ℝ) (j : ℕ) : ℝ :=
  if hj : j ≤ k then f ⟨j, Nat.lt_succ_of_le hj⟩
  else f ⟨k, Nat.lt_succ_self k⟩ + ((j - k : ℕ) : ℝ)

private lemma extendPrefix_of_le {k : ℕ} (f : Fin (k + 1) → ℝ) {j : ℕ} (hj : j ≤ k) :
    extendPrefix f j = f ⟨j, Nat.lt_succ_of_le hj⟩ := by
  simp only [extendPrefix, hj, ↓reduceDIte]

private lemma extendPrefix_strictMono {k : ℕ} {f : Fin (k + 1) → ℝ} (hf : StrictMono f) :
    StrictMono (extendPrefix f) := by
  intro a b hab
  unfold extendPrefix
  by_cases ha : a ≤ k <;> by_cases hb : b ≤ k
  · simp only [ha, hb, ↓reduceDIte]; exact hf hab
  · simp only [ha, hb, ↓reduceDIte]
    have hle : f ⟨a, Nat.lt_succ_of_le ha⟩ ≤ f ⟨k, Nat.lt_succ_self k⟩ := hf.monotone ha
    have hpos : (0 : ℝ) < ((b - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  · omega
  · simp only [ha, hb, ↓reduceDIte]
    have hlt : ((a - k : ℕ) : ℝ) < ((b - k : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith

private def IsPrefixSwitching (M m : ℝ) (k : ℕ) (f : Fin (k + 1) → ℝ) : Prop :=
  f ⟨0, Nat.zero_lt_succ k⟩ = 0 ∧ StrictMono f ∧
    (∀ n : ℕ, (h : 2 * n + 1 ≤ k) →
      evenStageMass (extendPrefix f) n (f ⟨2 * n + 1, Nat.lt_succ_of_le h⟩) = M) ∧
    (∀ n : ℕ, (h : 2 * n + 2 ≤ k) →
      oddStageMass (extendPrefix f) n (f ⟨2 * n + 2, Nat.lt_succ_of_le h⟩) = m)

private lemma exists_unique_evenStage_root {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {M : ℝ} (hlow : evenStageMass t n (t (2 * n)) < M) (hM : M < 1) :
    ∃! τ : ℝ, t (2 * n) < τ ∧ evenStageMass t n τ = M := by
  have hcont := evenStageMass_continuousOn ht0 ht n
  have hmono := evenStageMass_strictMonoOn ht0 ht n
  have hlim := tendsto_evenStageMass_atTop ht0 ht n
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlim (Ioi_mem_nhds hM))
  let B := max (t (2 * n)) B₀
  have hB_ge : t (2 * n) ≤ B := le_max_left _ _
  have hMB : M < evenStageMass t n B := hB₀ B (le_max_right _ _)
  obtain ⟨τ, ⟨hτ_ge, _⟩, hτ_eq⟩ :=
    intermediate_value_Icc hB_ge (hcont.mono Icc_subset_Ici_self) ⟨hlow.le, hMB.le⟩
  have hτ_gt : t (2 * n) < τ := lt_of_le_of_ne hτ_ge (by rintro rfl; linarith)
  refine ⟨τ, ⟨hτ_gt, hτ_eq⟩, fun τ' ⟨hτ'_gt, hτ'_eq⟩ => ?_⟩
  rcases lt_trichotomy τ' τ with hlt | rfl | hgt
  · exact absurd (hmono hτ'_gt.le hτ_ge hlt) (by linarith)
  · rfl
  · exact absurd (hmono hτ_ge hτ'_gt.le hgt) (by linarith)

private lemma exists_unique_oddStage_root {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (n : ℕ) {m : ℝ} (hm : 0 < m) (hhigh : m < oddStageMass t n (t (2 * n + 1))) :
    ∃! τ : ℝ, t (2 * n + 1) < τ ∧ oddStageMass t n τ = m := by
  have hcont := oddStageMass_continuousOn ht0 ht n
  have hanti := oddStageMass_strictAntiOn ht0 ht n
  have hlim := tendsto_oddStageMass_atTop ht0 ht n
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds hm))
  let B := max (t (2 * n + 1)) B₀
  have hB_ge : t (2 * n + 1) ≤ B := le_max_left _ _
  have hmB : oddStageMass t n B < m := hB₀ B (le_max_right _ _)
  obtain ⟨τ, ⟨hτ_ge, _⟩, hτ_eq⟩ :=
    intermediate_value_Icc' hB_ge (hcont.mono Icc_subset_Ici_self) ⟨hmB.le, hhigh.le⟩
  have hτ_gt : t (2 * n + 1) < τ := lt_of_le_of_ne hτ_ge (by rintro rfl; linarith)
  refine ⟨τ, ⟨hτ_gt, hτ_eq⟩, fun τ' ⟨hτ'_gt, hτ'_eq⟩ => ?_⟩
  rcases lt_trichotomy τ' τ with hlt | rfl | hgt
  · exact absurd (hanti hτ'_gt.le hτ_ge hlt) (by linarith)
  · rfl
  · exact absurd (hanti hτ_ge hτ'_gt.le hgt) (by linarith)

private lemma exists_unique_prefixSwitching {M m : ℝ} (hm : 0 < m) (hmM : m < M) (hM : M < 1) :
    ∀ k : ℕ, ∃! f : Fin (k + 1) → ℝ, IsPrefixSwitching M m k f
  | 0 => by
    refine ⟨fun _ => 0, ⟨rfl, fun a b hab => by omega, fun _ h => by omega,
      fun _ h => by omega⟩, fun g ⟨hg0, _, _, _⟩ => ?_⟩
    ext i
    fin_cases i
    exact hg0
  | k + 1 => by
    obtain ⟨f, ⟨hf0, hf_mono, hf_even, hf_odd⟩, hf_uniq⟩ :=
      exists_unique_prefixSwitching hm hmM hM k
    let t := extendPrefix f
    have ht0 : t 0 = 0 := by
      dsimp only [t]
      rw [extendPrefix_of_le f (Nat.zero_le k)]
      exact hf0
    have ht_mono : StrictMono t := extendPrefix_strictMono hf_mono
    have hstep : ∃! x : ℝ, f ⟨k, Nat.lt_succ_self k⟩ < x ∧
        (∀ n : ℕ, (h : 2 * n + 1 = k + 1) → evenStageMass t n x = M) ∧
        (∀ n : ℕ, (h : 2 * n + 2 = k + 1) → oddStageMass t n x = m) := by
      rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
      · rw [← two_mul] at hn
        subst hn
        have hlow : evenStageMass t n (t (2 * n)) < M := by
          cases n with
          | zero =>
            rw [evenStageMass_zero_at_zero ht0]
            linarith
          | succ r =>
            have hr : 2 * r + 2 ≤ 2 * (r + 1) := by omega
            have hprev := hf_odd r hr
            dsimp only [t]
            rw [← extendPrefix_of_le f hr] at hprev
            have htrans : evenStageMass (extendPrefix f) (r + 1)
                (extendPrefix f (2 * (r + 1))) =
                oddStageMass (extendPrefix f) r (extendPrefix f (2 * r + 2)) := by
              have harg : extendPrefix f (2 * (r + 1)) = extendPrefix f (2 * r + 2) := by
                congr 1
              rw [harg]
              exact evenStageMass_succ_eq_oddStageMass_at_even (extendPrefix f) r
            rw [htrans, hprev]
            exact hmM
        obtain ⟨x, ⟨hx_gt, hx_eq⟩, hx_uniq⟩ := exists_unique_evenStage_root ht0 ht_mono n hlow hM
        dsimp only [t] at hx_gt hx_eq hx_uniq
        rw [extendPrefix_of_le f le_rfl] at hx_gt
        refine ⟨x, ⟨hx_gt, fun n' hn' => ?_, fun _ hn' => by omega⟩, ?_⟩
        · obtain rfl : n' = n := by omega
          exact hx_eq
        · rintro x' ⟨hx'_gt, hx'_even, _⟩
          rw [← extendPrefix_of_le f le_rfl] at hx'_gt
          exact hx_uniq x' ⟨hx'_gt, hx'_even n rfl⟩
      · subst hn
        have hhigh : m < oddStageMass t n (t (2 * n + 1)) := by
          have hr : 2 * n + 1 ≤ 2 * n + 1 := le_rfl
          have hprev := hf_even n hr
          dsimp only [t]
          rw [← extendPrefix_of_le f hr] at hprev
          rw [oddStageMass_eq_evenStageMass_at_odd, hprev]
          exact hmM
        obtain ⟨x, ⟨hx_gt, hx_eq⟩, hx_uniq⟩ := exists_unique_oddStage_root ht0 ht_mono n hm hhigh
        dsimp only [t] at hx_gt hx_eq hx_uniq
        rw [extendPrefix_of_le f le_rfl] at hx_gt
        refine ⟨x, ⟨hx_gt, fun _ hn' => by omega, fun n' hn' => ?_⟩, ?_⟩
        · obtain rfl : n' = n := by omega
          exact hx_eq
        · rintro x' ⟨hx'_gt, _, hx'_odd⟩
          rw [← extendPrefix_of_le f le_rfl] at hx'_gt
          exact hx_uniq x' ⟨hx'_gt, hx'_odd n rfl⟩
    obtain ⟨x, ⟨hx_gt, hx_even, hx_odd⟩, hx_uniq⟩ := hstep
    let g : Fin (k + 2) → ℝ := Fin.snoc f x
    have hg_mono : StrictMono g := by
      intro a b hab
      by_cases ha : a = Fin.last (k + 1) <;> by_cases hb : b = Fin.last (k + 1)
      · subst ha hb; exact absurd hab (lt_irrefl _)
      · subst ha
        obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        have hlt_val := Fin.lt_def.mp hab
        have hb'_lt := b'.isLt
        simp at hlt_val
        omega
      · subst hb
        obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
        have hle : f a' ≤ f ⟨k, Nat.lt_succ_self k⟩ :=
          hf_mono.monotone (Nat.lt_succ_iff.mp a'.isLt)
        simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt hle hx_gt
      · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
        obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
        simp only [g, Fin.snoc_castSucc]
        exact hf_mono (Fin.castSucc_lt_castSucc_iff.mp hab)
    have hg_prefix : IsPrefixSwitching M m (k + 1) g := by
      refine ⟨by simpa [g] using hf0, hg_mono, ?_, ?_⟩
      · intro n hn
        have hcongr : evenStageMass (extendPrefix g) n = evenStageMass t n := by
          ext τ
          refine evenStageMass_congr (fun j hj => ?_) τ
          have hj_le : j ≤ k := by omega
          dsimp only [t]
          rw [extendPrefix_of_le g (Nat.le_succ_of_le hj_le), extendPrefix_of_le f hj_le]
          simp [g, Fin.snoc, Nat.lt_succ_of_le hj_le]
        rw [hcongr]
        rcases lt_or_eq_of_le hn with hlt | heq
        · have hle : 2 * n + 1 ≤ k := Nat.lt_succ_iff.mp hlt
          have hval : g ⟨2 * n + 1, Nat.lt_succ_of_le hn⟩ =
              f ⟨2 * n + 1, Nat.lt_succ_of_le hle⟩ := by
            simp [g, Fin.snoc, Nat.lt_succ_of_le hle]
          rw [hval]
          exact hf_even n hle
        · have hidx : (⟨2 * n + 1, Nat.lt_succ_of_le hn⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
            ext; exact heq
          rw [hidx]
          simpa [g] using hx_even n heq
      · intro n hn
        have hcongr : oddStageMass (extendPrefix g) n = oddStageMass t n := by
          ext τ
          refine oddStageMass_congr (fun j hj => ?_) τ
          have hj_le : j ≤ k := by omega
          dsimp only [t]
          rw [extendPrefix_of_le g (Nat.le_succ_of_le hj_le), extendPrefix_of_le f hj_le]
          simp [g, Fin.snoc, Nat.lt_succ_of_le hj_le]
        rw [hcongr]
        rcases lt_or_eq_of_le hn with hlt | heq
        · have hle : 2 * n + 2 ≤ k := Nat.lt_succ_iff.mp hlt
          have hval : g ⟨2 * n + 2, Nat.lt_succ_of_le hn⟩ =
              f ⟨2 * n + 2, Nat.lt_succ_of_le hle⟩ := by
            simp [g, Fin.snoc, Nat.lt_succ_of_le hle]
          rw [hval]
          exact hf_odd n hle
        · have hidx : (⟨2 * n + 2, Nat.lt_succ_of_le hn⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
            ext; exact heq
          rw [hidx]
          simpa [g] using hx_odd n heq
    refine ⟨g, hg_prefix, fun g' ⟨hg'0, hg'_mono, hg'_even, hg'_odd⟩ => ?_⟩
    let f' : Fin (k + 1) → ℝ := Fin.init g'
    have hf'_prefix : IsPrefixSwitching M m k f' := by
      refine ⟨hg'0, fun a b hab => hg'_mono (Fin.castSucc_lt_castSucc_iff.mpr hab), ?_, ?_⟩
      · intro n hn
        have hcongr : evenStageMass (extendPrefix f') n = evenStageMass (extendPrefix g') n := by
          ext τ
          refine evenStageMass_congr (fun j hj => ?_) τ
          have hj_le : j ≤ k := by omega
          rw [extendPrefix_of_le f' hj_le, extendPrefix_of_le g' (Nat.le_succ_of_le hj_le)]
          rfl
        rw [hcongr]
        exact hg'_even n (Nat.le_succ_of_le hn)
      · intro n hn
        have hcongr : oddStageMass (extendPrefix f') n = oddStageMass (extendPrefix g') n := by
          ext τ
          refine oddStageMass_congr (fun j hj => ?_) τ
          have hj_le : j ≤ k := by omega
          rw [extendPrefix_of_le f' hj_le, extendPrefix_of_le g' (Nat.le_succ_of_le hj_le)]
          rfl
        rw [hcongr]
        exact hg'_odd n (Nat.le_succ_of_le hn)
    have hf'_eq : f' = f := hf_uniq f' hf'_prefix
    have hlast_eq : g' (Fin.last (k + 1)) = x := by
      refine hx_uniq (g' (Fin.last (k + 1))) ⟨?_, ?_, ?_⟩
      · have hlt : f' ⟨k, Nat.lt_succ_self k⟩ < g' (Fin.last (k + 1)) :=
          hg'_mono (Fin.castSucc_lt_last ⟨k, Nat.lt_succ_self k⟩)
        rwa [hf'_eq] at hlt
      · intro n hn
        have hcongr : evenStageMass t n = evenStageMass (extendPrefix g') n := by
          ext τ
          refine evenStageMass_congr (fun j hj => ?_) τ
          have hj_le : j ≤ k := by omega
          dsimp only [t]
          rw [extendPrefix_of_le f hj_le, ← hf'_eq,
            extendPrefix_of_le g' (Nat.le_succ_of_le hj_le)]
          rfl
        rw [hcongr]
        have hidx : (⟨2 * n + 1, Nat.lt_succ_of_le (le_of_eq hn)⟩ : Fin (k + 2)) =
            Fin.last (k + 1) := by
          ext; exact hn
        simpa [hidx] using hg'_even n (le_of_eq hn)
      · intro n hn
        have hcongr : oddStageMass t n = oddStageMass (extendPrefix g') n := by
          ext τ
          refine oddStageMass_congr (fun j hj => ?_) τ
          have hj_le : j ≤ k := by omega
          dsimp only [t]
          rw [extendPrefix_of_le f hj_le, ← hf'_eq,
            extendPrefix_of_le g' (Nat.le_succ_of_le hj_le)]
          rfl
        rw [hcongr]
        have hidx : (⟨2 * n + 2, Nat.lt_succ_of_le (le_of_eq hn)⟩ : Fin (k + 2)) =
            Fin.last (k + 1) := by
          ext; exact hn
        simpa [hidx] using hg'_odd n (le_of_eq hn)
    ext i
    refine Fin.lastCases ?_ ?_ i
    · rw [hlast_eq]; simp [g]
    · intro j
      change f' j = g (Fin.castSucc j)
      rw [hf'_eq]
      simp [g]

/-- Existence and uniqueness of the switching time sequence $\{t_n\}_{n \ge 0}$ in the normalized
case $u_0 = 1$ with $0 < m < M < 1$ (`arXiv:2002.01536`, Section 2). -/
theorem exists_unique_switchingSequence_unit {M m : ℝ} (hm : 0 < m) (hmM : m < M) (hM : M < 1) :
    ∃! t : ℕ → ℝ, IsSwitchingSequence 1 M m t := by
  let P : ∀ k : ℕ, Fin (k + 1) → ℝ := fun k =>
    Classical.choose (exists_unique_prefixSwitching hm hmM hM k)
  have hP : ∀ k : ℕ, IsPrefixSwitching M m k (P k) := fun k =>
    (Classical.choose_spec (exists_unique_prefixSwitching hm hmM hM k)).1
  have hP_uniq : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ), IsPrefixSwitching M m k f → f = P k :=
    fun k f hf => (Classical.choose_spec (exists_unique_prefixSwitching hm hmM hM k)).2 f hf
  have hP_agree : ∀ (j k : ℕ) (hjk : j ≤ k),
      P k ⟨j, Nat.lt_succ_of_le hjk⟩ = P j ⟨j, Nat.lt_succ_self j⟩ := by
    intro j k hjk
    induction k with
    | zero =>
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
      rfl
    | succ k ih =>
      rcases lt_or_eq_of_le hjk with hlt | rfl
      · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
        let f' : Fin (k + 1) → ℝ := Fin.init (P (k + 1))
        have hf'_eq : f' = P k := by
          refine hP_uniq k f' ?_
          rcases hP (k + 1) with ⟨h0, hmono, heven, hodd⟩
          refine ⟨h0, fun a b hab => hmono (Fin.castSucc_lt_castSucc_iff.mpr hab), ?_, ?_⟩
          · intro n hn
            have hcongr : evenStageMass (extendPrefix f') n =
                evenStageMass (extendPrefix (P (k + 1))) n := by
              ext τ
              refine evenStageMass_congr (fun i hi => ?_) τ
              have hi_le : i ≤ k := by omega
              rw [extendPrefix_of_le f' hi_le,
                extendPrefix_of_le (P (k + 1)) (Nat.le_succ_of_le hi_le)]
              rfl
            rw [hcongr]
            exact heven n (Nat.le_succ_of_le hn)
          · intro n hn
            have hcongr : oddStageMass (extendPrefix f') n =
                oddStageMass (extendPrefix (P (k + 1))) n := by
              ext τ
              refine oddStageMass_congr (fun i hi => ?_) τ
              have hi_le : i ≤ k := by omega
              rw [extendPrefix_of_le f' hi_le,
                extendPrefix_of_le (P (k + 1)) (Nat.le_succ_of_le hi_le)]
              rfl
            rw [hcongr]
            exact hodd n (Nat.le_succ_of_le hn)
        have hstep : P (k + 1) ⟨j, Nat.lt_succ_of_le hjk⟩ = f' ⟨j, Nat.lt_succ_of_le hle⟩ := rfl
        rw [hstep, hf'_eq]
        exact ih hle
      · rfl
  let t : ℕ → ℝ := fun k => P k ⟨k, Nat.lt_succ_self k⟩
  have ht0 : t 0 = 0 := (hP 0).1
  have ht_mono : StrictMono t := by
    intro a b hab
    dsimp only [t]
    rw [← hP_agree a b hab.le]
    exact (hP b).2.1 hab
  have ht_seq : IsSwitchingSequence 1 M m t := by
    refine ⟨ht0, ht_mono, fun n => ?_, fun n => ?_⟩
    · rw [totalMass_switchingControl_eq_mul, one_mul,
        totalMass_unit_eq_evenStageMass ht0 ht_mono n (ht_mono.monotone (by omega))
          (fun s hs => unitSwitchingControl_of_even_stage hs.1 hs.2)]
      have hcongr : evenStageMass t n = evenStageMass (extendPrefix (P (2 * n + 1))) n := by
        ext τ
        refine evenStageMass_congr (fun j hj => ?_) τ
        have hj_le : j ≤ 2 * n + 1 := by omega
        rw [extendPrefix_of_le (P (2 * n + 1)) hj_le]
        exact (hP_agree j (2 * n + 1) hj_le).symm
      rw [hcongr]
      exact (hP (2 * n + 1)).2.2.1 n le_rfl
    · rw [totalMass_switchingControl_eq_mul, one_mul, totalMass_unit_eq_oddStageMass ht0 ht_mono n
        (ht_mono.monotone (by omega))
        (fun s hs => unitSwitchingControl_of_odd_stage ht_mono hs.1 hs.2)]
      have hcongr : oddStageMass t n = oddStageMass (extendPrefix (P (2 * n + 2))) n := by
        ext τ
        refine oddStageMass_congr (fun j hj => ?_) τ
        have hj_le : j ≤ 2 * n + 2 := Nat.le_succ_of_le hj
        rw [extendPrefix_of_le (P (2 * n + 2)) hj_le]
        exact (hP_agree j (2 * n + 2) hj_le).symm
      rw [hcongr]
      exact (hP (2 * n + 2)).2.2.2 n le_rfl
  refine ⟨t, ht_seq, fun t' ⟨ht'0, ht'_mono, ht'M, ht'm⟩ => ?_⟩
  ext k
  let f' : Fin (k + 1) → ℝ := fun i => t' i.val
  have hf'_eq : f' = P k := by
    refine hP_uniq k f' ⟨ht'0, fun a b hab => ht'_mono hab, fun n hn => ?_, fun n hn => ?_⟩
    · have hcongr : evenStageMass (extendPrefix f') n = evenStageMass t' n := by
        ext τ
        refine evenStageMass_congr (fun j hj => ?_) τ
        have hj_le : j ≤ k := by omega
        rw [extendPrefix_of_le f' hj_le]
      rw [hcongr]
      have hmass := ht'M n
      rw [totalMass_switchingControl_eq_mul, one_mul,
        totalMass_unit_eq_evenStageMass ht'0 ht'_mono n (ht'_mono.monotone (by omega))
          (fun s hs => unitSwitchingControl_of_even_stage hs.1 hs.2)] at hmass
      exact hmass
    · have hcongr : oddStageMass (extendPrefix f') n = oddStageMass t' n := by
        ext τ
        refine oddStageMass_congr (fun j hj => ?_) τ
        have hj_le : j ≤ k := by omega
        rw [extendPrefix_of_le f' hj_le]
      rw [hcongr]
      have hmass := ht'm n
      rw [totalMass_switchingControl_eq_mul, one_mul,
        totalMass_unit_eq_oddStageMass ht'0 ht'_mono n (ht'_mono.monotone (by omega))
          (fun s hs => unitSwitchingControl_of_odd_stage ht'_mono hs.1 hs.2)] at hmass
      exact hmass
  exact congrFun hf'_eq ⟨k, Nat.lt_succ_self k⟩

/-- Existence and uniqueness of the switching time sequence $\{t_n\}_{n \ge 0}$ for any boundary
amplitude $u_0 > 0$ and mass bounds $0 < m < M < u_0$ (`arXiv:2002.01536`, Section 2). -/
theorem exists_unique_switchingSequence {u₀ M m : ℝ} (hu₀ : 0 < u₀)
    (hm : 0 < m) (hmM : m < M) (hM : M < u₀) :
    ∃! t : ℕ → ℝ, IsSwitchingSequence u₀ M m t := by
  have hm' : 0 < m / u₀ := div_pos hm hu₀
  have hmM' : m / u₀ < M / u₀ := div_lt_div_of_pos_right hmM hu₀
  have hM' : M / u₀ < 1 := (div_lt_one hu₀).mpr hM
  obtain ⟨t, ht, ht_uniq⟩ := exists_unique_switchingSequence_unit hm' hmM' hM'
  refine ⟨t, (isSwitchingSequence_iff_unit hu₀ t).mpr ht, fun t' ht' => ?_⟩
  exact ht_uniq t' ((isSwitchingSequence_iff_unit hu₀ t').mp ht')

/-- Every switching sequence diverges to $+\infty$. -/
theorem tendsto_switchingSequence_atTop {u₀ M m : ℝ} {t : ℕ → ℝ} (hu₀ : 0 < u₀)
    (hmM : m < M) (ht : IsSwitchingSequence u₀ M m t) :
    Tendsto t atTop atTop := by
  obtain ⟨_, _, hM_unit, hm_unit⟩ := (isSwitchingSequence_iff_unit hu₀ t).mp ht
  rcases ht with ⟨ht0, ht_mono, _, _⟩
  refine ht_mono.monotone.tendsto_atTop_atTop fun B => ?_
  by_contra! hall
  have hbdd : BddAbove (range t) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hall k).le
  have hL : Tendsto t atTop (nhds (sSup (range t))) := tendsto_atTop_ciSup ht_mono.monotone hbdd
  have hstep_lim : Tendsto (fun n : ℕ => t (2 * n + 2) - t (2 * n + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => t (2 * n + 2)) atTop (nhds (sSup (range t))) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩)
    have h2 : Tendsto (fun n : ℕ => t (2 * n + 1)) atTop (nhds (sSup (range t))) :=
      hL.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩)
    simpa using h1.sub h2
  have hdiff_eq : ∀ n : ℕ,
      M / u₀ - m / u₀ = 8 * ∑' k : ℕ,
        (1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1)))) *
          oddStageTerm t n (t (2 * n + 1)) k := by
    intro n
    have h1 := hM_unit n
    have h2 := hm_unit n
    rw [totalMass_switchingControl_eq_mul, one_mul,
      totalMass_unit_eq_evenStageMass ht0 ht_mono n (ht_mono.monotone (by omega))
        (fun s hs => unitSwitchingControl_of_even_stage hs.1 hs.2),
      ← oddStageMass_eq_evenStageMass_at_odd] at h1
    rw [totalMass_switchingControl_eq_mul, one_mul,
      totalMass_unit_eq_oddStageMass ht0 ht_mono n (ht_mono.monotone (by omega))
        (fun s hs => unitSwitchingControl_of_odd_stage ht_mono hs.1 hs.2)] at h2
    rw [← h1, ← h2]
    have heq1 : oddStageMass t n (t (2 * n + 1)) =
        8 * ∑' k : ℕ, oddStageTerm t n (t (2 * n + 1)) k := rfl
    have heq2 : oddStageMass t n (t (2 * n + 2)) =
        8 * ∑' k : ℕ, oddStageTerm t n (t (2 * n + 2)) k := rfl
    rw [heq1, heq2, ← mul_sub,
      ← (summable_oddStageTerm ht0 ht_mono n le_rfl).tsum_sub
        (summable_oddStageTerm ht0 ht_mono n (ht_mono.monotone (by omega)))]
    congr 1
    refine tsum_congr fun k => ?_
    unfold oddStageTerm
    have hexp : Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 2)) =
        Real.exp (-(oddEigenval k) ^ 2 * t (2 * n + 1)) *
          Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  have hexp_le : ∀ n k : ℕ,
      Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1))) ≤ 1 := by
    intro n k
    have hpos_diff : 0 ≤ t (2 * n + 2) - t (2 * n + 1) :=
      sub_nonneg.mpr (ht_mono.monotone (by omega))
    rw [Real.exp_le_one_iff]; nlinarith [oddEigenval_sq_pos k]
  have hlim_zero : Tendsto (fun n : ℕ =>
      8 * ∑' k : ℕ,
        (1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1)))) *
          oddStageTerm t n (t (2 * n + 1)) k) atTop (nhds 0) := by
    have hzero : (0 : ℝ) = 8 * ∑' _k : ℕ, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_tsum_of_dominated summable_inv_oddEigenval_sq (fun k => ?_) ?_
    · have h1 : Tendsto (fun n : ℕ =>
          1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1))))
          atTop (nhds 0) := by
        have harg : Tendsto (fun n : ℕ =>
            -(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1))) atTop (nhds 0) := by
          simpa using hstep_lim.const_mul (-(oddEigenval k) ^ 2)
        have hexp : Tendsto (fun n : ℕ =>
            Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1))))
            atTop (nhds 1) := by
          simpa only [Function.comp_def, Real.exp_zero] using
            Real.continuous_exp.continuousAt.tendsto.comp harg
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
      refine squeeze_zero (fun n => mul_nonneg (sub_nonneg.mpr (hexp_le n k))
        (oddStageTerm_nonneg ht_mono n _ k)) (fun n => ?_) h1
      have hterm_le := oddStageTerm_le_inv_sq ht0 ht_mono n (le_rfl : t (2 * n + 1) ≤ _) k
      have hinv_le : 1 / (oddEigenval k) ^ 2 ≤ 1 := by
        have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        have h2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
        exact div_le_one_of_le₀ (by linarith [oddEigenval_sq_ge_pi_sq k]) (sq_nonneg _)
      calc
        (1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1)))) *
            oddStageTerm t n (t (2 * n + 1)) k
          ≤ (1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1)))) *
              (1 / (oddEigenval k) ^ 2) :=
            mul_le_mul_of_nonneg_left hterm_le (sub_nonneg.mpr (hexp_le n k))
        _ ≤ (1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1)))) * 1 :=
            mul_le_mul_of_nonneg_left hinv_le (sub_nonneg.mpr (hexp_le n k))
        _ = 1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1))) := mul_one _
    · refine Eventually.of_forall fun n k => ?_
      have hexp_nonneg : 0 ≤ Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1))) :=
        Real.exp_nonneg _
      have hnonneg : 0 ≤ (1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1)))) *
          oddStageTerm t n (t (2 * n + 1)) k :=
        mul_nonneg (sub_nonneg.mpr (hexp_le n k)) (oddStageTerm_nonneg ht_mono n _ k)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc
        (1 - Real.exp (-(oddEigenval k) ^ 2 * (t (2 * n + 2) - t (2 * n + 1)))) *
            oddStageTerm t n (t (2 * n + 1)) k
          ≤ 1 * (1 / (oddEigenval k) ^ 2) :=
            mul_le_mul (by linarith)
              (oddStageTerm_le_inv_sq ht0 ht_mono n le_rfl k)
              (oddStageTerm_nonneg ht_mono n _ k) zero_le_one
        _ = 1 / (oddEigenval k) ^ 2 := one_mul _
  have hconst_lim : Tendsto (fun _ : ℕ => M / u₀ - m / u₀) atTop (nhds 0) := by
    convert hlim_zero using 1
    ext n
    exact hdiff_eq n
  have hzero_eq : (0 : ℝ) = M / u₀ - m / u₀ := tendsto_nhds_unique hconst_lim tendsto_const_nhds
  have hlt_div : m / u₀ < M / u₀ := div_lt_div_of_pos_right hmM hu₀
  linarith

/-- Total mass invariance (`arXiv:2002.01536`, Section 1–2): for all $\tau \ge t_1$,
$m \le \mu(\tau) \le M$. -/
theorem totalMass_mem_Icc_of_ge_t1 {u₀ M m : ℝ} {t : ℕ → ℝ}
    (hu₀ : 0 < u₀) (hmM : m < M)
    (ht : IsSwitchingSequence u₀ M m t) {τ : ℝ} (hτ : t 1 ≤ τ) :
    m ≤ totalMass (switchingControl u₀ t) τ ∧ totalMass (switchingControl u₀ t) τ ≤ M := by
  obtain ⟨_, _, hM_unit, hm_unit⟩ := (isSwitchingSequence_iff_unit hu₀ t).mp ht
  have ht_top := tendsto_switchingSequence_atTop hu₀ hmM ht
  rcases ht with ⟨ht0, ht_mono, _, _⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp ht_top (τ + 1))
  have hex_gt : ∃ j : ℕ, τ < t j := ⟨N, by linarith [hN N le_rfl]⟩
  classical
  let k := Nat.find hex_gt
  have hk_gt : τ < t k := Nat.find_spec hex_gt
  have hk_ne_zero : k ≠ 0 := by
    intro hk0; rw [hk0] at hk_gt; linarith [ht_mono (Nat.zero_lt_one)]
  have hk_ne_one : k ≠ 1 := by
    intro hk1; rw [hk1] at hk_gt; linarith
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
  rw [hr_eq] at hk_gt
  have hr_ge_one : 1 ≤ r := by omega
  have hr_le : t r ≤ τ := by
    by_contra! hlt
    have hlt_k : r < k := by rw [hr_eq]; exact Nat.lt_succ_self r
    exact Nat.find_min hex_gt hlt_k hlt
  have heven_val : ∀ j : ℕ, evenStageMass t j (t (2 * j + 1)) = M / u₀ := by
    intro j
    have hM' := hM_unit j
    rw [totalMass_switchingControl_eq_mul, one_mul,
      totalMass_unit_eq_evenStageMass ht0 ht_mono j (ht_mono.monotone (by omega))
        (fun s hs => unitSwitchingControl_of_even_stage hs.1 hs.2)] at hM'
    exact hM'
  have hodd_val : ∀ j : ℕ, oddStageMass t j (t (2 * j + 2)) = m / u₀ := by
    intro j
    have hm' := hm_unit j
    rw [totalMass_switchingControl_eq_mul, one_mul,
      totalMass_unit_eq_oddStageMass ht0 ht_mono j (ht_mono.monotone (by omega))
        (fun s hs => unitSwitchingControl_of_odd_stage ht_mono hs.1 hs.2)] at hm'
    exact hm'
  have hunit_bounds : m / u₀ ≤ totalMass (unitSwitchingControl t) τ ∧
      totalMass (unitSwitchingControl t) τ ≤ M / u₀ := by
    rcases Nat.even_or_odd r with ⟨p, hp⟩ | ⟨n, rfl⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      have hr_eq' : r = 2 * (n + 1) := by omega
      rw [hr_eq'] at hr_le hk_gt
      have hmass_τ : totalMass (unitSwitchingControl t) τ = evenStageMass t (n + 1) τ :=
        totalMass_unit_eq_evenStageMass ht0 ht_mono (n + 1) hr_le
          (fun s hs =>
            unitSwitchingControl_of_even_stage hs.1 (lt_of_lt_of_le hs.2 hk_gt.le))
      have hmass_lo : evenStageMass t (n + 1) (t (2 * (n + 1))) = m / u₀ := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, evenStageMass_succ_eq_oddStageMass_at_even]
        exact hodd_val n
      have hmono := (evenStageMass_strictMonoOn ht0 ht_mono (n + 1)).monotoneOn
      rw [hmass_τ, ← hmass_lo, ← heven_val (n + 1)]
      exact ⟨hmono le_rfl hr_le hr_le, hmono hr_le (le_trans hr_le hk_gt.le) hk_gt.le⟩
    · have hmass_τ : totalMass (unitSwitchingControl t) τ = oddStageMass t n τ :=
        totalMass_unit_eq_oddStageMass ht0 ht_mono n hr_le
          (fun s hs =>
            unitSwitchingControl_of_odd_stage ht_mono hs.1 (lt_of_lt_of_le hs.2 hk_gt.le))
      have hmass_hi : oddStageMass t n (t (2 * n + 1)) = M / u₀ := by
        rw [oddStageMass_eq_evenStageMass_at_odd]; exact heven_val n
      have hanti := (oddStageMass_strictAntiOn ht0 ht_mono n).antitoneOn
      rw [hmass_τ, ← hodd_val n, ← hmass_hi]
      exact ⟨hanti hr_le (le_trans hr_le hk_gt.le) hk_gt.le, hanti le_rfl hr_le hr_le⟩
  rw [totalMass_switchingControl_eq_mul]
  refine ⟨?_, ?_⟩
  · calc m = u₀ * (m / u₀) := (mul_div_cancel₀ m hu₀.ne').symm
      _ ≤ u₀ * totalMass (unitSwitchingControl t) τ :=
          mul_le_mul_of_nonneg_left hunit_bounds.1 hu₀.le
  · calc u₀ * totalMass (unitSwitchingControl t) τ
        ≤ u₀ * (M / u₀) := mul_le_mul_of_nonneg_left hunit_bounds.2 hu₀.le
      _ = M := mul_div_cancel₀ M hu₀.ne'

/-- Uniqueness of the heat solution determined by a switching sequence (`arXiv:2002.01536`,
Section 2). -/
theorem heatSolution_unique_of_switchingSequence {u₀ : ℝ} {t₁ t₂ : ℕ → ℝ} (ht : t₁ = t₂) :
    heatSolution (switchingControl u₀ t₁) = heatSolution (switchingControl u₀ t₂) := by
  subst ht
  rfl

/-- Combined existence and uniqueness of the heat solution associated with the switching control
problem (`arXiv:2002.01536`, Section 2). -/
theorem exists_unique_heatSolution_switchingSequence {u₀ M m : ℝ}
    (hu₀ : 0 < u₀) (hm : 0 < m) (hmM : m < M) (hM : M < u₀) :
    ∃! u : ℝ → ℝ → ℝ, ∃ t : ℕ → ℝ,
      IsSwitchingSequence u₀ M m t ∧ u = heatSolution (switchingControl u₀ t) := by
  obtain ⟨t, ht, ht_uniq⟩ := exists_unique_switchingSequence hu₀ hm hmM hM
  refine ⟨heatSolution (switchingControl u₀ t), ⟨t, ht, rfl⟩, ?_⟩
  rintro u ⟨t', ht', rfl⟩
  rw [ht_uniq t' ht']

end Papers.arxiv_2002_01536
