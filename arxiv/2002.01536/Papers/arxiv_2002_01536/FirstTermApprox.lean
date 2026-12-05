module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2002_01536.Defs

/-!
# First-Term Approximation of the Switching Sequence (`arXiv:2002.01536`, Section 3)

Formalizes the first-mode truncation $\tilde{\mu}(t)$ of the total mass series (`eq:3.1`), the
symmetric mass thresholds $M = \frac{8}{\pi^2}(1 - \alpha)$ and $m = \frac{8}{\pi^2}\alpha$
(`eq:3.2`–`eq:3.3`), the closed-form switching times $t_n$ (`eq:3.4`–`eq:3.9`), their constant
step size $t_{n+1} - t_n = \frac{1}{\pi^2}\ln\frac{1-\alpha}{\alpha}$, verification and
uniqueness of the first-term switching sequence, and the lower bound $\tilde{\mu}(t) \le \mu(t)$.
-/

public section

namespace Papers.arxiv_2002_01536

open scoped BigOperators
open MeasureTheory Set Filter

/-! ### 1. First-term truncated mass and symmetric thresholds (`eq:3.1`–`eq:3.3`) -/

/-- First-term truncated mass $\tilde{\mu}(t) = 8 \int_0^t \phi(\tau) e^{-\lambda_1^2 (t - \tau)}
\,d\tau$ (`eq:3.1`), where $\lambda_1 = \pi$. -/
noncomputable def firstTermMass (ϕ : ℝ → ℝ) (t : ℝ) : ℝ :=
  8 * ∫ τ in (0 : ℝ)..t, ϕ τ * Real.exp (-(oddEigenval 0) ^ 2 * (t - τ))

lemma firstTermMass_def (ϕ : ℝ → ℝ) (t : ℝ) :
    firstTermMass ϕ t =
      8 * ∫ τ in (0 : ℝ)..t, ϕ τ * Real.exp (-(oddEigenval 0) ^ 2 * (t - τ)) := by
  unfold firstTermMass; rfl

@[simp]
lemma firstTermMass_zero (ϕ : ℝ → ℝ) : firstTermMass ϕ 0 = 0 := by
  simp [firstTermMass]

/-- Factored form $\tilde{\mu}(t) = 8 e^{-\pi^2 t} \int_0^t \phi(\tau) e^{\pi^2 \tau}\,d\tau$. -/
theorem firstTermMass_eq_exp_mul_integral (ϕ : ℝ → ℝ) (t : ℝ) :
    firstTermMass ϕ t =
      8 * Real.exp (-Real.pi ^ 2 * t) * ∫ τ in (0 : ℝ)..t, ϕ τ * Real.exp (Real.pi ^ 2 * τ) := by
  unfold firstTermMass
  rw [oddEigenval_zero]
  have hfun : (fun τ : ℝ => ϕ τ * Real.exp (-Real.pi ^ 2 * (t - τ))) =
      fun τ : ℝ => Real.exp (-Real.pi ^ 2 * t) * (ϕ τ * Real.exp (Real.pi ^ 2 * τ)) := by
    ext τ
    have hexp : -Real.pi ^ 2 * (t - τ) = -Real.pi ^ 2 * t + Real.pi ^ 2 * τ := by ring
    rw [hexp, Real.exp_add]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- Upper mass threshold $M = \frac{8}{\pi^2}(1 - \alpha)$ (`eq:3.2`). -/
noncomputable def firstTermUpper (α : ℝ) : ℝ :=
  (8 / Real.pi ^ 2) * (1 - α)

/-- Lower mass threshold $m = \frac{8}{\pi^2}\alpha$ (`eq:3.3`). -/
noncomputable def firstTermLower (α : ℝ) : ℝ :=
  (8 / Real.pi ^ 2) * α

lemma firstTermUpper_def (α : ℝ) :
    firstTermUpper α = (8 / Real.pi ^ 2) * (1 - α) := by
  unfold firstTermUpper; rfl

lemma firstTermLower_def (α : ℝ) :
    firstTermLower α = (8 / Real.pi ^ 2) * α := by
  unfold firstTermLower; rfl

private lemma eight_lt_pi_sq : (8 : ℝ) < Real.pi ^ 2 := by
  have hzeta := hasSum_zeta_two.summable
  have hpartial : ∑ i ∈ Finset.range 4, (1 : ℝ) / (i : ℝ) ^ 2 ≤
      ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
    hzeta.sum_le_tsum (Finset.range 4) (fun _ _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hpartial
  norm_num at hpartial
  linarith

/-- Ordering $0 < m < M < 1$ of the symmetric thresholds for $0 < \alpha < \frac{1}{2}$. -/
lemma firstTermThresholds_ordered {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    0 < firstTermLower α ∧ firstTermLower α < firstTermUpper α ∧ firstTermUpper α < 1 := by
  unfold firstTermLower firstTermUpper
  have hc_pos : 0 < 8 / Real.pi ^ 2 := div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hc_lt_one : 8 / Real.pi ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos Real.pi_pos)).mpr eight_lt_pi_sq
  refine ⟨mul_pos hc_pos hα0, mul_lt_mul_of_pos_left (by linarith) hc_pos, ?_⟩
  nlinarith

/-! ### 2. Closed-form first-term switching sequence (`eq:3.4`–`eq:3.9`) -/

/-- Closed-form first-term switching times $t_0 = 0$ and
$t_n = \frac{1}{\pi^2} \ln \frac{(1 - \alpha)^{n-1}}{\alpha^n}$ for $n \ge 1$. -/
noncomputable def firstTermSwitchTime (α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (1 / Real.pi ^ 2) * Real.log ((1 - α) ^ (n - 1) / α ^ n)

lemma firstTermSwitchTime_def (α : ℝ) (n : ℕ) :
    firstTermSwitchTime α n =
      if n = 0 then 0 else (1 / Real.pi ^ 2) * Real.log ((1 - α) ^ (n - 1) / α ^ n) := by
  unfold firstTermSwitchTime; rfl

@[simp]
lemma firstTermSwitchTime_zero (α : ℝ) : firstTermSwitchTime α 0 = 0 := by
  simp [firstTermSwitchTime]

lemma firstTermSwitchTime_of_pos (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    firstTermSwitchTime α n = (1 / Real.pi ^ 2) * Real.log ((1 - α) ^ (n - 1) / α ^ n) := by
  simp [firstTermSwitchTime, Nat.ne_of_gt hn]

/-- Exponential identity $e^{\pi^2 t_n} = \frac{(1 - \alpha)^{n-1}}{\alpha^n}$ valid for all
$n \in \mathbb{N}$ (reducing to $1 = 1$ at $n = 0$). -/
theorem exp_pi_sq_firstTermSwitchTime {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    Real.exp (Real.pi ^ 2 * firstTermSwitchTime α n) = (1 - α) ^ (n - 1) / α ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [firstTermSwitchTime_of_pos α hn]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have harg : Real.pi ^ 2 * ((1 / Real.pi ^ 2) * Real.log ((1 - α) ^ (n - 1) / α ^ n)) =
        Real.log ((1 - α) ^ (n - 1) / α ^ n) := by
      field_simp [hpi]
    have hpos : 0 < (1 - α) ^ (n - 1) / α ^ n :=
      div_pos (pow_pos (by linarith) _) (pow_pos hα0 _)
    rw [harg, Real.exp_log hpos]

/-- Exponential identity $e^{-\pi^2 t_n} = \frac{\alpha^n}{(1 - \alpha)^{n-1}}$ (`eq:3.8`) for
$n \ge 1$. -/
theorem exp_neg_pi_sq_firstTermSwitchTime {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-Real.pi ^ 2 * firstTermSwitchTime α n) = α ^ n / (1 - α) ^ (n - 1) := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [firstTermSwitchTime_of_pos α hn]
  have harg : -Real.pi ^ 2 * ((1 / Real.pi ^ 2) * Real.log ((1 - α) ^ (n - 1) / α ^ n)) =
      -Real.log ((1 - α) ^ (n - 1) / α ^ n) := by
    field_simp [hpi]
  have hpos : 0 < (1 - α) ^ (n - 1) / α ^ n :=
    div_pos (pow_pos (by linarith) _) (pow_pos hα0 _)
  rw [harg, Real.exp_neg, Real.exp_log hpos, inv_div]

/-- First switching time identity $e^{-\pi^2 t_1} = \alpha$ (`eq:3.4`). -/
lemma exp_neg_pi_sq_firstTermSwitchTime_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-Real.pi ^ 2 * firstTermSwitchTime α 1) = α := by
  simpa using exp_neg_pi_sq_firstTermSwitchTime hα0 hα1 (le_refl 1)

/-- Second switching time identity $e^{-\pi^2 t_2} = \frac{\alpha^2}{1 - \alpha}$ (`eq:3.6`). -/
lemma exp_neg_pi_sq_firstTermSwitchTime_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-Real.pi ^ 2 * firstTermSwitchTime α 2) = α ^ 2 / (1 - α) := by
  simpa using exp_neg_pi_sq_firstTermSwitchTime hα0 hα1 (by decide : 1 ≤ 2)

/-- Third switching time identity $e^{-\pi^2 t_3} = \frac{\alpha^3}{(1 - \alpha)^2}$. -/
lemma exp_neg_pi_sq_firstTermSwitchTime_three {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-Real.pi ^ 2 * firstTermSwitchTime α 3) = α ^ 3 / (1 - α) ^ 2 := by
  simpa using exp_neg_pi_sq_firstTermSwitchTime hα0 hα1 (by decide : 1 ≤ 3)

/-- Fourth switching time identity $e^{-\pi^2 t_4} = \frac{\alpha^4}{(1 - \alpha)^3}$. -/
lemma exp_neg_pi_sq_firstTermSwitchTime_four {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.exp (-Real.pi ^ 2 * firstTermSwitchTime α 4) = α ^ 4 / (1 - α) ^ 3 := by
  simpa using exp_neg_pi_sq_firstTermSwitchTime hα0 hα1 (by decide : 1 ≤ 4)

/-- Constant switching interval $t_{n+1} - t_n = \frac{1}{\pi^2}\ln\frac{1 - \alpha}{\alpha}$
independent of $n \ge 1$. -/
theorem firstTermSwitchTime_sub_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    firstTermSwitchTime α (n + 1) - firstTermSwitchTime α n =
      (1 / Real.pi ^ 2) * Real.log ((1 - α) / α) := by
  rw [firstTermSwitchTime_of_pos α (by omega : 1 ≤ n + 1), firstTermSwitchTime_of_pos α hn]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
  have hpos1 : (1 - α) ^ n / α ^ (n + 1) ≠ 0 :=
    (div_pos (pow_pos (by linarith) _) (pow_pos hα0 _)).ne'
  have hpos2 : (1 - α) ^ (n - 1) / α ^ n ≠ 0 :=
    (div_pos (pow_pos (by linarith) _) (pow_pos hα0 _)).ne'
  rw [← mul_sub, ← Real.log_div hpos1 hpos2]
  congr 2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change (1 - α) ^ (m + 1) / α ^ (m + 1 + 1) / ((1 - α) ^ m / α ^ (m + 1)) = (1 - α) / α
  simp only [pow_succ]
  field_simp [hα0.ne', (sub_pos.mpr hα1).ne']

/-- Strict monotonicity $0 = t_0 < t_1 < t_2 < \cdots$ for $0 < \alpha < \frac{1}{2}$. -/
theorem firstTermSwitchTime_strictMono {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    StrictMono (firstTermSwitchTime α) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hα1 : α < 1 := by linarith
  have hc_pos : 0 < 1 / Real.pi ^ 2 := div_pos zero_lt_one (sq_pos_of_pos Real.pi_pos)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [firstTermSwitchTime_zero, firstTermSwitchTime_of_pos α (le_refl 1)]
    simp only [Nat.sub_self, pow_zero, pow_one]
    refine mul_pos hc_pos (Real.log_pos ?_)
    exact (one_lt_div hα0).mpr (by linarith)
  · rw [← sub_pos, firstTermSwitchTime_sub_succ hα0 hα1 hn]
    refine mul_pos hc_pos (Real.log_pos ?_)
    exact (one_lt_div hα0).mpr (by linarith)

/-! ### 3. Evaluation of first-term mass along switching controls and uniqueness -/

/-- Alternating exponential sum $\sum_{j=0}^n \bigl(e^{\pi^2 t_{2j+1}} - e^{\pi^2 t_{2j}}\bigr)$
appearing in the stage integrals of $\tilde{\mu}(t)$. -/
noncomputable def firstTermAltExpSum (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (Real.exp (Real.pi ^ 2 * t (2 * j + 1)) - Real.exp (Real.pi ^ 2 * t (2 * j)))

lemma firstTermAltExpSum_def (t : ℕ → ℝ) (n : ℕ) :
    firstTermAltExpSum t n =
      ∑ j ∈ Finset.range (n + 1),
        (Real.exp (Real.pi ^ 2 * t (2 * j + 1)) - Real.exp (Real.pi ^ 2 * t (2 * j))) := by
  unfold firstTermAltExpSum; rfl

@[simp]
lemma firstTermAltExpSum_zero (t : ℕ → ℝ) :
    firstTermAltExpSum t 0 = Real.exp (Real.pi ^ 2 * t 1) - Real.exp (Real.pi ^ 2 * t 0) := by
  simp [firstTermAltExpSum]

lemma firstTermAltExpSum_succ (t : ℕ → ℝ) (n : ℕ) :
    firstTermAltExpSum t (n + 1) =
      firstTermAltExpSum t n +
        (Real.exp (Real.pi ^ 2 * t (2 * n + 3)) - Real.exp (Real.pi ^ 2 * t (2 * n + 2))) := by
  unfold firstTermAltExpSum
  rw [Finset.sum_range_succ]
  congr 1

private lemma unitSwitchingControl_eq_one (t : ℕ → ℝ) (τ : ℝ) :
    unitSwitchingControl t τ = switchingControl 1 t τ := by
  rw [switchingControl_eq_u₀_mul_unit, one_mul]

private lemma eqOn_switchingControl_indicator {u₀ : ℝ} {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht : StrictMono t) (N : ℕ) :
    EqOn (switchingControl u₀ t)
      (fun τ : ℝ =>
        ∑ j ∈ Finset.range N, (Ico (t (2 * j)) (t (2 * j + 1))).indicator (fun _ => u₀) τ)
      (Iio (t (2 * N))) := by
  intro τ hτ
  simp only [mem_Iio] at hτ
  rcases lt_or_ge τ 0 with hneg | hnonneg
  · rw [switchingControl_of_lt_zero ht0 ht.monotone hneg]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : τ ∉ Ico (t (2 * j)) (t (2 * j + 1)) := by
      simp only [mem_Ico, not_and_or, not_le]
      left
      have h0 : 0 ≤ t (2 * j) := ht0 ▸ ht.monotone (Nat.zero_le _)
      linarith
    simp [hnot]
  · have hex : ∃ m : ℕ, m < 2 * N ∧ t m ≤ τ ∧ τ < t (m + 1) := by
      have hex_all : ∃ m : ℕ, t m ≤ τ ∧ τ < t (m + 1) := by
        induction N with
        | zero =>
          simp only [mul_zero, ht0] at hτ
          linarith
        | succ N ih =>
          rcases lt_or_ge τ (t (2 * N)) with hlt | hge
          · exact ih hlt
          · rcases lt_or_ge τ (t (2 * N + 1)) with hmid | hge'
            · exact ⟨2 * N, hge, hmid⟩
            · exact ⟨2 * N + 1, hge', hτ⟩
      rcases hex_all with ⟨m, hm1, hm2⟩
      refine ⟨m, ?_, hm1, hm2⟩
      by_contra hge
      push Not at hge
      have hle : t (2 * N) ≤ t m := ht.monotone hge
      linarith
    rcases hex with ⟨m, hm_lt, hm1, hm2⟩
    rcases Nat.even_or_odd m with ⟨k, hm_eq⟩ | ⟨k, hm_eq⟩
    · have hm2k : m = 2 * k := by omega
      subst hm2k
      have hk_lt : k < N := by omega
      rw [switchingControl_of_even_stage hm1 hm2]
      dsimp only
      symm
      rw [Finset.sum_eq_single k]
      · simp [hm1, hm2]
      · intro j _ hjk
        have hnot : τ ∉ Ico (t (2 * j)) (t (2 * j + 1)) := by
          simp only [mem_Ico, not_and_or, not_le]
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · right
            have hle : t (2 * j + 1) ≤ t (2 * k) := ht.monotone (by omega)
            linarith
          · left
            have hle : t (2 * k + 1) ≤ t (2 * j) := ht.monotone (by omega)
            linarith
        simp [hnot]
      · intro hk_not
        exact False.elim (hk_not (Finset.mem_range.mpr hk_lt))
    · have hm2k : m = 2 * k + 1 := by omega
      subst hm2k
      rw [switchingControl_of_odd_stage ht hm1 hm2]
      dsimp only
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : τ ∉ Ico (t (2 * j)) (t (2 * j + 1)) := by
        simp only [mem_Ico, not_and_or, not_le]
        rcases le_or_gt j k with hle_jk | hgt_jk
        · right
          have hle : t (2 * j + 1) ≤ t (2 * k + 1) := ht.monotone (by omega)
          linarith
        · left
          have hle : t (2 * k + 2) ≤ t (2 * j) := ht.monotone (by omega)
          linarith
      simp [hnot]

private lemma integrable_switchingControl_of_lt {u₀ : ℝ} {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht : StrictMono t) {a b : ℝ} {N : ℕ} (hb : max a b < t (2 * N)) :
    IntervalIntegrable (switchingControl u₀ t) MeasureTheory.volume a b := by
  let g : ℝ → ℝ := fun τ =>
    ∑ j ∈ Finset.range N, (Ico (t (2 * j)) (t (2 * j + 1))).indicator (fun _ => u₀) τ
  have hg_int : IntervalIntegrable g MeasureTheory.volume a b := by
    have hsum := IntervalIntegrable.sum
      (f := fun j (τ : ℝ) => (Ico (t (2 * j)) (t (2 * j + 1))).indicator (fun _ => u₀) τ)
      (μ := MeasureTheory.volume) (a := a) (b := b) (Finset.range N) fun j _ =>
        ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico,
         (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico⟩
    have heq : (∑ j ∈ Finset.range N,
        fun τ : ℝ => (Ico (t (2 * j)) (t (2 * j + 1))).indicator (fun _ => u₀) τ) = g := by
      ext τ
      simp [g]
    rwa [heq] at hsum
  have hae : (fun τ => switchingControl u₀ t τ) =ᵐ[MeasureTheory.volume.restrict (uIoc a b)] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun τ hτ => ?_
    have hτ_lt : τ < t (2 * N) := by
      rcases le_total a b with hab | hba
      · rw [uIoc_of_le hab] at hτ
        exact hτ.2.trans_lt ((le_max_right a b).trans_lt hb)
      · rw [uIoc_of_ge hba] at hτ
        exact hτ.2.trans_lt ((le_max_left a b).trans_lt hb)
    exact eqOn_switchingControl_indicator ht0 ht N hτ_lt
  exact hg_int.congr_ae hae.symm

private lemma integrable_unitSwitchingControl_mul_exp {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht : StrictMono t) {a b : ℝ} {N : ℕ} (hb : max a b < t (2 * N)) :
    IntervalIntegrable (fun τ : ℝ => unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ))
      MeasureTheory.volume a b := by
  have hfun : (fun τ : ℝ => unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ)) =
      fun τ : ℝ => Real.exp (Real.pi ^ 2 * τ) * switchingControl 1 t τ := by
    ext τ
    rw [unitSwitchingControl_eq_one]
    ring
  rw [hfun]
  exact (integrable_switchingControl_of_lt ht0 ht hb).continuousOn_mul
    (by fun_prop : Continuous fun τ : ℝ => Real.exp (Real.pi ^ 2 * τ)).continuousOn

private lemma integral_exp_pi_sq (a b : ℝ) :
    ∫ τ in a..b, Real.exp (Real.pi ^ 2 * τ) =
      (Real.exp (Real.pi ^ 2 * b) - Real.exp (Real.pi ^ 2 * a)) / Real.pi ^ 2 := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ => Real.exp (Real.pi ^ 2 * y) / Real.pi ^ 2)
        (Real.exp (Real.pi ^ 2 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => Real.pi ^ 2 * y) (Real.pi ^ 2 * 1) x :=
      (hasDerivAt_id x).const_mul (Real.pi ^ 2)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (Real.pi ^ 2 * y))
        (Real.exp (Real.pi ^ 2 * x) * (Real.pi ^ 2 * 1)) x :=
      (Real.hasDerivAt_exp (Real.pi ^ 2 * x)).comp x h1
    convert h2.div_const (Real.pi ^ 2) using 1
    field_simp [hpi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

private lemma integral_unit_even_stage {t : ℕ → ℝ} (ht : StrictMono t) (j : ℕ) :
    ∫ τ in (t (2 * j))..(t (2 * j + 1)),
      unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ) =
    (Real.exp (Real.pi ^ 2 * t (2 * j + 1)) - Real.exp (Real.pi ^ 2 * t (2 * j))) /
      Real.pi ^ 2 := by
  have hle : t (2 * j) ≤ t (2 * j + 1) := ht.monotone (by omega)
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn (fun τ : ℝ => unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ))
      (fun τ : ℝ => Real.exp (Real.pi ^ 2 * τ)) (Ioo (t (2 * j)) (t (2 * j + 1))) := by
    intro τ hτ
    dsimp only
    rw [unitSwitchingControl_eq_one, switchingControl_of_even_stage hτ.1.le hτ.2, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle]
  exact integral_exp_pi_sq (t (2 * j)) (t (2 * j + 1))

private lemma integral_unit_odd_stage {t : ℕ → ℝ} (ht : StrictMono t) (j : ℕ) :
    ∫ τ in (t (2 * j + 1))..(t (2 * j + 2)),
      unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ) = 0 := by
  have hle : t (2 * j + 1) ≤ t (2 * j + 2) := ht.monotone (by omega)
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn (fun τ : ℝ => unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ))
      (fun _ : ℝ => (0 : ℝ)) (Ioo (t (2 * j + 1)) (t (2 * j + 2))) := by
    intro τ hτ
    dsimp only
    rw [unitSwitchingControl_eq_one, switchingControl_of_odd_stage ht hτ.1.le hτ.2, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  simp

private lemma integral_unit_prefix {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    (∫ τ in (0 : ℝ)..(t (2 * n + 1)),
        unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ)) =
      (1 / Real.pi ^ 2) * firstTermAltExpSum t n ∧
    (∫ τ in (0 : ℝ)..(t (2 * n + 2)),
        unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ)) =
      (1 / Real.pi ^ 2) * firstTermAltExpSum t n := by
  induction n with
  | zero =>
    have h1 : ∫ τ in (0 : ℝ)..(t 1),
        unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ) =
        (1 / Real.pi ^ 2) * firstTermAltExpSum t 0 := by
      have h0eq : (0 : ℝ) = t (2 * 0) := by simp [ht0]
      rw [h0eq]
      simpa [firstTermAltExpSum_zero, div_eq_inv_mul] using integral_unit_even_stage ht 0
    refine ⟨h1, ?_⟩
    have hb1 : max (0 : ℝ) (t 1) < t (2 * 1) := by
      rw [max_eq_right (ht0 ▸ ht.monotone (Nat.zero_le 1))]
      exact ht (by omega)
    have hb2 : max (t 1) (t 2) < t (2 * 2) := by
      rw [max_eq_right (ht.monotone (by omega))]
      exact ht (by omega)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (integrable_unitSwitchingControl_mul_exp ht0 ht hb1)
      (integrable_unitSwitchingControl_mul_exp ht0 ht hb2), h1]
    have h2 : ∫ τ in (t 1)..(t 2),
        unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ) = 0 := by
      simpa using integral_unit_odd_stage ht 0
    rw [h2, add_zero]
  | succ n ih =>
    have hidx1 : 2 * (n + 1) = 2 * n + 2 := by omega
    have hodd : ∫ τ in (0 : ℝ)..(t (2 * (n + 1) + 1)),
        unitSwitchingControl t τ * Real.exp (Real.pi ^ 2 * τ) =
        (1 / Real.pi ^ 2) * firstTermAltExpSum t (n + 1) := by
      have hb1 : max (0 : ℝ) (t (2 * (n + 1))) < t (2 * (n + 2)) := by
        rw [max_eq_right (ht0 ▸ ht.monotone (Nat.zero_le _))]
        exact ht (by omega)
      have hb2 : max (t (2 * (n + 1))) (t (2 * (n + 1) + 1)) < t (2 * (n + 2)) := by
        rw [max_eq_right (ht.monotone (by omega))]
        exact ht (by omega)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (integrable_unitSwitchingControl_mul_exp ht0 ht hb1)
        (integrable_unitSwitchingControl_mul_exp ht0 ht hb2),
        hidx1, ih.2, ← hidx1, integral_unit_even_stage ht (n + 1), firstTermAltExpSum_succ]
      ring_nf
    refine ⟨hodd, ?_⟩
    have hb3 : max (0 : ℝ) (t (2 * (n + 1) + 1)) < t (2 * (n + 3)) := by
      rw [max_eq_right (ht0 ▸ ht.monotone (Nat.zero_le _))]
      exact ht (by omega)
    have hb4 : max (t (2 * (n + 1) + 1)) (t (2 * (n + 1) + 2)) < t (2 * (n + 3)) := by
      rw [max_eq_right (ht.monotone (by omega))]
      exact ht (by omega)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (integrable_unitSwitchingControl_mul_exp ht0 ht hb3)
      (integrable_unitSwitchingControl_mul_exp ht0 ht hb4),
      hodd, integral_unit_odd_stage ht (n + 1), add_zero]

/-- Value of $\tilde{\mu}(t_{2n+1})$ along any strictly increasing switching sequence with
$t_0 = 0$. -/
theorem firstTermMass_unit_odd_stage {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    firstTermMass (unitSwitchingControl t) (t (2 * n + 1)) =
      (8 / Real.pi ^ 2) * (firstTermAltExpSum t n / Real.exp (Real.pi ^ 2 * t (2 * n + 1))) := by
  rw [firstTermMass_eq_exp_mul_integral, (integral_unit_prefix ht0 ht n).1]
  have hneg : -Real.pi ^ 2 * t (2 * n + 1) = -(Real.pi ^ 2 * t (2 * n + 1)) := by ring
  rw [hneg, Real.exp_neg]
  ring

/-- Value of $\tilde{\mu}(t_{2n+2})$ along any strictly increasing switching sequence with
$t_0 = 0$. -/
theorem firstTermMass_unit_even_stage {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t) (n : ℕ) :
    firstTermMass (unitSwitchingControl t) (t (2 * n + 2)) =
      (8 / Real.pi ^ 2) * (firstTermAltExpSum t n / Real.exp (Real.pi ^ 2 * t (2 * n + 2))) := by
  rw [firstTermMass_eq_exp_mul_integral, (integral_unit_prefix ht0 ht n).2]
  have hneg : -Real.pi ^ 2 * t (2 * n + 2) = -(Real.pi ^ 2 * t (2 * n + 2)) := by ring
  rw [hneg, Real.exp_neg]
  ring

/-- Predicate stating that $t : \mathbb{N} \to \mathbb{R}$ is a first-term switching sequence
between thresholds $M$ and $m$. -/
def IsFirstTermSwitchingSequence (M m : ℝ) (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧
    (∀ n : ℕ, firstTermMass (unitSwitchingControl t) (t (2 * n + 1)) = M) ∧
    (∀ n : ℕ, firstTermMass (unitSwitchingControl t) (t (2 * n + 2)) = m)

private lemma firstTermAltExpSum_switchTime {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    firstTermAltExpSum (firstTermSwitchTime α) n = (1 - α) ^ (2 * n + 1) / α ^ (2 * n + 1) := by
  induction n with
  | zero =>
    rw [firstTermAltExpSum_zero, exp_pi_sq_firstTermSwitchTime hα0 hα1 1,
      exp_pi_sq_firstTermSwitchTime hα0 hα1 0]
    simp only [Nat.sub_self, pow_zero, pow_one, mul_zero]
    field_simp [hα0.ne']
    ring
  | succ n ih =>
    rw [firstTermAltExpSum_succ, ih,
      exp_pi_sq_firstTermSwitchTime hα0 hα1 (2 * n + 3),
      exp_pi_sq_firstTermSwitchTime hα0 hα1 (2 * n + 2)]
    have hsub1 : 2 * n + 3 - 1 = 2 * n + 2 := by omega
    have hsub2 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
    have hexp1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    rw [hsub1, hsub2, hexp1]
    have hpow_a2 : (1 - α) ^ (2 * n + 2) = (1 - α) ^ (2 * n + 1) * (1 - α) := by
      rw [pow_succ]
    have hpow_a3 : (1 - α) ^ (2 * n + 3) = (1 - α) ^ (2 * n + 1) * (1 - α) ^ 2 := by
      have : 2 * n + 3 = (2 * n + 1) + 2 := by omega
      rw [this, pow_add]
    have hpow_b2 : α ^ (2 * n + 2) = α ^ (2 * n + 1) * α := by
      rw [pow_succ]
    have hpow_b3 : α ^ (2 * n + 3) = α ^ (2 * n + 1) * α ^ 2 := by
      have : 2 * n + 3 = (2 * n + 1) + 2 := by omega
      rw [this, pow_add]
    rw [hpow_a2, hpow_a3, hpow_b2, hpow_b3]
    field_simp [hα0.ne']
    ring

/-- The closed-form sequence `firstTermSwitchTime α` satisfies the first-term switching
equations for $0 < \alpha < \frac{1}{2}$. -/
theorem firstTermSwitchTime_isFirstTermSwitchingSequence {α : ℝ} (hα0 : 0 < α)
    (hαhalf : α < 1 / 2) :
    IsFirstTermSwitchingSequence (firstTermUpper α) (firstTermLower α)
      (firstTermSwitchTime α) := by
  have hα1 : α < 1 := by linarith
  have hmono : StrictMono (firstTermSwitchTime α) := firstTermSwitchTime_strictMono hα0 hαhalf
  refine ⟨firstTermSwitchTime_zero α, hmono, fun n => ?_, fun n => ?_⟩
  · rw [firstTermMass_unit_odd_stage (firstTermSwitchTime_zero α) hmono n,
      firstTermAltExpSum_switchTime hα0 hα1 n,
      exp_pi_sq_firstTermSwitchTime hα0 hα1 (2 * n + 1), firstTermUpper_def]
    have hsub : 2 * n + 1 - 1 = 2 * n := by omega
    rw [hsub]
    field_simp [hα0.ne', (sub_pos.mpr hα1).ne']
    ring
  · rw [firstTermMass_unit_even_stage (firstTermSwitchTime_zero α) hmono n,
      firstTermAltExpSum_switchTime hα0 hα1 n,
      exp_pi_sq_firstTermSwitchTime hα0 hα1 (2 * n + 2), firstTermLower_def]
    have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
    rw [hsub]
    field_simp [hα0.ne', (sub_pos.mpr hα1).ne']
    ring

private lemma eq_firstTermSwitchTime_of_exp_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} {x : ℝ} (hexp : Real.exp (Real.pi ^ 2 * x) = (1 - α) ^ (n - 1) / α ^ n) :
    x = firstTermSwitchTime α n := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hinj := Real.exp_injective
    (hexp.trans (exp_pi_sq_firstTermSwitchTime hα0 hα1 n).symm)
  exact mul_left_cancel₀ hpi hinj

/-- Uniqueness of the first-term switching sequence for $0 < \alpha < \frac{1}{2}$. -/
theorem firstTermSwitchTime_unique {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {t : ℕ → ℝ}
    (ht : IsFirstTermSwitchingSequence (firstTermUpper α) (firstTermLower α) t) :
    t = firstTermSwitchTime α := by
  rcases ht with ⟨ht0, ht_mono, hodd, heven⟩
  have hα1 : α < 1 := by linarith
  have hc_ne : (8 / Real.pi ^ 2 : ℝ) ≠ 0 :=
    (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)).ne'
  have hS_odd : ∀ n : ℕ,
      firstTermAltExpSum t n = (1 - α) * Real.exp (Real.pi ^ 2 * t (2 * n + 1)) := by
    intro n
    have h := hodd n
    rw [firstTermMass_unit_odd_stage ht0 ht_mono n, firstTermUpper_def] at h
    have hdiv := mul_left_cancel₀ hc_ne h
    exact (div_eq_iff (Real.exp_pos _).ne').mp hdiv
  have hS_even : ∀ n : ℕ,
      firstTermAltExpSum t n = α * Real.exp (Real.pi ^ 2 * t (2 * n + 2)) := by
    intro n
    have h := heven n
    rw [firstTermMass_unit_even_stage ht0 ht_mono n, firstTermLower_def] at h
    have hdiv := mul_left_cancel₀ hc_ne h
    exact (div_eq_iff (Real.exp_pos _).ne').mp hdiv
  have hpair : ∀ n : ℕ,
      t (2 * n + 1) = firstTermSwitchTime α (2 * n + 1) ∧
      t (2 * n + 2) = firstTermSwitchTime α (2 * n + 2) := by
    intro n
    induction n with
    | zero =>
      have h0 : firstTermAltExpSum t 0 = Real.exp (Real.pi ^ 2 * t 1) - 1 := by
        simp [firstTermAltExpSum_zero, ht0]
      have hE1 : Real.exp (Real.pi ^ 2 * t 1) = (1 - α) ^ 0 / α ^ 1 := by
        have hlin : Real.exp (Real.pi ^ 2 * t 1) - 1 =
            (1 - α) * Real.exp (Real.pi ^ 2 * t 1) := by
          simpa [h0] using hS_odd 0
        have hmul : α * Real.exp (Real.pi ^ 2 * t 1) = 1 := by linarith
        simp only [pow_zero, pow_one]
        exact eq_one_div_of_mul_eq_one_right hmul
      have ht1 : t 1 = firstTermSwitchTime α 1 :=
        eq_firstTermSwitchTime_of_exp_eq hα0 hα1 hE1
      refine ⟨ht1, ?_⟩
      have hE2 : Real.exp (Real.pi ^ 2 * t 2) = (1 - α) ^ 1 / α ^ 2 := by
        have hmul : α * Real.exp (Real.pi ^ 2 * t 2) =
            (1 - α) * Real.exp (Real.pi ^ 2 * t 1) := by
          simpa using (hS_even 0).symm.trans (hS_odd 0)
        rw [hE1] at hmul
        simp only [pow_zero, pow_one] at hmul ⊢
        rw [eq_div_iff (pow_ne_zero 2 hα0.ne')]
        calc
          Real.exp (Real.pi ^ 2 * t 2) * α ^ 2
            = (α * Real.exp (Real.pi ^ 2 * t 2)) * α := by ring
          _ = ((1 - α) * (1 / α)) * α := by rw [hmul]
          _ = 1 - α := by field_simp [hα0.ne']
      exact eq_firstTermSwitchTime_of_exp_eq hα0 hα1 hE2
    | succ n ih =>
      have hidx1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      have hidx2 : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
      have hSn : firstTermAltExpSum t n = (1 - α) ^ (2 * n + 1) / α ^ (2 * n + 1) := by
        rw [hS_even n, ih.2, exp_pi_sq_firstTermSwitchTime hα0 hα1 (2 * n + 2)]
        have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
        rw [hsub]
        field_simp [hα0.ne']
        ring
      have hE2n2 : Real.exp (Real.pi ^ 2 * t (2 * n + 2)) =
          (1 - α) ^ (2 * n + 1) / α ^ (2 * n + 2) := by
        rw [ih.2, exp_pi_sq_firstTermSwitchTime hα0 hα1 (2 * n + 2)]
        have hsub : 2 * n + 2 - 1 = 2 * n + 1 := by omega
        rw [hsub]
      have hE2n3 : Real.exp (Real.pi ^ 2 * t (2 * n + 3)) =
          (1 - α) ^ (2 * n + 2) / α ^ (2 * n + 3) := by
        have hstep := hS_odd (n + 1)
        rw [firstTermAltExpSum_succ, hSn, hE2n2, hidx1] at hstep
        have hmul : α * Real.exp (Real.pi ^ 2 * t (2 * n + 3)) =
            (1 - α) ^ (2 * n + 1) / α ^ (2 * n + 2) -
              (1 - α) ^ (2 * n + 1) / α ^ (2 * n + 1) := by
          linarith
        rw [eq_div_iff (pow_ne_zero _ hα0.ne')]
        have hpow_a : (1 - α) ^ (2 * n + 2) = (1 - α) ^ (2 * n + 1) * (1 - α) := by
          rw [pow_succ]
        have hpow_b2 : α ^ (2 * n + 2) = α ^ (2 * n + 1) * α := by
          rw [pow_succ]
        have hpow_b3 : α ^ (2 * n + 3) = α ^ (2 * n + 2) * α := by
          rw [pow_succ]
        rw [hpow_a, hpow_b3]
        calc
          Real.exp (Real.pi ^ 2 * t (2 * n + 3)) * (α ^ (2 * n + 2) * α)
            = (α * Real.exp (Real.pi ^ 2 * t (2 * n + 3))) * α ^ (2 * n + 2) := by ring
          _ = ((1 - α) ^ (2 * n + 1) / α ^ (2 * n + 2) -
                (1 - α) ^ (2 * n + 1) / α ^ (2 * n + 1)) * α ^ (2 * n + 2) := by rw [hmul]
          _ = (1 - α) ^ (2 * n + 1) * (1 - α) := by
                rw [hpow_b2]
                field_simp [hα0.ne']
      have ht2n3 : t (2 * n + 3) = firstTermSwitchTime α (2 * n + 3) :=
        eq_firstTermSwitchTime_of_exp_eq hα0 hα1 hE2n3
      rw [hidx1]
      refine ⟨ht2n3, ?_⟩
      rw [hidx2]
      have hE2n4 : Real.exp (Real.pi ^ 2 * t (2 * n + 4)) =
          (1 - α) ^ (2 * n + 3) / α ^ (2 * n + 4) := by
        have hmul : α * Real.exp (Real.pi ^ 2 * t (2 * n + 4)) =
            (1 - α) * Real.exp (Real.pi ^ 2 * t (2 * n + 3)) := by
          have h := (hS_even (n + 1)).symm.trans (hS_odd (n + 1))
          rwa [hidx1, hidx2] at h
        rw [hE2n3] at hmul
        rw [eq_div_iff (pow_ne_zero _ hα0.ne')]
        calc
          Real.exp (Real.pi ^ 2 * t (2 * n + 4)) * α ^ (2 * n + 4)
            = (α * Real.exp (Real.pi ^ 2 * t (2 * n + 4))) * α ^ (2 * n + 3) := by
                rw [pow_succ']
                ring
          _ = ((1 - α) * ((1 - α) ^ (2 * n + 2) / α ^ (2 * n + 3))) *
                α ^ (2 * n + 3) := by rw [hmul]
          _ = (1 - α) ^ (2 * n + 3) := by
                field_simp [hα0.ne']
                ring
      exact eq_firstTermSwitchTime_of_exp_eq hα0 hα1 hE2n4
  funext m
  rcases m with _ | m
  · simp [ht0]
  · rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hm : 2 * n + 1 = n + n + 1 := by omega
      rw [← hm]
      exact (hpair n).1
    · have hm : 2 * n + 2 = 2 * n + 1 + 1 := by omega
      rw [← hm]
      exact (hpair n).2

/-! ### 4. Comparison between first-term mass $\tilde{\mu}(t)$ and exact total mass $\mu(t)$ -/

private lemma integral_exp_neg_oddEigenval_sq_le (t : ℝ) (k : ℕ) :
    ∫ τ in (0 : ℝ)..t, Real.exp (-(oddEigenval k) ^ 2 * (t - τ)) ≤
      1 / (oddEigenval k) ^ 2 := by
  have hk : (oddEigenval k) ^ 2 ≠ 0 := (oddEigenval_sq_pos k).ne'
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt
        (fun y : ℝ => Real.exp (-(oddEigenval k) ^ 2 * (t - y)) / (oddEigenval k) ^ 2)
        (Real.exp (-(oddEigenval k) ^ 2 * (t - x))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(oddEigenval k) ^ 2 * (t - y))
        ((oddEigenval k) ^ 2) x := by
      have hsub : HasDerivAt (fun y : ℝ => t - y) (-1) x := (hasDerivAt_id x).const_sub t
      convert hsub.const_mul (-(oddEigenval k) ^ 2) using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(oddEigenval k) ^ 2 * (t - y)))
        (Real.exp (-(oddEigenval k) ^ 2 * (t - x)) * (oddEigenval k) ^ 2) x :=
      (Real.hasDerivAt_exp _).comp x h1
    convert h2.div_const ((oddEigenval k) ^ 2) using 1
    rw [mul_div_assoc, div_self hk, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  have hnonneg : 0 ≤ Real.exp (-(oddEigenval k) ^ 2 * t) / (oddEigenval k) ^ 2 :=
    div_nonneg (Real.exp_nonneg _) (oddEigenval_sq_pos k).le
  linarith

/-- Integrability of the shifted mass kernel $\tau \mapsto 8 \sum_{k=0}^\infty
e^{-\lambda_{2k+1}^2 (t - \tau)}$ on $(0, t]$. -/
theorem integrableOn_massKernel_sub (t : ℝ) :
    IntegrableOn (fun τ : ℝ => massKernel (t - τ)) (Set.Ioc 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioc_eq_empty (not_lt.mpr ht)]
    exact integrableOn_empty
  · have hfn_ker : (fun τ : ℝ => massKernel (t - τ)) =
        fun τ : ℝ => 8 * ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (t - τ)) := by
      ext τ; exact massKernel_def (t - τ)
    rw [hfn_ker]
    refine Integrable.const_mul ?_ 8
    have hF_int : ∀ k : ℕ,
        Integrable (fun τ : ℝ => Real.exp (-(oddEigenval k) ^ 2 * (t - τ)))
          (MeasureTheory.volume.restrict (Ioc 0 t)) := fun k =>
      (Continuous.intervalIntegrable (by fun_prop) 0 t).1
    have hrestrict : MeasureTheory.volume.restrict (Ioc 0 t) =
        MeasureTheory.volume.restrict (Ioo 0 t) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hrestrict]
    have hmeas_sum : AEStronglyMeasurable
        (fun τ : ℝ => ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (t - τ)))
        (MeasureTheory.volume.restrict (Ioo 0 t)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (N : ℕ) (τ : ℝ) =>
          ∑ k ∈ Finset.range N, Real.exp (-(oddEigenval k) ^ 2 * (t - τ)))
        (fun N => (by fun_prop : Continuous fun τ : ℝ =>
          ∑ k ∈ Finset.range N, Real.exp (-(oddEigenval k) ^ 2 * (t - τ))).aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun τ hτ => ?_
      exact (summable_oddExp (sub_pos.mpr hτ.2)).hasSum.tendsto_sum_nat
    have hfin : HasFiniteIntegral
        (fun τ : ℝ => ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (t - τ)))
        (MeasureTheory.volume.restrict (Ioo 0 t)) := by
      rw [HasFiniteIntegral]
      have hcongr : EqOn
          (fun τ : ℝ => ‖∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (t - τ))‖ₑ)
          (fun τ : ℝ => ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(oddEigenval k) ^ 2 * (t - τ))))
          (Ioo 0 t) := by
        intro τ hτ
        dsimp only
        have hnonneg : 0 ≤ ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (t - τ)) :=
          tsum_nonneg fun _ => Real.exp_nonneg _
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnonneg,
          ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _)
            (summable_oddExp (sub_pos.mpr hτ.2))]
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
      calc
        ∫⁻ τ in Ioo 0 t, ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(oddEigenval k) ^ 2 * (t - τ)))
          = ∑' k : ℕ, ∫⁻ τ in Ioo 0 t, ENNReal.ofReal (Real.exp (-(oddEigenval k) ^ 2 * (t - τ))) :=
            lintegral_tsum fun k =>
              (by fun_prop : Measurable fun τ : ℝ =>
                ENNReal.ofReal (Real.exp (-(oddEigenval k) ^ 2 * (t - τ)))).aemeasurable
        _ = ∑' k : ℕ,
              ∫⁻ τ in Ioc 0 t, ENNReal.ofReal (Real.exp (-(oddEigenval k) ^ 2 * (t - τ))) := by
            rw [← hrestrict]
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (1 / (oddEigenval k) ^ 2) := by
            refine tsum_le_tsum fun k => ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (hF_int k)
              (ae_of_all _ fun _ => Real.exp_nonneg _),
              ← intervalIntegral.integral_of_le ht.le]
            exact ENNReal.ofReal_le_ofReal (integral_exp_neg_oddEigenval_sq_le t k)
        _ = ENNReal.ofReal (∑' k : ℕ, 1 / (oddEigenval k) ^ 2) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              summable_inv_oddEigenval_sq).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ⟨hmeas_sum, hfin⟩

/-- Lower bound $\tilde{\mu}(t) \le \mu(t)$ whenever $\phi \ge 0$ on $(0, t]$ and the product
$\tau \mapsto \text{massKernel}(t - \tau)\phi(\tau)$ is interval-integrable on $[0, t]$. -/
theorem firstTermMass_le_totalMass_of_integrable {ϕ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hϕ_nonneg : ∀ τ ∈ Set.Ioc 0 t, 0 ≤ ϕ τ)
    (h_prod_int : IntervalIntegrable (fun τ => massKernel (t - τ) * ϕ τ)
      MeasureTheory.volume 0 t) :
    firstTermMass ϕ t ≤ totalMass ϕ t := by
  rw [firstTermMass_def, totalMass_def]
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (h_prod_int.1.mono_set Ioo_subset_Ioc_self) ?_
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun τ hτ => ?_
    exact mul_nonneg (by positivity)
      (mul_nonneg (hϕ_nonneg τ (Ioo_subset_Ioc_self hτ)) (Real.exp_nonneg _))
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun τ hτ => ?_
    have hs : 0 < t - τ := sub_pos.mpr hτ.2
    have hker : 8 * Real.exp (-(oddEigenval 0) ^ 2 * (t - τ)) ≤ massKernel (t - τ) := by
      rw [massKernel_def]
      have h0 : Real.exp (-(oddEigenval 0) ^ 2 * (t - τ)) ≤
          ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (t - τ)) :=
        (summable_oddExp hs).le_tsum 0 fun _ _ => Real.exp_nonneg _
      linarith
    calc
      8 * (ϕ τ * Real.exp (-(oddEigenval 0) ^ 2 * (t - τ)))
        = (8 * Real.exp (-(oddEigenval 0) ^ 2 * (t - τ))) * ϕ τ := by ring
      _ ≤ massKernel (t - τ) * ϕ τ :=
          mul_le_mul_of_nonneg_right hker (hϕ_nonneg τ (Ioo_subset_Ioc_self hτ))

/-- Lower bound $\tilde{\mu}(t) \le \mu(t)$ for any nonnegative bounded integrable boundary
control $\phi$ on $(0, t]$. -/
theorem firstTermMass_le_totalMass {ϕ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hϕ_nonneg : ∀ τ ∈ Set.Ioc 0 t, 0 ≤ ϕ τ)
    (hϕ_int : IntervalIntegrable ϕ MeasureTheory.volume 0 t)
    (hϕ_bdd : ∃ C : ℝ, ∀ τ ∈ Set.Ioc 0 t, ϕ τ ≤ C) :
    firstTermMass ϕ t ≤ totalMass ϕ t := by
  refine firstTermMass_le_totalMass_of_integrable ht hϕ_nonneg ?_
  obtain ⟨C, hC⟩ := hϕ_bdd
  have hbdd_ae : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Ioc 0 t)), ‖ϕ τ‖ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun τ hτ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hϕ_nonneg τ hτ)]
    exact hC τ hτ
  have hint : IntegrableOn (fun τ => massKernel (t - τ) * ϕ τ) (Ioc 0 t) := by
    have hmul := (integrableOn_massKernel_sub t).bdd_mul hϕ_int.1.aestronglyMeasurable hbdd_ae
    have hcomm : (fun τ => massKernel (t - τ) * ϕ τ) = fun τ => ϕ τ * massKernel (t - τ) := by
      ext τ; ring
    rw [hcomm]
    exact hmul
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hint

/-- Lower bound $\tilde{\mu}(t) \le \mu(t)$ along any unbounded strictly increasing switching
sequence $0 = s_0 < s_1 < s_2 < \cdots$ with $u_0 \ge 0$. -/
theorem firstTermMass_le_totalMass_switching {u₀ : ℝ} (hu₀ : 0 ≤ u₀) {s : ℕ → ℝ}
    (hs0 : s 0 = 0) (hs_mono : StrictMono s) (hs_top : Tendsto s atTop atTop)
    (t : ℝ) (ht : 0 ≤ t) :
    firstTermMass (switchingControl u₀ s) t ≤ totalMass (switchingControl u₀ s) t := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs_top (t + 1))
  have hlt : max 0 t < s (2 * M) := by
    rw [max_eq_right ht]
    have hle : t + 1 ≤ s (2 * M) := hM (2 * M) (by omega)
    linarith
  have hint_ϕ : IntervalIntegrable (switchingControl u₀ s) MeasureTheory.volume 0 t :=
    integrable_switchingControl_of_lt hs0 hs_mono hlt
  have hnonneg : ∀ τ ∈ Set.Ioc 0 t, 0 ≤ switchingControl u₀ s τ := by
    intro τ hτ
    have hτ_lt : τ < s (2 * M) := hτ.2.trans_lt ((le_max_right 0 t).trans_lt hlt)
    rw [eqOn_switchingControl_indicator hs0 hs_mono M hτ_lt]
    refine Finset.sum_nonneg fun j _ => ?_
    exact Set.indicator_nonneg (fun _ _ => hu₀) _
  have hbdd : ∃ C : ℝ, ∀ τ ∈ Set.Ioc 0 t, switchingControl u₀ s τ ≤ C := by
    refine ⟨(M : ℝ) * u₀, fun τ hτ => ?_⟩
    have hτ_lt : τ < s (2 * M) := hτ.2.trans_lt ((le_max_right 0 t).trans_lt hlt)
    rw [eqOn_switchingControl_indicator hs0 hs_mono M hτ_lt]
    calc
      ∑ j ∈ Finset.range M, (Ico (s (2 * j)) (s (2 * j + 1))).indicator (fun _ => u₀) τ
        ≤ ∑ _j ∈ Finset.range M, u₀ := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hmem : τ ∈ Ico (s (2 * j)) (s (2 * j + 1))
          · simp [hmem]
          · simp [hmem, hu₀]
      _ = (M : ℝ) * u₀ := by simp
  exact firstTermMass_le_totalMass ht hnonneg hint_ϕ hbdd

end Papers.arxiv_2002_01536
