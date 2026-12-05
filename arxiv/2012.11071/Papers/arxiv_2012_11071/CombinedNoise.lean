module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Josef Diblík, Alexandra
   Rodkina, Zdeněk Šmarda, "Stabilization of cycles for difference equations with a noisy PF
   control", arXiv:2012.11071, https://arxiv.org/abs/2012.11071, DOI:
   https://doi.org/10.1016/j.automatica.2020.108862. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2012_11071.Preliminaries
public import Papers.arxiv_2012_11071.Noise
public import Papers.arxiv_2012_11071.Multiplicative

/-!
# Proportional Feedback Impulse Cycle Stabilization: Combined Multiplicative and Additive Noise

This module formalizes the combined multiplicative and additive stochastic proportional feedback
equation and Proposition `\label{prop:combined}` of E. Braverman, J. Diblík,
A. Rodkina, and Z. Šmarda, *Stabilization of cycles for difference equations with a noisy PF
control* (`arXiv:2012.11071v1`), proved under standard Lean axioms.

## Main declarations

- `combinedPFOrbit`: trajectory $x_0$ at $n = 0$,
  $x_{n+1} = \max(f((\nu + \ell_1 \chi_{n+1}(\omega)) x_n) + \ell_2 \chi_{n+1}(\omega), 0)$
  when $k \mid n$ and $x_{n+1} = f(x_n)$ otherwise.
- `exists_delta_prob_ge_combinedPFOrbit_near_cycle`: finite-time high-probability cycle
  stabilization for `combinedPFOrbit` under `IsPFSlopeMap`, strict positivity on $(0, \infty)$,
  and `IsPFUpperChargedNoise` (Proposition `\label{prop:combined}`).
- `IsPFDensityNoise.exists_delta_prob_ge_combinedPFOrbit_near_cycle`: density-noise
  specialization of Proposition `\label{prop:combined}`.

## Source correspondence

Corresponds to `PF_impulse_cycle_AUT_for_arxiv.tex`
(`arXiv:2012.11071v1`, Equation `\label{5_new}` at line 342 and Proposition `\label{prop:combined}`
at lines 1075–1090).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2012_11071

/-! ### Combined Multiplicative and Additive Noise PF Trajectory & Proposition 1 -/

/-- Trajectory of the proportional feedback difference equation combining multiplicative and
additive stochastic perturbations at every step $n$ divisible by $k$:
$x_0$ at $n = 0$,
$x_{n+1} = \max(f((\nu + \ell_1 \chi_{n+1}(\omega)) x_n) + \ell_2 \chi_{n+1}(\omega), 0)$
when $k \mid n$, and $x_{n+1} = f(x_n)$ otherwise. -/
noncomputable def combinedPFOrbit {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ₁ ℓ₂ : ℝ)
    (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
    if k ∣ n then
      max (f ((ν + ℓ₁ * χ (n + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω n) +
        ℓ₂ * χ (n + 1) ω) 0
    else
      f (combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω n)

@[simp, grind =]
theorem combinedPFOrbit_zero {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ₁ ℓ₂ : ℝ)
    (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) :
    combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω 0 = x₀ := rfl

/-- One-step unfolding of `combinedPFOrbit`. -/
theorem combinedPFOrbit_succ {Ω : Type*} (f : ℝ → ℝ) (k : ℕ) (ν ℓ₁ ℓ₂ : ℝ)
    (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) (n : ℕ) :
    combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (n + 1) =
      if k ∣ n then
        max (f ((ν + ℓ₁ * χ (n + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω n) +
          ℓ₂ * χ (n + 1) ω) 0
      else
        f (combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω n) := rfl

@[simp]
theorem combinedPFOrbit_succ_of_dvd {Ω : Type*} (f : ℝ → ℝ) {k : ℕ} (ν ℓ₁ ℓ₂ : ℝ)
    (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : k ∣ n) :
    combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (n + 1) =
      max (f ((ν + ℓ₁ * χ (n + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω n) +
        ℓ₂ * χ (n + 1) ω) 0 := by simp [combinedPFOrbit_succ, h]

@[simp]
theorem combinedPFOrbit_succ_of_not_dvd {Ω : Type*} (f : ℝ → ℝ) {k : ℕ} (ν ℓ₁ ℓ₂ : ℝ)
    (χ : ℕ → Ω → ℝ) (x₀ : ℝ) (ω : Ω) {n : ℕ} (h : ¬ k ∣ n) :
    combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (n + 1) =
      f (combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω n) := by simp [combinedPFOrbit_succ, h]

/-- When the additive noise level $\ell_2 = 0$ and $x_0 \ge 0$, `combinedPFOrbit` coincides
pathwise with `multPFOrbit` under `IsPFSlopeMap`. -/
theorem combinedPFOrbit_eq_multPFOrbit_of_zero {Ω : Type*} {f : ℝ → ℝ} {b : ℝ}
    (hf : IsPFSlopeMap f b) (k : ℕ) (ν ℓ₁ : ℝ) (χ : ℕ → Ω → ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {ω : Ω} (hνℓ : ∀ n, 0 ≤ ν + ℓ₁ * χ (n + 1) ω) :
    combinedPFOrbit f k ν ℓ₁ 0 χ x₀ ω = multPFOrbit f k ν ℓ₁ χ x₀ ω := by
  have hnonneg : ∀ n, 0 ≤ multPFOrbit f k ν ℓ₁ χ x₀ ω n := by
    intro n; induction n with
    | zero => rw [multPFOrbit_zero]; exact hx₀
    | succ n ih =>
      rw [multPFOrbit_succ]
      split_ifs
      · exact hf.nonneg (mul_nonneg (hνℓ n) ih)
      · exact hf.nonneg ih
  funext n; induction n with
  | zero => rw [combinedPFOrbit_zero, multPFOrbit_zero]
  | succ n ih =>
    rw [combinedPFOrbit_succ, multPFOrbit_succ, ih]
    split_ifs
    · simp only [zero_mul, add_zero, max_eq_left_iff]
      exact hf.nonneg (mul_nonneg (hνℓ n) (hnonneg n))
    · rfl

/-- Cycle-phase evaluation of `combinedPFOrbit`: for $1 \le j \le k$, the $(m k + j)$-th state
equals $f^{j - 1}(\max(f((\nu + \ell_1 \chi_{m k + 1}(\omega)) x_{m k}(\omega)) +
\ell_2 \chi_{m k + 1}(\omega), 0))$. -/
theorem combinedPFOrbit_mul_add {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} {ν ℓ₁ ℓ₂ : ℝ}
    {χ : ℕ → Ω → ℝ} {x₀ : ℝ} {ω : Ω} {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ k) (m : ℕ) :
    combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k + j) =
      (f^[j - 1])
        (max (f ((ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k)) +
          ℓ₂ * χ (m * k + 1) ω) 0) := by
  induction j with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · have hnot_dvd : ¬ k ∣ (m * k + i) := fun hdvd ↦
        absurd (Nat.le_of_dvd hi_pos ((Nat.dvd_add_right (dvd_mul_left k m)).mp hdvd)) (by omega)
      rw [← Nat.add_assoc, combinedPFOrbit_succ_of_not_dvd f ν ℓ₁ ℓ₂ χ x₀ ω hnot_dvd,
        ih (by omega) (by omega), show i + 1 - 1 = (i - 1) + 1 by omega,
        Function.iterate_succ_apply']

/-- Subsequence step relation for `combinedPFOrbit` along multiples of $k \ge 1$. -/
theorem combinedPFOrbit_succ_mul {Ω : Type*} {f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {ν ℓ₁ ℓ₂ : ℝ} {χ : ℕ → Ω → ℝ} {x₀ : ℝ} {ω : Ω} (m : ℕ) :
    combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω ((m + 1) * k) =
      (f^[k - 1])
        (max (f ((ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k)) +
          ℓ₂ * χ (m * k + 1) ω) 0) := by
  rw [Nat.succ_mul]; exact combinedPFOrbit_mul_add hk le_rfl m

section CombinedStabilization

private lemma iterate_pos_of_pos' {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) (j : ℕ) :
    ∀ x > 0, 0 < (f^[j]) x := by
  induction j with
  | zero => intro x hx; exact hx
  | succ j ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf_pos _ (ih x hx)

private lemma iterate_nonneg_of_nonneg' {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (j : ℕ) :
    ∀ x ≥ 0, 0 ≤ (f^[j]) x := by
  induction j with
  | zero => intro x hx; exact hx
  | succ j ih => intro x hx; rw [Function.iterate_succ_apply']; exact hf.nonneg (ih x hx)

private lemma iterate_zero' {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (j : ℕ) :
    (f^[j]) 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, hf.map_zero]

private lemma continuousOn_iterate_nonneg' {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (j : ℕ) :
    ContinuousOn (f^[j]) (Set.Ici 0) := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact hf.continuousOn_nonneg.comp ih fun x hx ↦ iterate_nonneg_of_nonneg' hf j x hx

private lemma strictMonoOn_iterate_Icc_pred {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k - 1) :
    StrictMonoOn (f^[j]) (Set.Icc 0 (pfThreshold f b (k - 1))) := by
  induction j with
  | zero => exact strictMonoOn_id
  | succ i ih =>
    have hi_le : i ≤ k - 1 := Nat.le_of_succ_le hj
    have ih' := ih hi_le
    have hmaps : Set.MapsTo (f^[i]) (Set.Icc 0 (pfThreshold f b (k - 1))) (Set.Icc 0 b) := by
      intro u hu
      have htop : (f^[i]) (pfThreshold f b (k - 1)) ≤ b := by
        rw [show k - 1 = i + ((k - 1) - i) from (Nat.add_sub_of_le hi_le).symm,
          hf.iterate_pfThreshold_add i ((k - 1) - i)]
        exact hf.pfThreshold_le_self (by omega)
      have hlo : 0 ≤ (f^[i]) u := by
        simpa [iterate_zero' hf i] using
          ih'.monotoneOn ⟨le_rfl, (hf.pfThreshold_pos (k - 1)).le⟩ hu hu.1
      exact ⟨hlo, (ih'.monotoneOn hu ⟨(hf.pfThreshold_pos (k - 1)).le, le_rfl⟩ hu.2).trans htop⟩
    rw [Function.iterate_succ']; exact hf.strictMonoOn_Icc.comp ih' hmaps

private lemma combined_step_invariant {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    {k : ℕ} (hk : 1 ≤ k) {ν δ₁ δ₂ a₀ c₀ xHat ε ℓ₁ ℓ₂ u χ₁ χ₂ : ℝ}
    (ha₀_pos : 0 < a₀) (hc₀_lt : c₀ < pfThreshold f b k)
    (hfa₀_sub : 0 < f a₀ - δ₂) (hfc₀_add : f c₀ + δ₂ ≤ pfThreshold f b (k - 1))
    (hlo_inv : a₀ < (ν - δ₁) * (f^[k - 1]) (f a₀ - δ₂))
    (hhi_inv : (ν + δ₁) * (f^[k - 1]) (f c₀ + δ₂) < c₀)
    (hphase_lo : ∀ j, 1 ≤ j → j ≤ k → (f^[j]) xHat - ε < (f^[j - 1]) (f a₀ - δ₂))
    (hphase_hi : ∀ j, 1 ≤ j → j ≤ k → (f^[j - 1]) (f c₀ + δ₂) < (f^[j]) xHat + ε)
    (hℓ₁_nonneg : 0 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ δ₁) (hℓ₂_nonneg : 0 ≤ ℓ₂) (hℓ₂_le : ℓ₂ ≤ δ₂)
    (hu : u ∈ Set.Icc a₀ c₀) (hχ₁ : χ₁ ∈ Set.Icc (-1 : ℝ) 1) (hχ₂ : χ₂ ∈ Set.Icc (-1 : ℝ) 1) :
    (ν + ℓ₁ * χ₂) * (f^[k - 1]) (max (f u + ℓ₂ * χ₁) 0) ∈ Set.Icc a₀ c₀ ∧
      ∀ j, 1 ≤ j → j ≤ k →
        (f^[j - 1]) (max (f u + ℓ₂ * χ₁) 0) ∈ Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε) := by
  have hc₀_le_b : c₀ ≤ b := hc₀_lt.le.trans (hf.pfThreshold_le_self hk)
  have hfu_lo : f a₀ ≤ f u := hf.strictMonoOn_Icc.monotoneOn
    ⟨ha₀_pos.le, hu.1.trans (hu.2.trans hc₀_le_b)⟩ ⟨ha₀_pos.le.trans hu.1, hu.2.trans hc₀_le_b⟩ hu.1
  have hfu_hi : f u ≤ f c₀ := hf.strictMonoOn_Icc.monotoneOn
    ⟨ha₀_pos.le.trans hu.1, hu.2.trans hc₀_le_b⟩ ⟨ha₀_pos.le.trans (hu.1.trans hu.2), hc₀_le_b⟩ hu.2
  have hℓ₂_lo : -δ₂ ≤ ℓ₂ * χ₁ := by nlinarith [hχ₁.1]
  have hℓ₂_hi : ℓ₂ * χ₁ ≤ δ₂ := by nlinarith [hχ₁.2]
  have hmax_eq : max (f u + ℓ₂ * χ₁) 0 = f u + ℓ₂ * χ₁ := max_eq_left (by linarith)
  rw [hmax_eq]
  have hy_lo_Icc : f a₀ - δ₂ ∈ Set.Icc 0 (pfThreshold f b (k - 1)) :=
    ⟨hfa₀_sub.le, (by linarith : f a₀ - δ₂ ≤ f c₀ + δ₂).trans hfc₀_add⟩
  have hy_Icc : f u + ℓ₂ * χ₁ ∈ Set.Icc 0 (pfThreshold f b (k - 1)) :=
    ⟨by linarith, (by linarith : f u + ℓ₂ * χ₁ ≤ f c₀ + δ₂).trans hfc₀_add⟩
  have hy_hi_Icc : f c₀ + δ₂ ∈ Set.Icc 0 (pfThreshold f b (k - 1)) := ⟨by linarith, hfc₀_add⟩
  have hν₂_lo : ν - δ₁ ≤ ν + ℓ₁ * χ₂ := by nlinarith [hχ₂.1]
  have hν₂_hi : ν + ℓ₁ * χ₂ ≤ ν + δ₁ := by nlinarith [hχ₂.2]
  have hfk1_mono := (strictMonoOn_iterate_Icc_pred hf hk le_rfl).monotoneOn
  have hfk1_nonneg : 0 ≤ (f^[k - 1]) (f u + ℓ₂ * χ₁) :=
    iterate_nonneg_of_nonneg' hf (k - 1) _ hy_Icc.1
  have hν_lo_pos : 0 < ν - δ₁ := by
    rcases le_or_gt (ν - δ₁) 0 with hle | hgt
    · nlinarith [iterate_nonneg_of_nonneg' hf (k - 1) _ hy_lo_Icc.1]
    · exact hgt
  refine ⟨⟨?_, ?_⟩, fun j hj₁ hj₂ ↦ ?_⟩
  · exact hlo_inv.le.trans ((mul_le_mul_of_nonneg_left
      (hfk1_mono hy_lo_Icc hy_Icc (by linarith)) hν_lo_pos.le).trans
      (mul_le_mul_of_nonneg_right hν₂_lo hfk1_nonneg))
  · exact ((mul_le_mul_of_nonneg_right hν₂_hi hfk1_nonneg).trans
      (mul_le_mul_of_nonneg_left (hfk1_mono hy_Icc hy_hi_Icc (by linarith))
        (hν_lo_pos.trans_le (by linarith)).le)).trans hhi_inv.le
  · have hfj_mono := (strictMonoOn_iterate_Icc_pred hf hk (by omega : j - 1 ≤ k - 1)).monotoneOn
    exact ⟨(hphase_lo j hj₁ hj₂).trans_le (hfj_mono hy_lo_Icc hy_Icc (by linarith)),
      (hfj_mono hy_Icc hy_hi_Icc (by linarith)).trans_lt (hphase_hi j hj₁ hj₂)⟩

private lemma combined_upper_step {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {ν δ₁ δ₂ δ_uc μ₂ a₀ c₀ q_hi U_max W_max ℓ₁ ℓ₂ w χ₁ χ₂ : ℝ}
    (hν_lo_pos : 0 < ν - δ₁)
    (ha₀_pos : 0 < a₀) (hc₀_pos : 0 < c₀) (hc₀_lt_B : c₀ < pfThreshold f b k)
    (hμ₂_pos : 0 < μ₂) (hc₀_eq : μ₂ * (f^[k]) c₀ = c₀)
    (hq_hi_eq : q_hi = (ν + δ₁) / μ₂) (hq_hi_lt_one : q_hi < 1)
    (hW_eq : W_max = f b + 1 + (f b / b) * U_max)
    (hℓ₁_nonneg : 0 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ δ₁) (hℓ₂_nonneg : 0 ≤ ℓ₂) (hℓ₂_le : ℓ₂ ≤ δ₂)
    (hδ₂_le_one : δ₂ ≤ 1) (hδ₂_le_uc : δ₂ ≤ δ_uc)
    (hδ_uc : ∀ y₁ y₂ : ℝ, y₁ ∈ Set.Icc 0 W_max → y₂ ∈ Set.Icc 0 W_max → |y₁ - y₂| ≤ δ_uc →
      |(f^[k - 1]) y₁ - (f^[k - 1]) y₂| < (1 - q_hi) * a₀ / (2 * (ν + δ₁)))
    (hw : c₀ ≤ w) (hw_top : w ≤ U_max)
    (hχ₁ : χ₁ ∈ Set.Icc (-1 : ℝ) 1) (hχ₂ : χ₂ ∈ Set.Icc (-1 : ℝ) 1) :
    (ν + ℓ₁ * χ₂) * (f^[k - 1]) (max (f w + ℓ₂ * χ₁) 0) ≤ q_hi * w + (1 - q_hi) * a₀ / 2 := by
  have hfk := hf.iterate hk
  have hw_pos : 0 < w := hc₀_pos.trans_le hw
  have hν₂_le : ν + ℓ₁ * χ₂ ≤ ν + δ₁ := by nlinarith [hχ₂.2]
  have hfk_c₀_pos : 0 < (f^[k]) c₀ := iterate_pos_of_pos' hf_pos k c₀ hc₀_pos
  have hfk_bound : (ν + δ₁) * (f^[k]) w ≤ q_hi * w := by
    have hdiv_le : (f^[k]) w / w ≤ (f^[k]) c₀ / c₀ := by
      rcases le_or_gt w (pfThreshold f b k) with hwB | hBw
      · exact hfk.strictAntiOn_div_Ioc.antitoneOn ⟨hc₀_pos, hc₀_lt_B.le⟩ ⟨hw_pos, hwB⟩ hw
      · exact ((hfk.div_lt_div_of_gt hBw).trans
          (hfk.strictAntiOn_div_Ioc ⟨hc₀_pos, hc₀_lt_B.le⟩ ⟨hfk.b_pos, le_rfl⟩ hc₀_lt_B)).le
    have hfk_le : (f^[k]) w ≤ ((f^[k]) c₀ / c₀) * w := (div_le_iff₀ hw_pos).mp hdiv_le
    have hψ : (f^[k]) c₀ / c₀ = 1 / μ₂ := by
      calc
        (f^[k]) c₀ / c₀ = (1 * (f^[k]) c₀) / (μ₂ * (f^[k]) c₀) := by
          rw [one_mul]; congr 1; exact hc₀_eq.symm
        _ = 1 / μ₂ := mul_div_mul_right 1 μ₂ hfk_c₀_pos.ne'
    rw [hψ] at hfk_le
    calc
      (ν + δ₁) * (f^[k]) w ≤ (ν + δ₁) * ((1 / μ₂) * w) :=
        mul_le_mul_of_nonneg_left hfk_le (by linarith)
      _ = q_hi * w := by rw [hq_hi_eq]; ring
  have hν₂_pos : 0 < ν + ℓ₁ * χ₂ := hν_lo_pos.trans_le (by nlinarith [hχ₂.1])
  rcases le_or_gt (f w + ℓ₂ * χ₁) 0 with hy_nonpos | hy_pos
  · have h1 : 0 ≤ q_hi * w := mul_nonneg
      (hq_hi_eq ▸ div_nonneg (by linarith [hν_lo_pos, hℓ₁_le] : 0 ≤ ν + δ₁) hμ₂_pos.le) hw_pos.le
    have h2 : 0 ≤ (1 - q_hi) * a₀ / 2 :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hq_hi_lt_one.le) ha₀_pos.le) (by norm_num)
    rw [max_eq_right hy_nonpos, iterate_zero' hf (k - 1), mul_zero]
    linarith
  · rw [max_eq_left hy_pos.le]
    have hfw_le_W : f w ≤ f b + (f b / b) * U_max := by
      rcases le_or_gt w b with hleb | hgtb
      · have h1 := hf.strictMonoOn_Icc.monotoneOn ⟨hw_pos.le, hleb⟩ ⟨hf.b_pos.le, le_rfl⟩ hleb
        have h2 : 0 ≤ (f b / b) * U_max :=
          mul_nonneg (div_nonneg hf.map_b_pos.le hf.b_pos.le) (hw_pos.le.trans hw_top)
        linarith
      · have h1 : f w ≤ (f b / b) * w :=
          (div_le_iff₀ hw_pos).mp (hf.div_lt_div_of_gt hgtb).le
        have h2 := mul_le_mul_of_nonneg_left hw_top (div_nonneg hf.map_b_pos.le hf.b_pos.le)
        linarith [hf.map_b_pos]
    have hℓχ_le_one : ℓ₂ * χ₁ ≤ 1 :=
      (by nlinarith [hχ₁.2] : ℓ₂ * χ₁ ≤ δ₂).trans hδ₂_le_one
    have hy_mem_W : f w + ℓ₂ * χ₁ ∈ Set.Icc 0 W_max :=
      ⟨hy_pos.le, by rw [hW_eq]; linarith⟩
    have hfw_mem_W : f w ∈ Set.Icc 0 W_max :=
      ⟨hf.nonneg hw_pos.le, by rw [hW_eq]; linarith⟩
    have hdist : |f w + ℓ₂ * χ₁ - f w| ≤ δ_uc := by
      rw [show f w + ℓ₂ * χ₁ - f w = ℓ₂ * χ₁ by ring, abs_mul, abs_of_nonneg hℓ₂_nonneg]
      exact (by simpa using mul_le_mul_of_nonneg_left (abs_le.mpr hχ₁) hℓ₂_nonneg :
        ℓ₂ * |χ₁| ≤ ℓ₂).trans (hℓ₂_le.trans hδ₂_le_uc)
    have huc := hδ_uc (f w + ℓ₂ * χ₁) (f w) hy_mem_W hfw_mem_W hdist
    have hfk_split : (f^[k]) w = (f^[k - 1]) (f w) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply]
    have hfk1_le : (f^[k - 1]) (f w + ℓ₂ * χ₁) ≤
        (f^[k]) w + (1 - q_hi) * a₀ / (2 * (ν + δ₁)) := by
      have habs_lt := (abs_lt.mp huc).2
      rw [← hfk_split] at habs_lt
      linarith
    have hν_add_pos : 0 < ν + δ₁ := by linarith
    calc
      (ν + ℓ₁ * χ₂) * (f^[k - 1]) (f w + ℓ₂ * χ₁)
        ≤ (ν + δ₁) * (f^[k - 1]) (f w + ℓ₂ * χ₁) :=
          mul_le_mul_of_nonneg_right hν₂_le (iterate_nonneg_of_nonneg' hf (k - 1) _ hy_pos.le)
      _ ≤ (ν + δ₁) * ((f^[k]) w + (1 - q_hi) * a₀ / (2 * (ν + δ₁))) :=
          mul_le_mul_of_nonneg_left hfk1_le hν_add_pos.le
      _ = (ν + δ₁) * (f^[k]) w + (1 - q_hi) * a₀ / 2 := by field_simp [hν_add_pos.ne']
      _ ≤ q_hi * w + (1 - q_hi) * a₀ / 2 := by linarith

private lemma combined_global_bounds {Ω : Type*} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {ν δ₁ δ₂ a₀ c₀ q_hi y_max0 U_max ℓ₁ ℓ₂ x₀ : ℝ} {χ : ℕ → Ω → ℝ}
    (hν_lo_pos : 0 < ν - δ₁) (ha₀_pos : 0 < a₀) (ha₀_lt_c₀ : a₀ < c₀)
    (hc₀_le_b : c₀ ≤ b) (hq_hi_lt_one : q_hi < 1) (hx₀ : 0 < x₀)
    (hℓ₁_nonneg : 0 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ δ₁) (hℓ₂_pos : 0 < ℓ₂) (hℓ₂_le : ℓ₂ ≤ δ₂)
    (hδ₂_le_one : δ₂ ≤ 1)
    (hy_max0 : ∀ y ∈ Set.Icc 0 (f b + 1), (f^[k - 1]) y ≤ (f^[k - 1]) y_max0)
    (hU_def : U_max = max ((ν + δ₁) * x₀) (max c₀ ((ν + δ₁) * (f^[k - 1]) y_max0)))
    (hupper : ∀ {w χ₁ χ₂ : ℝ}, c₀ ≤ w → w ≤ U_max →
      χ₁ ∈ Set.Icc (-1 : ℝ) 1 → χ₂ ∈ Set.Icc (-1 : ℝ) 1 →
      (ν + ℓ₁ * χ₂) * (f^[k - 1]) (max (f w + ℓ₂ * χ₁) 0) ≤ q_hi * w + (1 - q_hi) * a₀ / 2) :
    ∃ L₁ : ℝ, 0 < L₁ ∧
      (∀ {ω : Ω}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) → ∀ m : ℕ,
        (ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k) ≤ U_max) ∧
      (∀ {ω : Ω} {m : ℕ}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) →
        χ (m * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 →
        (ν + ℓ₁ * χ ((m + 1) * k + 1) ω) *
          combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω ((m + 1) * k) ∈ Set.Icc (min L₁ a₀) U_max) := by
  have hcont_fk1 := continuousOn_iterate_nonneg' hf (k - 1)
  have hU_pos : 0 < U_max := by
    rw [hU_def]; exact (mul_pos (by linarith) hx₀).trans_le (le_max_left _ _)
  let u : Ω → ℕ → ℝ := fun ω m ↦
    (ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k)
  have hstep_u : ∀ ω m, u ω (m + 1) =
      (ν + ℓ₁ * χ ((m + 1) * k + 1) ω) *
        (f^[k - 1]) (max (f (u ω m) + ℓ₂ * χ (m * k + 1) ω) 0) := fun ω m ↦ by
    dsimp [u]; rw [combinedPFOrbit_succ_mul hk m]
  have hu_nonneg : ∀ {ω : Ω}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) → ∀ m : ℕ, 0 ≤ u ω m := by
    intro ω hω m
    induction m with
    | zero =>
      dsimp [u]; rw [Nat.zero_mul, Nat.zero_add, combinedPFOrbit_zero]
      exact mul_nonneg (hν_lo_pos.le.trans (by nlinarith [(hω 1).1])) hx₀.le
    | succ m _ =>
      rw [hstep_u]
      exact mul_nonneg (hν_lo_pos.le.trans (by nlinarith [(hω ((m + 1) * k + 1)).1]))
        (iterate_nonneg_of_nonneg' hf (k - 1) _ (le_max_right _ _))
  have hu_le_U : ∀ {ω : Ω}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) → ∀ m : ℕ, u ω m ≤ U_max := by
    intro ω hω m
    induction m with
    | zero =>
      dsimp [u]
      rw [Nat.zero_mul, Nat.zero_add, combinedPFOrbit_zero, hU_def]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [(hω 1).2]) hx₀.le).trans (le_max_left _ _)
    | succ m ih =>
      rw [hstep_u]
      rcases le_or_gt (u ω m) c₀ with hle_c₀ | hgt_c₀
      · have hfu_le : f (u ω m) ≤ f b := hf.strictMonoOn_Icc.monotoneOn
          ⟨hu_nonneg hω m, hle_c₀.trans hc₀_le_b⟩ ⟨hf.b_pos.le, le_rfl⟩ (hle_c₀.trans hc₀_le_b)
        have hν_hi : ν + ℓ₁ * χ ((m + 1) * k + 1) ω ≤ ν + δ₁ := by
          nlinarith [(hω ((m + 1) * k + 1)).2]
        have hℓχ : ℓ₂ * χ (m * k + 1) ω ≤ 1 :=
          (by nlinarith [(hω (m * k + 1)).2] : ℓ₂ * χ (m * k + 1) ω ≤ δ₂).trans hδ₂_le_one
        have hy_mem : max (f (u ω m) + ℓ₂ * χ (m * k + 1) ω) 0 ∈ Set.Icc 0 (f b + 1) :=
          ⟨le_max_right _ _, max_le (by linarith) (by linarith [hf.map_b_pos])⟩
        calc
          (ν + ℓ₁ * χ ((m + 1) * k + 1) ω) *
              (f^[k - 1]) (max (f (u ω m) + ℓ₂ * χ (m * k + 1) ω) 0)
            ≤ (ν + δ₁) * (f^[k - 1]) (max (f (u ω m) + ℓ₂ * χ (m * k + 1) ω) 0) :=
              mul_le_mul_of_nonneg_right hν_hi
                (iterate_nonneg_of_nonneg' hf (k - 1) _ (le_max_right _ _))
          _ ≤ (ν + δ₁) * (f^[k - 1]) y_max0 :=
              mul_le_mul_of_nonneg_left (hy_max0 _ hy_mem) (by linarith)
          _ ≤ U_max := by rw [hU_def]; exact (le_max_right _ _).trans (le_max_right _ _)
      · have huc := hupper hgt_c₀.le ih (hω (m * k + 1)) (hω ((m + 1) * k + 1))
        have hlt_w : q_hi * u ω m + (1 - q_hi) * a₀ / 2 ≤ u ω m := by
          have : a₀ < u ω m := ha₀_lt_c₀.trans hgt_c₀
          nlinarith [sub_pos.mpr hq_hi_lt_one]
        exact huc.trans (hlt_w.trans ih)
  let Y_max := f b + δ₂ + (f b / b) * U_max
  have hslope_U_nonneg : 0 ≤ (f b / b) * U_max :=
    mul_nonneg (div_nonneg hf.map_b_pos.le hf.b_pos.le) hU_pos.le
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show ℓ₂ / 2 ≤ Y_max by linarith [hf.map_b_pos]))
    (hcont_fk1.mono fun y hy ↦ (half_pos hℓ₂_pos).le.trans hy.1)
  let L₁ := (ν - δ₁) * (f^[k - 1]) y_min
  refine ⟨L₁, mul_pos hν_lo_pos
    (iterate_pos_of_pos' hf_pos (k - 1) y_min ((half_pos hℓ₂_pos).trans_le hy_min_mem.1)),
    hu_le_U, fun {ω m} hω hχm ↦ ?_⟩
  have hfu_le : f (u ω m) ≤ f b + (f b / b) * U_max := by
    rcases le_or_gt (u ω m) b with hleb | hgtb
    · have h1 := hf.strictMonoOn_Icc.monotoneOn ⟨hu_nonneg hω m, hleb⟩ ⟨hf.b_pos.le, le_rfl⟩ hleb
      linarith
    · have h1 : f (u ω m) ≤ (f b / b) * u ω m :=
        (div_le_iff₀ (hf.b_pos.trans hgtb)).mp (hf.div_lt_div_of_gt hgtb).le
      have h2 := mul_le_mul_of_nonneg_left (hu_le_U hω m)
        (div_nonneg hf.map_b_pos.le hf.b_pos.le)
      linarith [hf.map_b_pos]
  have hfu_nonneg : 0 ≤ f (u ω m) := hf.nonneg (hu_nonneg hω m)
  have hy_pos : 0 < f (u ω m) + ℓ₂ * χ (m * k + 1) ω := by nlinarith [hχm.1]
  have hy_mem : f (u ω m) + ℓ₂ * χ (m * k + 1) ω ∈ Set.Icc (ℓ₂ / 2) Y_max :=
    ⟨by nlinarith [hχm.1], by nlinarith [hχm.2]⟩
  change u ω (m + 1) ∈ Set.Icc (min L₁ a₀) U_max
  refine ⟨(min_le_left _ _).trans ?_, hu_le_U hω (m + 1)⟩
  rw [hstep_u, max_eq_left hy_pos.le]
  have hν_le : ν - δ₁ ≤ ν + ℓ₁ * χ ((m + 1) * k + 1) ω := by
    nlinarith [(hω ((m + 1) * k + 1)).1]
  have hfk1_nonneg := iterate_nonneg_of_nonneg' hf (k - 1) y_min
    ((half_pos hℓ₂_pos).le.trans hy_min_mem.1)
  exact (mul_le_mul_of_nonneg_left (hy_min hy_mem) (hν_lo_pos.le.trans hν_le)).trans'
    (mul_le_mul_of_nonneg_right hν_le hfk1_nonneg)

private lemma combined_block_hits {Ω : Type*} {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b)
    (hf_pos : ∀ x > 0, 0 < f x) {k : ℕ} (hk : 1 ≤ k)
    {ν δ₁ δ₂ μ₁ a₀ c₀ q_hi q_lo U_max L₁ ℓ₁ ℓ₂ x₀ : ℝ} {χ : ℕ → Ω → ℝ}
    (hν_lo_pos : 0 < ν - δ₁)
    (hμ₁_pos : 0 < μ₁) (hμ₁_mem : μ₁ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)))
    (ha₀_mem : a₀ ∈ Set.Ioo 0 (pfThreshold f b k)) (hc₀_mem : c₀ ∈ Set.Ioo 0 (pfThreshold f b k))
    (ha₀_lt_c₀ : a₀ < c₀) (ha₀_eq : pfPsiInv f b k μ₁ = a₀)
    (hfc₀_add : f c₀ + δ₂ ≤ pfThreshold f b (k - 1))
    (hfc₀_ok : (ν + δ₁) * (f^[k - 1]) (f c₀ + δ₂) < c₀)
    (hq_hi_pos : 0 < q_hi) (hq_lo_eq : q_lo = (ν - δ₁) / μ₁) (hq_lo_gt_one : 1 < q_lo)
    (hL₁_pos : 0 < L₁)
    (hℓ₁_nonneg : 0 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ δ₁) (hℓ₂_pos : 0 < ℓ₂) (hℓ₂_le : ℓ₂ ≤ δ₂)
    {r_hi r_lo : ℕ}
    (hr_hi : q_hi ^ r_hi * U_max + a₀ / 2 < c₀)
    (hr_lo : a₀ ≤ q_lo ^ r_lo * min L₁ a₀)
    (hstep_one : ∀ {ω : Ω} {m : ℕ}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) →
      (ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k) ∈
        Set.Icc a₀ c₀ →
      (ν + ℓ₁ * χ ((m + 1) * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω ((m + 1) * k) ∈
        Set.Icc a₀ c₀)
    (hupper : ∀ {w χ₁ χ₂ : ℝ}, c₀ ≤ w → w ≤ U_max →
      χ₁ ∈ Set.Icc (-1 : ℝ) 1 → χ₂ ∈ Set.Icc (-1 : ℝ) 1 →
      (ν + ℓ₁ * χ₂) * (f^[k - 1]) (max (f w + ℓ₂ * χ₁) 0) ≤ q_hi * w + (1 - q_hi) * a₀ / 2)
    (hkick_pos : ∀ {ω : Ω} {m : ℕ}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) →
      χ (m * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 →
      (ν + ℓ₁ * χ ((m + 1) * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω ((m + 1) * k) ∈
        Set.Icc (min L₁ a₀) U_max)
    (hu_le_U : ∀ {ω : Ω}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) → ∀ m : ℕ,
      (ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k) ≤ U_max)
    {ω : Ω} (hω : ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1)
    {q : ℕ} (hblock : ∀ i < r_hi + r_lo + 1,
      χ ((q * (r_hi + r_lo + 1) + i) * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1) :
    (ν + ℓ₁ * χ (((q + 1) * (r_hi + r_lo + 1)) * k + 1) ω) *
      combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (((q + 1) * (r_hi + r_lo + 1)) * k) ∈
        Set.Icc a₀ c₀ := by
  let r := r_hi + r_lo + 1
  let u : ℕ → ℝ := fun m ↦
    (ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k)
  have hstep_u : ∀ m, u (m + 1) =
      (ν + ℓ₁ * χ ((m + 1) * k + 1) ω) *
        (f^[k - 1]) (max (f (u m) + ℓ₂ * χ (m * k + 1) ω) 0) := fun m ↦ by
    dsimp [u]; rw [combinedPFOrbit_succ_mul hk m]
  have hfk_split : ∀ y : ℝ, (f^[k]) y = (f^[k - 1]) (f y) := fun y ↦ by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply]
  have hlow_step : ∀ {m : ℕ}, χ (m * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 →
      u m ∈ Set.Icc (min L₁ a₀) a₀ → q_lo * u m ≤ u (m + 1) := by
    intro m hχm hm
    have hw_pos : 0 < u m := (lt_min hL₁_pos ha₀_mem.1).trans_le hm.1
    have hfw_pos : 0 < f (u m) := hf_pos _ hw_pos
    have hy_pos : 0 < f (u m) + ℓ₂ * χ (m * k + 1) ω := by nlinarith [hχm.1]
    have hfa₀_le_fc₀ : f a₀ ≤ f c₀ := hf.strictMonoOn_Icc.monotoneOn
      ⟨ha₀_mem.1.le, ha₀_mem.2.le.trans (hf.pfThreshold_le_self hk)⟩
      ⟨hc₀_mem.1.le, hc₀_mem.2.le.trans (hf.pfThreshold_le_self hk)⟩ ha₀_lt_c₀.le
    have hfw_le : f (u m) ≤ f a₀ := hf.strictMonoOn_Icc.monotoneOn
      ⟨hw_pos.le, hm.2.trans (ha₀_mem.2.le.trans (hf.pfThreshold_le_self hk))⟩
      ⟨ha₀_mem.1.le, ha₀_mem.2.le.trans (hf.pfThreshold_le_self hk)⟩ hm.2
    have hfw_le_top : f (u m) ≤ pfThreshold f b (k - 1) := hfw_le.trans
      (hfa₀_le_fc₀.trans ((le_add_of_nonneg_right (hℓ₂_pos.trans_le hℓ₂_le).le).trans hfc₀_add))
    have hy_le : f (u m) + ℓ₂ * χ (m * k + 1) ω ≤ pfThreshold f b (k - 1) := by
      have hℓχ : ℓ₂ * χ (m * k + 1) ω ≤ δ₂ := by nlinarith [hχm.2]
      linarith
    have hfk1_ge : (f^[k]) (u m) ≤ (f^[k - 1]) (f (u m) + ℓ₂ * χ (m * k + 1) ω) := by
      rw [hfk_split]
      exact (strictMonoOn_iterate_Icc_pred hf hk le_rfl).monotoneOn
        ⟨hfw_pos.le, hfw_le_top⟩ ⟨hy_pos.le, hy_le⟩ (by nlinarith [hχm.1])
    have hfk_ge : q_lo * u m ≤ (ν - δ₁) * (f^[k]) (u m) := by
      have hpsi_le : pfPsi f k (u m) ≤ μ₁ := by
        rw [← pfPsi_pfPsiInv hf hk hμ₁_mem, ha₀_eq]
        exact (strictMonoOn_pfPsi_Icc hf hk).monotoneOn
          ⟨hw_pos.le, hm.2.trans ha₀_mem.2.le⟩ ⟨ha₀_mem.1.le, ha₀_mem.2.le⟩ hm.2
      rw [pfPsi_of_pos f k hw_pos] at hpsi_le
      have hfk_w : u m / μ₁ ≤ (f^[k]) (u m) := by
        rw [div_le_iff₀ hμ₁_pos]
        have := (div_le_iff₀ (iterate_pos_of_pos' hf_pos k _ hw_pos)).mp hpsi_le
        linarith
      calc
        q_lo * u m = (ν - δ₁) * (u m / μ₁) := by rw [hq_lo_eq]; ring
        _ ≤ (ν - δ₁) * (f^[k]) (u m) := mul_le_mul_of_nonneg_left hfk_w hν_lo_pos.le
    have hν_ge : ν - δ₁ ≤ ν + ℓ₁ * χ ((m + 1) * k + 1) ω := by
      nlinarith [(hω ((m + 1) * k + 1)).1]
    rw [hstep_u, max_eq_left hy_pos.le]
    exact hfk_ge.trans (mul_le_mul hν_ge hfk1_ge
      (iterate_pos_of_pos' hf_pos k _ hw_pos).le (hν_lo_pos.le.trans hν_ge))
  have hsub_step : ∀ {m : ℕ}, χ (m * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 →
      u m ∈ Set.Icc (min L₁ a₀) c₀ → u (m + 1) ∈ Set.Icc (min L₁ a₀) c₀ := by
    intro m hχm hm
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (u m) a₀ with hw_le | hw_gt
      · have hw_pos : 0 < u m := (lt_min hL₁_pos ha₀_mem.1).trans_le hm.1
        exact hm.1.trans ((le_mul_of_one_le_left hw_pos.le hq_lo_gt_one.le).trans
          (hlow_step hχm ⟨hm.1, hw_le⟩))
      · exact (min_le_right _ _).trans (hstep_one hω ⟨hw_gt.le, hm.2⟩).1
    · rcases le_or_gt (u m) a₀ with hw_a₀ | hw_gt_a₀
      · have hw_pos : 0 < u m := (lt_min hL₁_pos ha₀_mem.1).trans_le hm.1
        have hfw_pos : 0 < f (u m) := hf_pos _ hw_pos
        have hfw_le : f (u m) ≤ f c₀ := hf.strictMonoOn_Icc.monotoneOn
          ⟨hw_pos.le, hw_a₀.trans (ha₀_mem.2.le.trans (hf.pfThreshold_le_self hk))⟩
          ⟨hc₀_mem.1.le, hc₀_mem.2.le.trans (hf.pfThreshold_le_self hk)⟩
          (hw_a₀.trans ha₀_lt_c₀.le)
        have hy_pos : 0 < f (u m) + ℓ₂ * χ (m * k + 1) ω :=
          add_pos_of_pos_of_nonneg hfw_pos (mul_nonneg hℓ₂_pos.le (by linarith [hχm.1]))
        have hy_le_top : f (u m) + ℓ₂ * χ (m * k + 1) ω ≤ f c₀ + δ₂ := by nlinarith [hχm.2]
        have hy_Icc : f (u m) + ℓ₂ * χ (m * k + 1) ω ∈ Set.Icc 0 (pfThreshold f b (k - 1)) :=
          ⟨hy_pos.le, hy_le_top.trans hfc₀_add⟩
        have hfk1_le := (strictMonoOn_iterate_Icc_pred hf hk le_rfl).monotoneOn hy_Icc
          ⟨hy_Icc.1.trans hy_le_top, hfc₀_add⟩ hy_le_top
        rw [hstep_u, max_eq_left hy_pos.le]
        exact ((mul_le_mul_of_nonneg_right (by nlinarith [(hω ((m + 1) * k + 1)).2])
          (iterate_nonneg_of_nonneg' hf (k - 1) _ hy_Icc.1)).trans
          (mul_le_mul_of_nonneg_left hfk1_le (by linarith))).trans hfc₀_ok.le
      · exact (hstep_one hω ⟨hw_gt_a₀.le, hm.2⟩).2
  have hstart : u (q * r + 1) ∈ Set.Icc (min L₁ a₀) U_max :=
    hkick_pos hω (hblock 0 (by omega))
  have hphase1 : ∀ s ≤ r_hi, u (q * r + 1 + s) ∈ Set.Icc (min L₁ a₀) c₀ ∨
      (min L₁ a₀ ≤ u (q * r + 1 + s) ∧ u (q * r + 1 + s) ≤ q_hi ^ s * U_max + a₀ / 2) := by
    intro s hs
    induction s with
    | zero =>
      right
      exact ⟨hstart.1, by
        simpa using hstart.2.trans (le_add_of_nonneg_right (half_pos ha₀_mem.1).le)⟩
    | succ s ih =>
      have hidx : q * r + 1 + (s + 1) = (q * r + 1 + s) + 1 := by omega
      have hχs : χ ((q * r + 1 + s) * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 := by
        convert hblock (1 + s) (by omega) using 2; ring
      rcases ih (by omega) with hin | ⟨hlow_s, hhi_s⟩
      · left; rw [hidx]; exact hsub_step hχs hin
      · rcases le_or_gt (u (q * r + 1 + s)) c₀ with hle_c₀ | hgt_c₀
        · left; rw [hidx]; exact hsub_step hχs ⟨hlow_s, hle_c₀⟩
        · right; rw [hidx]
          refine ⟨(hkick_pos hω hχs).1, ?_⟩
          rw [hstep_u]
          have huc := hupper hgt_c₀.le (hu_le_U hω (q * r + 1 + s))
            (hω ((q * r + 1 + s) * k + 1)) (hω ((q * r + 1 + s + 1) * k + 1))
          have hstep_mul : q_hi * u (q * r + 1 + s) ≤ q_hi * (q_hi ^ s * U_max + a₀ / 2) :=
            mul_le_mul_of_nonneg_left hhi_s hq_hi_pos.le
          have hstep_eq : q_hi * (q_hi ^ s * U_max + a₀ / 2) + (1 - q_hi) * a₀ / 2 =
              q_hi ^ (s + 1) * U_max + a₀ / 2 := by ring
          exact huc.trans ((add_le_add_left hstep_mul _).trans_eq hstep_eq)
  have hin_c₀ : u (q * r + 1 + r_hi) ∈ Set.Icc (min L₁ a₀) c₀ := by
    rcases hphase1 r_hi le_rfl with hin | ⟨hlow, hhi⟩
    · exact hin
    · exact ⟨hlow, hhi.trans hr_hi.le⟩
  have hphase2 : ∀ s ≤ r_lo, u (q * r + 1 + r_hi + s) ∈ Set.Icc a₀ c₀ ∨
      (q_lo ^ s * min L₁ a₀ ≤ u (q * r + 1 + r_hi + s) ∧ u (q * r + 1 + r_hi + s) ≤ c₀) := by
    intro s hs
    induction s with
    | zero => right; simpa using hin_c₀
    | succ s ih =>
      have hidx : q * r + 1 + r_hi + (s + 1) = (q * r + 1 + r_hi + s) + 1 := by omega
      have hχs : χ ((q * r + 1 + r_hi + s) * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 := by
        convert hblock (1 + r_hi + s) (by omega) using 2; ring
      rcases ih (by omega) with hin | ⟨hlow_s, hhi_s⟩
      · left; rw [hidx]; exact hstep_one hω hin
      · rcases le_or_gt a₀ (u (q * r + 1 + r_hi + s)) with hge_a₀ | hlt_a₀
        · left; rw [hidx]; exact hstep_one hω ⟨hge_a₀, hhi_s⟩
        · right; rw [hidx]
          have hpow_ge : min L₁ a₀ ≤ q_lo ^ s * min L₁ a₀ :=
            le_mul_of_one_le_left (lt_min hL₁_pos ha₀_mem.1).le (one_le_pow₀ hq_lo_gt_one.le)
          have hmem_s : u (q * r + 1 + r_hi + s) ∈ Set.Icc (min L₁ a₀) c₀ :=
            ⟨hpow_ge.trans hlow_s, hhi_s⟩
          refine ⟨?_, (hsub_step hχs hmem_s).2⟩
          calc
            q_lo ^ (s + 1) * min L₁ a₀ = q_lo * (q_lo ^ s * min L₁ a₀) := by ring
            _ ≤ q_lo * u (q * r + 1 + r_hi + s) :=
                mul_le_mul_of_nonneg_left hlow_s (zero_lt_one.trans hq_lo_gt_one).le
            _ ≤ u (q * r + 1 + r_hi + s + 1) :=
                hlow_step hχs ⟨hmem_s.1, hlt_a₀.le⟩
  change u ((q + 1) * r) ∈ Set.Icc a₀ c₀
  rw [show (q + 1) * r = q * r + 1 + r_hi + r_lo by dsimp [r]; ring]
  rcases hphase2 r_lo le_rfl with hin | ⟨hlow, hhi⟩
  · exact hin
  · exact ⟨hr_lo.trans hlow, hhi⟩

private lemma eventually_gt_iterate_sub {f : ℝ → ℝ} {b ν δ₁ a₀ xHat ε : ℝ} {k : ℕ}
    (hf : IsPFSlopeMap f b) (hfa₀_pos : 0 < f a₀)
    (ha₀_strict : a₀ < (ν - δ₁) * (f^[k - 1]) (f a₀))
    (hnear : ∀ j ∈ Finset.Icc 1 k, (f^[j]) xHat - ε / 2 < (f^[j]) a₀) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (f a₀), a₀ < (ν - δ₁) * (f^[k - 1]) y ∧
      ∀ j ∈ Finset.Icc 1 k, (f^[j]) xHat - ε < (f^[j - 1]) y := by
  refine Filter.Eventually.and
    (((continuousOn_const.mul (continuousOn_iterate_nonneg' hf (k - 1))).continuousAt
      (Ici_mem_nhds hfa₀_pos)).preimage_mem_nhds (Ioi_mem_nhds ha₀_strict)) ?_
  rw [eventually_all_finset]
  intro j hj
  have hj_mem := Finset.mem_Icc.mp hj
  have h2 : (f^[j - 1]) (f a₀) = (f^[j]) a₀ := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply]
  exact ((continuousOn_iterate_nonneg' hf (j - 1)).continuousAt
    (Ici_mem_nhds hfa₀_pos)).preimage_mem_nhds (Ioi_mem_nhds (by linarith [hnear j hj]))

private lemma eventually_lt_iterate_add {f : ℝ → ℝ} {b ν δ₁ c₀ xHat ε : ℝ} {k : ℕ}
    (hf : IsPFSlopeMap f b) (hfc₀_pos : 0 < f c₀)
    (hc₀_strict : (ν + δ₁) * (f^[k - 1]) (f c₀) < c₀)
    (hnear : ∀ j ∈ Finset.Icc 1 k, (f^[j]) c₀ < (f^[j]) xHat + ε / 2) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (f c₀), (ν + δ₁) * (f^[k - 1]) y < c₀ ∧
      ∀ j ∈ Finset.Icc 1 k, (f^[j - 1]) y < (f^[j]) xHat + ε := by
  refine Filter.Eventually.and
    (((continuousOn_const.mul (continuousOn_iterate_nonneg' hf (k - 1))).continuousAt
      (Ici_mem_nhds hfc₀_pos)).preimage_mem_nhds (Iio_mem_nhds hc₀_strict)) ?_
  rw [eventually_all_finset]
  intro j hj
  have hj_mem := Finset.mem_Icc.mp hj
  have h2 : (f^[j - 1]) (f c₀) = (f^[j]) c₀ := by
    conv_rhs => rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply]
  exact ((continuousOn_iterate_nonneg' hf (j - 1)).continuousAt
    (Ici_mem_nhds hfc₀_pos)).preimage_mem_nhds (Iio_mem_nhds (by linarith [hnear j hj]))

private lemma combined_zero_l2_case {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    {k : ℕ} (hk : 1 ≤ k) {χ : ℕ → Ω → ℝ} (hχ : IsPFUpperChargedNoise P χ)
    {xHat ν δ₁ μ₁ μ₂ x₀ ε γ ℓ₁ : ℝ}
    (hμ₁_gt : pfPsi f k 0 < μ₁) (hμ₁_lt_ν : μ₁ < ν - δ₁)
    (hν_add_lt : ν + δ₁ < μ₂) (hμ₂_lt : μ₂ < pfPsi f k (pfThreshold f b k))
    (hν_lo_pos : 0 < ν - δ₁) (hx₀ : 0 < x₀) (hε : 0 < ε) (hγ : γ < 1)
    (hℓ₁_nonneg : 0 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ δ₁)
    (hnear₁ : ∀ j ∈ Finset.Icc 1 k, (f^[j]) xHat - ε / 2 < (f^[j]) (pfPsiInv f b k μ₁))
    (hnear₂ : ∀ j ∈ Finset.Icc 1 k, (f^[j]) (pfPsiInv f b k μ₂) < (f^[j]) xHat + ε / 2) :
    ∃ M : ℕ,
      ENNReal.ofReal γ ≤
        P {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
          combinedPFOrbit f k ν ℓ₁ 0 χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} ∧
      γ ≤
        P.real {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
          combinedPFOrbit f k ν ℓ₁ 0 χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} := by
  obtain ⟨m₁, hm₁⟩ := exists_varPFOrbit_mem_Ioo hf hf_pos hk hμ₁_gt
    (by linarith) hμ₂_lt hx₀ (half_pos hε)
  have hfull_meas : MeasurableSet {ω : Ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1} := by
    have heq : {ω : Ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ n : ℕ, (χ n) ⁻¹' Set.Icc (-1 : ℝ) 1 := by ext ω; simp
    rw [heq]; exact MeasurableSet.iInter fun n ↦ hχ.measurable n measurableSet_Icc
  have hfull_one : P {ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1} = 1 := by
    have h1 := measure_compl hfull_meas (measure_ne_top P _)
    have h2 : P ({ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1})ᶜ = 0 := ae_iff.mp hχ.ae_forall_mem_Icc
    rw [measure_univ, h2] at h1
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)
  have hsub0 : {ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1} ⊆
      {ω | ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ k →
        combinedPFOrbit f k ν ℓ₁ 0 χ x₀ ω (m * k + j) ∈
          Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} := by
    intro ω hω m hm j hj₁ hj₂
    have hj_mem := Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩
    have hlo_near := hnear₁ j hj_mem
    have hhi_near := hnear₂ j hj_mem
    have horb := @hm₁ (fun n ↦ ν + ℓ₁ * χ (n + 1) ω)
      (fun n ↦ ⟨by nlinarith [(hω (n * k + 1)).1], by nlinarith [(hω (n * k + 1)).2]⟩)
      m hm j hj₁ hj₂
    have heq := combinedPFOrbit_eq_multPFOrbit_of_zero hf k ν ℓ₁ χ hx₀.le
      (fun n ↦ hν_lo_pos.le.trans (by nlinarith [(hω (n + 1)).1]))
    have horb' : combinedPFOrbit f k ν ℓ₁ 0 χ x₀ ω (m * k + j) ∈
        Set.Ioo ((f^[j]) (pfPsiInv f b k μ₁) - ε / 2)
          ((f^[j]) (pfPsiInv f b k μ₂) + ε / 2) := by
      rw [congrFun heq (m * k + j), multPFOrbit_eq_varPFOrbit]
      exact horb
    exact ⟨by linarith [horb'.1], by linarith [horb'.2]⟩
  have hprob_one : P {ω | ∀ m ≥ m₁, ∀ j, 1 ≤ j → j ≤ k →
      combinedPFOrbit f k ν ℓ₁ 0 χ x₀ ω (m * k + j) ∈
        Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} = 1 :=
    le_antisymm prob_le_one (hfull_one ▸ measure_mono hsub0)
  refine ⟨m₁, ?_, ?_⟩
  · rw [hprob_one]; exact ENNReal.ofReal_le_one.mpr hγ.le
  · rw [measureReal_def, hprob_one, ENNReal.toReal_one]; exact hγ.le

private lemma combined_pos_l2_case {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    {k : ℕ} (hk : 1 ≤ k) {χ : ℕ → Ω → ℝ} (hχ : IsPFUpperChargedNoise P χ)
    {xHat ν δ₁ δ₂ δ_uc μ₁ μ₂ a₀ c₀ q_hi y_max0 U_max W_max x₀ ε γ ℓ₁ ℓ₂ : ℝ}
    (hν_lo_pos : 0 < ν - δ₁) (hν_sub_gt : μ₁ < ν - δ₁)
    (hμ₁_pos : 0 < μ₁) (hμ₁_mem : μ₁ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k (pfThreshold f b k)))
    (hμ₂_pos : 0 < μ₂)
    (ha₀_mem : a₀ ∈ Set.Ioo 0 (pfThreshold f b k)) (hc₀_mem : c₀ ∈ Set.Ioo 0 (pfThreshold f b k))
    (ha₀_lt_c₀ : a₀ < c₀) (ha₀_eq : pfPsiInv f b k μ₁ = a₀)
    (hc₀_eq : μ₂ * (f^[k]) c₀ = c₀)
    (hq_hi_eq : q_hi = (ν + δ₁) / μ₂) (hq_hi_pos : 0 < q_hi) (hq_hi_lt_one : q_hi < 1)
    (hy_max0 : ∀ y ∈ Set.Icc 0 (f b + 1), (f^[k - 1]) y ≤ (f^[k - 1]) y_max0)
    (hU_eq : U_max = max ((ν + δ₁) * x₀) (max c₀ ((ν + δ₁) * (f^[k - 1]) y_max0)))
    (hW_eq : W_max = f b + 1 + (f b / b) * U_max)
    (hδ_uc : ∀ y₁ y₂ : ℝ, y₁ ∈ Set.Icc 0 W_max → y₂ ∈ Set.Icc 0 W_max → |y₁ - y₂| ≤ δ_uc →
      |(f^[k - 1]) y₁ - (f^[k - 1]) y₂| < (1 - q_hi) * a₀ / (2 * (ν + δ₁)))
    (hfa₀_sub : 0 < f a₀ - δ₂) (hfc₀_add : f c₀ + δ₂ ≤ pfThreshold f b (k - 1))
    (hfa₀_ok : a₀ < (ν - δ₁) * (f^[k - 1]) (f a₀ - δ₂) ∧
      ∀ j ∈ Finset.Icc 1 k, (f^[j]) xHat - ε < (f^[j - 1]) (f a₀ - δ₂))
    (hfc₀_ok : (ν + δ₁) * (f^[k - 1]) (f c₀ + δ₂) < c₀ ∧
      ∀ j ∈ Finset.Icc 1 k, (f^[j - 1]) (f c₀ + δ₂) < (f^[j]) xHat + ε)
    (hδ₂_le_one : δ₂ ≤ 1) (hδ₂_le_uc : δ₂ ≤ δ_uc)
    (hx₀ : 0 < x₀) (hγ : γ < 1)
    (hℓ₁_nonneg : 0 ≤ ℓ₁) (hℓ₁_le : ℓ₁ ≤ δ₁) (hℓ₂_pos : 0 < ℓ₂) (hℓ₂_le : ℓ₂ ≤ δ₂) :
    ∃ M : ℕ,
      ENNReal.ofReal γ ≤
        P {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
          combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} ∧
      γ ≤
        P.real {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
          combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} := by
  let u : Ω → ℕ → ℝ := fun ω m ↦
    (ν + ℓ₁ * χ (m * k + 1) ω) * combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k)
  have hstep_u : ∀ ω m, u ω (m + 1) =
      (ν + ℓ₁ * χ ((m + 1) * k + 1) ω) *
        (f^[k - 1]) (max (f (u ω m) + ℓ₂ * χ (m * k + 1) ω) 0) := fun ω m ↦ by
    dsimp [u]; rw [combinedPFOrbit_succ_mul hk m]
  have hstep_one : ∀ {ω : Ω} {m : ℕ}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) →
      u ω m ∈ Set.Icc a₀ c₀ → u ω (m + 1) ∈ Set.Icc a₀ c₀ ∧
        ∀ j, 1 ≤ j → j ≤ k →
          combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k + j) ∈
            Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε) := by
    intro ω m hω hm
    have hinv := combined_step_invariant hf hk ha₀_mem.1 hc₀_mem.2 hfa₀_sub hfc₀_add
      hfa₀_ok.1 hfc₀_ok.1 (fun j hj₁ hj₂ ↦ hfa₀_ok.2 j (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩))
      (fun j hj₁ hj₂ ↦ hfc₀_ok.2 j (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩))
      hℓ₁_nonneg hℓ₁_le hℓ₂_pos.le hℓ₂_le hm (hω (m * k + 1)) (hω ((m + 1) * k + 1))
    refine ⟨by simpa [hstep_u] using hinv.1, fun j hj₁ hj₂ ↦ ?_⟩
    rw [combinedPFOrbit_mul_add hj₁ hj₂ m]
    exact hinv.2 j hj₁ hj₂
  have hstep_inv : ∀ {ω : Ω} {m₀ : ℕ}, (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) →
      u ω m₀ ∈ Set.Icc a₀ c₀ → ∀ d : ℕ, u ω (m₀ + d) ∈ Set.Icc a₀ c₀ ∧
        ∀ j, 1 ≤ j → j ≤ k →
          combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω ((m₀ + d) * k + j) ∈
            Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε) := by
    intro ω m₀ hω hm₀ d
    induction d with
    | zero => rw [Nat.add_zero]; exact ⟨hm₀, (hstep_one hω hm₀).2⟩
    | succ d ih =>
      have h1 := hstep_one hω ih.1
      rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega]
      exact ⟨h1.1, (hstep_one hω h1.1).2⟩
  have hupper : ∀ {w χ₁ χ₂ : ℝ}, c₀ ≤ w → w ≤ U_max →
      χ₁ ∈ Set.Icc (-1 : ℝ) 1 → χ₂ ∈ Set.Icc (-1 : ℝ) 1 →
      (ν + ℓ₁ * χ₂) * (f^[k - 1]) (max (f w + ℓ₂ * χ₁) 0) ≤ q_hi * w + (1 - q_hi) * a₀ / 2 :=
    fun hw hw_top hχ₁ hχ₂ ↦ combined_upper_step hf hf_pos hk hν_lo_pos
      ha₀_mem.1 hc₀_mem.1 hc₀_mem.2 hμ₂_pos hc₀_eq hq_hi_eq hq_hi_lt_one hW_eq
      hℓ₁_nonneg hℓ₁_le hℓ₂_pos.le hℓ₂_le hδ₂_le_one hδ₂_le_uc hδ_uc hw hw_top hχ₁ hχ₂
  obtain ⟨L₁, hL₁_pos, hu_le_U, hkick_pos⟩ :=
    combined_global_bounds hf hf_pos hk hν_lo_pos ha₀_mem.1 ha₀_lt_c₀
      (hc₀_mem.2.le.trans (hf.pfThreshold_le_self hk)) hq_hi_lt_one hx₀
      hℓ₁_nonneg hℓ₁_le hℓ₂_pos hℓ₂_le hδ₂_le_one hy_max0 hU_eq hupper
  let q_lo := (ν - δ₁) / μ₁
  have hq_lo_gt_one : 1 < q_lo := (one_lt_div hμ₁_pos).mpr hν_sub_gt
  have htend_hi : Tendsto (fun j : ℕ ↦ q_hi ^ j * U_max + a₀ / 2) atTop (𝓝 (a₀ / 2)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_hi_pos.le hq_hi_lt_one).mul_const
      U_max).add tendsto_const_nhds
  obtain ⟨r_hi, hr_hi⟩ := (htend_hi.eventually
    (gt_mem_nhds (show a₀ / 2 < c₀ by linarith [ha₀_mem.1, ha₀_lt_c₀]))).exists
  have htend_lo : Tendsto (fun j : ℕ ↦ q_lo ^ j * min L₁ a₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq_lo_gt_one).atTop_mul_const (lt_min hL₁_pos ha₀_mem.1)
  obtain ⟨r_lo, hr_lo⟩ := (htend_lo.eventually (eventually_ge_atTop a₀)).exists
  let r := r_hi + r_lo + 1
  obtain ⟨Q, hQ_enn, hQ_real⟩ := hχ.exists_prob_gt_block_mem_Icc
    (idx := fun q (i : Fin r) ↦ (0 + q * r + i.1) * k + 1)
    (injective_strideBlockIndex 0 r hk) (by norm_num : (0 : ℝ) < 1 / 2) hγ
  have hsub : {ω | (∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∃ q < Q, ∀ i : Fin r, χ ((0 + q * r + i.1) * k + 1) ω ∈
          Set.Icc (1 - (1 / 2 : ℝ)) 1} ⊆
      {ω | ∀ m ≥ Q * r, ∀ j, 1 ≤ j → j ≤ k →
        combinedPFOrbit f k ν ℓ₁ ℓ₂ χ x₀ ω (m * k + j) ∈
          Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} := by
    rintro ω ⟨hω, q, hq_lt, hblock⟩
    have hblock' : ∀ i < r, χ ((q * r + i) * k + 1) ω ∈ Set.Icc (1 / 2 : ℝ) 1 := fun i hi ↦ by
      have hmem := hblock ⟨i, hi⟩
      rwa [Nat.zero_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hmem
    have hin_end : u ω ((q + 1) * r) ∈ Set.Icc a₀ c₀ :=
      combined_block_hits hf hf_pos hk hν_lo_pos hμ₁_pos hμ₁_mem
        ha₀_mem hc₀_mem ha₀_lt_c₀ ha₀_eq hfc₀_add hfc₀_ok.1 hq_hi_pos rfl hq_lo_gt_one
        hL₁_pos hℓ₁_nonneg hℓ₁_le hℓ₂_pos hℓ₂_le hr_hi hr_lo
        (fun {ω' m'} hω' hm' ↦ (hstep_one hω' hm').1) hupper hkick_pos hu_le_U hω hblock'
    intro m hm j hj₁ hj₂
    have hm_ge : (q + 1) * r ≤ m := (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hq_lt)).trans hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm_ge
    exact (hstep_inv hω hin_end d).2 j hj₁ hj₂
  have hinter_eq : P ({ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1} ∩
        {ω | ∃ q < Q, ∀ i : Fin r, χ ((0 + q * r + i.1) * k + 1) ω ∈
          Set.Icc (1 - (1 / 2 : ℝ)) 1}) =
      P {ω | ∃ q < Q, ∀ i : Fin r, χ ((0 + q * r + i.1) * k + 1) ω ∈
        Set.Icc (1 - (1 / 2 : ℝ)) 1} := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    have hdiff : P ({ω | ∃ q < Q, ∀ i : Fin r, χ ((0 + q * r + i.1) * k + 1) ω ∈
          Set.Icc (1 - (1 / 2 : ℝ)) 1} \
        {ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1}) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hχ.ae_forall_mem_Icc)
    have hle := measure_le_inter_add_sdiff (μ := P)
      {ω | ∃ q < Q, ∀ i : Fin r, χ ((0 + q * r + i.1) * k + 1) ω ∈
        Set.Icc (1 - (1 / 2 : ℝ)) 1}
      {ω | ∀ n, χ n ω ∈ Set.Icc (-1 : ℝ) 1}
    rwa [Set.inter_comm, hdiff, add_zero] at hle
  have hmono := measure_mono (μ := P) hsub
  simp only [← Set.ofPred_and] at hinter_eq
  rw [hinter_eq] at hmono
  refine ⟨Q * r, hQ_enn.le.trans hmono, ?_⟩
  rw [measureReal_def] at hQ_real ⊢
  exact hQ_real.le.trans (ENNReal.toReal_mono (measure_ne_top P _) hmono)

/-- **Proposition `\label{prop:combined}`**: Under Assumption `\label{as:slope}`
(`IsPFSlopeMap f b`), strict positivity on $(0, \infty)$, and the upper-tail noise condition
`IsPFUpperChargedNoise P χ`, for every $\hat{x} \in (0, b_k)$, $x_0 > 0$, $\varepsilon > 0$, and
$\gamma < 1$, there exist $\delta_1, \delta_2 > 0$ such that for all $0 \le \ell_1 \le \delta_1$
and $0 \le \ell_2 \le \delta_2$ there is a nonrandom $M \in \mathbb{N}$ with
$\mathbb{P}\{x_{m k + j} \in (f^j(\hat{x}) - \varepsilon, f^j(\hat{x}) + \varepsilon)\;
\forall m \ge M,\; 1 \le j \le k\} \ge \gamma$. -/
theorem exists_delta_prob_ge_combinedPFOrbit_near_cycle {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    {k : ℕ} (hk : 1 ≤ k) {χ : ℕ → Ω → ℝ} (hχ : IsPFUpperChargedNoise P χ)
    {xHat : ℝ} (hxHat : xHat ∈ Set.Ioo 0 (pfThreshold f b k))
    {x₀ : ℝ} (hx₀ : 0 < x₀) {ε : ℝ} (hε : 0 < ε) {γ : ℝ} (hγ : γ < 1) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ ℓ₁ ℓ₂ : ℝ, 0 ≤ ℓ₁ → ℓ₁ ≤ δ₁ → 0 ≤ ℓ₂ → ℓ₂ ≤ δ₂ →
      ∃ M : ℕ,
        ENNReal.ofReal γ ≤
          P {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
            combinedPFOrbit f k (pfControlParam f b k ((f^[k]) xHat)) ℓ₁ ℓ₂ χ x₀ ω
              (m * k + j) ∈ Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} ∧
        γ ≤
          P.real {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
            combinedPFOrbit f k (pfControlParam f b k ((f^[k]) xHat)) ℓ₁ ℓ₂ χ x₀ ω
              (m * k + j) ∈ Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} := by
  set B := pfThreshold f b k
  set ν := pfControlParam f b k ((f^[k]) xHat)
  have hν_eq : ν = pfPsi f k xHat := by
    change pfControlParam f b k ((f^[k]) xHat) = pfPsi f k xHat
    rw [pfControlParam_def, pfIterInv_iterate hf k (Set.Ioo_subset_Icc_self hxHat)]
  have hν_mem : ν ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k B) :=
    hν_eq ▸ (bijOn_pfPsi_Ioo hf hk).mapsTo hxHat
  have hpsiInv_ν : pfPsiInv f b k ν = xHat := hν_eq ▸ pfPsiInv_pfPsi hf hk hxHat
  have hnhds_xHat : (⋂ j ∈ Finset.Icc 1 k,
      (f^[j]) ⁻¹' Set.Ioo ((f^[j]) xHat - ε / 2) ((f^[j]) xHat + ε / 2)) ∈ 𝓝 xHat := by
    rw [biInter_finset_mem]
    exact fun j _ ↦ ((continuousOn_iterate_nonneg' hf j).continuousAt
      (Ici_mem_nhds hxHat.1)).preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have hnhds_ν : (pfPsiInv f b k) ⁻¹' (⋂ j ∈ Finset.Icc 1 k,
      (f^[j]) ⁻¹' Set.Ioo ((f^[j]) xHat - ε / 2) ((f^[j]) xHat + ε / 2)) ∈ 𝓝 ν :=
    ((continuousOn_pfPsiInv_Ioo hf hk).continuousAt
      (Ioo_mem_nhds hν_mem.1 hν_mem.2)).preimage_mem_nhds (hpsiInv_ν ▸ hnhds_xHat)
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhds_iff.mp hnhds_ν
  let η := min η₀ (min (pfPsi f k B - ν) (ν - pfPsi f k 0))
  have hη_pos : 0 < η := lt_min hη₀_pos (lt_min (sub_pos.mpr hν_mem.2) (sub_pos.mpr hν_mem.1))
  let μ₁ := ν - η / 2
  let μ₂ := ν + η / 2
  have hμ₁_gt : pfPsi f k 0 < μ₁ := by
    have : η ≤ ν - pfPsi f k 0 := (min_le_right _ _).trans (min_le_right _ _); dsimp [μ₁]; linarith
  have hμ₂_lt : μ₂ < pfPsi f k B := by
    have : η ≤ pfPsi f k B - ν := (min_le_right _ _).trans (min_le_left _ _); dsimp [μ₂]; linarith
  have hμ₁_mem : μ₁ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k B) :=
    ⟨hμ₁_gt, (by dsimp [μ₁]; linarith : μ₁ < ν).trans hν_mem.2⟩
  have hμ₂_mem : μ₂ ∈ Set.Ioo (pfPsi f k 0) (pfPsi f k B) :=
    ⟨hν_mem.1.trans (by dsimp [μ₂]; linarith : ν < μ₂), hμ₂_lt⟩
  let a₀ := pfPsiInv f b k μ₁
  let c₀ := pfPsiInv f b k μ₂
  have ha₀_mem : a₀ ∈ Set.Ioo 0 B := pfPsiInv_mem_Ioo hf hk hμ₁_mem
  have hc₀_mem : c₀ ∈ Set.Ioo 0 B := pfPsiInv_mem_Ioo hf hk hμ₂_mem
  have ha₀_lt_c₀ : a₀ < c₀ :=
    strictMonoOn_pfPsiInv_Ioo hf hk hμ₁_mem hμ₂_mem (by dsimp [μ₁, μ₂]; linarith)
  have hμ₁_ball : μ₁ ∈ Metric.ball ν η₀ := by
    rw [Metric.mem_ball, Real.dist_eq, show μ₁ - ν = -(η / 2) by dsimp [μ₁]; ring, abs_neg,
      abs_of_pos (half_pos hη_pos)]
    exact (half_lt_self hη_pos).trans_le (min_le_left _ _)
  have hμ₂_ball : μ₂ ∈ Metric.ball ν η₀ := by
    rw [Metric.mem_ball, Real.dist_eq, show μ₂ - ν = η / 2 by dsimp [μ₂]; ring,
      abs_of_pos (half_pos hη_pos)]
    exact (half_lt_self hη_pos).trans_le (min_le_left _ _)
  let δ₁ := η / 4
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hν_sub_gt_μ₁ : μ₁ < ν - δ₁ := by dsimp [μ₁, δ₁]; linarith
  have hν_add_lt_μ₂ : ν + δ₁ < μ₂ := by dsimp [μ₂, δ₁]; linarith
  have hμ₁_pos : 0 < μ₁ := (pfPsi_zero_nonneg hf hk).trans_lt hμ₁_gt
  have hμ₂_pos : 0 < μ₂ := (pfPsi_zero_nonneg hf hk).trans_lt hμ₂_mem.1
  have hν_lo_pos : 0 < ν - δ₁ := hμ₁_pos.trans hν_sub_gt_μ₁
  have hfk_a₀_pos : 0 < (f^[k]) a₀ := iterate_pos_of_pos' hf_pos k a₀ ha₀_mem.1
  have hfk_c₀_pos : 0 < (f^[k]) c₀ := iterate_pos_of_pos' hf_pos k c₀ hc₀_mem.1
  have ha₀_eq : μ₁ * (f^[k]) a₀ = a₀ := by
    have hpsi := pfPsi_pfPsiInv hf hk hμ₁_mem
    change pfPsi f k a₀ = μ₁ at hpsi
    rw [pfPsi_of_pos f k ha₀_mem.1] at hpsi; rw [← hpsi, div_mul_cancel₀ _ hfk_a₀_pos.ne']
  have hc₀_eq : μ₂ * (f^[k]) c₀ = c₀ := by
    have hpsi := pfPsi_pfPsiInv hf hk hμ₂_mem
    change pfPsi f k c₀ = μ₂ at hpsi
    rw [pfPsi_of_pos f k hc₀_mem.1] at hpsi; rw [← hpsi, div_mul_cancel₀ _ hfk_c₀_pos.ne']
  have hfk_split : ∀ y : ℝ, (f^[k]) y = (f^[k - 1]) (f y) := fun y ↦ by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply]
  have ha₀_strict : a₀ < (ν - δ₁) * (f^[k - 1]) (f a₀) := by
    rw [← hfk_split]; calc
      a₀ = μ₁ * (f^[k]) a₀ := ha₀_eq.symm
      _ < (ν - δ₁) * (f^[k]) a₀ := mul_lt_mul_of_pos_right hν_sub_gt_μ₁ hfk_a₀_pos
  have hc₀_strict : (ν + δ₁) * (f^[k - 1]) (f c₀) < c₀ := by
    rw [← hfk_split]; calc
      (ν + δ₁) * (f^[k]) c₀ < μ₂ * (f^[k]) c₀ := mul_lt_mul_of_pos_right hν_add_lt_μ₂ hfk_c₀_pos
      _ = c₀ := hc₀_eq
  have hfa₀_pos : 0 < f a₀ := hf_pos a₀ ha₀_mem.1
  have hfc₀_pos : 0 < f c₀ := hf_pos c₀ hc₀_mem.1
  have hfc₀_lt_pred : f c₀ < pfThreshold f b (k - 1) := by
    have hlt := hf.strictMonoOn_Icc ⟨hc₀_mem.1.le, hc₀_mem.2.le.trans (hf.pfThreshold_le_self hk)⟩
      ⟨(hf.pfThreshold_pos k).le, hf.pfThreshold_le_self hk⟩ hc₀_mem.2
    have hstep : f B = pfThreshold f b (k - 1) := by
      have : f (pfThreshold f b ((k - 1) + 1)) = pfThreshold f b (k - 1) :=
        hf.map_pfThreshold_succ (k - 1)
      simpa [B, show (k - 1) + 1 = k by omega] using this
    rwa [hstep] at hlt
  let q_hi := (ν + δ₁) / μ₂
  have hq_hi_pos : 0 < q_hi := div_pos (by linarith) hμ₂_pos
  have hq_hi_lt_one : q_hi < 1 := (div_lt_one hμ₂_pos).mpr hν_add_lt_μ₂
  obtain ⟨y_max0, _, hy_max0⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ f b + 1 by linarith [hf.map_b_pos]))
    ((continuousOn_iterate_nonneg' hf (k - 1)).mono Set.Icc_subset_Ici_self)
  let U_max := max ((ν + δ₁) * x₀) (max c₀ ((ν + δ₁) * (f^[k - 1]) y_max0))
  let W_max := f b + 1 + (f b / b) * U_max
  have huc_Icc : UniformContinuousOn (f^[k - 1]) (Set.Icc 0 W_max) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuousOn_iterate_nonneg' hf (k - 1)).mono Set.Icc_subset_Ici_self)
  rw [Metric.uniformContinuousOn_iff] at huc_Icc
  obtain ⟨δ_uc0, hδ_uc0_pos, hδ_uc0⟩ := huc_Icc ((1 - q_hi) * a₀ / (2 * (ν + δ₁)))
    (div_pos (mul_pos (sub_pos.mpr hq_hi_lt_one) ha₀_mem.1) (by linarith))
  let δ_uc := δ_uc0 / 2
  have hδ_uc_pos : 0 < δ_uc := half_pos hδ_uc0_pos
  have hδ_uc : ∀ y₁ y₂ : ℝ, y₁ ∈ Set.Icc 0 W_max → y₂ ∈ Set.Icc 0 W_max → |y₁ - y₂| ≤ δ_uc →
      |(f^[k - 1]) y₁ - (f^[k - 1]) y₂| < (1 - q_hi) * a₀ / (2 * (ν + δ₁)) := by
    intro y₁ y₂ hy₁ hy₂ hdist
    rw [← Real.dist_eq] at hdist ⊢
    exact hδ_uc0 y₁ hy₁ y₂ hy₂ (hdist.trans_lt (half_lt_self hδ_uc0_pos))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_gt_iterate_sub hf hfa₀_pos ha₀_strict
      (fun j hj ↦ (Set.mem_iInter₂.mp (hη₀ hμ₁_ball) j hj).1) hε)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (eventually_lt_iterate_add hf hfc₀_pos hc₀_strict
      (fun j hj ↦ (Set.mem_iInter₂.mp (hη₀ hμ₂_ball) j hj).2) hε)
  let δ₂ := min (min (f a₀ / 2) (pfThreshold f b (k - 1) - f c₀))
    (min (min 1 δ_uc) (min (r₁ / 2) (r₂ / 2)))
  have hδ₂_pos : 0 < δ₂ :=
    lt_min (lt_min (half_pos hfa₀_pos) (sub_pos.mpr hfc₀_lt_pred))
      (lt_min (lt_min zero_lt_one hδ_uc_pos) (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)))
  have hfa₀_ok := hr₁ (y := f a₀ - δ₂) (by
    rw [Real.dist_eq, show f a₀ - δ₂ - f a₀ = -δ₂ by ring, abs_neg, abs_of_pos hδ₂_pos]
    have : δ₂ ≤ r₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith)
  have hfc₀_ok := hr₂ (y := f c₀ + δ₂) (by
    rw [Real.dist_eq, show f c₀ + δ₂ - f c₀ = δ₂ by ring, abs_of_pos hδ₂_pos]
    have : δ₂ ≤ r₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith)
  have hfa₀_sub : 0 < f a₀ - δ₂ := by
    have : δ₂ ≤ f a₀ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hfc₀_add : f c₀ + δ₂ ≤ pfThreshold f b (k - 1) := by
    have : δ₂ ≤ pfThreshold f b (k - 1) - f c₀ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ₂_le_one : δ₂ ≤ 1 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₂_le_uc : δ₂ ≤ δ_uc :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, fun ℓ₁ ℓ₂ hℓ₁_nonneg hℓ₁_le hℓ₂_nonneg hℓ₂_le ↦ ?_⟩
  rcases hℓ₂_nonneg.eq_or_lt with rfl | hℓ₂_pos
  · exact combined_zero_l2_case hf hf_pos hk hχ hμ₁_gt hν_sub_gt_μ₁ hν_add_lt_μ₂ hμ₂_lt
      hν_lo_pos hx₀ hε hγ hℓ₁_nonneg hℓ₁_le
      (fun j hj ↦ (Set.mem_iInter₂.mp (hη₀ hμ₁_ball) j hj).1)
      (fun j hj ↦ (Set.mem_iInter₂.mp (hη₀ hμ₂_ball) j hj).2)
  · exact combined_pos_l2_case hf hf_pos hk hχ hν_lo_pos hν_sub_gt_μ₁ hμ₁_pos hμ₁_mem hμ₂_pos
      ha₀_mem hc₀_mem ha₀_lt_c₀ rfl hc₀_eq rfl hq_hi_pos hq_hi_lt_one
      hy_max0 rfl rfl hδ_uc hfa₀_sub hfc₀_add hfa₀_ok hfc₀_ok hδ₂_le_one hδ₂_le_uc
      hx₀ hγ hℓ₁_nonneg hℓ₁_le hℓ₂_pos hℓ₂_le

/-- Density-noise corollary of `exists_delta_prob_ge_combinedPFOrbit_near_cycle`. -/
theorem IsPFDensityNoise.exists_delta_prob_ge_combinedPFOrbit_near_cycle {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {χ : ℕ → Ω → ℝ} {ϕ : ℝ → ℝ} (hχ : IsPFDensityNoise P χ ϕ)
    {f : ℝ → ℝ} {b : ℝ} (hf : IsPFSlopeMap f b) (hf_pos : ∀ x > 0, 0 < f x)
    {k : ℕ} (hk : 1 ≤ k)
    {xHat : ℝ} (hxHat : xHat ∈ Set.Ioo 0 (pfThreshold f b k))
    {x₀ : ℝ} (hx₀ : 0 < x₀) {ε : ℝ} (hε : 0 < ε) {γ : ℝ} (hγ : γ < 1) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ ℓ₁ ℓ₂ : ℝ, 0 ≤ ℓ₁ → ℓ₁ ≤ δ₁ → 0 ≤ ℓ₂ → ℓ₂ ≤ δ₂ →
      ∃ M : ℕ,
        ENNReal.ofReal γ ≤
          P {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
            combinedPFOrbit f k (pfControlParam f b k ((f^[k]) xHat)) ℓ₁ ℓ₂ χ x₀ ω
              (m * k + j) ∈ Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} ∧
        γ ≤
          P.real {ω | ∀ m ≥ M, ∀ j, 1 ≤ j → j ≤ k →
            combinedPFOrbit f k (pfControlParam f b k ((f^[k]) xHat)) ℓ₁ ℓ₂ χ x₀ ω
              (m * k + j) ∈ Set.Ioo ((f^[j]) xHat - ε) ((f^[j]) xHat + ε)} :=
  Papers.arxiv_2012_11071.exists_delta_prob_ge_combinedPFOrbit_near_cycle hf hf_pos hk
    hχ.isPFUpperChargedNoise hxHat hx₀ hε hγ

end CombinedStabilization


end Papers.arxiv_2012_11071
