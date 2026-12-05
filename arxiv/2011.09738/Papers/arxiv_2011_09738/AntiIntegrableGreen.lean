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

public import Papers.arxiv_2011_09738.AntiIntegrablePaths

/-!
# Full-Lattice Anti-Integrable Green's Operator and Single-Site Breather Seed

This module constructs the full-lattice uncoupled linearized Green's operator `latGreen`
on `SymmetricHalfPeriodPath Ω` (acting by a non-degenerate Hill inverse `G_0` at site `0` and
`(d^2/dt^2 + 1)^{-1}` via `freeSiteGreenFun` at all sites `n ≠ 0`), establishes its uniform
Banach operator norm bound `latGreenBound Ω C_0`, linearity, and defines the single-site
anti-integrable seed path `seedPath`.

All declarations live strictly inside `namespace Papers.arxiv_2011_09738`.
-/

namespace Papers.arxiv_2011_09738

open Real Filter Topology ENNReal
open scoped BoundedContinuousFunction

noncomputable section

public section

/-! ### 1. Full-Lattice Uncoupled Linearized Green's Operator `G_lat` -/

/-- Operator-norm bound `√(C_0^2 + (freeGreenBound Ω)^2)` for the full-lattice uncoupled
inverse `G_lat` acting by `G_0` at site `0` and `(d^2/dt^2 + 1)^{-1}` at sites `n ≠ 0`. -/
def latGreenBound (Ω C_0 : ℝ) : ℝ :=
  Real.sqrt (C_0 ^ 2 + (freeGreenBound Ω) ^ 2)

lemma latGreenBound_pos {Ω C_0 : ℝ} (hΩ : 1 < Ω) (hC0 : 0 < C_0) :
    0 < latGreenBound Ω C_0 := by
  unfold latGreenBound
  have hf := freeGreenBound_pos hΩ
  positivity

private lemma continuous_finset_sum_real {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    (∫ s in a..b, ∑ i ∈ S, f i s) = ∑ i ∈ S, ∫ s in a..b, f i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hk_cont : Continuous (f k) := hf k (Finset.mem_insert_self k s)
    have hs_cont : Continuous (fun x => ∑ i ∈ s, f i x) :=
      continuous_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add
        (hk_cont.intervalIntegrable a b) (hs_cont.intervalIntegrable a b),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma norm_lpSingle_zero_sub (a b : ℝ) :
    ‖lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) a -
      lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) b‖ = |a - b| := by
  have heq : lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) a -
      lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) b =
      lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) (a - b) := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, lp.single_apply]
  rw [heq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]

private lemma freeSiteGreenFun_sq_le_integral_raw {Ω : ℝ} (hΩ : 1 < Ω)
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    (freeSiteGreenFun Ω f t) ^ 2 ≤
      ((Real.pi / Ω) / (2 ^ 2 * Real.cos (Real.pi / (2 * Ω)) ^ 2)) *
        ∫ s in t..(t + Real.pi / Ω), (f s) ^ 2 := by
  have hτ : 0 ≤ Real.pi / Ω := by positivity
  have hle : t ≤ t + Real.pi / Ω := by linarith
  have hcs := sq_intervalIntegral_le hle
    (g := fun s => Real.sin (s - t - Real.pi / (2 * Ω)) * f s) (by fun_prop)
  have hsub : t + Real.pi / Ω - t = Real.pi / Ω := by ring
  rw [hsub] at hcs
  have hc1 : Continuous (fun s => (Real.sin (s - t - Real.pi / (2 * Ω)) * f s) ^ 2) :=
    by fun_prop
  have hc2 : Continuous (fun s => (f s) ^ 2) := by fun_prop
  have hint_le :
      ∫ s in t..(t + Real.pi / Ω), (Real.sin (s - t - Real.pi / (2 * Ω)) * f s) ^ 2 ≤
      ∫ s in t..(t + Real.pi / Ω), (f s) ^ 2 := by
    refine intervalIntegral.integral_mono_on hle (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun s _ => ?_
    have hsin : (Real.sin (s - t - Real.pi / (2 * Ω))) ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one (s - t - Real.pi / (2 * Ω)),
        abs_nonneg (Real.sin (s - t - Real.pi / (2 * Ω))),
        sq_abs (Real.sin (s - t - Real.pi / (2 * Ω)))]
    calc
      (Real.sin (s - t - Real.pi / (2 * Ω)) * f s) ^ 2 =
          (Real.sin (s - t - Real.pi / (2 * Ω))) ^ 2 * (f s) ^ 2 := by ring
      _ ≤ 1 * (f s) ^ 2 := mul_le_mul_of_nonneg_right hsin (sq_nonneg _)
      _ = (f s) ^ 2 := one_mul _
  rw [freeSiteGreenFun_def, mul_pow]
  have hc_sq : 0 ≤ (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) ^ 2 := sq_nonneg _
  have htot := le_trans hcs (mul_le_mul_of_nonneg_left hint_le hτ)
  have hden : (1 / (2 * Real.cos (Real.pi / (2 * Ω)))) ^ 2 *
      ((Real.pi / Ω) * ∫ s in t..(t + Real.pi / Ω), (f s) ^ 2) =
      ((Real.pi / Ω) / (2 ^ 2 * Real.cos (Real.pi / (2 * Ω)) ^ 2)) *
        ∫ s in t..(t + Real.pi / Ω), (f s) ^ 2 := by ring
  exact le_trans (mul_le_mul_of_nonneg_left htot hc_sq) (le_of_eq hden)

lemma coord_continuous_l2 (n : ℤ) : Continuous (fun x : LatticeL2 => x n) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hxy => ?_⟩
  rw [Real.dist_eq]
  have hsub : y n - x n = (y - x) n := rfl
  rw [hsub]
  exact lt_of_le_of_lt (lp.norm_apply_le_norm (by norm_num) (y - x) n)
    (by simpa [dist_eq_norm] using hxy)

private lemma offdiag_finset_sq_sum_le_bcf {Ω : ℝ} (hΩ : 1 < Ω)
    (u : ℝ →ᵇ LatticeL2) (t : ℝ) (S : Finset ℤ) :
    ∑ n ∈ S, (freeSiteGreenFun Ω (fun s => (u s) n) t) ^ 2 ≤
      (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 := by
  have hτ : 0 ≤ Real.pi / Ω := by positivity
  have hle : t ≤ t + Real.pi / Ω := by linarith
  have hcos_ne : Real.cos (Real.pi / (2 * Ω)) ≠ 0 := (cos_half_tau_pos hΩ).ne'
  set α : ℝ := (Real.pi / Ω) / (2 ^ 2 * Real.cos (Real.pi / (2 * Ω)) ^ 2)
  have hα_nn : 0 ≤ α := by positivity
  have hcoord_cont : ∀ n : ℤ, Continuous (fun s => (u s) n) := fun n =>
    (coord_continuous_l2 n).comp u.continuous
  have hstep1 :
      ∑ n ∈ S, (freeSiteGreenFun Ω (fun s => (u s) n) t) ^ 2 ≤
      α * ∑ n ∈ S, ∫ s in t..(t + Real.pi / Ω), ((u s) n) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    exact freeSiteGreenFun_sq_le_integral_raw hΩ (hcoord_cont n) t
  have hstep2 :
      ∑ n ∈ S, ∫ s in t..(t + Real.pi / Ω), ((u s) n) ^ 2 =
      ∫ s in t..(t + Real.pi / Ω), ∑ n ∈ S, ((u s) n) ^ 2 := by
    exact (intervalIntegral_finset_sum S (fun n s => ((u s) n) ^ 2) t (t + Real.pi / Ω)
      (fun n _ => (hcoord_cont n).pow 2)).symm
  have hstep3 :
      ∫ s in t..(t + Real.pi / Ω), ∑ n ∈ S, ((u s) n) ^ 2 ≤
      (Real.pi / Ω) * ‖u‖ ^ 2 := by
    have hc1 : Continuous (fun s => ∑ n ∈ S, ((u s) n) ^ 2) :=
      continuous_finset_sum_real S (fun n s => ((u s) n) ^ 2)
        (fun n _ => (hcoord_cont n).pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (g := fun _ => ‖u‖ ^ 2)
      hle (hc1.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun s _ => ?_)
    · simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
    · have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsum : Summable (fun n : ℤ => ((u s) n) ^ 2) := by
        have h := (lp.memℓp (u s)).summable hp2
        simpa [Real.norm_eq_abs, sq_abs] using h
      have hle_tsum : ∑ n ∈ S, ((u s) n) ^ 2 ≤ ∑' n : ℤ, ((u s) n) ^ 2 :=
        hsum.sum_le_tsum S (fun n _ => sq_nonneg _)
      have htsum_eq : ∑' n : ℤ, ((u s) n) ^ 2 = ‖u s‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum hp2 (u s)
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have hnorm_le : ‖u s‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        have h1 : ‖u s‖ ≤ ‖u‖ := u.norm_coe_le_norm s
        nlinarith [norm_nonneg (u s)]
      linarith
  have hprod : α * ((Real.pi / Ω) * ‖u‖ ^ 2) = (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 := by
    simp only [α, freeGreenBound_def]
    field_simp
  calc
    ∑ n ∈ S, (freeSiteGreenFun Ω (fun s => (u s) n) t) ^ 2
      ≤ α * ∑ n ∈ S, ∫ s in t..(t + Real.pi / Ω), ((u s) n) ^ 2 := hstep1
    _ = α * ∫ s in t..(t + Real.pi / Ω), ∑ n ∈ S, ((u s) n) ^ 2 := by rw [hstep2]
    _ ≤ α * ((Real.pi / Ω) * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hstep3 hα_nn
    _ = (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 := hprod

private def offdiagVecOfBcf {Ω : ℝ} (hΩ : 1 < Ω)
    (u : ℝ →ᵇ LatticeL2) (t : ℝ) : LatticeL2 :=
  ⟨fun n => if n = 0 then 0 else freeSiteGreenFun Ω (fun s => (u s) n) t, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine summable_of_sum_le (c := (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2)
      (fun _ => sq_nonneg _) fun S => ?_
    calc
      ∑ n ∈ S, (if n = 0 then (0 : ℝ) else freeSiteGreenFun Ω (fun s => (u s) n) t) ^ 2
        ≤ ∑ n ∈ S, (freeSiteGreenFun Ω (fun s => (u s) n) t) ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          split_ifs <;> simp [sq_nonneg]
      _ ≤ (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 := offdiag_finset_sq_sum_le_bcf hΩ u t S⟩

private lemma offdiagVecOfBcf_apply {Ω : ℝ} (hΩ : 1 < Ω)
    (u : ℝ →ᵇ LatticeL2) (t : ℝ) (n : ℤ) :
    (offdiagVecOfBcf hΩ u t) n =
      if n = 0 then 0 else freeSiteGreenFun Ω (fun s => (u s) n) t := rfl

private lemma norm_offdiagVecOfBcf_le {Ω : ℝ} (hΩ : 1 < Ω)
    (u : ℝ →ᵇ LatticeL2) (t : ℝ) :
    ‖offdiagVecOfBcf hΩ u t‖ ≤ freeGreenBound Ω * ‖u‖ := by
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htsum : ‖offdiagVecOfBcf hΩ u t‖ ^ 2 ≤ (freeGreenBound Ω * ‖u‖) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp2 (offdiagVecOfBcf hΩ u t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    rw [h]
    have hsum : Summable (fun n : ℤ => ((offdiagVecOfBcf hΩ u t) n) ^ 2) := by
      have hm := (lp.memℓp (offdiagVecOfBcf hΩ u t)).summable hp2
      simpa [Real.norm_eq_abs, sq_abs] using hm
    have hle := hsum.tsum_le_of_sum_le fun S => by
      calc
        ∑ n ∈ S, ((offdiagVecOfBcf hΩ u t) n) ^ 2
          ≤ ∑ n ∈ S, (freeSiteGreenFun Ω (fun s => (u s) n) t) ^ 2 := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [offdiagVecOfBcf_apply]
            split_ifs <;> simp [sq_nonneg]
        _ ≤ (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 := offdiag_finset_sq_sum_le_bcf hΩ u t S
    linarith [show (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 = (freeGreenBound Ω * ‖u‖) ^ 2 by ring]
  have hfb := freeGreenBound_pos hΩ
  have hrhs : 0 ≤ freeGreenBound Ω * ‖u‖ := mul_nonneg hfb.le (norm_nonneg u)
  nlinarith [norm_nonneg (offdiagVecOfBcf hΩ u t), hrhs]

private def shiftBcf (u : ℝ →ᵇ LatticeL2) (h : ℝ) : ℝ →ᵇ LatticeL2 where
  toFun := fun s => u (s + h)
  continuous_toFun := u.continuous.comp (continuous_id.add continuous_const)
  map_bounded' := ⟨2 * ‖u‖, fun _ _ => u.dist_le_two_norm _ _⟩

private lemma offdiagVecOfBcf_sub_eq {Ω : ℝ} (hΩ : 1 < Ω)
    (u : ℝ →ᵇ LatticeL2) (t₁ t₂ : ℝ) :
    offdiagVecOfBcf hΩ u t₁ - offdiagVecOfBcf hΩ u t₂ =
      offdiagVecOfBcf hΩ (shiftBcf u (t₁ - t₂) - u) t₂ := by
  ext n
  have hsub_app : (offdiagVecOfBcf hΩ u t₁ - offdiagVecOfBcf hΩ u t₂) n =
      (offdiagVecOfBcf hΩ u t₁) n - (offdiagVecOfBcf hΩ u t₂) n := rfl
  rw [hsub_app, offdiagVecOfBcf_apply, offdiagVecOfBcf_apply, offdiagVecOfBcf_apply]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have ht1 : t₁ = t₂ + (t₁ - t₂) := by ring
    have hsh : freeSiteGreenFun Ω (fun s => (u s) n) t₁ =
        freeSiteGreenFun Ω (fun s => (u (s + (t₁ - t₂))) n) t₂ := by
      conv_lhs => rw [ht1]
      exact (freeSiteGreenFun_shift (fun s => (u s) n) (t₁ - t₂) t₂).symm
    rw [hsh, freeSiteGreenFun_def, freeSiteGreenFun_def, freeSiteGreenFun_def]
    have hc_shift : Continuous (fun s => (u (s + (t₁ - t₂))) n) :=
      (coord_continuous_l2 n).comp (shiftBcf u (t₁ - t₂)).continuous
    have hc_u : Continuous (fun s => (u s) n) := (coord_continuous_l2 n).comp u.continuous
    have h1 : Continuous (fun s => Real.sin (s - t₂ - Real.pi / (2 * Ω)) *
        (u (s + (t₁ - t₂))) n) := continuous_sin.comp (by fun_prop) |>.mul hc_shift
    have h2 : Continuous (fun s => Real.sin (s - t₂ - Real.pi / (2 * Ω)) * (u s) n) :=
      continuous_sin.comp (by fun_prop) |>.mul hc_u
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only
    have hdiff : ((shiftBcf u (t₁ - t₂) - u) s) n =
        (u (s + (t₁ - t₂))) n - (u s) n := rfl
    rw [hdiff]
    ring

private lemma continuous_offdiagVecOfBcf {Ω : ℝ} (hΩ : 1 < Ω)
    (u : SymmetricHalfPeriodPath Ω) :
    Continuous (fun t => offdiagVecOfBcf hΩ (u : ℝ →ᵇ LatticeL2) t) := by
  have hΩ_pos : 0 < Ω := by linarith
  have huc := u.uniformContinuous_of_pos hΩ_pos
  rw [Metric.continuous_iff]
  rw [Metric.uniformContinuous_iff] at huc
  intro t₂ ε hε
  have hfb := freeGreenBound_pos hΩ
  obtain ⟨δ, hδ, hbound⟩ := huc (ε / (2 * freeGreenBound Ω)) (by positivity)
  refine ⟨δ, hδ, fun t₁ ht => ?_⟩
  rw [dist_eq_norm, offdiagVecOfBcf_sub_eq]
  have hnorm_diff : ‖shiftBcf (u : ℝ →ᵇ LatticeL2) (t₁ - t₂) - (u : ℝ →ᵇ LatticeL2)‖ ≤
      ε / (2 * freeGreenBound Ω) := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro s
    have hdist : dist (s + (t₁ - t₂)) s < δ := by
      simpa [Real.dist_eq] using ht
    calc
      ‖(shiftBcf (u : ℝ →ᵇ LatticeL2) (t₁ - t₂) - (u : ℝ →ᵇ LatticeL2)) s‖ =
          dist ((u : ℝ →ᵇ LatticeL2) (s + (t₁ - t₂))) ((u : ℝ →ᵇ LatticeL2) s) := by
        change ‖(u : ℝ →ᵇ LatticeL2) (s + (t₁ - t₂)) - (u : ℝ →ᵇ LatticeL2) s‖ = _
        rw [← dist_eq_norm]
      _ ≤ ε / (2 * freeGreenBound Ω) := (hbound hdist).le
  calc
    ‖offdiagVecOfBcf hΩ (shiftBcf (u : ℝ →ᵇ LatticeL2) (t₁ - t₂) - (u : ℝ →ᵇ LatticeL2)) t₂‖
      ≤ freeGreenBound Ω *
          ‖shiftBcf (u : ℝ →ᵇ LatticeL2) (t₁ - t₂) - (u : ℝ →ᵇ LatticeL2)‖ :=
        norm_offdiagVecOfBcf_le hΩ _ t₂
    _ ≤ freeGreenBound Ω * (ε / (2 * freeGreenBound Ω)) :=
        mul_le_mul_of_nonneg_left hnorm_diff hfb.le
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- Raw site-wise values of `G_lat u`: `G_0 (u_0)` at site `0` and `(d^2/dt^2 + 1)^{-1} (u_n)`
at all sites `n ≠ 0`. -/
def rawLatGreen (Ω : ℝ)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (u : SymmetricHalfPeriodPath Ω) (t : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then (G_0 (u.site 0) : ℝ →ᵇ ℝ) t else freeSiteGreenFun Ω (u.site n : ℝ →ᵇ ℝ) t

lemma rawLatGreen_def (Ω : ℝ)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (u : SymmetricHalfPeriodPath Ω) (t : ℝ) (n : ℤ) :
    rawLatGreen Ω G_0 u t n =
      if n = 0 then (G_0 (u.site 0) : ℝ →ᵇ ℝ) t
      else freeSiteGreenFun Ω (u.site n : ℝ →ᵇ ℝ) t := by
  unfold rawLatGreen; rfl

private lemma rawLatGreen_finset_sq_sum_le {Ω C_0 : ℝ} (hΩ : 1 < Ω) (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (u : SymmetricHalfPeriodPath Ω) (t : ℝ) (S : Finset ℤ) :
    ∑ n ∈ S, (rawLatGreen Ω G_0 u t n) ^ 2 ≤
      (C_0 ^ 2 + (freeGreenBound Ω) ^ 2) * ‖u‖ ^ 2 := by
  have h0_bound : ((G_0 (u.site 0) : ℝ →ᵇ ℝ) t) ^ 2 ≤ C_0 ^ 2 * ‖u‖ ^ 2 := by
    have h1 : |(G_0 (u.site 0) : ℝ →ᵇ ℝ) t| ≤ ‖G_0 (u.site 0)‖ :=
      (G_0 (u.site 0)).abs_le_norm t
    have h2 : ‖G_0 (u.site 0)‖ ≤ C_0 * ‖u.site 0‖ := hG0_bound (u.site 0)
    have h3 : ‖u.site 0‖ ≤ ‖u‖ := u.norm_site_le 0
    have h4 : |(G_0 (u.site 0) : ℝ →ᵇ ℝ) t| ≤ C_0 * ‖u‖ := by
      nlinarith [norm_nonneg (u.site 0)]
    nlinarith [sq_abs ((G_0 (u.site 0) : ℝ →ᵇ ℝ) t), abs_nonneg ((G_0 (u.site 0) : ℝ →ᵇ ℝ) t)]
  have hsite_eq : ∀ n : ℤ, (u.site n : ℝ →ᵇ ℝ) = fun s => ((u : ℝ →ᵇ LatticeL2) s) n := fun n =>
    funext (u.site_apply n)
  by_cases h0 : (0 : ℤ) ∈ S
  · rw [← Finset.add_sum_erase S _ h0]
    have hrest : ∑ n ∈ S.erase 0, (rawLatGreen Ω G_0 u t n) ^ 2 =
        ∑ n ∈ S.erase 0, (freeSiteGreenFun Ω (fun s => ((u : ℝ →ᵇ LatticeL2) s) n) t) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [rawLatGreen, (Finset.mem_erase.mp hn).1, hsite_eq n]
    have h0eq : (rawLatGreen Ω G_0 u t 0) ^ 2 = ((G_0 (u.site 0) : ℝ →ᵇ ℝ) t) ^ 2 := by
      simp [rawLatGreen]
    rw [h0eq, hrest]
    have hoff : ∑ n ∈ S.erase 0,
        (freeSiteGreenFun Ω (fun s => ((u : ℝ →ᵇ LatticeL2) s) n) t) ^ 2 ≤
        (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 :=
      offdiag_finset_sq_sum_le_bcf hΩ (u : ℝ →ᵇ LatticeL2) t (S.erase 0)
    linarith
  · have hrest : ∑ n ∈ S, (rawLatGreen Ω G_0 u t n) ^ 2 =
        ∑ n ∈ S, (freeSiteGreenFun Ω (fun s => ((u : ℝ →ᵇ LatticeL2) s) n) t) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hne : n ≠ 0 := fun h => h0 (h ▸ hn)
      simp [rawLatGreen, hne, hsite_eq n]
    rw [hrest]
    have hoff : ∑ n ∈ S,
        (freeSiteGreenFun Ω (fun s => ((u : ℝ →ᵇ LatticeL2) s) n) t) ^ 2 ≤
        (freeGreenBound Ω) ^ 2 * ‖u‖ ^ 2 :=
      offdiag_finset_sq_sum_le_bcf hΩ (u : ℝ →ᵇ LatticeL2) t S
    nlinarith [sq_nonneg C_0, sq_nonneg ‖u‖]

/-- Full-lattice uncoupled linearized Green's operator `G_lat` on `SymmetricHalfPeriodPath Ω`,
acting by `G_0` at site `0` and `(d^2/dt^2 + 1)^{-1}` at all sites `n ≠ 0`. -/
def latGreen {Ω C_0 : ℝ} (hΩ : 1 < Ω) (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (u : SymmetricHalfPeriodPath Ω) : SymmetricHalfPeriodPath Ω :=
  let vec : ℝ → LatticeL2 := fun t =>
    lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) ((G_0 (u.site 0) : ℝ →ᵇ ℝ) t) +
      offdiagVecOfBcf hΩ (u : ℝ →ᵇ LatticeL2) t
  have hsite_eq : ∀ n : ℤ, (u.site n : ℝ →ᵇ ℝ) = fun s => ((u : ℝ →ᵇ LatticeL2) s) n := fun n =>
    funext (u.site_apply n)
  have hvec_apply : ∀ t : ℝ, ∀ n : ℤ, (vec t) n = rawLatGreen Ω G_0 u t n := by
    intro t n
    simp only [vec, lp.coeFn_add, Pi.add_apply, rawLatGreen]
    by_cases hn : n = 0
    · subst hn
      simp [offdiagVecOfBcf_apply]
    · simp [offdiagVecOfBcf_apply, hn, lp.single_apply, hsite_eq n]
  have hvec_norm : ∀ t : ℝ, ‖vec t‖ ≤ latGreenBound Ω C_0 * ‖u‖ := by
    intro t
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have htsum : ‖vec t‖ ^ 2 ≤ (latGreenBound Ω C_0 * ‖u‖) ^ 2 := by
      have h := lp.norm_rpow_eq_tsum hp2 (vec t)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
      rw [h]
      have hsum : Summable (fun n : ℤ => ((vec t) n) ^ 2) := by
        have hm := (lp.memℓp (vec t)).summable hp2
        simpa [Real.norm_eq_abs, sq_abs] using hm
      have hle := hsum.tsum_le_of_sum_le fun S => by
        simp_rw [hvec_apply t]
        exact rawLatGreen_finset_sq_sum_le hΩ hC0 G_0 hG0_bound u t S
      have hsq : (latGreenBound Ω C_0 * ‖u‖) ^ 2 =
          (C_0 ^ 2 + (freeGreenBound Ω) ^ 2) * ‖u‖ ^ 2 := by
        unfold latGreenBound
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hlb := latGreenBound_pos hΩ hC0
    have hrhs : 0 ≤ latGreenBound Ω C_0 * ‖u‖ := mul_nonneg hlb.le (norm_nonneg u)
    nlinarith [norm_nonneg (vec t), hrhs]
  have hvec_cont : Continuous vec := by
    have hc0 : Continuous (fun t : ℝ =>
        lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ)
          ((G_0 (u.site 0) : ℝ →ᵇ ℝ) t)) := by
      rw [Metric.continuous_iff]
      intro t₂ ε hε
      have hc := Metric.continuous_iff.mp (G_0 (u.site 0) : ℝ →ᵇ ℝ).continuous t₂ ε hε
      obtain ⟨δ, hδ, hb⟩ := hc
      refine ⟨δ, hδ, fun t₁ ht => ?_⟩
      rw [dist_eq_norm, norm_lpSingle_zero_sub]
      simpa [Real.dist_eq] using hb t₁ ht
    exact hc0.add (continuous_offdiagVecOfBcf hΩ u)
  ⟨{ toFun := vec
     continuous_toFun := hvec_cont
     map_bounded' := ⟨2 * (latGreenBound Ω C_0 * ‖u‖), fun t₁ t₂ => by
       calc
         dist (vec t₁) (vec t₂) ≤ ‖vec t₁‖ + ‖vec t₂‖ := dist_le_norm_add_norm _ _
         _ ≤ latGreenBound Ω C_0 * ‖u‖ + latGreenBound Ω C_0 * ‖u‖ :=
           add_le_add (hvec_norm t₁) (hvec_norm t₂)
         _ = 2 * (latGreenBound Ω C_0 * ‖u‖) := by ring⟩ },
   mem_symmetricHalfPeriodPathSubmodule.mpr
     ⟨fun t => by
        ext n
        simp only [BoundedContinuousFunction.coe_mk, hvec_apply, rawLatGreen]
        by_cases hn : n = 0
        · subst hn; simp [(G_0 (u.site 0)).even t]
        · simp [hn, freeSiteGreenFun_even (u.site n) t],
      fun t => by
        ext n
        simp only [BoundedContinuousFunction.coe_mk, lp.coeFn_neg, Pi.neg_apply,
          hvec_apply, rawLatGreen]
        by_cases hn : n = 0
        · subst hn; simp [(G_0 (u.site 0)).antiperiod t]
        · simp [hn, freeSiteGreenFun_antiperiod (u.site n) t]⟩⟩

lemma latGreen_apply {Ω C_0 : ℝ} (hΩ : 1 < Ω) (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (u : SymmetricHalfPeriodPath Ω) (t : ℝ) (n : ℤ) :
    ((latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2) t) n = rawLatGreen Ω G_0 u t n := by
  have hsite_eq : (u.site n : ℝ →ᵇ ℝ) = fun s => ((u : ℝ →ᵇ LatticeL2) s) n :=
    funext (u.site_apply n)
  simp only [latGreen, BoundedContinuousFunction.coe_mk, lp.coeFn_add, Pi.add_apply, rawLatGreen]
  by_cases hn : n = 0
  · subst hn; simp [offdiagVecOfBcf_apply]
  · simp [offdiagVecOfBcf_apply, hn, lp.single_apply, hsite_eq]

lemma norm_latGreen_le {Ω C_0 : ℝ} (hΩ : 1 < Ω) (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (u : SymmetricHalfPeriodPath Ω) :
    ‖latGreen hΩ hC0 G_0 hG0_bound u‖ ≤ latGreenBound Ω C_0 * ‖u‖ := by
  change ‖(latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2)‖ ≤ latGreenBound Ω C_0 * ‖u‖
  have hlb := latGreenBound_pos hΩ hC0
  have hrhs : 0 ≤ latGreenBound Ω C_0 * ‖u‖ := mul_nonneg hlb.le (norm_nonneg u)
  rw [BoundedContinuousFunction.norm_le hrhs]
  intro t
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have htsum : ‖(latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2) t‖ ^ 2 ≤
      (latGreenBound Ω C_0 * ‖u‖) ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp2 ((latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2) t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    rw [h]
    have hsum : Summable (fun n : ℤ =>
        (((latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2) t) n) ^ 2) := by
      have hm := (lp.memℓp ((latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2) t)).summable hp2
      simpa [Real.norm_eq_abs, sq_abs] using hm
    have hle := hsum.tsum_le_of_sum_le fun S => by
      simp_rw [latGreen_apply hΩ hC0 G_0 hG0_bound u t]
      exact rawLatGreen_finset_sq_sum_le hΩ hC0 G_0 hG0_bound u t S
    have hsq : (latGreenBound Ω C_0 * ‖u‖) ^ 2 =
        (C_0 ^ 2 + (freeGreenBound Ω) ^ 2) * ‖u‖ ^ 2 := by
      unfold latGreenBound
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [norm_nonneg ((latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2) t), hrhs]

lemma latGreen_sub {Ω C_0 : ℝ} (hΩ : 1 < Ω) (hC0 : 0 < C_0)
    (G_0 : SymmetricHalfPeriodScalar Ω →ₗ[ℝ] SymmetricHalfPeriodScalar Ω)
    (hG0_bound : ∀ f : SymmetricHalfPeriodScalar Ω, ‖G_0 f‖ ≤ C_0 * ‖f‖)
    (u v : SymmetricHalfPeriodPath Ω) :
    latGreen hΩ hC0 G_0 hG0_bound u - latGreen hΩ hC0 G_0 hG0_bound v =
      latGreen hΩ hC0 G_0 hG0_bound (u - v) := by
  ext t n
  change ((latGreen hΩ hC0 G_0 hG0_bound u : ℝ →ᵇ LatticeL2) t) n -
      ((latGreen hΩ hC0 G_0 hG0_bound v : ℝ →ᵇ LatticeL2) t) n =
    ((latGreen hΩ hC0 G_0 hG0_bound (u - v) : ℝ →ᵇ LatticeL2) t) n
  rw [latGreen_apply, latGreen_apply, latGreen_apply]
  simp only [rawLatGreen]
  by_cases hn : n = 0
  · subst hn
    have hsite : (u - v).site 0 = u.site 0 - v.site 0 := by
      ext s
      simp only [SymmetricHalfPeriodPath.site_apply, Submodule.coe_sub,
        FunLike.coe_sub, Pi.sub_apply, lp.coeFn_sub]
    simp [hsite, map_sub]
  · simp only [hn, ↓reduceIte]
    rw [freeSiteGreenFun_def, freeSiteGreenFun_def, freeSiteGreenFun_def]
    have h1 : Continuous (fun s => Real.sin (s - t - Real.pi / (2 * Ω)) *
        (u.site n : ℝ →ᵇ ℝ) s) := by fun_prop
    have h2 : Continuous (fun s => Real.sin (s - t - Real.pi / (2 * Ω)) *
        (v.site n : ℝ →ᵇ ℝ) s) := by fun_prop
    rw [← mul_sub, ← intervalIntegral.integral_sub
      (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [SymmetricHalfPeriodPath.site_apply]
    have hsub : (((u - v : SymmetricHalfPeriodPath Ω) : ℝ →ᵇ LatticeL2) s) n =
        ((u : ℝ →ᵇ LatticeL2) s) n - ((v : ℝ →ᵇ LatticeL2) s) n := rfl
    rw [hsub]
    ring

/-! ### 2. Single-Site Anti-Integrable Breather Seed -/

/-- Anti-integrable single-site breather seed `(u_0)_n(t) = x_0(t) δ_{n, 0}`. -/
def seedPath (Ω : ℝ) (x_0 : ℝ → ℝ)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t) :
    SymmetricHalfPeriodPath Ω :=
  ⟨{ toFun := fun t => lp.single (E := fun _ : ℤ => ℝ) (2 : ℝ≥0∞) (0 : ℤ) (x_0 t)
     continuous_toFun := by
       rw [Metric.continuous_iff]
       intro t₂ ε hε
       obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp hx0_cont t₂ ε hε
       refine ⟨δ, hδ, fun t₁ ht => ?_⟩
       rw [dist_eq_norm, norm_lpSingle_zero_sub]
       simpa [Real.dist_eq] using hb t₁ ht
     map_bounded' := by
       obtain ⟨C, hC⟩ := hx0_bnd
       refine ⟨C, fun t₁ t₂ => ?_⟩
       rw [dist_eq_norm, norm_lpSingle_zero_sub]
       simpa [Real.dist_eq] using hC t₁ t₂ },
   mem_symmetricHalfPeriodPathSubmodule.mpr
     ⟨fun t => by simp [hx0_even t],
      fun t => by simp [hx0_anti t, lp.single_neg]⟩⟩

@[simp]
lemma seedPath_apply (Ω : ℝ) (x_0 : ℝ → ℝ)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t) (t : ℝ) (n : ℤ) :
    ((seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti : ℝ →ᵇ LatticeL2) t) n =
      if n = 0 then x_0 t else 0 := by
  simp only [seedPath, BoundedContinuousFunction.coe_mk]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn, lp.single_apply]

lemma norm_seedPath_pos (Ω : ℝ) (x_0 : ℝ → ℝ)
    (hx0_cont : Continuous x_0) (hx0_bnd : ∃ C, ∀ t₁ t₂, dist (x_0 t₁) (x_0 t₂) ≤ C)
    (hx0_even : ∀ t : ℝ, x_0 (-t) = x_0 t)
    (hx0_anti : ∀ t : ℝ, x_0 (t + Real.pi / Ω) = -x_0 t)
    (hx0_ne : ∃ t : ℝ, x_0 t ≠ 0) :
    0 < ‖seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti‖ := by
  obtain ⟨t₀, ht₀⟩ := hx0_ne
  let u₀ := seedPath Ω x_0 hx0_cont hx0_bnd hx0_even hx0_anti
  have h1 : 0 < |x_0 t₀| := abs_pos.mpr ht₀
  have h2 : |x_0 t₀| ≤ ‖(u₀ : ℝ →ᵇ LatticeL2) t₀‖ := by
    have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ((u₀ : ℝ →ᵇ LatticeL2) t₀) 0
    simpa [u₀, Real.norm_eq_abs] using h
  have h3 : ‖(u₀ : ℝ →ᵇ LatticeL2) t₀‖ ≤ ‖u₀‖ :=
    (u₀ : ℝ →ᵇ LatticeL2).norm_coe_le_norm t₀
  linarith

end

end

end Papers.arxiv_2011_09738
