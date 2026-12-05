module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_13105.HarmonicTimeError

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Overall Space-Time Complexity Bounds for the Effective-Mass Schrödinger Equation

Formalization of  (Section 6.2) of Dong An, Di Fang, and Lin Lin,
*Time-dependent unbounded Hamiltonian simulation with vector norm scaling* (`arXiv:2012.13105v1`),
combining spatial finite-difference discretization with
operator-norm and vector-norm Trotter bounds, together with
intended-domain non-vacuity witnesses.

## Main declarations

- **Effective-mass time-discretization error bounds**:
  `harmonic_time_error_effMass`.
- **Overall space-time complexity bounds**: `main_harmonic`,
  `main_harmonic_effMass`.
- **Intended-domain non-vacuity witnesses**: `exists_nondegenerate_effMass_pde_solution`,
  `exists_noncommuting_fd_commutatorBound`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 6.2:
  - Effective-mass time-error specialization (,
    `main.tex:1013-1038`): `harmonic_time_error_effMass`.
  - Spatial grid scaling (, `main.tex:1009-1011`) and total Trotter-step
    complexity bounds (, `main.tex:1136-1160`): `main_harmonic`,
    `main_harmonic_effMass`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Overall Space-Time Complexity Bounds -/

section MainHarmonicTheorem

private lemma nat_ceil_bounds {c X : ℝ} (hc : 1 ≤ c) (hX : 1 ≤ X) :
    0 < ⌈c * X⌉₊ ∧ c * X ≤ (⌈c * X⌉₊ : ℝ) ∧ (⌈c * X⌉₊ : ℝ) ≤ (c + 1) * X := by
  have h1 : 1 ≤ c * X := by nlinarith
  have hpos : 0 < ⌈c * X⌉₊ := Nat.ceil_pos.mpr (zero_lt_one.trans_le h1)
  have hle : c * X ≤ (⌈c * X⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : (⌈c * X⌉₊ : ℝ) < c * X + 1 := Nat.ceil_lt_add_one (zero_le_one.trans h1)
  exact ⟨hpos, hle, by linarith⟩

private lemma rpow_half_eq_sqrt {x : ℝ} : x ^ (1 / 2 : ℝ) = Real.sqrt x :=
  (Real.sqrt_eq_rpow x).symm

private lemma rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
    rpow_half_eq_sqrt]

private lemma rpow_five_halves {x : ℝ} (hx : 0 < x) : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_two,
    rpow_half_eq_sqrt]

/-- **Overall space-time complexity bounds (, `main.tex:1136-1160`)**:
for globally bounded `C²` controls `f₁, f₂` and 1-periodic `C⁴` potential `V`, there exists a
constant `C > 0` independent of `T, φ, ε, n, L` such that for any horizon `T > 0` and any
non-degenerate 1-periodic `C⁴` solution `φ` (`S₄ > 0`, `S₀ > 0`), for all sufficiently small
`ε ∈ (0, ε₀]` there exist a spatial grid size `n ≥ 1` and Trotter step counts
`L_ope_s1, L_ope_g1, L_vec_s1, L_vec_g1, L_ope_2, L_vec_2 ≥ 1` achieving spatial error `≤ ε / 2`,
operator-norm temporal error `≤ ε / 2` (for the four `ope` bounds), total space-plus-time
rescaled-2-norm error `≤ ε` (for the four `vec` bounds), and matching all eight printed complexity
scalings of  (plus ). -/
theorem main_harmonic {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₀ : ∀ t, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hf₂'' : ∀ t, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂)
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hV : ContDiff ℝ 4 V) :
    ∃ C > 0,
      ∀ {T : ℝ}, 0 < T → ∀ {φ : ℝ → ℝ → ℂ},
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1) →
        ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
          (Set.Icc 0 T ×ˢ Set.Icc 0 1) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun τ ↦ φ τ x)
            (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
              (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t) →
        let S₄ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
          (Set.Icc 0 T ×ˢ Set.Icc 0 1))
        let S₂ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
          (Set.Icc 0 T ×ˢ Set.Icc 0 1))
        let S₀ := sSup ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1)
        0 < S₄ → 0 < S₀ →
        ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
          ∃ (n : ℕ) (_ : NeZero n)
            (L_ope_s1 L_ope_g1 L_vec_s1 L_vec_g1 L_ope_2 L_vec_2 : ℕ),
            0 < L_ope_s1 ∧ 0 < L_ope_g1 ∧ 0 < L_vec_s1 ∧ 0 < L_vec_g1 ∧
            0 < L_ope_2 ∧ 0 < L_vec_2 ∧
            let H₁ := fdLaplacianOp n
            let H₂ := fdPotentialOp V n
            let ψ₀ := sampleGrid n (φ 0)
            let ψT := exactPropagator f₁ f₂ H₁ H₂ T 0 ψ₀
            (n : ℝ) ≤ C * Real.sqrt (T * S₄ / ε) ∧
            rescaledNorm (sampleGrid n (φ T) - ψT) ≤ ε / 2 ∧
            ‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L_ope_s1 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            (L_ope_s1 : ℝ) ≤ C * (T ^ 3 / ε ^ 2 * S₄) ∧
            ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L_ope_g1 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            (L_ope_g1 : ℝ) ≤ C * (T ^ (5 / 2 : ℝ) / ε ^ (3 / 2 : ℝ) * S₄ ^ (1 / 2 : ℝ)) ∧
            ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L_ope_2 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L_ope_2 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            (L_ope_2 : ℝ) ≤ C * (T ^ 2 / ε * S₄ ^ (1 / 2 : ℝ)) ∧
            rescaledNorm (discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L_vec_s1 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            (L_vec_s1 : ℝ) ≤ C * (T ^ 2 / ε * ((T + 1) * S₄ + S₂ + S₀)) ∧
            rescaledNorm (discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L_vec_g1 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            (L_vec_g1 : ℝ) ≤ C * (T ^ 2 / ε *
              (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀ + S₀)) ∧
            rescaledNorm (discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L_vec_2 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            rescaledNorm (discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L_vec_2 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            (L_vec_2 : ℝ) ≤ C * (T ^ (3 / 2 : ℝ) / ε ^ (1 / 2 : ℝ) *
              ((T + 1) * S₄ + S₂ + S₀) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Ct, hCt_pos, h₀, hh₀_pos, htime⟩ :=
    harmonic_time_error hf₁ hf₂ hM₀ hM₁ hM₂ hf₀ hf₁' hf₂'' hper hV
  let cn : ℝ := Real.sqrt (2 * M₀ / 3) + 1
  have hcn1 : 1 ≤ cn := by dsimp [cn]; linarith [Real.sqrt_nonneg (2 * M₀ / 3)]
  let Kn : ℝ := cn + 1
  have hKn_pos : 0 < Kn := by dsimp [Kn]; linarith
  let c_os1 : ℝ := max 1 (2 * Ct * Kn ^ 2)
  let c_og1 : ℝ := max 1 (2 * Ct * Kn)
  let c_o2 : ℝ := max 1 (Real.sqrt (2 * Ct) * Kn)
  let c_vs1 : ℝ := max 1 (2 * Ct)
  let c_vg1 : ℝ := max 1 (2 * Ct)
  let c_v2 : ℝ := max 1 (Real.sqrt (2 * Ct))
  let C : ℝ := max Kn (max (c_os1 + 1) (max (c_og1 + 1) (max (c_o2 + 1)
    (max (c_vs1 + 1) (max (c_vg1 + 1) (c_v2 + 1))))))
  have hC_pos : 0 < C := lt_of_lt_of_le hKn_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun {T} hT {φ} hφ hφ4 hPDE ↦ ?_⟩
  intro S₄ S₂ S₀ hS₄ hS₀
  have hS₂_nn : 0 ≤ S₂ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  set Bv : ℝ := (T + 1) * S₄ + S₂ + S₀
  set Bg1 : ℝ := Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀ + S₀
  have hBv_pos : 0 < Bv := by positivity
  have hBg1_pos : 0 < Bg1 := by positivity
  set R : ℝ := max 1 (T / h₀)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_step : T / h₀ ≤ R := le_max_right _ _
  let ε₀ : ℝ := min (min (T * S₄) (Real.sqrt (T ^ 3 * S₄ / R)))
    (min (min ((T ^ (5 / 2 : ℝ) * Real.sqrt S₄ / R) ^ ((2 : ℝ) / 3))
        (T ^ 2 * Real.sqrt S₄ / R))
      (min (min (T ^ 2 * Bv / R) (T ^ 2 * Bg1 / R)) (T ^ 3 * Bv / R ^ 2)))
  have hε₀_pos : 0 < ε₀ := by
    have h1 : 0 < T * S₄ := by positivity
    have h2 : 0 < Real.sqrt (T ^ 3 * S₄ / R) := Real.sqrt_pos.mpr (by positivity)
    have h3 : 0 < (T ^ (5 / 2 : ℝ) * Real.sqrt S₄ / R) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by positivity) _
    have h4 : 0 < T ^ 2 * Real.sqrt S₄ / R := by positivity
    have h5 : 0 < T ^ 2 * Bv / R := by positivity
    have h6 : 0 < T ^ 2 * Bg1 / R := by positivity
    have h7 : 0 < T ^ 3 * Bv / R ^ 2 := by positivity
    exact lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) (lt_min (lt_min h5 h6) h7))
  refine ⟨ε₀, hε₀_pos, fun {ε} hε hε_le ↦ ?_⟩
  have hε1 : ε ≤ T * S₄ :=
    hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ Real.sqrt (T ^ 3 * S₄ / R) :=
    hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ (T ^ (5 / 2 : ℝ) * Real.sqrt S₄ / R) ^ ((2 : ℝ) / 3) :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε4 : ε ≤ T ^ 2 * Real.sqrt S₄ / R :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε5 : ε ≤ T ^ 2 * Bv / R :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _))))
  have hε6 : ε ≤ T ^ 2 * Bg1 / R :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _))))
  have hε7 : ε ≤ T ^ 3 * Bv / R ^ 2 :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set Xn : ℝ := Real.sqrt (T * S₄ / ε)
  set X_os1 : ℝ := T ^ 3 / ε ^ 2 * S₄
  set X_og1 : ℝ := T ^ (5 / 2 : ℝ) / ε ^ (3 / 2 : ℝ) * S₄ ^ (1 / 2 : ℝ)
  set X_o2 : ℝ := T ^ 2 / ε * S₄ ^ (1 / 2 : ℝ)
  set X_vs1 : ℝ := T ^ 2 / ε * Bv
  set X_vg1 : ℝ := T ^ 2 / ε * Bg1
  set X_v2 : ℝ := T ^ (3 / 2 : ℝ) / ε ^ (1 / 2 : ℝ) * Bv ^ (1 / 2 : ℝ)
  have hXn1 : 1 ≤ Xn := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hε).mpr hε1)
  have hXos1_R : R ≤ X_os1 := by
    have hsq : ε ^ 2 ≤ T ^ 3 * S₄ / R := by
      have := pow_le_pow_left₀ hε.le hε2 2
      rwa [Real.sq_sqrt (by positivity)] at this
    dsimp [X_os1]
    rw [le_div_iff₀ hR_pos] at hsq
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hXog1_R : R ≤ X_og1 := by
    have hpow := Real.rpow_le_rpow hε.le hε3 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one, le_div_iff₀ hR_pos] at hpow
    dsimp [X_og1]; rw [rpow_half_eq_sqrt, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hXo2_R : R ≤ X_o2 := by
    dsimp [X_o2]; rw [rpow_half_eq_sqrt, div_mul_eq_mul_div, le_div_iff₀ hε]
    rw [le_div_iff₀ hR_pos] at hε4; linarith
  have hXvs1_R : R ≤ X_vs1 := by
    dsimp [X_vs1]; rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    rw [le_div_iff₀ hR_pos] at hε5; linarith
  have hXvg1_R : R ≤ X_vg1 := by
    dsimp [X_vg1]; rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    rw [le_div_iff₀ hR_pos] at hε6; linarith
  have hXv2_R : R ≤ X_v2 := by
    have hsq : R ^ 2 ≤ T ^ 3 * Bv / ε := by
      rw [le_div_iff₀ (by positivity)] at hε7
      rw [le_div_iff₀ hε]; linarith
    have hXeq : X_v2 = Real.sqrt (T ^ 3 * Bv / ε) := by
      dsimp [X_v2]
      rw [rpow_three_halves hT, rpow_half_eq_sqrt, rpow_half_eq_sqrt]
      rw [show T ^ 3 * Bv / ε = T ^ 2 * (T * Bv / ε) by ring, Real.sqrt_mul (sq_nonneg T),
        Real.sqrt_sq hT.le, Real.sqrt_div (by positivity), Real.sqrt_mul hT.le]
      ring
    rw [hXeq, ← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_le_sqrt hsq
  let n : ℕ := ⌈cn * Xn⌉₊
  obtain ⟨hn_pos, hn_ge, hn_le⟩ := nat_ceil_bounds hcn1 hXn1
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hc_os1 : 1 ≤ c_os1 := le_max_left _ _
  have hc_og1 : 1 ≤ c_og1 := le_max_left _ _
  have hc_o2 : 1 ≤ c_o2 := le_max_left _ _
  have hc_vs1 : 1 ≤ c_vs1 := le_max_left _ _
  have hc_vg1 : 1 ≤ c_vg1 := le_max_left _ _
  have hc_v2 : 1 ≤ c_v2 := le_max_left _ _
  let L_os1 : ℕ := ⌈c_os1 * X_os1⌉₊
  let L_og1 : ℕ := ⌈c_og1 * X_og1⌉₊
  let L_o2 : ℕ := ⌈c_o2 * X_o2⌉₊
  let L_vs1 : ℕ := ⌈c_vs1 * X_vs1⌉₊
  let L_vg1 : ℕ := ⌈c_vg1 * X_vg1⌉₊
  let L_v2 : ℕ := ⌈c_v2 * X_v2⌉₊
  obtain ⟨hLos1_pos, hLos1_ge, hLos1_le⟩ := nat_ceil_bounds hc_os1 (hR1.trans hXos1_R)
  obtain ⟨hLog1_pos, hLog1_ge, hLog1_le⟩ := nat_ceil_bounds hc_og1 (hR1.trans hXog1_R)
  obtain ⟨hLo2_pos, hLo2_ge, hLo2_le⟩ := nat_ceil_bounds hc_o2 (hR1.trans hXo2_R)
  obtain ⟨hLvs1_pos, hLvs1_ge, hLvs1_le⟩ := nat_ceil_bounds hc_vs1 (hR1.trans hXvs1_R)
  obtain ⟨hLvg1_pos, hLvg1_ge, hLvg1_le⟩ := nat_ceil_bounds hc_vg1 (hR1.trans hXvg1_R)
  obtain ⟨hLv2_pos, hLv2_ge, hLv2_le⟩ := nat_ceil_bounds hc_v2 (hR1.trans hXv2_R)
  have hstep_of_ge : ∀ {L : ℕ} {c X : ℝ}, 1 ≤ c → R ≤ X → c * X ≤ (L : ℝ) →
      T / (L : ℝ) ≤ h₀ := fun {L c X} hc hXR hLge ↦ by
    have hRL : R ≤ (L : ℝ) := hXR.trans (le_trans (le_mul_of_one_le_left (hR_pos.le.trans hXR) hc)
      hLge)
    have hLpos : (0 : ℝ) < (L : ℝ) := hR_pos.trans_le hRL
    rw [div_le_iff₀ hLpos]
    have := (div_le_iff₀ hh₀_pos).mp (hR_step.trans hRL)
    linarith
  have hsp : rescaledNorm (sampleGrid n (φ T) -
      exactPropagator f₁ f₂ (fdLaplacianOp n) (fdPotentialOp V n) T 0 (sampleGrid n (φ 0))) ≤
      ε / 2 := by
    have hraw := harmonic_space_error hT.le n hf₁.continuous.continuousOn
      hf₂.continuous.continuousOn V hφ hφ4 hPDE ⟨hT.le, le_rfl⟩
    have hf1_sup : supNormIcc f₁ T ≤ M₀ := supNormIcc_le_of_forall hM₀ fun t _ ↦ by
      linarith [hf₀ t, abs_nonneg (f₂ t)]
    have hn_sq : 2 * M₀ * T * S₄ / (3 * ε) ≤ (n : ℝ) ^ 2 := by
      have h1 : Real.sqrt (2 * M₀ / 3) * Xn ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_right (by dsimp [cn]; linarith) (by positivity)).trans hn_ge
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
      linarith [show (2 * M₀ / 3) * (T * S₄ / ε) = 2 * M₀ * T * S₄ / (3 * ε) by ring]
    refine hraw.trans ?_
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    calc (T / (3 * (n : ℝ) ^ 2)) * supNormIcc f₁ T * S₄
        ≤ (T / (3 * (n : ℝ) ^ 2)) * M₀ * S₄ := by gcongr
      _ = M₀ * T * S₄ / (3 * (n : ℝ) ^ 2) := by ring
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          have := (div_le_iff₀ (by positivity : 0 < 3 * ε)).mp hn_sq
          linarith
  have hnsq_le : (n : ℝ) ^ 2 ≤ Kn ^ 2 * (T * S₄ / ε) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have htri_total : ∀ {L : ℕ} {stepOp : ℝ → ℝ → EuclideanSpace ℂ (ZMod n) →L[ℂ]
      EuclideanSpace ℂ (ZMod n)},
      rescaledNorm (discretePropagator stepOp L T (sampleGrid n (φ 0)) -
        exactPropagator f₁ f₂ (fdLaplacianOp n) (fdPotentialOp V n) T 0 (sampleGrid n (φ 0))) ≤
        ε / 2 →
      rescaledNorm (discretePropagator stepOp L T (sampleGrid n (φ 0)) -
        sampleGrid n (φ T)) ≤ ε := fun {L stepOp} ht ↦ by
    set ψT := exactPropagator f₁ f₂ (fdLaplacianOp n) (fdPotentialOp V n) T 0 (sampleGrid n (φ 0))
    have hsplit : discretePropagator stepOp L T (sampleGrid n (φ 0)) - sampleGrid n (φ T) =
        (discretePropagator stepOp L T (sampleGrid n (φ 0)) - ψT) +
        -(sampleGrid n (φ T) - ψT) := by abel
    have hneg : rescaledNorm (-(sampleGrid n (φ T) - ψT)) =
        rescaledNorm (sampleGrid n (φ T) - ψT) := by
      rw [rescaledNorm_apply, rescaledNorm_apply, norm_neg]
    rw [hsplit]
    linarith [rescaledNorm_add_le (discretePropagator stepOp L T (sampleGrid n (φ 0)) - ψT)
      (-(sampleGrid n (φ T) - ψT))]
  have ht_os1 := (htime hT.le n hLos1_pos
    (hstep_of_ge (le_max_left _ _) hXos1_R hLos1_ge)).1.1
  have ht_og1 := (htime hT.le n hLog1_pos
    (hstep_of_ge (le_max_left _ _) hXog1_R hLog1_ge)).1.2.1
  have ht_o2 := (htime hT.le n hLo2_pos
    (hstep_of_ge (le_max_left _ _) hXo2_R hLo2_ge)).1.2.2
  have ht_vs1 := ((htime hT.le n hLvs1_pos
    (hstep_of_ge (le_max_left _ _) hXvs1_R hLvs1_ge)).2 hφ hφ4 hPDE).1
  have ht_vg1 := ((htime hT.le n hLvg1_pos
    (hstep_of_ge (le_max_left _ _) hXvg1_R hLvg1_ge)).2 hφ hφ4 hPDE).2.1
  have ht_v2 := ((htime hT.le n hLv2_pos
    (hstep_of_ge (le_max_left _ _) hXv2_R hLv2_ge)).2 hφ hφ4 hPDE).2.2
  have he_os1 : Ct * ((n : ℝ) ^ 2 * T ^ 2 / (L_os1 : ℝ)) ≤ ε / 2 := by
    have hL : 2 * Ct * Kn ^ 2 * X_os1 ≤ (L_os1 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hLos1_ge
    have hLpos : (0 : ℝ) < (L_os1 : ℝ) := Nat.cast_pos.mpr hLos1_pos
    calc Ct * ((n : ℝ) ^ 2 * T ^ 2 / (L_os1 : ℝ))
        ≤ Ct * (Kn ^ 2 * (T * S₄ / ε) * T ^ 2 / (L_os1 : ℝ)) := by gcongr
      _ = (Ct * Kn ^ 2 * (T ^ 3 * S₄ / ε)) / (L_os1 : ℝ) := by ring
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ hLpos zero_lt_two]
          have hmul : 2 * Ct * Kn ^ 2 * (T ^ 3 * S₄ / ε) =
              ε * (2 * Ct * Kn ^ 2 * X_os1) := by dsimp [X_os1]; field_simp [hε.ne']
          linarith [mul_le_mul_of_nonneg_left hL hε.le]
  have he_og1 : Ct * ((n : ℝ) * T ^ 2 / (L_og1 : ℝ)) ≤ ε / 2 := by
    have hL : 2 * Ct * Kn * X_og1 ≤ (L_og1 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hLog1_ge
    have hLpos : (0 : ℝ) < (L_og1 : ℝ) := Nat.cast_pos.mpr hLog1_pos
    calc Ct * ((n : ℝ) * T ^ 2 / (L_og1 : ℝ))
        ≤ Ct * ((Kn * Xn) * T ^ 2 / (L_og1 : ℝ)) := by gcongr
      _ = (Ct * Kn * (Xn * T ^ 2)) / (L_og1 : ℝ) := by ring
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ hLpos zero_lt_two]
          have hmul : 2 * Ct * Kn * (Xn * T ^ 2) = ε * (2 * Ct * Kn * X_og1) := by
            dsimp [Xn, X_og1]
            rw [rpow_five_halves hT, rpow_three_halves hε, rpow_half_eq_sqrt,
              Real.sqrt_div (by positivity), Real.sqrt_mul hT.le]
            have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
            field_simp [hε.ne', hsq]
          linarith [mul_le_mul_of_nonneg_left hL hε.le]
  have he_o2 : Ct * ((n : ℝ) ^ 2 * T ^ 3 / (L_o2 : ℝ) ^ 2) ≤ ε / 2 := by
    have hL : Real.sqrt (2 * Ct) * Kn * X_o2 ≤ (L_o2 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hLo2_ge
    have hLsq : 2 * Ct * Kn ^ 2 * (T ^ 4 * S₄ / ε ^ 2) ≤ (L_o2 : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hL 2
      have hXsq : X_o2 ^ 2 = T ^ 4 * S₄ / ε ^ 2 := by
        dsimp [X_o2]; rw [rpow_half_eq_sqrt, mul_pow, div_pow, Real.sq_sqrt hS₄.le]; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hXsq] at hsq
      exact hsq
    have hLpos : (0 : ℝ) < (L_o2 : ℝ) := Nat.cast_pos.mpr hLo2_pos
    calc Ct * ((n : ℝ) ^ 2 * T ^ 3 / (L_o2 : ℝ) ^ 2)
        ≤ Ct * (Kn ^ 2 * (T * S₄ / ε) * T ^ 3 / (L_o2 : ℝ) ^ 2) := by gcongr
      _ = (Ct * Kn ^ 2 * (T ^ 4 * S₄ / ε)) / (L_o2 : ℝ) ^ 2 := by ring
      _ ≤ ε / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          have hmul : 2 * Ct * Kn ^ 2 * (T ^ 4 * S₄ / ε) =
              ε * (2 * Ct * Kn ^ 2 * (T ^ 4 * S₄ / ε ^ 2)) := by field_simp [hε.ne']
          linarith [mul_le_mul_of_nonneg_left hLsq hε.le]
  have he_vs1 : Ct * (T ^ 2 / (L_vs1 : ℝ)) * Bv ≤ ε / 2 := by
    have hL : 2 * Ct * X_vs1 ≤ (L_vs1 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hLvs1_ge
    have hLpos : (0 : ℝ) < (L_vs1 : ℝ) := Nat.cast_pos.mpr hLvs1_pos
    rw [show Ct * (T ^ 2 / (L_vs1 : ℝ)) * Bv = (Ct * T ^ 2 * Bv) / (L_vs1 : ℝ) by ring,
      div_le_div_iff₀ hLpos zero_lt_two]
    have hmul : 2 * Ct * T ^ 2 * Bv = ε * (2 * Ct * X_vs1) := by
      dsimp [X_vs1]; field_simp [hε.ne']
    linarith [mul_le_mul_of_nonneg_left hL hε.le]
  have he_vg1 : Ct * (T ^ 2 / (L_vg1 : ℝ)) * Bg1 ≤ ε / 2 := by
    have hL : 2 * Ct * X_vg1 ≤ (L_vg1 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hLvg1_ge
    have hLpos : (0 : ℝ) < (L_vg1 : ℝ) := Nat.cast_pos.mpr hLvg1_pos
    rw [show Ct * (T ^ 2 / (L_vg1 : ℝ)) * Bg1 = (Ct * T ^ 2 * Bg1) / (L_vg1 : ℝ) by ring,
      div_le_div_iff₀ hLpos zero_lt_two]
    have hmul : 2 * Ct * T ^ 2 * Bg1 = ε * (2 * Ct * X_vg1) := by
      dsimp [X_vg1]; field_simp [hε.ne']
    linarith [mul_le_mul_of_nonneg_left hL hε.le]
  have he_v2 : Ct * (T ^ 3 / (L_v2 : ℝ) ^ 2) * Bv ≤ ε / 2 := by
    have hL : Real.sqrt (2 * Ct) * X_v2 ≤ (L_v2 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hLv2_ge
    have hLsq : 2 * Ct * (T ^ 3 * Bv / ε) ≤ (L_v2 : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hL 2
      have hXsq : X_v2 ^ 2 = T ^ 3 * Bv / ε := by
        dsimp [X_v2]
        rw [rpow_three_halves hT, rpow_half_eq_sqrt, rpow_half_eq_sqrt,
          mul_pow, div_pow, mul_pow, Real.sq_sqrt hT.le, Real.sq_sqrt hε.le,
          Real.sq_sqrt hBv_pos.le]
        ring
      rw [mul_pow, Real.sq_sqrt (by positivity), hXsq] at hsq
      exact hsq
    have hLpos : (0 : ℝ) < (L_v2 : ℝ) := Nat.cast_pos.mpr hLv2_pos
    rw [show Ct * (T ^ 3 / (L_v2 : ℝ) ^ 2) * Bv = (Ct * T ^ 3 * Bv) / (L_v2 : ℝ) ^ 2 by ring,
      div_le_div_iff₀ (by positivity) zero_lt_two]
    have hmul : 2 * Ct * T ^ 3 * Bv = ε * (2 * Ct * (T ^ 3 * Bv / ε)) := by field_simp [hε.ne']
    linarith [mul_le_mul_of_nonneg_left hLsq hε.le]
  refine ⟨n, inferInstance, L_os1, L_og1, L_vs1, L_vg1, L_o2, L_v2,
    hLos1_pos, hLog1_pos, hLvs1_pos, hLvg1_pos, hLo2_pos, hLv2_pos,
    hn_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hsp,
    ht_os1.trans he_os1,
    hLos1_le.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)),
    ht_og1.trans he_og1,
    hLog1_le.trans (mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity)),
    ht_o2.1.trans he_o2,
    ht_o2.2.trans he_o2,
    hLo2_le.trans (mul_le_mul_of_nonneg_right
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)) (by positivity)),
    htri_total (ht_vs1.trans he_vs1),
    hLvs1_le.trans (mul_le_mul_of_nonneg_right
      (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)) (by positivity)),
    htri_total (ht_vg1.trans he_vg1),
    hLvg1_le.trans (mul_le_mul_of_nonneg_right
      ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity)),
    htri_total (ht_v2.1.trans he_v2),
    htri_total (ht_v2.2.trans he_v2),
    hLv2_le.trans (mul_le_mul_of_nonneg_right
      ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity))⟩

/-- **Time-discretization error bounds for the effective-mass Schrödinger Hamiltonian
( under the standing assumptions of `main.tex:902-907`)**. -/
theorem harmonic_time_error_effMass {M_eff ω V : ℝ → ℝ} {m₀ : ℝ}
    (hm₀ : 0 < m₀) (hM_low : ∀ t, m₀ ≤ M_eff t)
    (hM_cd : ContDiff ℝ 2 M_eff) (hω_cd : ContDiff ℝ 2 ω)
    {BM₀ BM₁ BM₂ Bω₀ Bω₁ Bω₂ : ℝ}
    (hM₀ : ∀ t, |M_eff t| ≤ BM₀) (hM₁ : ∀ t, |deriv M_eff t| ≤ BM₁)
    (hM₂ : ∀ t, |iteratedDeriv 2 M_eff t| ≤ BM₂)
    (hω₀ : ∀ t, |ω t| ≤ Bω₀) (hω₁ : ∀ t, |deriv ω t| ≤ Bω₁)
    (hω₂ : ∀ t, |iteratedDeriv 2 ω t| ≤ Bω₂)
    (hper : Function.Periodic V 1) (hV : ContDiff ℝ 4 V) :
    let f₁ := effMassControl₁ M_eff
    let f₂ := effMassControl₂ M_eff ω
    ∃ C > 0, ∃ h₀ > 0,
      ∀ {T : ℝ}, 0 ≤ T → ∀ (n : ℕ) [NeZero n], ∀ {L : ℕ}, 0 < L → T / (L : ℝ) ≤ h₀ →
        let H₁ := fdLaplacianOp n
        let H₂ := fdPotentialOp V n
        (‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) ^ 2 * T ^ 2 / (L : ℝ)) ∧
          ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) * T ^ 2 / (L : ℝ)) ∧
          ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) ∧
          ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2)) ∧
        (∀ {φ : ℝ → ℝ → ℂ},
          (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1) →
          ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
            (Set.Icc 0 T ×ˢ Set.Icc 0 1) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
            HasDerivAt (fun τ ↦ φ τ x)
              (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
                (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t) →
          let ψ₀ := sampleGrid n (φ 0)
          let ψT := exactPropagator f₁ f₂ H₁ H₂ T 0 ψ₀
          let S₄ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1))
          let S₂ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1))
          let S₀ := sSup ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1)
          rescaledNorm (discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 2 / (L : ℝ)) * ((T + 1) * S₄ + S₂ + S₀) ∧
          rescaledNorm (discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 2 / (L : ℝ)) *
              (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀ + S₀) ∧
          rescaledNorm (discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 3 / (L : ℝ) ^ 2) * ((T + 1) * S₄ + S₂ + S₀) ∧
          rescaledNorm (discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 3 / (L : ℝ) ^ 2) * ((T + 1) * S₄ + S₂ + S₀)) := by
  obtain ⟨hf₁, hf₂, M₀, M₁, M₂, hM₀_nn, hM₁_nn, hM₂_nn, hb₀, hb₁, hb₂⟩ :=
    effMassControls_contDiff_two_and_bounded hm₀ hM_low hM_cd hω_cd hM₀ hM₁ hM₂ hω₀ hω₁ hω₂
  exact harmonic_time_error hf₁ hf₂ hM₀_nn hM₁_nn hM₂_nn hb₀ hb₁ hb₂ hper hV

/-- **Overall space-time complexity bounds for the effective-mass Schrödinger Hamiltonian
( under the standing assumptions of `main.tex:902-907`)**. -/
theorem main_harmonic_effMass {M_eff ω V : ℝ → ℝ} {m₀ : ℝ}
    (hm₀ : 0 < m₀) (hM_low : ∀ t, m₀ ≤ M_eff t)
    (hM_cd : ContDiff ℝ 2 M_eff) (hω_cd : ContDiff ℝ 2 ω)
    {BM₀ BM₁ BM₂ Bω₀ Bω₁ Bω₂ : ℝ}
    (hM₀ : ∀ t, |M_eff t| ≤ BM₀) (hM₁ : ∀ t, |deriv M_eff t| ≤ BM₁)
    (hM₂ : ∀ t, |iteratedDeriv 2 M_eff t| ≤ BM₂)
    (hω₀ : ∀ t, |ω t| ≤ Bω₀) (hω₁ : ∀ t, |deriv ω t| ≤ Bω₁)
    (hω₂ : ∀ t, |iteratedDeriv 2 ω t| ≤ Bω₂)
    (hper : Function.Periodic V 1) (hV : ContDiff ℝ 4 V) :
    let f₁ := effMassControl₁ M_eff
    let f₂ := effMassControl₂ M_eff ω
    ∃ C > 0,
      ∀ {T : ℝ}, 0 < T → ∀ {φ : ℝ → ℝ → ℂ},
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1) →
        ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
          (Set.Icc 0 T ×ˢ Set.Icc 0 1) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun τ ↦ φ τ x)
            (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
              (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t) →
        let S₄ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
          (Set.Icc 0 T ×ˢ Set.Icc 0 1))
        let S₂ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
          (Set.Icc 0 T ×ˢ Set.Icc 0 1))
        let S₀ := sSup ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1)
        0 < S₄ → 0 < S₀ →
        ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
          ∃ (n : ℕ) (_ : NeZero n)
            (L_ope_s1 L_ope_g1 L_vec_s1 L_vec_g1 L_ope_2 L_vec_2 : ℕ),
            0 < L_ope_s1 ∧ 0 < L_ope_g1 ∧ 0 < L_vec_s1 ∧ 0 < L_vec_g1 ∧
            0 < L_ope_2 ∧ 0 < L_vec_2 ∧
            let H₁ := fdLaplacianOp n
            let H₂ := fdPotentialOp V n
            let ψ₀ := sampleGrid n (φ 0)
            let ψT := exactPropagator f₁ f₂ H₁ H₂ T 0 ψ₀
            (n : ℝ) ≤ C * Real.sqrt (T * S₄ / ε) ∧
            rescaledNorm (sampleGrid n (φ T) - ψT) ≤ ε / 2 ∧
            ‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L_ope_s1 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            (L_ope_s1 : ℝ) ≤ C * (T ^ 3 / ε ^ 2 * S₄) ∧
            ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L_ope_g1 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            (L_ope_g1 : ℝ) ≤ C * (T ^ (5 / 2 : ℝ) / ε ^ (3 / 2 : ℝ) * S₄ ^ (1 / 2 : ℝ)) ∧
            ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L_ope_2 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L_ope_2 T -
              exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤ ε / 2 ∧
            (L_ope_2 : ℝ) ≤ C * (T ^ 2 / ε * S₄ ^ (1 / 2 : ℝ)) ∧
            rescaledNorm (discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L_vec_s1 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            (L_vec_s1 : ℝ) ≤ C * (T ^ 2 / ε * ((T + 1) * S₄ + S₂ + S₀)) ∧
            rescaledNorm (discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L_vec_g1 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            (L_vec_g1 : ℝ) ≤ C * (T ^ 2 / ε *
              (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀ + S₀)) ∧
            rescaledNorm (discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L_vec_2 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            rescaledNorm (discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L_vec_2 T ψ₀ -
              sampleGrid n (φ T)) ≤ ε ∧
            (L_vec_2 : ℝ) ≤ C * (T ^ (3 / 2 : ℝ) / ε ^ (1 / 2 : ℝ) *
              ((T + 1) * S₄ + S₂ + S₀) ^ (1 / 2 : ℝ)) := by
  obtain ⟨hf₁, hf₂, M₀, M₁, M₂, hM₀_nn, hM₁_nn, hM₂_nn, hb₀, hb₁, hb₂⟩ :=
    effMassControls_contDiff_two_and_bounded hm₀ hM_low hM_cd hω_cd hM₀ hM₁ hM₂ hω₀ hω₁ hω₂
  exact main_harmonic hf₁ hf₂ hM₀_nn hM₁_nn hM₂_nn hb₀ hb₁ hb₂ hper hV

end MainHarmonicTheorem

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Intended-domain non-vacuity witness for `main_harmonic_effMass` and
`harmonic_time_error_effMass`**: the strictly time-dependent effective mass `M_eff(t) = 2 + cos t`,
time-dependent frequency `ω(t) = 2 + sin t`, constant 1-periodic potential `V(x) = 1`, and
plane-wave solution `φ(t, x) = exp(-i θ(t)) exp(2π i x)` jointly satisfy all hypotheses of
Section 6, `harmonic_time_error_effMass`, and `main_harmonic_effMass` with `S₄ = (2π)⁴ > 0` and
`S₀ = 1 > 0`. -/
theorem exists_nondegenerate_effMass_pde_solution (T : ℝ) (hT : 0 < T) :
    let M_eff : ℝ → ℝ := fun t ↦ 2 + Real.cos t
    let ω : ℝ → ℝ := fun t ↦ 2 + Real.sin t
    let V : ℝ → ℝ := fun _ ↦ 1
    let f₁ := effMassControl₁ M_eff
    let f₂ := effMassControl₂ M_eff ω
    ∃ φ : ℝ → ℝ → ℂ,
      (∀ t, (1 : ℝ) ≤ M_eff t) ∧
      ContDiff ℝ 2 M_eff ∧ ContDiff ℝ 2 ω ∧
      (∀ t, |M_eff t| ≤ 3) ∧ (∀ t, |deriv M_eff t| ≤ 1) ∧
      (∀ t, |iteratedDeriv 2 M_eff t| ≤ 1) ∧
      (∀ t, |ω t| ≤ 3) ∧ (∀ t, |deriv ω t| ≤ 1) ∧
      (∀ t, |iteratedDeriv 2 ω t| ≤ 1) ∧
      Function.Periodic V 1 ∧ ContDiff ℝ 4 V ∧
      (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivAt (fun τ ↦ φ τ x)
          (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
            (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t) ∧
      0 < sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
        (Set.Icc 0 T ×ˢ Set.Icc 0 1)) ∧
      0 < sSup ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1) := by
  intro M_eff ω V f₁ f₂
  let k : ℝ := 2 * Real.pi
  let ω_eff : ℝ → ℝ := fun t ↦ k ^ 2 * f₁ t + f₂ t
  let θ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, ω_eff τ
  let φ : ℝ → ℝ → ℂ := fun t x ↦
    Complex.exp (-Complex.I * (θ t : ℂ)) * Complex.exp ((k * x : ℝ) * Complex.I)
  have hM_low : ∀ t, (1 : ℝ) ≤ M_eff t := fun t ↦ by
    dsimp [M_eff]; linarith [Real.neg_one_le_cos t]
  have hM_cd : ContDiff ℝ 2 M_eff := contDiff_const.add Real.contDiff_cos
  have hω_cd : ContDiff ℝ 2 ω := contDiff_const.add Real.contDiff_sin
  have hdM : ∀ t, deriv M_eff t = -Real.sin t := fun t ↦
    ((Real.hasDerivAt_cos t).const_add 2).deriv
  have hddM : ∀ t, iteratedDeriv 2 M_eff t = -Real.cos t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv M_eff = fun τ ↦ -Real.sin τ from
      funext hdM]
    exact (Real.hasDerivAt_sin t).neg.deriv
  have hdω : ∀ t, deriv ω t = Real.cos t := fun t ↦
    ((Real.hasDerivAt_sin t).const_add 2).deriv
  have hddω : ∀ t, iteratedDeriv 2 ω t = -Real.sin t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv ω = fun τ ↦ Real.cos τ from funext hdω]
    exact (Real.hasDerivAt_cos t).deriv
  have hω_eff_cont : Continuous ω_eff := by
    have hf1_c : Continuous f₁ := by
      dsimp [f₁]; rw [effMassControl₁_def]
      exact continuous_const.div (continuous_const.mul hM_cd.continuous)
        fun t ↦ by linarith [hM_low t]
    have hf2_c : Continuous f₂ := by
      dsimp [f₂]; rw [effMassControl₂_def]
      exact (hM_cd.continuous.mul (hω_cd.continuous.pow 2)).div_const 2
    exact (continuous_const.mul hf1_c).add hf2_c
  have hθ_deriv : ∀ t, HasDerivAt θ (ω_eff t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hω_eff_cont.intervalIntegrable 0 t)
      (hω_eff_cont.stronglyMeasurableAtFilter _ _) hω_eff_cont.continuousAt
  have hφ_cd : ∀ t, ContDiff ℝ 4 (φ t) := fun t ↦
    contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const))
  have hφ_hasDeriv : ∀ t x, HasDerivAt (φ t) (((k : ℂ) * Complex.I) * φ t x) x := fun t x ↦ by
    have harg : HasDerivAt (fun y : ℝ ↦ ((k * y : ℝ) : ℂ) * Complex.I)
        ((k : ℂ) * Complex.I) x := by
      simpa using (((hasDerivAt_id x).const_mul k).ofReal_comp.mul_const Complex.I)
    have hmul := harg.cexp.const_mul (Complex.exp (-Complex.I * (θ t : ℂ)))
    refine hmul.congr_deriv ?_
    dsimp [φ]; ring
  have hφ_d1 : ∀ t x, deriv (φ t) x = ((k : ℂ) * Complex.I) * φ t x := fun t x ↦
    (hφ_hasDeriv t x).deriv
  have hφ_d2 : ∀ t x, iteratedDeriv 2 (φ t) x = -((k : ℂ) ^ 2) * φ t x := fun t x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (φ t) = fun y ↦ ((k : ℂ) * Complex.I) * φ t y from funext (hφ_d1 t)]
    rw [((hφ_hasDeriv t x).const_mul _).deriv]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((k : ℂ) * Complex.I) * (((k : ℂ) * Complex.I) * φ t x)
        = (k : ℂ) ^ 2 * Complex.I ^ 2 * φ t x := by ring
      _ = -((k : ℂ) ^ 2) * φ t x := by rw [hI2]; ring
  have hφ_d3 : ∀ t x, iteratedDeriv 3 (φ t) x = (-((k : ℂ) ^ 2) * ((k : ℂ) * Complex.I)) * φ t x :=
    fun t x ↦ by
      rw [iteratedDeriv_succ, show iteratedDeriv 2 (φ t) = fun z ↦ -((k : ℂ) ^ 2) * φ t z from
        funext (hφ_d2 t)]
      rw [((hφ_hasDeriv t x).const_mul _).deriv]; ring
  have hφ_d4 : ∀ t x, iteratedDeriv 4 (φ t) x = ((k : ℂ) ^ 4) * φ t x := fun t x ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 3 (φ t) =
        fun y ↦ (-((k : ℂ) ^ 2) * ((k : ℂ) * Complex.I)) * φ t y from funext (hφ_d3 t)]
    rw [((hφ_hasDeriv t x).const_mul _).deriv]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc -((k : ℂ) ^ 2) * ((k : ℂ) * Complex.I) * (((k : ℂ) * Complex.I) * φ t x)
        = -((k : ℂ) ^ 4) * Complex.I ^ 2 * φ t x := by ring
      _ = (k : ℂ) ^ 4 * φ t x := by rw [hI2]; ring
  have hnorm_φ : ∀ t x, ‖φ t x‖ = 1 := fun t x ↦ by
    dsimp [φ]
    rw [norm_mul, show -Complex.I * (θ t : ℂ) = ((-θ t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_d4 : ∀ t x, ‖iteratedDeriv 4 (φ t) x‖ = k ^ 4 := fun t x ↦ by
    rw [hφ_d4 t x, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < k), hnorm_φ t x, mul_one]
  refine ⟨φ, hM_low, hM_cd, hω_cd,
    fun t ↦ by
      rw [abs_of_pos (by linarith [hM_low t])]; dsimp [M_eff]; linarith [Real.cos_le_one t],
    fun t ↦ by rw [hdM t, abs_neg]; exact Real.abs_sin_le_one t,
    fun t ↦ by rw [hddM t, abs_neg]; exact Real.abs_cos_le_one t,
    fun t ↦ by
      have hpos : 0 < ω t := by dsimp [ω]; linarith [Real.neg_one_le_sin t]
      rw [abs_of_pos hpos]; dsimp [ω]; linarith [Real.sin_le_one t],
    fun t ↦ by rw [hdω t]; exact Real.abs_cos_le_one t,
    fun t ↦ by rw [hddω t, abs_neg]; exact Real.abs_sin_le_one t,
    fun _ ↦ rfl, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    refine ⟨hφ_cd t, fun x ↦ ?_⟩
    dsimp [φ, k]
    congr 1
    rw [show ((2 * Real.pi * (x + 1) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · simp_rw [hnorm_d4]; exact continuousOn_const
  · intro t _ x
    have harg : HasDerivAt (fun τ ↦ -Complex.I * (θ τ : ℂ)) (-Complex.I * (ω_eff t : ℂ)) t :=
      (hθ_deriv t).ofReal_comp.const_mul (-Complex.I)
    have hmul := harg.cexp.mul_const (Complex.exp ((k * x : ℝ) * Complex.I))
    refine hmul.congr_deriv ?_
    rw [hφ_d2 t x]
    dsimp [φ, ω_eff, V]
    push_cast; ring
  · simp_rw [hnorm_d4]
    have hne : (Set.Icc 0 T ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
      ⟨(0, 0), ⟨le_rfl, hT.le⟩, le_rfl, zero_le_one⟩
    rw [hne.image_const, csSup_singleton]
    positivity
  · simp_rw [hnorm_φ]
    have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    rw [hne.image_const, csSup_singleton]
    exact zero_lt_one

/-- **Intended-domain non-vacuity witness for `hasCommutatorBound_fd` on a non-commuting
discretization**: for the 1-periodic smooth potential `V(x) = 1 - cos (2π x)` and `n = 4` spatial
grid points, `(fdLaplacianOp 4, fdPotentialOp V 4, fdDiffOp 4)` satisfies `HasCommutatorBound`
with genuinely non-vanishing commutator `ad (fdLaplacianOp 4) (fdPotentialOp V 4) ≠ 0`. -/
theorem exists_noncommuting_fd_commutatorBound :
    let V : ℝ → ℝ := fun x ↦ 1 - Real.cos (2 * Real.pi * x)
    Function.Periodic V 1 ∧ ContDiff ℝ 4 V ∧
    HasCommutatorBound (fdLaplacianOp 4) (fdPotentialOp V 4) (fdDiffOp 4)
      (fdCommConst₁ V) (fdCommConst₂ V) ∧
    ad (fdLaplacianOp 4) (fdPotentialOp V 4) ≠ 0 := by
  intro V
  have hper : Function.Periodic V 1 := fun x ↦ by
    dsimp [V]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hcd : ContDiff ℝ 4 V :=
    contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  refine ⟨hper, hcd, hasCommutatorBound_fd 4 hper hcd, ?_⟩
  intro hzero
  let e₀ : EuclideanSpace ℂ (ZMod 4) := WithLp.toLp 2 fun k : ZMod 4 ↦ if k = 0 then 1 else 0
  have h1 := congrArg (fun T : EuclideanSpace ℂ (ZMod 4) →L[ℂ] EuclideanSpace ℂ (ZMod 4) ↦
    (T e₀) (1 : ZMod 4)) hzero
  simp only [zero_apply, PiLp.zero_apply, ad_apply, sub_apply, mul_apply_eq_comp, PiLp.sub_apply,
    fdLaplacianOp_apply, fdPotentialOp_apply] at h1
  have he : ∀ k : ZMod 4, e₀ k = if k = 0 then 1 else 0 := fun _ ↦ rfl
  have hV0 : V (0 : ℝ) = 0 := by simp [V]
  have hV1 : V ((1 : ℝ) / 4) = 1 := by
    dsimp [V]
    rw [show 2 * Real.pi * ((1 : ℝ) / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, sub_zero]
  have hv0 : ((0 : ZMod 4).val : ℝ) / (4 : ℝ) = 0 := by simp
  have hv1 : ((1 : ZMod 4).val : ℝ) / (4 : ℝ) = (1 : ℝ) / 4 := by
    rw [show (1 : ZMod 4).val = 1 from rfl, Nat.cast_one]
  simp only [he, show ((1 : ZMod 4) ≠ 0) by decide, show ((1 : ZMod 4) + 1 ≠ 0) by decide,
    show ((1 : ZMod 4) - 1 = 0) by decide, ↓reduceIte, mul_zero, mul_one, sub_zero, zero_sub] at h1
  simp only [Nat.cast_ofNat] at h1
  rw [hv0, hv1, hV0, hV1] at h1
  norm_num at h1

end NonVacuityWitnesses

end Papers.arxiv_2012_13105
