module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel L. Lapidus, Hùng Lũ', Machiel van
   Frankenhuijsen, "$p$-adic fractal strings of arbitrary rational dimensions and Cantor
   strings", arXiv:2012.11535 (v1), https://arxiv.org/abs/2012.11535v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2012_11535.DigitSubsetString
public import TauCeti.Analysis.Contour.Residue.SimplePole

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric-Wave Tube Formulas, Prime Asymptotics, and Average Minkowski Content

This module establishes the prime-limit asymptotics of the $p$-adic Cantor string dimensions and
oscillatory periods, derives the exact geometric step-function inner-tube volume formula for
$m$-digit subset $p$-adic fractal strings, proves their Minkowski non-measurability, and evaluates
their logarithmic Cesàro average Minkowski content together with its residue representation at
$s = D$ under standard Lean axioms. Using symmetric Dini Fourier series for unit-periodic scale
profiles, it also proves the explicit geometric-wave fractal tube formula for both general
$m$-digit subset strings and odd-prime $p$-adic Cantor strings at all non-jump scales, proves
non-summability over $\mathbb{Z}$ justifying symmetric partial sums, and establishes exact
midpoint convergence (strictly exceeding the step-function tube volume) at all discrete jump
scales $\varepsilon = p^{-N m}$.

## Main declarations

* `Papers.arxiv_2012_11535.tendsto_minkowskiDim_cantorString_cofinite`,
  `Papers.arxiv_2012_11535.tendsto_oscillatoryPeriod_cantorString_cofinite`: cofinite prime
  limits $D_{\mathcal{CS}_p} \to 1$ and $2\pi / \log p \to 0$ as $p \to \infty$.
* `Papers.arxiv_2012_11535.tubeVolume_digitSubsetString_of_mem_Ioc`,
  `Papers.arxiv_2012_11535.not_isMinkowskiMeasurable_digitSubsetString`,
  `Papers.arxiv_2012_11535.not_isMinkowskiMeasurable_cantorString`: step-function inner-tube
  volume formula and Minkowski non-measurability.
* `Papers.arxiv_2012_11535.hasAvgMinkowskiContent_digitSubsetString`,
  `Papers.arxiv_2012_11535.hasAvgMinkowskiContent_digitSubsetString_rpow_form`,
  `Papers.arxiv_2012_11535.avgMinkowskiContent_coe_eq_mul_residue`,
  `Papers.arxiv_2012_11535.avgMinkowskiContent_eq_mul_residue_re`,
  `Papers.arxiv_2012_11535.hasAvgMinkowskiContent_cantorString_of_two_lt`: average Minkowski
  content formulas and simple-pole residue identities.
* `Papers.arxiv_2012_11535.digitSubsetWaveTerm`,
  `Papers.arxiv_2012_11535.digitSubsetWaveTerm_eq_residue_mul`,
  `Papers.arxiv_2012_11535.not_summable_digitSubsetWaveTerm`,
  `Papers.arxiv_2012_11535.tendsto_sum_digitSubsetWaveTerm_of_ne_pow`,
  `Papers.arxiv_2012_11535.tendsto_waveSeries_cantorString_of_two_lt`,
  `Papers.arxiv_2012_11535.tendsto_sum_digitSubsetWaveTerm_of_eq_pow`,
  `Papers.arxiv_2012_11535.tubeVolume_lt_midpoint_of_eq_pow`,
  `Papers.arxiv_2012_11535.not_tendsto_sum_digitSubsetWaveTerm_tubeVolume_of_eq_pow`: complex
  geometric-wave modes, residue-mode representation, divergence of unconditional $\mathbb{Z}$-sums,
  pointwise convergence of symmetric partial sums to $V(\varepsilon)$ off jump scales, and
  strict-excess midpoint convergence at jump scales $\varepsilon = p^{-N m}$.

## Source correspondence

* `arXiv:2012.11535v1`, Section 4, Remark 4.4 (lines 583--589) and Subsection 4.1 (geometric
  waves, explicit fractal tube formulas, Minkowski non-measurability, and average Minkowski
  content, lines 598--686).

## Formalization Notes

* In `arXiv:2012.11535v1`, Subsection 4.1, pp. 11--12 (lines 608--615 and 645--654), the explicit
  geometric-wave fractal tube formulas for $V_{\mathcal{CS}_p}(\varepsilon)$ and
  $V_{\mathcal{L}_p}(\varepsilon)$ are stated over $\sum_{n \in \mathbb{Z}}$ for all sufficiently
  small $\varepsilon > 0$. Because the $n$-th wave mode decays as $O(|n|^{-1})$
  (`not_summable_digitSubsetWaveTerm`), the series is not unconditionally summable over
  $\mathbb{Z}$ and requires symmetric partial sums $\sum_{n = -K}^K$; moreover, at every discrete
  jump scale $\varepsilon = p^{-N m}$ ($N \ge 1$, arbitrarily close to $0$), the inner-tube volume
  $V(\varepsilon) = p^{-1}(|S|/p^m)^N$ is left-continuous while the symmetric Fourier series
  converges to the jump midpoint $\frac{1 + p^m / |S|}{2} V(\varepsilon) > V(\varepsilon)$
  (`tendsto_sum_digitSubsetWaveTerm_of_eq_pow`, `tubeVolume_lt_midpoint_of_eq_pow`, and
  `not_tendsto_sum_digitSubsetWaveTerm_tubeVolume_of_eq_pow`). Off the discrete jump scales
  $\{p^{-N m} \mid N \in \mathbb{N}\}$, symmetric partial sums converge to $V(\varepsilon)$ for all
  $\varepsilon \in (0, 1)$ (`tendsto_sum_digitSubsetWaveTerm_of_ne_pow`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

/-! ### Cofinite Prime Asymptotics for $p$-Adic Cantor Strings -/

section PrimeAsymptotics

private lemma odd_prime_half_cast (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) :
    (((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) + 1) / 2 := by
  have hodd : p % 2 = 1 := by
    have hndvd : ¬ 2 ∣ p := fun hdvd ↦ by
      rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | h2 <;> omega
    omega
  have hk : p = 2 * (p / 2) + 1 := by omega
  rw [show (p + 1) / 2 = p / 2 + 1 by omega]; conv_rhs => rw [hk]
  push_cast; ring

private lemma minkowskiDim_cantorString_of_two_lt_aux (p : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p) :
    (cantorString p).minkowskiDim = Real.log (((p : ℝ) + 1) / 2) / Real.log (p : ℝ) := by
  rw [cantorString_def, minkowskiDim_digitSubsetString, card_cantorDigitSet_of_two_lt p hp2,
    odd_prime_half_cast p hp2]; simp

private lemma tendsto_primes_nat_atTop :
    Tendsto (fun p : Nat.Primes ↦ p.1) Filter.cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact Nat.Primes.coe_nat_injective.tendsto_cofinite

/-- As the prime $p$ tends to infinity along `Filter.cofinite`, the Minkowski--Bouligand dimension
of the $p$-adic Cantor string $\mathcal{CS}_p$ converges to $1$. -/
theorem tendsto_minkowskiDim_cantorString_cofinite :
    Tendsto (fun p : Nat.Primes ↦
      have : Fact p.1.Prime := ⟨p.2⟩
      (cantorString p.1).minkowskiDim) Filter.cofinite (𝓝 1) := by
  have hp_top : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℝ)) Filter.cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_primes_nat_atTop
  have hlog_top : Tendsto (fun p : Nat.Primes ↦ Real.log (p.1 : ℝ)) Filter.cofinite atTop :=
    Real.tendsto_log_atTop.comp hp_top
  have hlog_half : Tendsto (fun p : Nat.Primes ↦ Real.log ((1 + (p.1 : ℝ)⁻¹) / 2))
      Filter.cofinite (𝓝 (Real.log ((1 + 0) / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp
      ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hp_top)).div_const 2)
  have hquot : Tendsto (fun p : Nat.Primes ↦
      1 + Real.log ((1 + (p.1 : ℝ)⁻¹) / 2) / Real.log (p.1 : ℝ)) Filter.cofinite (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.add (hlog_half.mul (tendsto_inv_atTop_zero.comp hlog_top))
  refine hquot.congr' ?_
  filter_upwards [tendsto_primes_nat_atTop.eventually (eventually_gt_atTop 2)] with p hp2
  have : Fact p.1.Prime := ⟨p.2⟩
  have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
  have hlog_ne : Real.log (p.1 : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  rw [minkowskiDim_cantorString_of_two_lt_aux p.1 hp2,
    show ((p.1 : ℝ) + 1) / 2 = (p.1 : ℝ) * ((1 + (p.1 : ℝ)⁻¹) / 2) by field_simp [hp_pos.ne'],
    Real.log_mul hp_pos.ne' (by positivity), add_div (Real.log (p.1 : ℝ)), div_self hlog_ne]

/-- As the prime $p$ tends to infinity along `Filter.cofinite`, the oscillatory period
$2\pi / \log p$ of the $p$-adic Cantor string $\mathcal{CS}_p$ converges to $0$. -/
theorem tendsto_oscillatoryPeriod_cantorString_cofinite :
    Tendsto (fun p : Nat.Primes ↦ 2 * Real.pi / Real.log (p.1 : ℝ)) Filter.cofinite (𝓝 0) := by
  have hlog_top : Tendsto (fun p : Nat.Primes ↦ Real.log (p.1 : ℝ)) Filter.cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_primes_nat_atTop)
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog_top)

end PrimeAsymptotics

/-! ### Step-Function Tube Volume, Minkowski Non-Measurability, and Average Content -/

section TubeVolumeAndContent

variable (p m : ℕ) [hp : Fact p.Prime]

private lemma prime_one_lt_real_w : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
private lemma prime_pos_real_w : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans (prime_one_lt_real_w p)

private lemma block_scale_pos_aux {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    0 < m ∧ 0 < (m : ℝ) ∧ 0 < Real.log (p : ℝ) ∧ 0 < (m : ℝ) * Real.log (p : ℝ) := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (prime_one_lt_real_w p)
  exact ⟨hm, hm_r, hlogp, mul_pos hm_r hlogp⟩

private lemma r_pos_lt_one_aux {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    0 < (p : ℝ) ^ (-(m : ℤ)) ∧ (p : ℝ) ^ (-(m : ℤ)) < 1 := by
  have hm : 0 < m := pos_of_nonempty_of_card_lt p m hS_ne hS_lt
  exact ⟨zpow_pos (prime_pos_real_w p) _, zpow_lt_one_of_neg₀ (prime_one_lt_real_w p) (by omega)⟩

private lemma minkowskiDim_digitSubsetString_lt_one (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).minkowskiDim < 1 := by
  obtain ⟨_, _, _, hlam⟩ := block_scale_pos_aux p m hS_ne hS_lt
  rw [minkowskiDim_digitSubsetString, div_lt_one hlam, ← Real.log_pow,
    Real.log_lt_log_iff (Nat.cast_pos.mpr hS_ne.card_pos) (pow_pos (prime_pos_real_w p) m)]
  exact_mod_cast hS_lt

private lemma q_eq_r_rpow_one_sub_minkowskiDim_aux (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (S.card : ℝ) / (p ^ m : ℝ) =
      ((p : ℝ) ^ (-(m : ℤ))) ^ (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) := by
  obtain ⟨_, hm_pos, hlogp, _⟩ := block_scale_pos_aux p m hS_ne hS_lt
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  rw [zpow_neg, zpow_natCast, Real.inv_rpow (pow_pos (prime_pos_real_w p) m).le,
    ← Real.rpow_natCast, ← Real.rpow_mul (prime_pos_real_w p).le, mul_sub, mul_one,
    Real.rpow_sub (prime_pos_real_w p), Real.rpow_natCast]
  have hD_pow : (p : ℝ) ^ ((m : ℝ) * D) = (S.card : ℝ) := by
    dsimp [D]; rw [minkowskiDim_digitSubsetString, Real.rpow_def_of_pos (prime_pos_real_w p),
      show Real.log (p : ℝ) *
          ((m : ℝ) * (Real.log (S.card : ℝ) / ((m : ℝ) * Real.log (p : ℝ)))) =
        Real.log (S.card : ℝ) by field_simp [hm_pos.ne', hlogp.ne'],
      Real.exp_log (Nat.cast_pos.mpr hS_ne.card_pos)]
  rw [hD_pow, inv_div]

private lemma p_rpow_mul_one_sub_minkowskiDim_aux (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (p : ℝ) ^ ((m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim)) =
      (p ^ m : ℝ) / (S.card : ℝ) := by
  have hq := congrArg Inv.inv (q_eq_r_rpow_one_sub_minkowskiDim_aux p m S hS_ne hS_lt)
  rw [inv_div, zpow_neg, zpow_natCast, Real.inv_rpow (pow_pos (prime_pos_real_w p) m).le,
    inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (prime_pos_real_w p).le] at hq
  simpa only [Real.rpow_natCast, Nat.cast_pow] using hq.symm

private lemma cpow_mul_eq_exp_log_aux (s : ℂ) :
    (p : ℂ) ^ ((m : ℂ) * s) = Complex.exp ((((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    ← Complex.ofReal_natCast p, ← Complex.ofReal_log (prime_pos_real_w p).le]
  congr 1; push_cast; ring

private lemma residue_digitSubsetZeta_mode_aux (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (n : ℤ) :
    TauCeti.Contour.residue (digitSubsetZeta p m S.card)
      (((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ) +
        Complex.I * (n : ℂ) * ((2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) =
      (((p ^ m : ℝ) / (S.card : ℝ) - 1 : ℝ) : ℂ) /
        (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) := by
  obtain ⟨_, _, _, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  let lam_r : ℝ := (m : ℝ) * Real.log (p : ℝ)
  let lam : ℂ := (lam_r : ℂ)
  have hlam_ne : lam ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hv_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  let ω : ℂ := (D : ℂ) + Complex.I * (n : ℂ) * ((2 * Real.pi / lam_r : ℝ) : ℂ)
  have hexp_ω : Complex.exp (lam * ω) = (S.card : ℂ) := by
    have hlamD : lam_r * D = Real.log (S.card : ℝ) := by
      dsimp [D, lam_r]; rw [minkowskiDim_digitSubsetString, mul_div_cancel₀ _ hlam_pos.ne']
    have harg : lam * ω = (Real.log (S.card : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [lam, ω] at hlam_ne ⊢; rw [← hlamD]; push_cast; field_simp [hlam_ne]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp,
      Real.exp_log (Nat.cast_pos.mpr hS_ne.card_pos), Complex.ofReal_natCast]
  let den : ℂ → ℂ := fun z ↦ Complex.exp (lam * z) - (S.card : ℂ)
  have hmero : MeromorphicAt (digitSubsetZeta p m S.card) ω := by
    have hden_ana : AnalyticAt ℂ (fun s : ℂ ↦ (p : ℂ) ^ ((m : ℂ) * s) - (S.card : ℂ)) ω := by
      rw [show (fun s : ℂ ↦ (p : ℂ) ^ ((m : ℂ) * s) - (S.card : ℂ)) = den from
        funext fun s ↦ by dsimp [den, lam, lam_r]; rw [cpow_mul_eq_exp_log_aux p m s]]
      dsimp [den]; fun_prop
    exact analyticAt_const.meromorphicAt.div hden_ana.meromorphicAt
  have hderiv : HasDerivAt den (lam * (S.card : ℂ)) ω := by
    have h1 : HasDerivAt (fun z : ℂ ↦ lam * z) lam ω := by
      simpa using (hasDerivAt_id ω).const_mul lam
    have h2 := h1.cexp.sub_const (S.card : ℂ)
    rw [hexp_ω, mul_comm] at h2; exact h2
  have hslope : Tendsto (fun z : ℂ ↦ (z - ω)⁻¹ * den z) (𝓝[≠] ω) (𝓝 (lam * (S.card : ℂ))) :=
    hderiv.tendsto_slope.congr fun z ↦ by simp [den, hexp_ω, slope_def_field, div_eq_inv_mul]
  have hinv := (hslope.inv₀ (mul_ne_zero hlam_ne hv_ne)).const_mul ((p ^ m : ℂ) - (S.card : ℂ))
  rw [show ((p ^ m : ℂ) - (S.card : ℂ)) * (lam * (S.card : ℂ))⁻¹ =
      (((p ^ m : ℝ) / (S.card : ℝ) - 1 : ℝ) : ℂ) / lam by push_cast; field_simp [hlam_ne, hv_ne]]
    at hinv
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero (hinv.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ ω)
  rw [digitSubsetZeta_def, cpow_mul_eq_exp_log_aux p m z]
  dsimp only [den, lam, lam_r, ω, D] at hz ⊢
  field_simp [sub_ne_zero.mpr hz]

/-- Exact geometric step-function evaluation of the inner-tube volume of
`digitSubsetString p m S hS_ne hS_lt`: for every $N \in \mathbb{N}$ and
$\varepsilon \in (p^{-(N + 1)m}, p^{-Nm}]$,
$V(\varepsilon) = \frac{1}{p}\left(\frac{|S|}{p^m}\right)^N$. -/
theorem tubeVolume_digitSubsetString_of_mem_Ioc (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (N : ℕ) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (((p : ℝ) ^ (-(m : ℤ))) ^ (N + 1)) (((p : ℝ) ^ (-(m : ℤ))) ^ N)) :
    (digitSubsetString p m S hS_ne hS_lt).tubeVolume ε =
      (((S.card : ℝ) / (p ^ m : ℝ)) ^ N) / (p : ℝ) := by
  obtain ⟨hr0, hr1⟩ := r_pos_lt_one_aux p m hS_ne hS_lt
  have hfs := isFractalString_digitSubsetString p m S hS_ne hS_lt
  let L := digitSubsetString p m S hS_ne hS_lt
  let f : ℝ → ℝ := fun v ↦ if v < ε then v / (p : ℝ) else 0
  have hsum_f : Summable (fun i : ℕ ↦ f (L.ballVolume i)) :=
    Summable.of_nonneg_of_le
      (fun i ↦ by dsimp [f]; split_ifs <;> positivity [L.ballVolume_pos i, prime_pos_real_w p])
      (fun i ↦ by
        dsimp [f]; split_ifs
        · exact div_le_self (L.ballVolume_pos i).le (prime_one_lt_real_w p).le
        · exact (L.ballVolume_pos i).le) hfs.summable_ballVolume
  rw [hfs.tubeVolume_eq_tsum ε]; change (∑' i : ℕ, f (L.ballVolume i)) = _
  rw [tsum_digitSubsetString_of_level p m S hS_ne hS_lt f hsum_f]
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  let q : ℝ := (S.card : ℝ) / (p ^ m : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one (pow_pos (prime_pos_real_w p) m)).mpr (by exact_mod_cast hS_lt)
  have hqr : q = (S.card : ℝ) * r := by dsimp [q, r]; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hpm_r : ((p : ℝ) ^ m) * r = 1 := by
    dsimp [r]; rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_pos (prime_pos_real_w p) m).ne']
  have hlevel (n : ℕ) : (S.card ^ n * (p ^ m - S.card)) • f (r ^ (n + 1)) =
      if N ≤ n then ((1 - q) / (p : ℝ)) * q ^ n else 0 := by
    have hiff : (r ^ (n + 1) < ε) ↔ N ≤ n :=
      ⟨fun hlt ↦ by
        by_contra! hgt
        have hle : r ^ N ≤ r ^ (n + 1) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
        linarith [hε.2, hle],
        fun hle ↦ (pow_le_pow_of_le_one hr0.le hr1.le (Nat.add_le_add_right hle 1)).trans_lt hε.1⟩
    dsimp [f]
    by_cases hNn : N ≤ n
    · have hlt_ε : r ^ (n + 1) < ε := hiff.mpr hNn
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_ε h, ite_eq_left_iff.mpr fun h ↦ absurd hNn h]
      simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hS_lt.le, hqr, pow_succ',
        mul_pow]
      have hnum : ((p : ℝ) ^ m - (S.card : ℝ)) * r = 1 - (S.card : ℝ) * r := by
        linear_combination hpm_r
      rw [← hnum]; ring
    · have hnlt : ¬ r ^ (n + 1) < ε := mt hiff.mp hNn
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hNn, smul_zero]
  rw [tsum_congr hlevel]
  have hsum_tail : Summable (fun n : ℕ ↦ if N ≤ n then ((1 - q) / (p : ℝ)) * q ^ n else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity [prime_pos_real_w p])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity [prime_pos_real_w p]])
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
  rw [← hsum_tail.sum_add_tsum_nat_add N,
    Finset.sum_eq_zero (fun i hi ↦ ite_eq_right_iff.mpr fun hle ↦
      absurd hle (Finset.mem_range.mp hi).not_ge), zero_add,
    show (fun k : ℕ ↦ if N ≤ k + N then ((1 - q) / (p : ℝ)) * q ^ (k + N) else 0) =
      fun k : ℕ ↦ (((1 - q) / (p : ℝ)) * q ^ N) * q ^ k from funext fun k ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left N k) h, pow_add]; ring,
    tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have h1q : 1 - q ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := (prime_pos_real_w p).ne'
  dsimp [q]; field_simp [h1q, hp_ne]
  exact div_self (sub_ne_zero.mpr (by exact_mod_cast hS_lt.ne'))

/-- `digitSubsetString p m S hS_ne hS_lt` is not Minkowski measurable for any nonempty proper
subset $S \subsetneq \mathrm{Fin}(p^m)$. -/
theorem not_isMinkowskiMeasurable_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    ¬ (digitSubsetString p m S hS_ne hS_lt).IsMinkowskiMeasurable := by
  obtain ⟨hr0, hr1⟩ := r_pos_lt_one_aux p m hS_ne hS_lt
  rintro ⟨M, _, hM⟩
  let L := digitSubsetString p m S hS_ne hS_lt
  let D : ℝ := L.minkowskiDim
  have hD_lt1 : D < 1 := minkowskiDim_digitSubsetString_lt_one p m S hS_ne hS_lt
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  let c : ℝ := (r + 1) / 2
  have hcr : r < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hc0 : 0 < c := hr0.trans hcr
  have htend_c (α : ℝ) (hα : 0 < α) : Tendsto (fun N : ℕ ↦ α * r ^ N) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul α)
      (Filter.Eventually.of_forall fun N ↦ mul_pos hα (pow_pos hr0 N))
  have hval (α : ℝ) (hαr : r < α) (hα1 : α ≤ 1) (N : ℕ) :
      L.tubeVolume (α * r ^ N) / (α * r ^ N) ^ (1 - D) = (1 / (p : ℝ)) / α ^ (1 - D) := by
    have hα0 : 0 < α := hr0.trans hαr
    have hmem : α * r ^ N ∈ Set.Ioc (r ^ (N + 1)) (r ^ N) :=
      ⟨by rw [pow_succ']; exact mul_lt_mul_of_pos_right hαr (pow_pos hr0 N),
        mul_le_of_le_one_left (pow_pos hr0 N).le hα1⟩
    rw [tubeVolume_digitSubsetString_of_mem_Ioc p m S hS_ne hS_lt N hmem,
      q_eq_r_rpow_one_sub_minkowskiDim_aux p m S hS_ne hS_lt,
      ← Real.rpow_natCast (r ^ (1 - D)) N, ← Real.rpow_mul hr0.le, mul_comm (1 - D) (N : ℝ),
      Real.rpow_mul hr0.le, Real.rpow_natCast, Real.mul_rpow hα0.le (pow_pos hr0 N).le]
    field_simp [(Real.rpow_pos_of_pos (pow_pos hr0 N) (1 - D)).ne',
      (Real.rpow_pos_of_pos hα0 (1 - D)).ne', (prime_pos_real_w p).ne']
  have hM1 : M = 1 / (p : ℝ) := tendsto_nhds_unique (hM.comp (htend_c 1 zero_lt_one))
    (tendsto_const_nhds.congr fun N ↦ by
      dsimp; rw [hval 1 hr1 le_rfl N, Real.one_rpow, div_one])
  have hM2 : M = (1 / (p : ℝ)) / c ^ (1 - D) := tendsto_nhds_unique (hM.comp (htend_c c hc0))
    (tendsto_const_nhds.congr fun N ↦ (hval c hcr hc1.le N).symm)
  have hgt : 1 / (p : ℝ) < (1 / (p : ℝ)) / c ^ (1 - D) :=
    (lt_div_iff₀ (Real.rpow_pos_of_pos hc0 _)).mpr
      (mul_lt_of_lt_one_right (by positivity [prime_pos_real_w p])
        (Real.rpow_lt_one hc0.le hc1 (by linarith)))
  linarith

/-- For every prime $p$, the $p$-adic Cantor string $\mathcal{CS}_p$ is not Minkowski
measurable. -/
theorem not_isMinkowskiMeasurable_cantorString :
    ¬ (cantorString p).IsMinkowskiMeasurable :=
  not_isMinkowskiMeasurable_digitSubsetString p 1 (cantorDigitSet p)
    (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p)

/-- Average Minkowski content of `digitSubsetString p m S hS_ne hS_lt`:
$\mathcal{M}_{\mathrm{av}}(\mathcal{L}_{p,m,S}) = \frac{p^m / |S| - 1}{p m (1 - D) \log p}$. -/
theorem hasAvgMinkowskiContent_digitSubsetString (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).HasAvgMinkowskiContent
      (((p ^ m : ℝ) / (S.card : ℝ) - 1) /
        ((p : ℝ) * (m : ℝ) *
          (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ))) := by
  obtain ⟨_, _, _, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  obtain ⟨hr0, hr1⟩ := r_pos_lt_one_aux p m hS_ne hS_lt
  let L := digitSubsetString p m S hS_ne hS_lt
  let D : ℝ := L.minkowskiDim
  have hD_lt1 : D < 1 := minkowskiDim_digitSubsetString_lt_one p m S hS_ne hS_lt
  have h1D_pos : 0 < 1 - D := sub_pos.mpr hD_lt1
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  let g : ℝ → ℝ := fun ε ↦ L.tubeVolume ε / ε ^ (1 - D) / ε
  let I_per : ℝ := ((p ^ m : ℝ) / (S.card : ℝ) - 1) / ((p : ℝ) * (1 - D))
  have hr_D1 : r ^ (D - 1) = (p ^ m : ℝ) / (S.card : ℝ) := by
    have hinv := congrArg Inv.inv (q_eq_r_rpow_one_sub_minkowskiDim_aux p m S hS_ne hS_lt)
    rw [inv_div, ← Real.rpow_neg hr0.le, neg_sub] at hinv; exact hinv.symm
  have hperiod (N : ℕ) : IntegrableOn g (Set.Ioc (r ^ (N + 1)) (r ^ N)) ∧
      ∫ ε in Set.Ioc (r ^ (N + 1)) (r ^ N), g ε = I_per := by
    let a := r ^ (N + 1); let b := r ^ N
    have ha0 : 0 < a := pow_pos hr0 (N + 1)
    have hab : a ≤ b := pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ N)
    let cN : ℝ := (r ^ N) ^ (1 - D) / (p : ℝ)
    let hfun : ℝ → ℝ := fun ε ↦ cN * ε ^ (D - 2)
    have heqOn : Set.EqOn g hfun (Set.Ioc a b) := fun ε hε ↦ by
      have hε0 : 0 < ε := ha0.trans hε.1
      dsimp [g, hfun, cN]
      rw [tubeVolume_digitSubsetString_of_mem_Ioc p m S hS_ne hS_lt N hε,
        q_eq_r_rpow_one_sub_minkowskiDim_aux p m S hS_ne hS_lt,
        ← Real.rpow_natCast (r ^ (1 - D)) N, ← Real.rpow_mul hr0.le, mul_comm (1 - D) (N : ℝ),
        Real.rpow_mul hr0.le, Real.rpow_natCast, div_div, ← Real.rpow_add_one hε0.ne',
        div_eq_mul_inv, ← Real.rpow_neg hε0.le]; congr 2; ring
    have hcont : ContinuousOn hfun (Set.Icc a b) :=
      continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (ha0.trans_le hx.1).ne')
    refine ⟨(hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun heqOn.symm
      measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc heqOn, ← intervalIntegral.integral_of_le hab]
    let F : ℝ → ℝ := fun x ↦ cN * (x ^ (D - 1) / (D - 1))
    have hD1_ne : D - 1 ≠ 0 := by linarith
    have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (hfun x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx
      refine (((Real.hasDerivAt_rpow_const (p := D - 1)
        (Or.inl (ha0.trans_le hx.1).ne')).div_const (D - 1)).const_mul cN).congr_deriv ?_
      dsimp [hfun]; rw [mul_div_cancel_left₀ _ hD1_ne, show D - 1 - 1 = D - 2 by ring]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Set.uIcc_of_le hab ▸ hcont).intervalIntegrable)]
    have hb_mul : (r ^ N) ^ (1 - D) * (r ^ N) ^ (D - 1) = 1 := by
      rw [← Real.rpow_add (pow_pos hr0 N), sub_add_sub_cancel, sub_self, Real.rpow_zero]
    have hp_ne : (p : ℝ) ≠ 0 := (prime_pos_real_w p).ne'
    have hs_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
    change F b - F a = _; dsimp [F, a, b, cN, I_per]
    rw [pow_succ, Real.mul_rpow (pow_pos hr0 N).le hr0.le, hr_D1]
    field_simp [hp_ne, hD1_ne, h1D_pos.ne', hs_ne]
    linear_combination (1 - D) * ((S.card : ℝ) - (p : ℝ) ^ m) * hb_mul
  have hK_int : ∀ K : ℕ,
      IntegrableOn g (Set.Ioc (r ^ K) 1) ∧ ∫ ε in Set.Ioc (r ^ K) 1, g ε = (K : ℝ) * I_per := by
    intro K; induction K with
    | zero => simp [pow_zero]
    | succ K ih =>
      rw [← Set.Ioc_union_Ioc_eq_Ioc (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ K))
        (pow_le_one₀ hr0.le hr1.le)]
      refine ⟨(hperiod K).1.union ih.1, ?_⟩
      rw [setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hperiod K).1 ih.1, (hperiod K).2, ih.2]; push_cast; ring
  let lam_r : ℝ := (m : ℝ) * Real.log (p : ℝ)
  have hneg_log_r : -Real.log r = lam_r := by dsimp [r, lam_r]; rw [Real.log_zpow]; push_cast; ring
  let K_of : ℝ → ℕ := fun T ↦ ⌊Real.log T / lam_r⌋₊
  let lo_fn : ℝ → ℝ := fun T ↦ (Real.log T)⁻¹ * ((K_of T : ℝ) * I_per)
  let hi_fn : ℝ → ℝ := fun T ↦ (Real.log T)⁻¹ * (((K_of T : ℝ) + 1) * I_per)
  let M_av : ℝ := (((p ^ m : ℝ) / (S.card : ℝ) - 1) /
    ((p : ℝ) * (m : ℝ) * (1 - D) * Real.log (p : ℝ)))
  have hM_eq : I_per / lam_r = M_av := by dsimp [I_per, lam_r, M_av]; rw [div_div]; congr 1; ring
  have hlo_tend : Tendsto lo_fn atTop (𝓝 M_av) := by
    rw [← hM_eq]
    have hsub : Tendsto (fun T : ℝ ↦ lam_r⁻¹ - (Real.log T)⁻¹) atTop (𝓝 lam_r⁻¹) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
    have h1 : Tendsto (fun T : ℝ ↦ (Real.log T)⁻¹ * (K_of T : ℝ)) atTop (𝓝 lam_r⁻¹) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
        have hlogT : 0 < Real.log T := Real.log_pos hT
        exact (by field_simp [hlogT.ne', hlam_pos.ne'] :
            lam_r⁻¹ - (Real.log T)⁻¹ = (Real.log T)⁻¹ * (Real.log T / lam_r - 1)).trans_le
          (mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)).le
            (inv_pos.mpr hlogT).le)
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
        have hlogT : 0 < Real.log T := Real.log_pos hT
        exact (mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hlogT.le hlam_pos.le))
          (inv_pos.mpr hlogT).le).trans_eq (by dsimp [lam_r]; field_simp [hlogT.ne', hlam_pos.ne'])
    simpa [lo_fn, div_eq_inv_mul, mul_assoc] using h1.mul_const I_per
  have hhi_tend : Tendsto hi_fn atTop (𝓝 M_av) := by
    rw [show hi_fn = fun T ↦ lo_fn T + (Real.log T)⁻¹ * I_per from
      funext fun T ↦ by dsimp [hi_fn, lo_fn]; ring]
    simpa using hlo_tend.add
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).mul_const I_per)
  have hbracket : ∀ᶠ T : ℝ in atTop,
      0 < Real.log T ∧ r ^ (K_of T + 1) < T⁻¹ ∧ T⁻¹ ≤ r ^ K_of T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hlogT : 0 < Real.log T := Real.log_pos hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    refine ⟨hlogT, ?_, ?_⟩
    · have hlt : Real.log T < ((K_of T : ℝ) + 1) * (-Real.log r) := by
        rw [hneg_log_r, ← div_lt_iff₀ hlam_pos]; exact Nat.lt_floor_add_one _
      rw [← Real.exp_log (pow_pos hr0 (K_of T + 1)), ← Real.exp_log (inv_pos.mpr hT0),
        Real.log_pow, Real.log_inv]; push_cast; exact Real.exp_lt_exp.mpr (by linarith)
    · have hle : (K_of T : ℝ) * (-Real.log r) ≤ Real.log T := by
        rw [hneg_log_r, ← le_div_iff₀ hlam_pos]
        exact Nat.floor_le (div_nonneg hlogT.le hlam_pos.le)
      rw [← Real.exp_log (inv_pos.mpr hT0), ← Real.exp_log (pow_pos hr0 (K_of T)),
        Real.log_inv, Real.log_pow]; exact Real.exp_le_exp.mpr (by linarith)
  have hg_nn (a : ℝ) (ha : 0 < a) : ∀ᵐ ε ∂(volume.restrict (Set.Ioc a 1)), 0 ≤ g ε := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun ε hε ↦ by
      have hε0 : 0 < ε := ha.trans hε.1
      dsimp [g]; rw [BallFamily.tubeVolume_def]
      exact div_nonneg (div_nonneg ENNReal.toReal_nonneg (Real.rpow_pos_of_pos hε0 _).le) hε0.le
  rw [BallFamily.hasAvgMinkowskiContent_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [hbracket, eventually_gt_atTop (1 : ℝ)] with T ⟨hlogT, hrK1, hTinv⟩ hT
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hlogT).le
    rw [← (hK_int (K_of T)).2]
    exact setIntegral_mono_set ((hK_int (K_of T + 1)).1.mono_set (Set.Ioc_subset_Ioc_left hrK1.le))
      (hg_nn T⁻¹ (inv_pos.mpr (zero_lt_one.trans hT)))
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_left hTinv))
  · filter_upwards [hbracket] with T ⟨hlogT, hrK1, _⟩
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hlogT).le
    rw [show ((K_of T : ℝ) + 1) * I_per = ((K_of T + 1 : ℕ) : ℝ) * I_per by push_cast; rfl,
      ← (hK_int (K_of T + 1)).2]
    exact setIntegral_mono_set (hK_int (K_of T + 1)).1 (hg_nn _ (pow_pos hr0 _))
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_left hrK1.le))

/-- Dimension-exponent form of the average Minkowski content of
`digitSubsetString p m S hS_ne hS_lt`:
$\mathcal{M}_{\mathrm{av}}(\mathcal{L}_{p,m,S}) =
\frac{p^{m(1 - D)} - 1}{p \log(p^{m(1 - D)})}$. -/
theorem hasAvgMinkowskiContent_digitSubsetString_rpow_form (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (digitSubsetString p m S hS_ne hS_lt).HasAvgMinkowskiContent
      (((p : ℝ) ^ ((m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim)) - 1) /
        ((p : ℝ) * Real.log ((p : ℝ) ^
          ((m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim))))) := by
  have h := hasAvgMinkowskiContent_digitSubsetString p m S hS_ne hS_lt
  rw [Real.log_rpow (prime_pos_real_w p), p_rpow_mul_one_sub_minkowskiDim_aux p m S hS_ne hS_lt]
  convert h using 2; ring

/-- Complex residue formula for the average Minkowski content of
`digitSubsetString p m S hS_ne hS_lt` at $s = D$:
$\mathcal{M}_{\mathrm{av}}(\mathcal{L}_{p,m,S}) =
\frac{1}{p(1 - D)} \mathrm{res}(\zeta_{p,m,|S|}; D)$. -/
theorem avgMinkowskiContent_coe_eq_mul_residue (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    ((((p ^ m : ℝ) / (S.card : ℝ) - 1) /
      ((p : ℝ) * (m : ℝ) *
        (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ)) : ℝ) : ℂ) =
      (1 / ((p : ℂ) * (1 - ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ)))) *
        TauCeti.Contour.residue (digitSubsetZeta p m S.card)
          ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ) := by
  obtain ⟨_, _, _, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  have hD_lt1 : D < 1 := minkowskiDim_digitSubsetString_lt_one p m S hS_ne hS_lt
  have hres := residue_digitSubsetZeta_mode_aux p m S hS_ne hS_lt 0
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hres
  rw [hres]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1D_ne : (1 : ℂ) - (D : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith
  have hlam_ne : (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  push_cast at hlam_ne ⊢; field_simp [hp_ne, h1D_ne, hlam_ne]

/-- Real-part residue formula for the average Minkowski content of
`digitSubsetString p m S hS_ne hS_lt` at $s = D$:
$\mathcal{M}_{\mathrm{av}}(\mathcal{L}_{p,m,S}) =
\frac{1}{p(1 - D)} \mathrm{Re}(\mathrm{res}(\zeta_{p,m,|S|}; D))$. -/
theorem avgMinkowskiContent_eq_mul_residue_re (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    (((p ^ m : ℝ) / (S.card : ℝ) - 1) /
      ((p : ℝ) * (m : ℝ) *
        (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ))) =
      (1 / ((p : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim))) *
        (TauCeti.Contour.residue (digitSubsetZeta p m S.card)
          ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ)).re := by
  have hc := congrArg Complex.re (avgMinkowskiContent_coe_eq_mul_residue p m S hS_ne hS_lt)
  let r_pre : ℝ := 1 / ((p : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim))
  have hcast :
      (1 / ((p : ℂ) * (1 - ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ)))) =
        (r_pre : ℂ) := by dsimp [r_pre]; push_cast; rfl
  rwa [Complex.ofReal_re, hcast, Complex.re_ofReal_mul] at hc

/-- Average Minkowski content of the $p$-adic Cantor string $\mathcal{CS}_p$ for every odd prime
$p > 2$: $\mathcal{M}_{\mathrm{av}}(\mathcal{CS}_p) = \frac{p - 1}{(p + p^2)\log(2p / (p + 1))}$. -/
theorem hasAvgMinkowskiContent_cantorString_of_two_lt (hp2 : 2 < p) :
    (cantorString p).HasAvgMinkowskiContent
      (((p : ℝ) - 1) / (((p : ℝ) + (p : ℝ) ^ 2) * Real.log (2 * (p : ℝ) / ((p : ℝ) + 1)))) := by
  have h := hasAvgMinkowskiContent_digitSubsetString p 1 (cantorDigitSet p)
    (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p)
  rw [← cantorString_def, minkowskiDim_cantorString_of_two_lt_aux p hp2,
    card_cantorDigitSet_of_two_lt p hp2, odd_prime_half_cast p hp2] at h
  have hp_pos : (0 : ℝ) < (p : ℝ) := prime_pos_real_w p
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (prime_one_lt_real_w p)
  have hlog_eq : (1 - Real.log (((p : ℝ) + 1) / 2) / Real.log (p : ℝ)) * Real.log (p : ℝ) =
      Real.log (2 * (p : ℝ) / ((p : ℝ) + 1)) := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hlogp_pos.ne',
      ← Real.log_div hp_pos.ne' (by positivity)]; congr 1; field_simp
  have hlog2_pos : 0 < Real.log (2 * (p : ℝ) / ((p : ℝ) + 1)) :=
    Real.log_pos ((one_lt_div hp1_pos).mpr (by linarith [prime_one_lt_real_w p]))
  have hval_eq :
      ((p : ℝ) ^ (1 : ℕ) / (((p : ℝ) + 1) / 2) - 1) /
          ((p : ℝ) * ((1 : ℕ) : ℝ) * (1 - Real.log (((p : ℝ) + 1) / 2) / Real.log (p : ℝ)) *
            Real.log (p : ℝ)) =
        ((p : ℝ) - 1) / (((p : ℝ) + (p : ℝ) ^ 2) * Real.log (2 * (p : ℝ) / ((p : ℝ) + 1))) := by
    rw [pow_one, Nat.cast_one, mul_one, mul_assoc (p : ℝ), hlog_eq]
    field_simp [hp1_pos.ne', hlog2_pos.ne', hp_pos.ne']; ring
  rwa [hval_eq] at h

end TubeVolumeAndContent

/-! ### Explicit Geometric-Wave Fractal Tube Formulas via Symmetric Dini Fourier Series -/

section GeometricWaves

variable (p m : ℕ) [hp : Fact p.Prime]

/-- The $n$-th complex geometric-wave mode ($n \in \mathbb{Z}$) in the fractal tube expansion of
`digitSubsetString p m S hS_ne hS_lt` at scale $\varepsilon \in \mathbb{R}$. -/
noncomputable def digitSubsetWaveTerm (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) (ε : ℝ) (n : ℤ) : ℂ :=
  let D := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  let p_osc := 2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))
  ((((p : ℝ) ^ ((m : ℝ) * (1 - D)) - 1) / ((p : ℝ) * Real.log ((p : ℝ) ^ m)) *
    ε ^ (1 - D) : ℝ) : ℂ) *
    ((Real.cos ((n : ℝ) * p_osc * Real.log ε) : ℂ) -
      Complex.I * (Real.sin ((n : ℝ) * p_osc * Real.log ε) : ℂ)) /
    ((1 - (D : ℂ)) - Complex.I * (n : ℂ) * (p_osc : ℂ))

theorem digitSubsetWaveTerm_def (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) (ε : ℝ) (n : ℤ) :
    digitSubsetWaveTerm p m S hS_ne hS_lt ε n =
      let D := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
      let p_osc := 2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))
      ((((p : ℝ) ^ ((m : ℝ) * (1 - D)) - 1) / ((p : ℝ) * Real.log ((p : ℝ) ^ m)) *
        ε ^ (1 - D) : ℝ) : ℂ) *
        ((Real.cos ((n : ℝ) * p_osc * Real.log ε) : ℂ) -
          Complex.I * (Real.sin ((n : ℝ) * p_osc * Real.log ε) : ℂ)) /
        ((1 - (D : ℂ)) - Complex.I * (n : ℂ) * (p_osc : ℂ)) := rfl

/-- Residue-mode identity for `digitSubsetWaveTerm`: for $\varepsilon > 0$ and $n \in \mathbb{Z}$,
the $n$-th geometric-wave mode equals
$\frac{\mathrm{res}(\zeta_{p,m,|S|}; \omega_n)}{p} \frac{\varepsilon^{1 - \omega_n}}{1 - \omega_n}$
at $\omega_n = D + i n \mathbf{p}$. -/
theorem digitSubsetWaveTerm_eq_residue_mul (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) {ε : ℝ} (hε : 0 < ε) (n : ℤ) :
    digitSubsetWaveTerm p m S hS_ne hS_lt ε n =
      (TauCeti.Contour.residue (digitSubsetZeta p m S.card)
        (((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ) +
          Complex.I * (n : ℂ) * ((2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) /
        (p : ℂ)) *
      ((ε : ℂ) ^ (1 - (((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ) +
          Complex.I * (n : ℂ) * ((2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))) /
        (1 - (((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ) +
          Complex.I * (n : ℂ) * ((2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)))) := by
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  let p_osc : ℝ := 2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))
  let ω : ℂ := (D : ℂ) + Complex.I * (n : ℂ) * (p_osc : ℂ)
  rw [residue_digitSubsetZeta_mode_aux p m S hS_ne hS_lt n, digitSubsetWaveTerm_def]; dsimp only
  have hcpow : (ε : ℂ) ^ (1 - ω) = ((ε ^ (1 - D) : ℝ) : ℂ) *
      ((Real.cos ((n : ℝ) * p_osc * Real.log ε) : ℂ) -
        Complex.I * (Real.sin ((n : ℝ) * p_osc * Real.log ε) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne'), ← Complex.ofReal_log hε.le,
      show (Real.log ε : ℂ) * (1 - ω) = (((1 - D) * Real.log ε : ℝ) : ℂ) +
        ((-(n : ℝ) * p_osc * Real.log ε : ℝ) : ℂ) * Complex.I by dsimp [ω]; push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show (1 - D) * Real.log ε = Real.log ε * (1 - D) by ring, ← Real.rpow_def_of_pos hε,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -(n : ℝ) * p_osc * Real.log ε = -((n : ℝ) * p_osc * Real.log ε) by ring,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  change (((((p : ℝ) ^ ((m : ℝ) * (1 - D)) - 1) / ((p : ℝ) * Real.log ((p : ℝ) ^ m)) *
      ε ^ (1 - D) : ℝ) : ℂ) *
    ((Real.cos ((n : ℝ) * p_osc * Real.log ε) : ℂ) -
      Complex.I * (Real.sin ((n : ℝ) * p_osc * Real.log ε) : ℂ)) /
    ((1 - (D : ℂ)) - Complex.I * (n : ℂ) * (p_osc : ℂ))) =
    (((((p ^ m : ℝ) / (S.card : ℝ) - 1 : ℝ) : ℂ) / (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) /
      (p : ℂ)) * ((ε : ℂ) ^ (1 - ω) / (1 - ω))
  rw [hcpow, p_rpow_mul_one_sub_minkowskiDim_aux p m S hS_ne hS_lt, Real.log_pow,
    show (1 : ℂ) - ω = (1 - (D : ℂ)) - Complex.I * (n : ℂ) * (p_osc : ℂ) by dsimp [ω]; ring]
  push_cast; ring

/-- For every $\varepsilon > 0$, the geometric-wave mode family
$n \mapsto \mathrm{digitSubsetWaveTerm}\ p\ m\ S\ \mathrm{hS\_ne}\ \mathrm{hS\_lt}\ \varepsilon\ n$
is not unconditionally summable over $\mathbb{Z}$. -/
theorem not_summable_digitSubsetWaveTerm (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) {ε : ℝ} (hε : 0 < ε) :
    ¬ Summable (fun n : ℤ ↦ digitSubsetWaveTerm p m S hS_ne hS_lt ε n) := by
  intro hsum
  obtain ⟨_, _, _, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  have hD_nonneg : 0 ≤ D :=
    (isFractalString_digitSubsetString p m S hS_ne hS_lt).minkowskiDim_nonneg
  have hD_lt1 : D < 1 := minkowskiDim_digitSubsetString_lt_one p m S hS_ne hS_lt
  let p_osc : ℝ := 2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))
  have hp_osc_pos : 0 < p_osc := div_pos (by positivity [Real.pi_pos]) hlam_pos
  let A : ℝ := ((p : ℝ) ^ ((m : ℝ) * (1 - D)) - 1) / ((p : ℝ) * Real.log ((p : ℝ) ^ m)) *
    ε ^ (1 - D)
  have hA_pos : 0 < A := by
    dsimp [A]; rw [p_rpow_mul_one_sub_minkowskiDim_aux p m S hS_ne hS_lt, Real.log_pow]
    have hgt1 : 1 < (p ^ m : ℝ) / (S.card : ℝ) :=
      (one_lt_div (Nat.cast_pos.mpr hS_ne.card_pos)).mpr (by exact_mod_cast hS_lt)
    exact mul_pos (div_pos (by linarith) (mul_pos (prime_pos_real_w p) hlam_pos))
      (Real.rpow_pos_of_pos hε _)
  have hsum_nat : Summable (fun k : ℕ ↦ ‖digitSubsetWaveTerm p m S hS_ne hS_lt ε (k : ℤ)‖) :=
    summable_norm_iff.mpr (hsum.comp_injective Nat.cast_injective)
  have hbound (k : ℕ) :
      (A / (1 + p_osc)) * (k : ℝ)⁻¹ ≤ ‖digitSubsetWaveTerm p m S hS_ne hS_lt ε (k : ℤ)‖ := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [digitSubsetWaveTerm_def]; dsimp only
      let θ : ℝ := ((k : ℤ) : ℝ) * p_osc * Real.log ε
      have hrot_norm : ‖(Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)‖ = 1 := by
        rw [show (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) =
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
              Real.sin_neg]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      let den : ℂ := (1 - (D : ℂ)) - Complex.I * ((k : ℤ) : ℂ) * (p_osc : ℂ)
      have hden_pos : 0 < ‖den‖ := norm_pos_iff.mpr fun h0 ↦ by
        have hre : den.re = 1 - D := by dsimp [den]; simp
        rw [h0, Complex.zero_re] at hre; linarith
      have hden_le : ‖den‖ ≤ (1 + p_osc) * (k : ℝ) := by
        calc ‖den‖
            ≤ ‖(1 : ℂ) - (D : ℂ)‖ + ‖Complex.I * ((k : ℤ) : ℂ) * (p_osc : ℂ)‖ := norm_sub_le _ _
          _ = |1 - D| + (k : ℝ) * p_osc := by
              rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                norm_mul, norm_mul, Complex.norm_I, one_mul, Int.cast_natCast, Complex.norm_natCast,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_osc_pos]
          _ = (1 - D) + (k : ℝ) * p_osc := by rw [abs_of_pos (by linarith)]
          _ ≤ (1 + p_osc) * (k : ℝ) := by linarith
      change (A / (1 + p_osc)) * (k : ℝ)⁻¹ ≤
        ‖(A : ℂ) * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) / den‖
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA_pos, hrot_norm,
        mul_one, ← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left hA_pos.le hden_pos hden_le
  have hharm : Summable (fun k : ℕ ↦ (A / (1 + p_osc)) * (k : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hsum_nat
  exact Real.not_summable_natCast_inv
    ((summable_mul_left_iff (div_pos hA_pos (by positivity)).ne').mp hharm)

private noncomputable def waveScaleProfile (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) (y : Fin 1 → ℝ) : ℂ :=
  let D := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  (((p : ℝ)⁻¹ * Real.exp ((m : ℝ) * (1 - D) * Real.log (p : ℝ) * Int.fract (y 0)) : ℝ) : ℂ)

private lemma isZPeriodic_waveScaleProfile (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) :
    FourierSeries.IsZPeriodic (waveScaleProfile p m S hS_ne hS_lt) := fun y k ↦ by
  simp [waveScaleProfile]

private lemma intervalIntegrable_waveScaleProfile (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) :
    IntervalIntegrable (fun y : ℝ ↦ waveScaleProfile p m S hS_ne hS_lt (fun _ ↦ y))
      volume 0 1 := by
  let D := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  let α : ℝ := (m : ℝ) * (1 - D) * Real.log (p : ℝ)
  have hcont : Continuous (fun y : ℝ ↦ (((p : ℝ)⁻¹ * Real.exp (α * y) : ℝ) : ℂ)) := by fun_prop
  refine (hcont.intervalIntegrable 0 1).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1 hy
  rw [Set.uIoc_of_le zero_le_one] at hy
  simp only [waveScaleProfile, Int.fract_eq_self.mpr ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩, α, D]

private lemma fourierCoeff_waveScaleProfile (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty)
    (hS_lt : S.card < p ^ m) (n : ℤ) :
    (∫ y in (0 : ℝ)..1,
      waveScaleProfile p m S hS_ne hS_lt (fun _ ↦ y) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ))) =
      ((((p : ℝ) ^ ((m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim)) - 1) /
        ((p : ℝ) * Real.log ((p : ℝ) ^ m)) : ℝ) : ℂ) /
      ((1 - ((digitSubsetString p m S hS_ne hS_lt).minkowskiDim : ℂ)) -
        Complex.I * (n : ℂ) * ((2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) := by
  obtain ⟨_, hm_pos, hlogp, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  let D : ℝ := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  have hD_lt1 : D < 1 := minkowskiDim_digitSubsetString_lt_one p m S hS_ne hS_lt
  let lam : ℝ := (m : ℝ) * Real.log (p : ℝ)
  let α : ℝ := (m : ℝ) * (1 - D) * Real.log (p : ℝ)
  have hα_pos : 0 < α := mul_pos (mul_pos hm_pos (sub_pos.mpr hD_lt1)) hlogp
  let β : ℂ := (α : ℂ) - 2 * Real.pi * Complex.I * (n : ℂ)
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    have hre : β.re = α := by dsimp [β]; simp
    rw [h0, Complex.zero_re] at hre; linarith
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let g : ℝ → ℂ := fun y ↦ (p : ℂ)⁻¹ * Complex.exp (β * (y : ℂ))
  have hae : ∀ᵐ y : ℝ ∂volume, y ∈ Set.uIoc (0 : ℝ) 1 →
      waveScaleProfile p m S hS_ne hS_lt (fun _ ↦ y) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) = g y := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1 hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    simp only [waveScaleProfile, Int.fract_eq_self.mpr ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩, g]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_exp,
      mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [β, α]; push_cast; ring
  rw [intervalIntegral.integral_congr_ae hae]
  let G : ℝ → ℂ := fun y ↦ ((p : ℂ) * β)⁻¹ * Complex.exp (β * (y : ℂ))
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g y) y := fun y _ ↦ by
    have hd_lin : HasDerivAt (fun z : ℝ ↦ β * (z : ℂ)) β y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul β
    refine (hd_lin.cexp.const_mul ((p : ℂ) * β)⁻¹).congr_deriv ?_
    dsimp [g]; field_simp [hp_ne, hβ_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by dsimp [g]; fun_prop) 0 1)]
  have hexp_β : Complex.exp β = (((p : ℝ) ^ ((m : ℝ) * (1 - D)) : ℝ) : ℂ) := by
    have hsplit : β = (α : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [β]; rw [Int.cast_neg]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp]
    congr 1; rw [Real.rpow_def_of_pos (prime_pos_real_w p)]; dsimp [α]; ring_nf
  have hβ_fac : β = (lam : ℂ) *
      ((1 - (D : ℂ)) - Complex.I * (n : ℂ) * ((2 * Real.pi / lam : ℝ) : ℂ)) := by
    have hdiv : (lam : ℂ) * ((2 * Real.pi / lam : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
      push_cast; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
    have hα_eq : (α : ℂ) = (lam : ℂ) * (1 - (D : ℂ)) := by dsimp [α, lam]; push_cast; ring
    dsimp [β]; rw [hα_eq]; linear_combination (Complex.I * (n : ℂ)) * hdiv
  dsimp [G]
  simp only [mul_one, mul_zero, Complex.exp_zero]
  rw [hexp_β, hβ_fac, Real.log_pow]
  have hden2_ne : ((1 - (D : ℂ)) -
      Complex.I * (n : ℂ) * ((2 * Real.pi / lam : ℝ) : ℂ)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hβ_fac; exact hβ_ne hβ_fac
  have hlam_ne : (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  dsimp only [lam, D] at hden2_ne ⊢
  push_cast at hlam_ne ⊢; field_simp [hp_ne, hlam_ne, hden2_ne]

private lemma sum_digitSubsetWaveTerm_eq_mul_fourierPartialSum (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {ε : ℝ} (K : ℕ) :
    (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), digitSubsetWaveTerm p m S hS_ne hS_lt ε n) =
      ((ε ^ (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) : ℝ) : ℂ) *
        FourierSeries.fourierPartialSum (waveScaleProfile p m S hS_ne hS_lt)
          (FourierSeries.symmFreqBox K)
          (fun _ ↦ -Real.log ε / ((m : ℝ) * Real.log (p : ℝ))) := by
  obtain ⟨_, _, _, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  have hinj : Set.InjOn (fun (n : ℤ) (_ : Fin 1) ↦ n)
      (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ) := fun _ _ _ _ h ↦ congrFun h 0
  rw [FourierSeries.fourierPartialSum_def, FourierSeries.symmFreqBox_def, Finset.sum_image hinj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fourierCoeff_waveScaleProfile p m S hS_ne hS_lt n, digitSubsetWaveTerm_def]
  let p_osc : ℝ := 2 * Real.pi / ((m : ℝ) * Real.log (p : ℝ))
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) *
      ((-Real.log ε / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ)) =
      (Real.cos ((n : ℝ) * p_osc * Real.log ε) : ℂ) -
        Complex.I * (Real.sin ((n : ℝ) * p_osc * Real.log ε) : ℂ) := by
    have hlam_c : (((m : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    have harg : 2 * Real.pi * Complex.I * (n : ℂ) *
        ((-Real.log ε / ((m : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ) =
        ((-((n : ℝ) * p_osc * Real.log ε) : ℝ) : ℂ) * Complex.I := by
      dsimp [p_osc]; push_cast at hlam_c ⊢; field_simp [hlam_c]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [hexp]; dsimp only [p_osc]; push_cast; ring

private lemma intervalIntegrable_exp_sub_one_div_c (c δ : ℝ) (hδ : 0 < δ) :
    IntervalIntegrable (fun t : ℝ ↦ ((Real.exp (c * t) - 1 : ℝ) : ℂ) / (t : ℂ)) volume 0 δ := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then c else (Real.exp (c * t) - 1) / t
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ by
    by_cases ht : t = 0
    · subst ht; rw [continuousAt_iff_punctured_nhds]
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (c * x)) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
      rw [show g 0 = c by simp [g]]
      refine hd.tendsto_slope_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
      dsimp [g]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx, div_eq_inv_mul]; simp
    · have hcexp : Continuous (fun x : ℝ ↦ Real.exp (c * x)) := by fun_prop
      exact ((hcexp.continuousAt.sub continuousAt_const).div
        continuousAt_id ht).congr (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds ht) fun x hx ↦ by
          dsimp [g]; exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx).symm)
  refine ((Complex.continuous_ofReal.comp hcont).intervalIntegrable 0 δ).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hδ.le] at ht
  dsimp [g]; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.1.ne', Complex.ofReal_div]

private lemma satisfiesSymmetricDini_waveScaleProfile_of_fract_mem_Ioo
    (S : Finset (Fin (p ^ m))) (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m)
    {x : Fin 1 → ℝ} (hfr : Int.fract (x 0) ∈ Set.Ioo (0 : ℝ) 1) :
    FourierSeries.SatisfiesSymmetricDini (waveScaleProfile p m S hS_ne hS_lt) x
      (waveScaleProfile p m S hS_ne hS_lt x) := by
  let D := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  let α : ℝ := (m : ℝ) * (1 - D) * Real.log (p : ℝ)
  let y₀ : ℝ := Int.fract (x 0)
  let δ : ℝ := min y₀ (1 - y₀) / 2
  have hmin : 0 < min y₀ (1 - y₀) := lt_min hfr.1 (sub_pos.mpr hfr.2)
  have hδ : 0 < δ := half_pos hmin
  refine ⟨δ, hδ, ?_⟩
  let C_pre : ℂ := (((p : ℝ)⁻¹ * Real.exp (α * y₀) : ℝ) : ℂ)
  refine (((intervalIntegrable_exp_sub_one_div_c α δ hδ).add
    (intervalIntegrable_exp_sub_one_div_c (-α) δ hδ)).const_mul C_pre).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hδ.le] at ht
  have ht_pos : 0 < t := ht.1
  have ht_lt_y : t < y₀ :=
    ht.2.trans_lt ((half_lt_self hmin).trans_le (min_le_left _ _))
  have ht_lt_1y : t < 1 - y₀ :=
    ht.2.trans_lt ((half_lt_self hmin).trans_le (min_le_right _ _))
  have hx_decomp : x 0 = y₀ + (⌊x 0⌋ : ℝ) := (Int.fract_add_floor (x 0)).symm
  have hfr_plus : Int.fract (x 0 + t) = y₀ + t := by
    rw [hx_decomp, show y₀ + (⌊x 0⌋ : ℝ) + t = (y₀ + t) + (⌊x 0⌋ : ℝ) by ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hfr.1], by linarith⟩]
  have hfr_minus : Int.fract (x 0 - t) = y₀ - t := by
    rw [hx_decomp, show y₀ + (⌊x 0⌋ : ℝ) - t = (y₀ - t) + (⌊x 0⌋ : ℝ) by ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith [hfr.2]⟩]
  dsimp only [waveScaleProfile, C_pre, α, D, y₀] at hfr_plus hfr_minus ⊢
  rw [hfr_plus, hfr_minus,
    show (m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ) *
        (Int.fract (x 0) + t) =
      (m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ) *
        Int.fract (x 0) +
      (m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ) * t
        by ring,
    show (m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ) *
        (Int.fract (x 0) - t) =
      (m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ) *
        Int.fract (x 0) +
      (-((m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) *
        Real.log (p : ℝ)) * t) by ring,
    Real.exp_add, Real.exp_add]
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  push_cast; field_simp [ht_c]; ring

private lemma satisfiesSymmetricDini_waveScaleProfile_natCast (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (N : ℕ) :
    FourierSeries.SatisfiesSymmetricDini (waveScaleProfile p m S hS_ne hS_lt) (fun _ ↦ (N : ℝ))
      ((((1 + (p ^ m : ℝ) / (S.card : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ)) := by
  let D := (digitSubsetString p m S hS_ne hS_lt).minkowskiDim
  let α : ℝ := (m : ℝ) * (1 - D) * Real.log (p : ℝ)
  have hexp_α : Real.exp α = (p ^ m : ℝ) / (S.card : ℝ) := by
    rw [← p_rpow_mul_one_sub_minkowskiDim_aux p m S hS_ne hS_lt,
      Real.rpow_def_of_pos (prime_pos_real_w p)]
    dsimp [α, D]; ring_nf
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨1 / 2, hδ, ?_⟩
  refine ((((intervalIntegrable_exp_sub_one_div_c α (1 / 2) hδ).const_mul (((p : ℝ)⁻¹ : ℝ) : ℂ)).add
    ((intervalIntegrable_exp_sub_one_div_c (-α) (1 / 2) hδ).const_mul
      ((((p : ℝ)⁻¹ * Real.exp α : ℝ) : ℂ))))).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le hδ.le] at ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := by linarith [ht.2]
  have hfr_plus : Int.fract ((N : ℝ) + t) = t := by
    rw [Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨ht0.le, ht1⟩]
  have hfr_minus : Int.fract ((N : ℝ) - t) = 1 - t := by
    rw [show (N : ℝ) - t = (1 - t) + (N : ℝ) - 1 by ring, Int.fract_sub_one,
      Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  rw [← hexp_α]; dsimp only [waveScaleProfile, α, D]
  rw [hfr_plus, hfr_minus,
    show (m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ) *
        (1 - t) =
      (m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) * Real.log (p : ℝ) +
      (-((m : ℝ) * (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) *
        Real.log (p : ℝ)) * t) by ring,
    Real.exp_add]
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  push_cast; field_simp [ht_c, hp_ne]; ring

/-- Explicit geometric-wave fractal tube formula for `digitSubsetString p m S hS_ne hS_lt`:
for every $\varepsilon \in (0, 1)$ that is not a discrete jump scale $p^{-N m}$ ($N \in
\mathbb{N}$), the symmetric partial sums $\sum_{n = -K}^K \mathrm{digitSubsetWaveTerm}(\varepsilon,
n)$ converge to $V_{\mathcal{L}}(\varepsilon)$ as $K \to \infty$. -/
theorem tendsto_sum_digitSubsetWaveTerm_of_ne_pow (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ N : ℕ, ε ≠ ((p : ℝ) ^ (-(m : ℤ))) ^ N) :
    Tendsto (fun K : ℕ ↦
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), digitSubsetWaveTerm p m S hS_ne hS_lt ε n)
      atTop (𝓝 (((digitSubsetString p m S hS_ne hS_lt).tubeVolume ε : ℝ) : ℂ)) := by
  obtain ⟨_, _, _, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  obtain ⟨hr0, _⟩ := r_pos_lt_one_aux p m hS_ne hS_lt
  let L := digitSubsetString p m S hS_ne hS_lt
  let D : ℝ := L.minkowskiDim
  let lam : ℝ := (m : ℝ) * Real.log (p : ℝ)
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  have hlog_r : Real.log r = -lam := by dsimp [r, lam]; rw [Real.log_zpow]; push_cast; ring
  let x₀ : ℝ := -Real.log ε / lam
  have hx₀_pos : 0 < x₀ := div_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2)) hlam_pos
  let N : ℕ := ⌊x₀⌋₊
  have hN_le : (N : ℝ) ≤ x₀ := Nat.floor_le hx₀_pos.le
  have hx₀_lt_N1 : x₀ < (N : ℝ) + 1 := Nat.lt_floor_add_one x₀
  have hN_floor : ⌊x₀⌋ = (N : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hN_le, by exact_mod_cast hx₀_lt_N1⟩
  have hN_lt : (N : ℝ) < x₀ := lt_of_le_of_ne hN_le fun heq ↦ hne N <| by
    have hlog_eq : Real.log ε = Real.log (r ^ N) := by
      rw [Real.log_pow, hlog_r]
      have := (div_eq_iff hlam_pos.ne').mp heq.symm; linarith
    rw [← Real.exp_log hε.1, hlog_eq, Real.exp_log (pow_pos hr0 N)]
  have hfr_mem : Int.fract x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Int.fract, hN_floor, Int.cast_natCast]; exact ⟨by linarith, by linarith⟩
  have hε_Ioc : ε ∈ Set.Ioc (r ^ (N + 1)) (r ^ N) :=
    ⟨by
      rw [← Real.exp_log (pow_pos hr0 (N + 1)), ← Real.exp_log hε.1, Real.log_pow, hlog_r]
      have := (div_lt_iff₀ hlam_pos).mp hx₀_lt_N1
      exact Real.exp_lt_exp.mpr (by push_cast; linarith),
     by
      rw [← Real.exp_log hε.1, ← Real.exp_log (pow_pos hr0 N), Real.log_pow, hlog_r]
      have := (le_div_iff₀ hlam_pos).mp hN_le
      exact Real.exp_le_exp.mpr (by linarith)⟩
  let x : Fin 1 → ℝ := fun _ ↦ x₀
  have hfour := FourierSeries.tendsto_fourierPartialSum_symmFreqBox_of_satisfiesSymmetricDini
    (isZPeriodic_waveScaleProfile p m S hS_ne hS_lt)
    (intervalIntegrable_waveScaleProfile p m S hS_ne hS_lt)
    (satisfiesSymmetricDini_waveScaleProfile_of_fract_mem_Ioo p m S hS_ne hS_lt (x := x) hfr_mem)
  have hmul := (hfour.const_mul ((ε ^ (1 - D) : ℝ) : ℂ)).congr fun K ↦
    (sum_digitSubsetWaveTerm_eq_mul_fourierPartialSum p m S hS_ne hS_lt K).symm
  have hlim_eq : ((ε ^ (1 - D) : ℝ) : ℂ) * waveScaleProfile p m S hS_ne hS_lt x =
      ((L.tubeVolume ε : ℝ) : ℂ) := by
    dsimp only [waveScaleProfile, x]
    rw [Int.fract, hN_floor, Int.cast_natCast, ← Complex.ofReal_mul,
      tubeVolume_digitSubsetString_of_mem_Ioc p m S hS_ne hS_lt N hε_Ioc]
    congr 1
    have h1 : (m : ℝ) * (1 - D) * Real.log (p : ℝ) * x₀ = Real.log ε * (-(1 - D)) := by
      dsimp [x₀, lam]; field_simp [hlam_pos.ne']
    have h2 : Real.exp (-((m : ℝ) * (1 - D) * Real.log (p : ℝ))) =
        (S.card : ℝ) / (p ^ m : ℝ) := by
      have hexp :
          Real.exp ((m : ℝ) * (1 - D) * Real.log (p : ℝ)) = (p ^ m : ℝ) / (S.card : ℝ) := by
        rw [← p_rpow_mul_one_sub_minkowskiDim_aux p m S hS_ne hS_lt,
          Real.rpow_def_of_pos (prime_pos_real_w p)]
        dsimp [D, L]; ring_nf
      rw [Real.exp_neg, hexp, inv_div]
    have hexp_val : Real.exp ((m : ℝ) * (1 - D) * Real.log (p : ℝ) * (x₀ - (N : ℝ))) =
        ε ^ (-(1 - D)) * (((S.card : ℝ) / (p ^ m : ℝ)) ^ N) := by
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, h1, ← Real.rpow_def_of_pos hε.1,
        show -((m : ℝ) * (1 - D) * Real.log (p : ℝ) * (N : ℝ)) =
          (N : ℝ) * (-((m : ℝ) * (1 - D) * Real.log (p : ℝ))) by ring,
        Real.exp_nat_mul, h2]
    dsimp only [D, L] at hexp_val ⊢
    rw [hexp_val]
    have hrpow_mul :
        ε ^ (1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim) *
          ε ^ (-(1 - (digitSubsetString p m S hS_ne hS_lt).minkowskiDim)) = 1 := by
      rw [← Real.rpow_add hε.1, add_neg_cancel, Real.rpow_zero]
    linear_combination ((((S.card : ℝ) / (p ^ m : ℝ)) ^ N) / (p : ℝ)) * hrpow_mul
  rwa [hlim_eq] at hmul

/-- Explicit geometric-wave fractal tube formula for the odd-prime $p$-adic Cantor string
$\mathcal{CS}_p$ ($p > 2$): for every $\varepsilon \in (0, 1)$ with
$\varepsilon \neq p^{-N}$ for all $N \in \mathbb{N}$, the symmetric wave partial sums converge to
$V_{\mathcal{CS}_p}(\varepsilon)$. -/
theorem tendsto_waveSeries_cantorString_of_two_lt (hp2 : 2 < p) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hne : ∀ N : ℕ, ε ≠ ((p : ℝ)⁻¹) ^ N) :
    Tendsto (fun K : ℕ ↦
      ((((p : ℝ) - 1) / (((p : ℝ) + (p : ℝ) ^ 2) * Real.log (p : ℝ)) *
        ε ^ (1 - (cantorString p).minkowskiDim) : ℝ) : ℂ) *
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ((Real.cos ((n : ℝ) * (2 * Real.pi / Real.log (p : ℝ)) * Real.log ε) : ℂ) -
          Complex.I * (Real.sin ((n : ℝ) * (2 * Real.pi / Real.log (p : ℝ)) * Real.log ε) : ℂ)) /
        ((1 - ((cantorString p).minkowskiDim : ℂ)) -
          Complex.I * (n : ℂ) * ((2 * Real.pi / Real.log (p : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (((cantorString p).tubeVolume ε : ℝ) : ℂ)) := by
  have htend := tendsto_sum_digitSubsetWaveTerm_of_ne_pow p 1 (cantorDigitSet p)
    (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p) hε (by simpa [zpow_neg_one] using hne)
  rw [← cantorString_def] at htend
  have hpre :
      (((p : ℝ) ^ (((1 : ℕ) : ℝ) * (1 - (cantorString p).minkowskiDim)) - 1) /
        ((p : ℝ) * Real.log ((p : ℝ) ^ (1 : ℕ)))) =
        ((p : ℝ) - 1) / (((p : ℝ) + (p : ℝ) ^ 2) * Real.log (p : ℝ)) := by
    rw [cantorString_def, p_rpow_mul_one_sub_minkowskiDim_aux p 1 (cantorDigitSet p)
      (nonempty_cantorDigitSet p) (card_cantorDigitSet_lt p),
      card_cantorDigitSet_of_two_lt p hp2, odd_prime_half_cast p hp2, pow_one]
    have hp_ne : (p : ℝ) ≠ 0 := (prime_pos_real_w p).ne'
    have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity [prime_pos_real_w p]
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (prime_one_lt_real_w p)).ne'
    field_simp [hp_ne, hp1_ne, hlog_ne]; ring
  refine htend.congr fun K ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [digitSubsetWaveTerm_def]; dsimp only
  rw [← cantorString_def, hpre]
  simp [mul_div_assoc]

private lemma jumpScale_mem_Ioc_aux {S : Finset (Fin (p ^ m))}
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (N : ℕ) :
    ((p : ℝ) ^ (-(m : ℤ))) ^ N ∈
      Set.Ioc (((p : ℝ) ^ (-(m : ℤ))) ^ (N + 1)) (((p : ℝ) ^ (-(m : ℤ))) ^ N) := by
  obtain ⟨hr0, hr1⟩ := r_pos_lt_one_aux p m hS_ne hS_lt
  exact ⟨pow_lt_pow_right_of_lt_one₀ hr0 hr1 (Nat.lt_succ_self N), le_rfl⟩

/-- At every discrete jump scale $\varepsilon = p^{-N m}$ ($N \in \mathbb{N}$), the symmetric
geometric-wave partial sums of `digitSubsetString p m S hS_ne hS_lt` converge to the jump midpoint
$\frac{1 + p^m / |S|}{2} V_{\mathcal{L}}(p^{-N m})$. -/
theorem tendsto_sum_digitSubsetWaveTerm_of_eq_pow (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (N : ℕ) :
    Tendsto (fun K : ℕ ↦
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        digitSubsetWaveTerm p m S hS_ne hS_lt (((p : ℝ) ^ (-(m : ℤ))) ^ N) n)
      atTop
      (𝓝 ((((1 + (p ^ m : ℝ) / (S.card : ℝ)) / 2) *
        (digitSubsetString p m S hS_ne hS_lt).tubeVolume
          (((p : ℝ) ^ (-(m : ℤ))) ^ N) : ℝ) : ℂ)) := by
  obtain ⟨_, _, _, hlam_pos⟩ := block_scale_pos_aux p m hS_ne hS_lt
  obtain ⟨hr0, _⟩ := r_pos_lt_one_aux p m hS_ne hS_lt
  let L := digitSubsetString p m S hS_ne hS_lt
  let D : ℝ := L.minkowskiDim
  let r : ℝ := (p : ℝ) ^ (-(m : ℤ))
  let ε : ℝ := r ^ N
  have hlog_scale : -Real.log ε / ((m : ℝ) * Real.log (p : ℝ)) = (N : ℝ) := by
    dsimp [ε, r]; rw [Real.log_pow, Real.log_zpow]
    push_cast; field_simp [hlam_pos.ne']
  have hfour := FourierSeries.tendsto_fourierPartialSum_symmFreqBox_of_satisfiesSymmetricDini
    (isZPeriodic_waveScaleProfile p m S hS_ne hS_lt)
    (intervalIntegrable_waveScaleProfile p m S hS_ne hS_lt)
    (satisfiesSymmetricDini_waveScaleProfile_natCast p m S hS_ne hS_lt N)
  have hmul : Tendsto (fun K : ℕ ↦
        ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), digitSubsetWaveTerm p m S hS_ne hS_lt ε n)
      atTop (𝓝 (((ε ^ (1 - D) : ℝ) : ℂ) *
        ((((1 + (p ^ m : ℝ) / (S.card : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ)))) :=
    (hfour.const_mul ((ε ^ (1 - D) : ℝ) : ℂ)).congr fun K ↦ by
      rw [← hlog_scale]
      exact (sum_digitSubsetWaveTerm_eq_mul_fourierPartialSum p m S hS_ne hS_lt K).symm
  have hε_rpow : ε ^ (1 - D) = ((S.card : ℝ) / (p ^ m : ℝ)) ^ N := by
    dsimp [ε]; rw [q_eq_r_rpow_one_sub_minkowskiDim_aux p m S hS_ne hS_lt,
      ← Real.rpow_natCast (r ^ (1 - D)) N, ← Real.rpow_mul hr0.le,
      mul_comm (1 - D) (N : ℝ), Real.rpow_mul hr0.le, Real.rpow_natCast]
  have hlim_eq :
      ((ε ^ (1 - D) : ℝ) : ℂ) * ((((1 + (p ^ m : ℝ) / (S.card : ℝ)) / (2 * (p : ℝ)) : ℝ) : ℂ)) =
        ((((1 + (p ^ m : ℝ) / (S.card : ℝ)) / 2) * L.tubeVolume ε : ℝ) : ℂ) := by
    rw [tubeVolume_digitSubsetString_of_mem_Ioc p m S hS_ne hS_lt N
      (jumpScale_mem_Ioc_aux p m hS_ne hS_lt N), hε_rpow]
    push_cast; ring
  dsimp only [L, ε, r] at hlim_eq hmul
  rwa [hlim_eq] at hmul

/-- At every discrete jump scale $\varepsilon = p^{-N m}$ ($N \in \mathbb{N}$), the symmetric
Fourier midpoint limit strictly exceeds the step-function inner-tube volume
$V_{\mathcal{L}}(p^{-N m})$. -/
theorem tubeVolume_lt_midpoint_of_eq_pow (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) (N : ℕ) :
    (digitSubsetString p m S hS_ne hS_lt).tubeVolume (((p : ℝ) ^ (-(m : ℤ))) ^ N) <
      ((1 + (p ^ m : ℝ) / (S.card : ℝ)) / 2) *
        (digitSubsetString p m S hS_ne hS_lt).tubeVolume (((p : ℝ) ^ (-(m : ℤ))) ^ N) := by
  have hv_pos : 0 < (digitSubsetString p m S hS_ne hS_lt).tubeVolume
      (((p : ℝ) ^ (-(m : ℤ))) ^ N) := by
    rw [tubeVolume_digitSubsetString_of_mem_Ioc p m S hS_ne hS_lt N
      (jumpScale_mem_Ioc_aux p m hS_ne hS_lt N)]
    exact div_pos (pow_pos (div_pos (Nat.cast_pos.mpr hS_ne.card_pos)
      (pow_pos (prime_pos_real_w p) m)) N) (prime_pos_real_w p)
  have hgt1 : 1 < (p ^ m : ℝ) / (S.card : ℝ) :=
    (one_lt_div (Nat.cast_pos.mpr hS_ne.card_pos)).mpr (by exact_mod_cast hS_lt)
  exact lt_mul_of_one_lt_left hv_pos (by linarith)

/-- Every jump scale $\varepsilon = p^{-N m}$ with $1 \le N$ lies strictly inside $(0, 1)$, tends to
$0$ as $N \to \infty$, and has symmetric geometric-wave partial sums that do not converge to
$V_{\mathcal{L}}(\varepsilon)$. -/
theorem not_tendsto_sum_digitSubsetWaveTerm_tubeVolume_of_eq_pow (S : Finset (Fin (p ^ m)))
    (hS_ne : S.Nonempty) (hS_lt : S.card < p ^ m) {N : ℕ} (hN : 1 ≤ N) :
    ((p : ℝ) ^ (-(m : ℤ))) ^ N ∈ Set.Ioo (0 : ℝ) 1 ∧
    ¬ Tendsto (fun K : ℕ ↦
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        digitSubsetWaveTerm p m S hS_ne hS_lt (((p : ℝ) ^ (-(m : ℤ))) ^ N) n)
      atTop
      (𝓝 (((digitSubsetString p m S hS_ne hS_lt).tubeVolume
        (((p : ℝ) ^ (-(m : ℤ))) ^ N) : ℝ) : ℂ)) := by
  obtain ⟨hr0, hr1⟩ := r_pos_lt_one_aux p m hS_ne hS_lt
  refine ⟨⟨pow_pos hr0 N, pow_lt_one₀ hr0.le hr1 (by omega)⟩, fun htend ↦ ?_⟩
  have hmid := tendsto_sum_digitSubsetWaveTerm_of_eq_pow p m S hS_ne hS_lt N
  have heq_r := Complex.ofReal_injective (tendsto_nhds_unique hmid htend)
  exact (tubeVolume_lt_midpoint_of_eq_pow p m S hS_ne hS_lt N).ne' heq_r

end GeometricWaves

end Papers.arxiv_2012_11535
