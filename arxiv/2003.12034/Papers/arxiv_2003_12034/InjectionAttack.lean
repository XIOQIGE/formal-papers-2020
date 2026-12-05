module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Mitev, Arsenia Chorti, E. Veronica
   Belmega, Martin Reed, "Man-in-the-Middle and Denial of Service Attacks in Wireless Secret Key
   Generation", arXiv:2003.12034 (v1), https://arxiv.org/abs/2003.12034. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Man-in-the-Middle Injection Attacks and QPSK Pilot Randomization

This module formalizes Section II (lines 109–199) and Fig. 1 of Mitev, Chorti, Belmega, and Reed
(`arXiv:2003.12034v1`), analyzing two-antenna null-space precoding injection attacks in wireless
secret key generation (W-SKG) and randomized QPSK pilot probing.

## Main declarations

- `Papers.arxiv_2003_12034.injectedSignal`, `Papers.arxiv_2003_12034.injectionPrecoding_eq_iff`:
  Fig. 1 and Eq. (1), showing that a two-antenna adversary Mallory achieves identical injected
  signals $\mathbf{H_A}^T\mathbf{P}X_J = \mathbf{H_B}^T\mathbf{P}X_J$ at Alice and Bob iff
  $P_1 = ((H_{B2} - H_{A2}) / (H_{A1} - H_{B1})) P_2$.
- `Papers.arxiv_2003_12034.injectionPrecoding_normSq_le_iff`,
  `Papers.arxiv_2003_12034.canonicalInjectionPrecoder`,
  `Papers.arxiv_2003_12034.errata_eq2_power_bound_violates_budget`: exact precoding transmit power
  bound $\|P_1\|^2 + \|P_2\|^2 \le \Gamma \iff \|P_2\| \le \sqrt{\Gamma} /
  \sqrt{1 + \|(H_{B2} - H_{A2}) / (H_{A1} - H_{B1})\|^2}$, construction of a budget-saturating
  precoder, and an explicit counterexample to the approximate bound in Eq. (2) (`main.tex:145-147`).
- `Papers.arxiv_2003_12034.cnLaw`: scalar circularly symmetric complex Gaussian distribution
  $\mathcal{CN}(0, v)$ induced from `TauCeti.Probability.properComplexGaussianMeasure`.
- `Papers.arxiv_2003_12034.qpskSymbol`, `Papers.arxiv_2003_12034.qpskLaw`: discrete uniform
  QPSK pilot constellation $\{\pm r \pm j r\}$ ($r = \sqrt{P/2}$) and its moments
  $\mathbb{E}[X] = 0$, $\mathbb{E}[\|X\|^2] = P$.
- `Papers.arxiv_2003_12034.lemma1_sharedRandomness_cnLaw`: Lemma 1 (`main.tex:175-193`),
  proving that the post-multiplied shared randomness $X Y H$ follows $\mathcal{CN}(0, P^2 \sigma^2)$
  when $X, Y$ are independent uniform QPSK pilots and $H \sim \mathcal{CN}(0, \sigma^2)$.
- `Papers.arxiv_2003_12034.qpsk_mul_injected_joint_ne_prod`,
  `Papers.arxiv_2003_12034.qpsk_mul_injected_not_indep`,
  `Papers.arxiv_2003_12034.localObsAlice_not_indep_injected`,
  `Papers.arxiv_2003_12034.localObs_not_indep_injected`,
  `Papers.arxiv_2003_12034.eq13_mutualInfo_pos`: formal refutation of Section II Eq. (13)
  (`main.tex:196-198`), showing for all $P > 0$, $\sigma^2 \ge 0$, $\sigma_J^2 > 0$, $\Gamma > 0$
  that $(XW, YW)$ is not independent circularly symmetric Gaussian and that the mutual information
  $I(\tilde{Z}_A, \tilde{Z}_B; W) = D_{\mathrm{KL}}(P_{(\tilde{Z}_A, \tilde{Z}_B), W} \Vert
  P_{(\tilde{Z}_A, \tilde{Z}_B)} \otimes P_W)$ is strictly positive.

## Source correspondence

Anchored to `main.tex` (`arXiv:2003.12034v1`, Section II,
lines 109–199):

- Fig. 1 (lines 115–133) & Eq. (1) (`main.tex:140-142`):
  `injectedSignal`, `injectionPrecoding_eq_iff`.
- Eq. (2) (`main.tex:144-147`): `precodingNormSq`, `injectionPrecoding_normSq_le_iff`,
  `canonicalInjectionPrecoder`, `errata_eq2_power_bound_violates_budget`.
- Eqs. (3)–(4) (`main.tex:153-154`) & Eqs. (6)–(8) (`main.tex:166-173`):
  `unrandomizedObsAlice`, `unrandomizedObsBob`, `randomizedObsAlice`,
  `localObsAlice`, `localObsBob`, `localObsAlice_expand`, `localObsBob_expand`.
- QPSK pilot moments (`main.tex:164`): `qpskSymbol`, `qpskLaw`, `qpskSymbol_normSq`,
  `integral_qpskLaw`, `integral_normSq_qpskLaw`.
- Lemma 1 (`main.tex:175-193`, proof Eqs. (9)–(12)): `qpsk_mul_cnLaw`,
  `lemma1_sharedRandomness_cnLaw`.
- Marginal laws and Eq. (13) refutation (`main.tex:196-198`):
  `qpsk_mul_injected_cnLaw`, `qpsk_mul_noise_cnLaw`, `qpsk_mul_injected_joint_ne_prod`,
  `qpsk_mul_injected_not_indep`, `randomizedPilotMeasure`, `localObsAlice_not_indep_injected`,
  `localObs_not_indep_injected`, `eq13_mutualInfo_pos`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

namespace Papers.arxiv_2003_12034

/-! ### Two-Antenna Injection Precoding (Fig. 1 and Eqs. (1)–(2)) -/

/-- Received injected signal $W = \mathbf{H}^T \mathbf{P} X_J = (H_1 P_1 + H_2 P_2) X_J$ at a
single-antenna legitimate node from Mallory's two-antenna precoded transmission
(Fig. 1 and Eq. (1) of `arXiv:2003.12034v1`). -/
@[expose] def injectedSignal (h1 h2 p1 p2 xJ : ℂ) : ℂ :=
  (h1 * p1 + h2 * p2) * xJ

/-- Total squared norm $\|P_1\|^2 + \|P_2\|^2$ of Mallory's two-antenna precoding vector
$\mathbf{P} = [P_1, P_2]^T$. -/
@[expose] noncomputable def precodingNormSq (p1 p2 : ℂ) : ℝ :=
  ‖p1‖ ^ 2 + ‖p2‖ ^ 2

/-- **Eq. (1) (`main.tex:140-142`) — Null-space injection precoding condition**: when
$H_{A1} \ne H_{B1}$ and Mallory's symbol $X_J \ne 0$, the injected signals at Alice and Bob
coincide ($\mathbf{H_A}^T \mathbf{P} X_J = \mathbf{H_B}^T \mathbf{P} X_J$) if and only if
$P_1 = \frac{H_{B2} - H_{A2}}{H_{A1} - H_{B1}} P_2$. -/
theorem injectionPrecoding_eq_iff {hA1 hA2 hB1 hB2 p1 p2 xJ : ℂ}
    (hh : hA1 ≠ hB1) (hxJ : xJ ≠ 0) :
    injectedSignal hA1 hA2 p1 p2 xJ = injectedSignal hB1 hB2 p1 p2 xJ ↔
      p1 = ((hB2 - hA2) / (hA1 - hB1)) * p2 := by
  have hdiff : hA1 - hB1 ≠ 0 := sub_ne_zero.mpr hh
  simp only [injectedSignal, mul_eq_mul_right_iff, hxJ, or_false]
  constructor
  · intro heq
    have hlin : (hA1 - hB1) * p1 = (hB2 - hA2) * p2 := by
      calc
        (hA1 - hB1) * p1 = (hA1 * p1 + hA2 * p2) - (hB1 * p1 + hB2 * p2) + (hB2 - hA2) * p2 := by
          ring
        _ = (hB2 - hA2) * p2 := by rw [heq, sub_self, zero_add]
    rw [div_mul_eq_mul_div, eq_div_iff hdiff, mul_comm p1]
    exact hlin
  · intro hp1
    rw [hp1]
    have h1 : hA1 * ((hB2 - hA2) / (hA1 - hB1) * p2) + hA2 * p2 =
        ((hA1 * (hB2 - hA2) + hA2 * (hA1 - hB1)) / (hA1 - hB1)) * p2 := by
      field_simp [hdiff]
    have h2 : hB1 * ((hB2 - hA2) / (hA1 - hB1) * p2) + hB2 * p2 =
        ((hB1 * (hB2 - hA2) + hB2 * (hA1 - hB1)) / (hA1 - hB1)) * p2 := by
      field_simp [hdiff]
    rw [h1, h2]
    congr 2
    ring

/-- **Corrected Eq. (2) (`main.tex:144-147`) — Exact precoding power bound**: under Eq. (1)
($P_1 = \frac{H_{B2} - H_{A2}}{H_{A1} - H_{B1}} P_2$) and $\Gamma \ge 0$, the total precoder
power $\|P_1\|^2 + \|P_2\|^2 \le \Gamma$ holds if and only if
$\|P_2\| \le \sqrt{\Gamma} / \sqrt{1 + \|(H_{B2} - H_{A2}) / (H_{A1} - H_{B1})\|^2}$. -/
theorem injectionPrecoding_normSq_le_iff {hA1 hA2 hB1 hB2 p2 : ℂ} {Γ : ℝ}
    (hΓ : 0 ≤ Γ) :
    let ratio := (hB2 - hA2) / (hA1 - hB1)
    precodingNormSq (ratio * p2) p2 ≤ Γ ↔
      ‖p2‖ ≤ Real.sqrt Γ / Real.sqrt (1 + ‖ratio‖ ^ 2) := by
  intro ratio
  have hden_pos : 0 < 1 + ‖ratio‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖ratio‖ ^ 2) := Real.sqrt_pos.mpr hden_pos
  have hnorm : precodingNormSq (ratio * p2) p2 = (1 + ‖ratio‖ ^ 2) * ‖p2‖ ^ 2 := by
    simp only [precodingNormSq, norm_mul, mul_pow]
    ring
  rw [hnorm, le_div_iff₀ hsqrt_pos]
  constructor
  · intro hle
    have hsq : (‖p2‖ * Real.sqrt (1 + ‖ratio‖ ^ 2)) ^ 2 ≤ (Real.sqrt Γ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt hΓ]
      linarith
    have hnonneg : 0 ≤ ‖p2‖ * Real.sqrt (1 + ‖ratio‖ ^ 2) := by positivity
    nlinarith [Real.sqrt_nonneg Γ]
  · intro hle
    have hsq : (‖p2‖ * Real.sqrt (1 + ‖ratio‖ ^ 2)) ^ 2 ≤ (Real.sqrt Γ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt hΓ] at hsq
    linarith

/-- Canonical budget-saturating null-space precoder $\mathbf{P} = [P_1, P_2]^T$ achieving equal
injected signals at Alice and Bob with total transmit power $\|P_1\|^2 + \|P_2\|^2 = \Gamma$. -/
@[expose] noncomputable def canonicalInjectionPrecoder (hA1 hA2 hB1 hB2 : ℂ) (Γ : ℝ) : ℂ × ℂ :=
  let ratio := (hB2 - hA2) / (hA1 - hB1)
  let p2 : ℂ := (Real.sqrt Γ / Real.sqrt (1 + ‖ratio‖ ^ 2) : ℝ)
  (ratio * p2, p2)

/-- `canonicalInjectionPrecoder` simultaneously achieves equal injected signals at Alice and Bob
and saturates Mallory's total power budget $\Gamma$. -/
theorem canonicalInjectionPrecoder_spec {hA1 hA2 hB1 hB2 xJ : ℂ} {Γ : ℝ}
    (hh : hA1 ≠ hB1) (hxJ : xJ ≠ 0) (hΓ : 0 ≤ Γ) :
    let P := canonicalInjectionPrecoder hA1 hA2 hB1 hB2 Γ
    injectedSignal hA1 hA2 P.1 P.2 xJ = injectedSignal hB1 hB2 P.1 P.2 xJ ∧
      precodingNormSq P.1 P.2 = Γ := by
  intro P
  refine ⟨(injectionPrecoding_eq_iff hh hxJ).mpr rfl, ?_⟩
  set ratio := (hB2 - hA2) / (hA1 - hB1)
  have hden_pos : 0 < 1 + ‖ratio‖ ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (1 + ‖ratio‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  simp only [P, canonicalInjectionPrecoder, precodingNormSq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg Γ) (Real.sqrt_nonneg _)), div_pow]
  field_simp [hsqrt_ne]
  rw [Real.sq_sqrt hΓ, Real.sq_sqrt hden_pos.le]
  ring

/-- **Counterexample to Eq. (2) (`main.tex:145-147`)**: for $H_{A1} = 1$, $H_{B1} = 0$,
$H_{A2} = 0$, $H_{B2} = 1$, and $\Gamma = 1$, the ratio $(H_{B2} - H_{A2}) / (H_{A1} - H_{B1}) = 1$
has modulus $1$, so $P_2 = 1$ satisfies Eq. (2) ($1 \le \sqrt{1} / 1$), yet under Eq. (1)
($P_1 = 1$) Mallory's total transmit power is $\|P_1\|^2 + \|P_2\|^2 = 2 > 1 = \Gamma$. -/
theorem errata_eq2_power_bound_violates_budget :
    let hA1 : ℂ := 1
    let hB1 : ℂ := 0
    let hA2 : ℂ := 0
    let hB2 : ℂ := 1
    let Γ : ℝ := 1
    let p2 : ℂ := 1
    let p1 : ℂ := ((hB2 - hA2) / (hA1 - hB1)) * p2
    injectedSignal hA1 hA2 p1 p2 1 = injectedSignal hB1 hB2 p1 p2 1 ∧
      ‖p2‖ ≤ Real.sqrt Γ / ‖(hB2 - hA2) / (hA1 - hB1)‖ ∧
      Γ < precodingNormSq p1 p2 := by
  norm_num [injectedSignal, precodingNormSq]

/-! ### Unrandomized and Randomized Observations (Eqs. (3)–(4), (6)–(8)) -/

/-- Alice's unrandomized observation $Z_A = X H + W + N_A$ (Eq. (3)). -/
@[expose] def unrandomizedObsAlice (x h w nA : ℂ) : ℂ :=
  x * h + w + nA

/-- Bob's observation $Z_B = X H + W + N_B$ (Eq. (4)). -/
@[expose] def unrandomizedObsBob (x h w nB : ℂ) : ℂ :=
  x * h + w + nB

/-- Alice's observation $Z_A = Y H + W + N_A$ under randomized pilots (Eq. (6)). -/
@[expose] def randomizedObsAlice (y h w nA : ℂ) : ℂ :=
  y * h + w + nA

/-- Alice's post-multiplied local observation $\tilde{Z}_A = X Z_A$ (Eq. (7)). -/
@[expose] def localObsAlice (x y h w nA : ℂ) : ℂ :=
  x * randomizedObsAlice y h w nA

/-- Bob's post-multiplied local observation $\tilde{Z}_B = Y Z_B$ (Eq. (8)). -/
@[expose] def localObsBob (x y h w nB : ℂ) : ℂ :=
  y * unrandomizedObsBob x h w nB

/-- Expansion $\tilde{Z}_A = X Y H + X W + X N_A$ (Eq. (7) of `arXiv:2003.12034v1`). -/
theorem localObsAlice_expand (x y h w nA : ℂ) :
    localObsAlice x y h w nA = x * y * h + x * w + x * nA := by
  simp only [localObsAlice, randomizedObsAlice]
  ring

/-- Expansion $\tilde{Z}_B = X Y H + Y W + Y N_B$ (Eq. (8) of `arXiv:2003.12034v1`). -/
theorem localObsBob_expand (x y h w nB : ℂ) :
    localObsBob x y h w nB = x * y * h + y * w + y * nB := by
  simp only [localObsBob, unrandomizedObsBob]
  ring

/-! ### Complex Circularly Symmetric Gaussian Law & QPSK Pilots (Lemma 1) -/

/-- $1 \times 1$ complex covariance matrix $v \cdot I_1$ on `Unit`. -/
private abbrev unitCov (v : ℝ) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ ↦ (v : ℂ)

/-- `unitCov v` is positive semidefinite whenever $v \ge 0$. -/
private lemma unitCov_posSemidef {v : ℝ} (hv : 0 ≤ v) : (unitCov v).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply]
  · intro x
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fintype.univ_punit, Finset.sum_singleton]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply]
    have hmul : star (x ()) * (v : ℂ) * x () =
        ((v * (x ()).re * (x ()).re + v * (x ()).im * (x ()).im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
        ring
      · simp
        ring
    rw [hmul, Complex.zero_le_real]
    nlinarith [sq_nonneg (x ()).re, sq_nonneg (x ()).im]

/-- Scalar circularly symmetric complex Gaussian distribution $\mathcal{CN}(0, v)$ on $\mathbb{C}$,
obtained by evaluating `TauCeti.Probability.properComplexGaussianMeasure` on `Unit → ℂ`. -/
@[expose] noncomputable def cnLaw (v : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ))).map (fun z : Unit → ℂ ↦ z ())

/-- Definitional unfolding lemma for `cnLaw`. -/
theorem cnLaw_def (v : ℝ) :
    cnLaw v =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.of fun _ _ : Unit ↦ (v : ℂ))).map (fun z : Unit → ℂ ↦ z ()) :=
  rfl

/-- `cnLaw v` is a probability measure on $\mathbb{C}$. -/
instance isProbabilityMeasure_cnLaw (v : ℝ) : IsProbabilityMeasure (cnLaw v) := by
  refine ⟨?_⟩
  rw [cnLaw_def, Measure.map_apply (measurable_pi_apply ()) MeasurableSet.univ]
  exact measure_univ

/-- Complex scaling invariance of $\mathcal{CN}(0, v)$: if $Z \sim \mathcal{CN}(0, v)$ ($v \ge 0$)
and $c \in \mathbb{C}$, then $c Z \sim \mathcal{CN}(0, \|c\|^2 v)$. -/
theorem cnLaw_scale {v : ℝ} (hv : 0 ≤ v) (c : ℂ) :
    (cnLaw v).map (fun z ↦ c * z) = cnLaw (‖c‖ ^ 2 * v) := by
  let L : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ c
  have hcov : L * unitCov v * Lᴴ = unitCov (‖c‖ ^ 2 * v) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.mul_apply,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.conjTranspose_apply]
    simp only [L, Matrix.of_apply, Complex.ofReal_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    apply Complex.ext <;> simp <;> ring
  have hmean : L *ᵥ (0 : Unit → ℂ) + 0 = 0 := by
    ext i
    simp [L]
  have haff :=
    TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Unit → ℂ) (unitCov_posSemidef hv) L 0
  rw [hmean, hcov] at haff
  have hmeasL : Measurable (fun z : Unit → ℂ ↦ L *ᵥ z + 0) :=
    Continuous.measurable (by continuity)
  have heval :
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) (unitCov v)).map
          (fun z : Unit → ℂ ↦ L *ᵥ z + 0)).map (fun z : Unit → ℂ ↦ z ()) =
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (unitCov (‖c‖ ^ 2 * v))).map (fun z : Unit → ℂ ↦ z ()) := by
    rw [haff]
  rw [Measure.map_map (measurable_pi_apply ()) hmeasL] at heval
  rw [cnLaw_def, cnLaw_def, Measure.map_map (measurable_const_mul c) (measurable_pi_apply ())]
  convert heval using 2
  funext z
  simp [L, Matrix.mulVec, dotProduct]

/-- Real and imaginary parts of $Z \sim \mathcal{CN}(0, v)$ follow the bivariate real Gaussian
$\mathcal{N}(0, (v/2) I_2)$. -/
theorem cnLaw_re_im {v : ℝ} (hv : 0 ≤ v) :
    (cnLaw v).map (fun z ↦ WithLp.toLp 2 ![z.re, z.im]) =
      ProbabilityTheory.multivariateGaussian 0 ((v / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hmeas : Measurable (fun z : ℂ ↦ WithLp.toLp 2 ![z.re, z.im]) := by fun_prop
  rw [cnLaw_def, Measure.map_map hmeas (measurable_pi_apply ())]
  have h :=
    TauCeti.Probability.map_finTwo_re_im_eval_properComplexGaussianMeasure
      (0 : Unit → ℂ) (unitCov_posSemidef hv) ()
  have h0 : (WithLp.toLp 2 ![((0 : Unit → ℂ) ()).re, ((0 : Unit → ℂ) ()).im] :
      EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    fin_cases i <;> simp
  have hv' : ((unitCov v () ()).re / 2) = v / 2 := by
    simp
  rw [h0, hv'] at h
  exact h

/-- The four scaled QPSK constellation symbols $\{\pm r \pm j r\}$ with $r = \sqrt{P / 2}$
(`main.tex:164`). -/
@[expose] noncomputable def qpskSymbol (P : ℝ) : Fin 4 → ℂ
  | 0 => ⟨Real.sqrt (P / 2), Real.sqrt (P / 2)⟩
  | 1 => ⟨Real.sqrt (P / 2), -Real.sqrt (P / 2)⟩
  | 2 => ⟨-Real.sqrt (P / 2), Real.sqrt (P / 2)⟩
  | 3 => ⟨-Real.sqrt (P / 2), -Real.sqrt (P / 2)⟩

/-- Discrete uniform distribution $\mathcal{U}(\{\pm r \pm j r\})$ over the scaled QPSK
constellation (`main.tex:164`). -/
@[expose] noncomputable def qpskLaw (P : ℝ) : Measure ℂ :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))).map (qpskSymbol P)

/-- Uniform measure on `Fin 4` is finite. -/
private instance instIsFiniteMeasureUniformFin4 :
    IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))) :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_lt_top]⟩

/-- `qpskLaw P` is a probability measure on $\mathbb{C}$. -/
instance isProbabilityMeasure_qpskLaw (P : ℝ) : IsProbabilityMeasure (qpskLaw P) := by
  refine ⟨?_⟩
  rw [qpskLaw, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

/-- Every symbol in the QPSK constellation $\{\pm r \pm j r\}$ ($r = \sqrt{P / 2}$, $P \ge 0$)
has constant modulus squared $\|x\|^2 = P$. -/
theorem qpskSymbol_normSq {P : ℝ} (hP : 0 ≤ P) (k : Fin 4) :
    ‖qpskSymbol P k‖ ^ 2 = P := by
  have hP2 : 0 ≤ P / 2 := by positivity
  fin_cases k <;>
    simp only [qpskSymbol, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, neg_mul,
      mul_neg, neg_neg, Real.mul_self_sqrt hP2] <;>
    ring

/-- The randomized QPSK pilot has zero mean $\mathbb{E}[X] = 0$ (`main.tex:164`). -/
theorem integral_qpskLaw (P : ℝ) :
    ∫ x, x ∂qpskLaw P = 0 := by
  rw [qpskLaw, integral_map (Measurable.of_discrete).aemeasurable
    (Continuous.aestronglyMeasurable (by continuity)), integral_fintype]
  · simp only [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Fin.sum_univ_four, qpskSymbol]
    apply Complex.ext <;> simp
  · exact Integrable.of_finite

/-- The randomized QPSK pilot has average power $\mathbb{E}[\|X\|^2] = P$ (`main.tex:164`). -/
theorem integral_normSq_qpskLaw {P : ℝ} (hP : 0 ≤ P) :
    ∫ x, ‖x‖ ^ 2 ∂qpskLaw P = P := by
  rw [qpskLaw, integral_map (Measurable.of_discrete).aemeasurable
    (Continuous.aestronglyMeasurable (by continuity)), integral_fintype]
  · simp only [Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Fin.sum_univ_four, smul_eq_mul, qpskSymbol_normSq hP]
    ring
  · exact Integrable.of_finite

/-- Multiplying an independent $\mathcal{CN}(0, v)$ random variable by a uniform QPSK symbol
$X \sim \mathcal{U}(\{\pm r \pm j r\})$ ($P \ge 0, v \ge 0$) yields a $\mathcal{CN}(0, P v)$
random variable (`main.tex:193`). -/
theorem qpsk_mul_cnLaw {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v) :
    ((qpskLaw P).prod (cnLaw v)).map (fun q : ℂ × ℂ ↦ q.1 * q.2) = cnLaw (P * v) := by
  ext s hs
  have hmul_meas : Measurable (fun q : ℂ × ℂ ↦ q.1 * q.2) := continuous_mul.measurable
  have hpre_meas : MeasurableSet ((fun q : ℂ × ℂ ↦ q.1 * q.2) ⁻¹' s) := hmul_meas hs
  rw [Measure.map_apply hmul_meas hs, Measure.prod_apply hpre_meas, qpskLaw,
    lintegral_map (measurable_measure_prodMk_left hpre_meas) Measurable.of_discrete,
    lintegral_fintype]
  have hterm : ∀ k : Fin 4,
      cnLaw v (Prod.mk (qpskSymbol P k) ⁻¹' ((fun q : ℂ × ℂ ↦ q.1 * q.2) ⁻¹' s)) *
        Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)) {k} =
      cnLaw (P * v) s * (4 : ℝ≥0∞)⁻¹ := by
    intro k
    have hk_meas : Measurable (fun z : ℂ ↦ qpskSymbol P k * z) := measurable_const_mul _
    have hpre_eq : Prod.mk (qpskSymbol P k) ⁻¹' ((fun q : ℂ × ℂ ↦ q.1 * q.2) ⁻¹' s) =
        (fun z : ℂ ↦ qpskSymbol P k * z) ⁻¹' s := rfl
    rw [hpre_eq, ← Measure.map_apply hk_meas hs, cnLaw_scale hv, qpskSymbol_normSq hP k]
    simp [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ k)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm ((4 : ℕ) : ℝ≥0∞), mul_assoc, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- **Lemma 1 (`main.tex:175-193`)**: when Alice's and Bob's pilots $X, Y$ are independent uniform
QPSK symbols with power $P \ge 0$ and the channel realization is $H \sim \mathcal{CN}(0, \sigma^2)$
($\sigma^2 \ge 0$), the post-multiplied source of shared randomness satisfies
$X Y H \sim \mathcal{CN}(0, P^2 \sigma^2)$. -/
theorem lemma1_sharedRandomness_cnLaw {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 ≤ σSq) :
    (((qpskLaw P).prod (qpskLaw P)).prod (cnLaw σSq)).map
        (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 * q.1.2 * q.2) =
      cnLaw (P ^ 2 * σSq) := by
  have h1 : (((qpskLaw P).prod (qpskLaw P)).prod (cnLaw σSq)).map
      (fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1, q.1.2 * q.2)) =
      (qpskLaw P).prod (((qpskLaw P).prod (cnLaw σSq)).map (fun r : ℂ × ℂ ↦ r.1 * r.2)) := by
    ext s hs
    have hf : Measurable (fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1, q.1.2 * q.2)) :=
      Measurable.prodMk (measurable_fst.comp measurable_fst)
        ((measurable_snd.comp measurable_fst).mul measurable_snd)
    have hg : Measurable (fun r : ℂ × ℂ ↦ r.1 * r.2) := continuous_mul.measurable
    rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), Measure.prod_apply hs]
    conv_lhs => rw [lintegral_prod _ (measurable_measure_prodMk_left (hf hs)).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.map_apply hg (measurable_prodMk_left hs),
      Measure.prod_apply (hg (measurable_prodMk_left hs))]
    rfl
  have hcomp : (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 * q.1.2 * q.2) =
      (fun r : ℂ × ℂ ↦ r.1 * r.2) ∘ (fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1, q.1.2 * q.2)) := by
    funext q
    simp [mul_assoc]
  have hf : Measurable (fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1, q.1.2 * q.2)) :=
    Measurable.prodMk (measurable_fst.comp measurable_fst)
      ((measurable_snd.comp measurable_fst).mul measurable_snd)
  have hg : Measurable (fun r : ℂ × ℂ ↦ r.1 * r.2) := continuous_mul.measurable
  rw [hcomp, ← Measure.map_map hg hf, h1, qpsk_mul_cnLaw hP hσ, qpsk_mul_cnLaw hP (by positivity),
    sq, mul_assoc]

/-- Post-multiplied injected signal $X W$ (and $Y W$) follows $\mathcal{CN}(0, P \sigma_J^2 \Gamma)$
when $W \sim \mathcal{CN}(0, \sigma_J^2 \Gamma)$ (`main.tex:196`). -/
theorem qpsk_mul_injected_cnLaw {P σJSq Γ : ℝ} (hP : 0 ≤ P) (hσJ : 0 ≤ σJSq) (hΓ : 0 ≤ Γ) :
    ((qpskLaw P).prod (cnLaw (σJSq * Γ))).map (fun q : ℂ × ℂ ↦ q.1 * q.2) =
      cnLaw (P * (σJSq * Γ)) :=
  qpsk_mul_cnLaw hP (mul_nonneg hσJ hΓ)

/-- Post-multiplied receiver noise $X N_A$ (and $Y N_B$) follows $\mathcal{CN}(0, P)$ when
$N_A, N_B \sim \mathcal{CN}(0, 1)$ (`main.tex:196`). -/
theorem qpsk_mul_noise_cnLaw {P : ℝ} (hP : 0 ≤ P) :
    ((qpskLaw P).prod (cnLaw 1)).map (fun q : ℂ × ℂ ↦ q.1 * q.2) = cnLaw P := by
  simpa using qpsk_mul_cnLaw hP zero_le_one

/-- **Eq. (13) (`main.tex:196-198`) — Refutation of joint Gaussianity, independence, and zero
mutual information under QPSK pilot randomization**: helper establishing that $\mathcal{CN}(0, 0)$
is the Dirac mass at $0$. -/
theorem cnLaw_zero : cnLaw 0 = Measure.dirac 0 := by
  have hscale := cnLaw_scale (v := 0) le_rfl (0 : ℂ)
  have hfun : (fun z : ℂ ↦ (0 : ℂ) * z) = fun _ ↦ (0 : ℂ) := by
    funext z
    simp
  rw [hfun, Measure.map_const, measure_univ, one_smul] at hscale
  simpa using hscale.symm

/-- For $v > 0$, $\mathcal{CN}(0, v)$ assigns strictly positive measure to every nonempty open
subset of $\mathbb{C}$. -/
private lemma cnLaw_measure_pos_of_isOpen {v : ℝ} (hv : 0 < v) {U : Set ℂ}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < cnLaw v U := by
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ WithLp.toLp 2 ![z.re, z.im]
      invFun := fun x ↦ Complex.equivRealProdCLM.symm (x 0, x 1)
      left_inv := fun z ↦ by cases z; rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop) }
  have hS : (((v / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hsupp : (ProbabilityTheory.multivariateGaussian 0
      ((v / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).support = Set.univ := by
    rw [TauCeti.Probability.support_multivariateGaussian hS.posSemidef 0]
    ext y
    simp only [Set.mem_univ, iff_true, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      sub_zero, LinearMap.mem_range]
    refine ⟨(2 / v) • y, ?_⟩
    rw [LinearEquiv.map_smul, LinearMap.smul_apply, LinearMap.map_smul, smul_smul]
    have hmul : v / 2 * (2 / v) = 1 := by field_simp
    rw [hmul, one_smul]
    ext i
    simp [Matrix.toEuclideanLin]
  have hmap : (cnLaw v).map e =
      ProbabilityTheory.multivariateGaussian 0 ((v / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    cnLaw_re_im hv.le
  have hU' : IsOpen (e '' U) := e.isOpenMap U hU
  rcases hne with ⟨z0, hz0⟩
  have hpos : 0 < ((cnLaw v).map e) (e '' U) := by
    rw [hmap]
    have hmem : e z0 ∈ (ProbabilityTheory.multivariateGaussian 0
        ((v / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).support := by
      rw [hsupp]
      trivial
    exact (Measure.mem_support_iff_forall (e z0)).mp hmem (e '' U) (hU'.mem_nhds ⟨z0, hz0, rfl⟩)
  rwa [Measure.map_apply e.continuous.measurable hU'.measurableSet, e.preimage_image U] at hpos

/-- For any $v \ge 0$, $\mathcal{CN}(0, v)$ assigns strictly positive measure to every open
neighborhood of $0 \in \mathbb{C}$. -/
private lemma cnLaw_zero_mem_pos {v : ℝ} (hv : 0 ≤ v) {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) : 0 < cnLaw v U := by
  rcases eq_or_lt_of_le hv with rfl | hv'
  · rw [cnLaw_zero, Measure.dirac_apply' _ hU.measurableSet, Set.indicator_of_mem h0]
    exact zero_lt_one
  · exact cnLaw_measure_pos_of_isOpen hv' hU ⟨0, h0⟩

/-- The QPSK pilot distribution is supported entirely on `Set.range (qpskSymbol P)`. -/
private lemma qpskLaw_compl_range_eq_zero (P : ℝ) :
    qpskLaw P (Set.range (qpskSymbol P))ᶜ = 0 := by
  rw [qpskLaw, Measure.map_apply Measurable.of_discrete (Set.toFinite _).measurableSet.compl]
  have hpre : qpskSymbol P ⁻¹' (Set.range (qpskSymbol P))ᶜ = ∅ := by
    ext k
    simp
  rw [hpre, measure_empty]

/-- The QPSK pilot distribution assigns probability $1$ to `Set.range (qpskSymbol P)`. -/
private lemma qpskLaw_range_eq_one (P : ℝ) :
    qpskLaw P (Set.range (qpskSymbol P)) = 1 := by
  have h := measure_compl (μ := qpskLaw P) (Set.toFinite (Set.range (qpskSymbol P))).measurableSet
    (measure_ne_top _ _)
  rw [qpskLaw_compl_range_eq_zero, measure_univ] at h
  exact ((tsub_eq_zero_iff_le.mp h.symm).antisymm
    (by rw [← measure_univ (μ := qpskLaw P)]; exact measure_mono (Set.subset_univ _))).symm

/-- **Refutation of $(XW, YW) \sim \mathcal{CN}(\mathbf{0}, \sigma_J^2 P \Gamma \mathbf{I}_2)$
(`main.tex:196`)**: for any $P > 0$ and injected variance $v > 0$ (in particular
$v = \sigma_J^2 \Gamma > 0$), every QPSK pilot symbol has constant modulus $\sqrt{P}$, forcing
$\|XW\| = \|YW\| = \sqrt{P}\|W\|$ almost surely. Hence the joint law of $(XW, YW)$ is never the
independent product $\mathcal{CN}(0, P v) \otimes \mathcal{CN}(0, P v)$. -/
theorem qpsk_mul_injected_joint_ne_prod {P v : ℝ} (hP : 0 < P) (hv : 0 < v) :
    (((qpskLaw P).prod (qpskLaw P)).prod (cnLaw v)).map
        (fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1 * q.2, q.1.2 * q.2)) ≠
      (cnLaw (P * v)).prod (cnLaw (P * v)) := by
  intro heq
  let A : Set ℂ := {z | ‖z‖ < 1}
  let B : Set ℂ := {z | 1 < ‖z‖}
  have hA : IsOpen A := isOpen_lt continuous_norm continuous_const
  have hB : IsOpen B := isOpen_lt continuous_const continuous_norm
  have hPv : 0 < P * v := mul_pos hP hv
  have hprod_pos : 0 < ((cnLaw (P * v)).prod (cnLaw (P * v))) (A ×ˢ B) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos
      (cnLaw_measure_pos_of_isOpen hPv hA ⟨0, by simp [A]⟩).ne'
      (cnLaw_measure_pos_of_isOpen hPv hB ⟨2, by simp [B]⟩).ne'
  have hzero : ((((qpskLaw P).prod (qpskLaw P)).prod (cnLaw v)).map
      (fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1 * q.2, q.1.2 * q.2))) (A ×ˢ B) = 0 := by
    rw [Measure.map_apply (by fun_prop) (hA.measurableSet.prod hB.measurableSet)]
    have hsub : (fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1 * q.2, q.1.2 * q.2)) ⁻¹' (A ×ˢ B) ⊆
        (((Set.range (qpskSymbol P))ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.range (qpskSymbol P))ᶜ))
          ×ˢ Set.univ := by
      rintro ⟨⟨x, y⟩, w⟩ ⟨hxw, hyw⟩
      by_contra hnot
      simp only [Set.mem_prod, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, and_true,
        true_and, not_or, not_not] at hnot
      rcases hnot with ⟨⟨kx, rfl⟩, ⟨ky, rfl⟩⟩
      have hnx : ‖qpskSymbol P kx‖ = Real.sqrt P := by
        rw [← Real.sqrt_sq (norm_nonneg _), qpskSymbol_normSq hP.le]
      have hny : ‖qpskSymbol P ky‖ = Real.sqrt P := by
        rw [← Real.sqrt_sq (norm_nonneg _), qpskSymbol_normSq hP.le]
      have h1 : ‖qpskSymbol P kx * w‖ < 1 := hxw
      have h2 : 1 < ‖qpskSymbol P ky * w‖ := hyw
      rw [norm_mul, hnx] at h1
      rw [norm_mul, hny] at h2
      linarith
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod]
    have hleft : ((qpskLaw P).prod (qpskLaw P))
        (((Set.range (qpskSymbol P))ᶜ ×ˢ Set.univ) ∪
          (Set.univ ×ˢ (Set.range (qpskSymbol P))ᶜ)) = 0 := by
      refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
      rw [Measure.prod_prod, Measure.prod_prod, qpskLaw_compl_range_eq_zero,
        zero_mul, mul_zero, add_zero]
    rw [hleft, zero_mul]
  rw [heq] at hzero
  exact hprod_pos.ne' hzero

/-- **Refutation of independence of $XW$ and $YW$ (`main.tex:196`)**: for any $P > 0$ and $v > 0$,
$XW$ and $YW$ are not independent under the QPSK-randomized pilot model (even though they are
uncorrelated and each marginally follows $\mathcal{CN}(0, Pv)$). -/
theorem qpsk_mul_injected_not_indep {P v : ℝ} (hP : 0 < P) (hv : 0 < v) :
    ¬ ((fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 * q.2) ⟂ᵢ[(((qpskLaw P).prod (qpskLaw P)).prod (cnLaw v))]
      (fun q : (ℂ × ℂ) × ℂ ↦ q.1.2 * q.2)) := by
  intro hindep
  set μ : Measure ((ℂ × ℂ) × ℂ) := ((qpskLaw P).prod (qpskLaw P)).prod (cnLaw v)
  have hf1 : Measurable (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 * q.2) := by fun_prop
  have hf2 : Measurable (fun q : (ℂ × ℂ) × ℂ ↦ q.1.2 * q.2) := by fun_prop
  have hjoint : μ.map (fun q ↦ (q.1.1 * q.2, q.1.2 * q.2)) =
      (μ.map (fun q ↦ q.1.1 * q.2)).prod (μ.map (fun q ↦ q.1.2 * q.2)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hf1.aemeasurable hf2.aemeasurable).mp hindep
  have hm1 : μ.map (fun q ↦ q.1.1 * q.2) = cnLaw (P * v) := by
    have hcomp : (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1 * q.2) =
        (fun r : ℂ × ℂ ↦ r.1 * r.2) ∘ Prod.map Prod.fst id := rfl
    rw [hcomp, ← Measure.map_map continuous_mul.measurable (measurable_fst.prodMap measurable_id)]
    dsimp only [μ]
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
    exact qpsk_mul_cnLaw hP.le hv.le
  have hm2 : μ.map (fun q ↦ q.1.2 * q.2) = cnLaw (P * v) := by
    have hcomp : (fun q : (ℂ × ℂ) × ℂ ↦ q.1.2 * q.2) =
        (fun r : ℂ × ℂ ↦ r.1 * r.2) ∘ Prod.map Prod.snd id := rfl
    rw [hcomp, ← Measure.map_map continuous_mul.measurable (measurable_snd.prodMap measurable_id)]
    dsimp only [μ]
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]
    exact qpsk_mul_cnLaw hP.le hv.le
  rw [hm1, hm2] at hjoint
  exact qpsk_mul_injected_joint_ne_prod hP hv hjoint

/-- Joint product law of the Section II QPSK-randomized pilot model (`main.tex:163-198`):
independent uniform QPSK pilots $X, Y \sim \mathcal{U}(\{\pm r \pm jr\})$, channel
$H \sim \mathcal{CN}(0, \sigma^2)$, receiver noises $N_A, N_B \sim \mathcal{CN}(0, 1)$,
and injected signal $W \sim \mathcal{CN}(0, \sigma_J^2 \Gamma)$. -/
@[expose] noncomputable def randomizedPilotMeasure (P σSq σJSq Γ : ℝ) :
    Measure ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) :=
  ((((qpskLaw P).prod (qpskLaw P)).prod (cnLaw σSq)).prod ((cnLaw 1).prod (cnLaw 1))).prod
    (cnLaw (σJSq * Γ))

/-- `randomizedPilotMeasure P σSq σJSq Γ` is a probability measure. -/
instance isProbabilityMeasure_randomizedPilotMeasure (P σSq σJSq Γ : ℝ) :
    IsProbabilityMeasure (randomizedPilotMeasure P σSq σJSq Γ) := by
  unfold randomizedPilotMeasure
  infer_instance

/-- **Refutation of independence between $\tilde{Z}_A$ and $W$ (`main.tex:196-198`)**: for all
$P > 0$, $\sigma^2 \ge 0$, $\sigma_J^2 > 0$, and $\Gamma > 0$, Alice's post-multiplied local
observation $\tilde{Z}_A = X (Y H + W + N_A)$ is not independent of Mallory's injected signal $W$
(since $\|X\| = \sqrt{P}$ is constant across the QPSK constellation, leaking $\|W\|$ into
$\|\tilde{Z}_A\|$). -/
theorem localObsAlice_not_indep_injected {P σSq σJSq Γ : ℝ}
    (hP : 0 < P) (hσ : 0 ≤ σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) :
    let μ := randomizedPilotMeasure P σSq σJSq Γ
    let zA : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) → ℂ :=
      fun ω ↦ localObsAlice ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.2 ω.1.2.1
    let w : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) → ℂ := fun ω ↦ ω.2
    ¬ (zA ⟂ᵢ[μ] w) := by
  intro μ zA w hindepA
  have hv : 0 < σJSq * Γ := mul_pos hσJ hΓ
  set R : ℝ := Real.sqrt P
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hP
  let U : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) → ℂ := fun ω ↦ ω.1.1.1.2 * ω.1.1.2 + ω.1.2.1
  have hindepUW : U ⟂ᵢ[μ] w :=
    indepFun_prod (X := fun a : ((ℂ × ℂ) × ℂ) × (ℂ × ℂ) ↦ a.1.1.2 * a.1.2 + a.2.1)
      (Y := id) (by fun_prop) measurable_id
  have hq1 : qpskLaw P (Set.range (qpskSymbol P)) = 1 := qpskLaw_range_eq_one P
  have hZpos : 0 < μ {ω | ‖zA ω‖ ≤ R} := by
    set ε : ℝ := 1 / (4 * (R + 1))
    have hε_pos : 0 < ε := by positivity
    have hHpos : 0 < cnLaw σSq {z : ℂ | ‖z‖ < ε} :=
      cnLaw_zero_mem_pos hσ (isOpen_lt continuous_norm continuous_const) (by simpa using hε_pos)
    have hNpos : 0 < cnLaw 1 {z : ℂ | ‖z‖ < 1 / 4} :=
      cnLaw_measure_pos_of_isOpen zero_lt_one (isOpen_lt continuous_norm continuous_const)
        ⟨0, by norm_num⟩
    have hWpos0 : 0 < cnLaw (σJSq * Γ) {z : ℂ | ‖z‖ < 1 / 4} :=
      cnLaw_measure_pos_of_isOpen hv (isOpen_lt continuous_norm continuous_const)
        ⟨0, by norm_num⟩
    let E : Set ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) :=
      ((((Set.range (qpskSymbol P)) ×ˢ (Set.range (qpskSymbol P))) ×ˢ {z | ‖z‖ < ε})
        ×ˢ ({z | ‖z‖ < 1 / 4} ×ˢ Set.univ)) ×ˢ {z | ‖z‖ < 1 / 4}
    have hsub : E ⊆ {ω | ‖zA ω‖ ≤ R} := by
      rintro ⟨⟨⟨⟨x, y⟩, h⟩, ⟨nA, nB⟩⟩, w0⟩ ⟨⟨⟨⟨⟨kx, rfl⟩, ⟨ky, rfl⟩⟩, hh⟩, ⟨hnA, _⟩⟩, hw0⟩
      change ‖qpskSymbol P kx * (qpskSymbol P ky * h + w0 + nA)‖ ≤ R
      have hnx : ‖qpskSymbol P kx‖ = R := by
        rw [← Real.sqrt_sq (norm_nonneg _), qpskSymbol_normSq hP.le]
      have hny : ‖qpskSymbol P ky‖ = R := by
        rw [← Real.sqrt_sq (norm_nonneg _), qpskSymbol_normSq hP.le]
      have hh' : ‖h‖ < ε := hh
      have hw' : ‖w0‖ < 1 / 4 := hw0
      have hn' : ‖nA‖ < 1 / 4 := hnA
      rw [norm_mul, hnx]
      have htri : ‖qpskSymbol P ky * h + w0 + nA‖ ≤ ‖qpskSymbol P ky‖ * ‖h‖ + ‖w0‖ + ‖nA‖ := by
        calc
          ‖qpskSymbol P ky * h + w0 + nA‖
              ≤ ‖qpskSymbol P ky * h + w0‖ + ‖nA‖ := norm_add_le _ _
          _ ≤ ‖qpskSymbol P ky * h‖ + ‖w0‖ + ‖nA‖ := by gcongr; exact norm_add_le _ _
          _ = ‖qpskSymbol P ky‖ * ‖h‖ + ‖w0‖ + ‖nA‖ := by rw [norm_mul]
      have hRe : R * ε < 1 / 4 := by
        have hden : 0 < 4 * (R + 1) := by positivity
        rw [show R * ε = R / (4 * (R + 1)) by ring, div_lt_div_iff₀ hden (by norm_num)]
        linarith
      have hsum : ‖qpskSymbol P ky * h + w0 + nA‖ < 1 := by
        have hmul_lt : ‖qpskSymbol P ky‖ * ‖h‖ < R * ε := by
          rw [hny]
          exact mul_lt_mul_of_pos_left hh' hR_pos
        linarith
      nlinarith [norm_nonneg (qpskSymbol P ky * h + w0 + nA)]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp only [E, μ, randomizedPilotMeasure, Measure.prod_prod, hq1, measure_univ, mul_one, one_mul]
    exact ENNReal.mul_pos (ENNReal.mul_pos hHpos.ne' hNpos.ne').ne' hWpos0.ne'
  have hle : ∀ n : ℕ, μ {ω | ‖zA ω‖ ≤ R} ≤ μ {ω | (n : ℝ) ≤ ‖U ω‖} := by
    intro n
    let S1 : Set ℂ := {z | ‖z‖ ≤ R}
    let T : Set ℂ := {z | (n : ℝ) + 1 < ‖z‖}
    have hS1 : MeasurableSet S1 := (isClosed_le continuous_norm continuous_const).measurableSet
    have hT : MeasurableSet T := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hWpos : 0 < μ (w ⁻¹' T) := by
      have hWeq : μ (w ⁻¹' T) = cnLaw (σJSq * Γ) T := by
        have hpre : w ⁻¹' T = Set.univ ×ˢ T := by
          ext ω
          simp [w]
        rw [hpre]
        dsimp only [μ, randomizedPilotMeasure]
        rw [Measure.prod_prod, measure_univ, one_mul]
      rw [hWeq]
      refine cnLaw_measure_pos_of_isOpen hv (isOpen_lt continuous_const continuous_norm)
        ⟨(((n : ℝ) + 2 : ℝ) : ℂ), ?_⟩
      simp only [T, Set.mem_ofPred_eq, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
      linarith
    have hsub : zA ⁻¹' S1 ∩ w ⁻¹' T ⊆
        (U ⁻¹' {z | (n : ℝ) ≤ ‖z‖} ∩ w ⁻¹' T) ∪
          (((((Set.range (qpskSymbol P))ᶜ ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ) := by
      intro ω ⟨hz, hwT⟩
      by_cases hx : ω.1.1.1.1 ∈ Set.range (qpskSymbol P)
      · left
        refine ⟨?_, hwT⟩
        rcases hx with ⟨kx, hkx⟩
        have hnx : ‖ω.1.1.1.1‖ = R := by
          rw [← hkx, ← Real.sqrt_sq (norm_nonneg _), qpskSymbol_normSq hP.le]
        have hza : R * ‖U ω + w ω‖ ≤ R * 1 := by
          have hfactor : zA ω = ω.1.1.1.1 * (U ω + w ω) := by
            simp only [zA, U, w, localObsAlice, randomizedObsAlice]
            ring
          have hz' : ‖ω.1.1.1.1 * (U ω + w ω)‖ ≤ R := by
            simpa [S1, hfactor] using hz
          rw [norm_mul, hnx] at hz'
          linarith
        have huw : ‖U ω + w ω‖ ≤ 1 := le_of_mul_le_mul_left hza hR_pos
        have hwt : (n : ℝ) + 1 < ‖w ω‖ := hwT
        have htri : ‖w ω‖ ≤ ‖U ω + w ω‖ + ‖U ω‖ := by
          calc
            ‖w ω‖ = ‖(U ω + w ω) + (-U ω)‖ := by ring_nf
            _ ≤ ‖U ω + w ω‖ + ‖-U ω‖ := norm_add_le _ _
            _ = ‖U ω + w ω‖ + ‖U ω‖ := by rw [norm_neg]
        change (n : ℝ) ≤ ‖U ω‖
        linarith
      · right
        exact ⟨⟨⟨⟨hx, trivial⟩, trivial⟩, trivial⟩, trivial⟩
    have hnull : μ (((((Set.range (qpskSymbol P))ᶜ ×ˢ Set.univ) ×ˢ Set.univ) ×ˢ Set.univ)
        ×ˢ Set.univ) = 0 := by
      simp [μ, randomizedPilotMeasure, Measure.prod_prod, qpskLaw_compl_range_eq_zero]
    have hbound : μ (zA ⁻¹' S1) * μ (w ⁻¹' T) ≤ μ (U ⁻¹' {z | (n : ℝ) ≤ ‖z‖}) * μ (w ⁻¹' T) := by
      rw [← indepFun_iff_measure_inter_preimage_eq_mul.mp hindepA S1 T hS1 hT,
        ← indepFun_iff_measure_inter_preimage_eq_mul.mp hindepUW
          {z | (n : ℝ) ≤ ‖z‖} T (isClosed_le continuous_const continuous_norm).measurableSet hT]
      calc
        μ (zA ⁻¹' S1 ∩ w ⁻¹' T)
            ≤ μ ((U ⁻¹' {z | (n : ℝ) ≤ ‖z‖} ∩ w ⁻¹' T) ∪ _) := measure_mono hsub
        _ ≤ μ (U ⁻¹' {z | (n : ℝ) ≤ ‖z‖} ∩ w ⁻¹' T) + μ _ := measure_union_le _ _
        _ = μ (U ⁻¹' {z | (n : ℝ) ≤ ‖z‖} ∩ w ⁻¹' T) := by rw [hnull, add_zero]
    rw [mul_comm (μ (zA ⁻¹' S1)), mul_comm (μ (U ⁻¹' _))] at hbound
    exact (ENNReal.mul_le_mul_iff_right hWpos.ne' (measure_ne_top _ _)).mp hbound
  have htend : Filter.Tendsto (fun n : ℕ ↦ μ {ω | (n : ℝ) ≤ ‖U ω‖}) Filter.atTop (nhds 0) := by
    have hempty : (⋂ n : ℕ, {ω | (n : ℝ) ≤ ‖U ω‖}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨n, hn⟩ := exists_nat_gt ‖U ω‖
      linarith [hall n]
    rw [← measure_empty (μ := μ), ← hempty]
    exact tendsto_measure_iInter_atTop
      (fun n ↦
        (isClosed_le continuous_const (continuous_norm.comp (by fun_prop))).nullMeasurableSet)
      (fun m n hmn ω hω ↦ show (m : ℝ) ≤ ‖U ω‖ from le_trans (Nat.cast_le.mpr hmn) hω)
      ⟨0, measure_ne_top _ _⟩
  exact hZpos.not_ge (ge_of_tendsto htend (Filter.Eventually.of_forall hle))

/-- **Refutation of independence between $(\tilde{Z}_A, \tilde{Z}_B)$ and $W$**
(`main.tex:196-198`): for all $P > 0$, $\sigma^2 \ge 0$, $\sigma_J^2 > 0$, and $\Gamma > 0$, the
joint local observations $(\tilde{Z}_A, \tilde{Z}_B)$ are not independent of Mallory's injected
signal $W$. -/
theorem localObs_not_indep_injected {P σSq σJSq Γ : ℝ}
    (hP : 0 < P) (hσ : 0 ≤ σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) :
    let μ := randomizedPilotMeasure P σSq σJSq Γ
    let zPair : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) → ℂ × ℂ :=
      fun ω ↦ (localObsAlice ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.2 ω.1.2.1,
        localObsBob ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.2 ω.1.2.2)
    let w : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) → ℂ := fun ω ↦ ω.2
    ¬ (zPair ⟂ᵢ[μ] w) := by
  intro μ zPair w hindep
  exact localObsAlice_not_indep_injected hP hσ hσJ hΓ (hindep.comp measurable_fst measurable_id)

/-- **Refutation of Eq. (13) (`main.tex:196-198`) — Strictly positive mutual information**:
for all $P > 0$, $\sigma^2 \ge 0$, $\sigma_J^2 > 0$, and $\Gamma > 0$, the mutual information
$I(\tilde{Z}_A, \tilde{Z}_B; W) = D_{\mathrm{KL}}\bigl(P_{(\tilde{Z}_A, \tilde{Z}_B), W}
\Vert P_{(\tilde{Z}_A, \tilde{Z}_B)} \otimes P_W\bigr)$ is strictly positive (in particular,
nonzero), refuting the claim $I(\tilde{Z}_A, \tilde{Z}_B; W) = 0$ in Eq. (13) of
`arXiv:2003.12034v1`. -/
theorem eq13_mutualInfo_pos {P σSq σJSq Γ : ℝ}
    (hP : 0 < P) (hσ : 0 ≤ σSq) (hσJ : 0 < σJSq) (hΓ : 0 < Γ) :
    let μ := randomizedPilotMeasure P σSq σJSq Γ
    let zPair : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) → ℂ × ℂ :=
      fun ω ↦ (localObsAlice ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.2 ω.1.2.1,
        localObsBob ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.2 ω.1.2.2)
    let w : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) → ℂ := fun ω ↦ ω.2
    0 < InformationTheory.klDiv (μ.map fun ω ↦ (zPair ω, w ω))
      ((μ.map zPair).prod (μ.map w)) := by
  intro μ zPair w
  have hzA : Measurable (fun ω : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) ↦
      localObsAlice ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.2 ω.1.2.1) := by
    unfold localObsAlice randomizedObsAlice
    fun_prop
  have hzB : Measurable (fun ω : ((((ℂ × ℂ) × ℂ) × (ℂ × ℂ)) × ℂ) ↦
      localObsBob ω.1.1.1.1 ω.1.1.1.2 ω.1.1.2 ω.2 ω.1.2.2) := by
    unfold localObsBob unrandomizedObsBob
    fun_prop
  have hzPair : Measurable zPair := hzA.prodMk hzB
  have hw : Measurable w := measurable_snd
  have : IsProbabilityMeasure (μ.map fun ω ↦ (zPair ω, w ω)) :=
    ⟨by rw [Measure.map_apply (hzPair.prodMk hw) MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure (μ.map zPair) :=
    ⟨by rw [Measure.map_apply hzPair MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure (μ.map w) :=
    ⟨by rw [Measure.map_apply hw MeasurableSet.univ]; exact measure_univ⟩
  refine pos_iff_ne_zero.mpr ?_
  rw [ne_eq, InformationTheory.klDiv_eq_zero_iff,
    ← indepFun_iff_map_prod_eq_prod_map_map hzPair.aemeasurable hw.aemeasurable]
  exact localObs_not_indep_injected hP hσ hσJ hΓ

end Papers.arxiv_2003_12034
