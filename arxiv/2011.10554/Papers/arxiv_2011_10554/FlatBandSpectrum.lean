module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2011_10554.FlatBandStates
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Five-Band Bloch Spectrum and Finite-Torus Single-Particle Spectral Lower Bound

This module formalizes the five-band Bloch Hamiltonian, dispersion branches, strict top-band
criterion `t_{fp}² > 3 t_p t_f`, and finite-torus single-particle spectral lower bound of
Section II (`Eq. (9)`) and Section III.B (`Theorem 1`) of `arXiv:2011.10554v4`:

* Triangular-lattice Bloch structure factor `blochG` (`g(k)`) with sharp bounds
  `-3 / 2 ≤ blochG k ≤ 3` and `blochG (0, 0) = 3`.
* Five dispersion branches `bandEfp`, `bandEpPlus`, `bandE2Plus`, `bandE2Minus`, and `bandE1`,
  and equivalence `flatBand_strictly_highest_iff` between `bandEfp` being strictly above all four
  other bands across the Brillouin zone and `3 * t_p * t_f < t_fp ^ 2`.
* Five-band Bloch Hamiltonian matrix `blochHam` in the orbital basis
  `(p_{A,x}, p_{A,y}, p_{B,x}, p_{B,y}, f)` at `μ_f = muFCrit`, its Hermiticity
  `blochHam_isHermitian`, and exact characteristic polynomial factorization `blochHam_charpoly`.

## Main declarations

* `Papers.arxiv_2011_10554.blochG`, `Papers.arxiv_2011_10554.neg_three_div_two_le_blochG`,
  `Papers.arxiv_2011_10554.blochG_le_three`, `Papers.arxiv_2011_10554.blochG_zero`:
  triangular-lattice structure factor and sharp Brillouin-zone bounds.
* `Papers.arxiv_2011_10554.bandEfp`, `Papers.arxiv_2011_10554.bandEpPlus`,
  `Papers.arxiv_2011_10554.bandE2Plus`, `Papers.arxiv_2011_10554.bandE2Minus`,
  `Papers.arxiv_2011_10554.bandE1`, `Papers.arxiv_2011_10554.flatBand_strictly_highest_iff`:
  five-band dispersion branches and strict top-band condition.
* `Papers.arxiv_2011_10554.blochHam`, `Papers.arxiv_2011_10554.blochHam_isHermitian`,
  `Papers.arxiv_2011_10554.blochHam_charpoly`: five-band Bloch Hamiltonian and exact determinant
  factorization.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section II (`Eq. (9)`, lines 269–280), formalized under
  standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

public section

/-! ### Five-Band Bloch Structure Factor and Dispersion Branches (`Eq. (9)`) -/

/-- Triangular-lattice Bloch structure factor
`g(k) = 2 cos(3 k_x / 2) cos(√3 k_y / 2) + cos(√3 k_y)`. -/
noncomputable def blochG (k : ℝ × ℝ) : ℝ :=
  2 * Real.cos (3 * k.1 / 2) * Real.cos (Real.sqrt 3 * k.2 / 2) + Real.cos (Real.sqrt 3 * k.2)

lemma blochG_def (k : ℝ × ℝ) :
    blochG k = 2 * Real.cos (3 * k.1 / 2) * Real.cos (Real.sqrt 3 * k.2 / 2) +
      Real.cos (Real.sqrt 3 * k.2) := by unfold blochG; rfl

private noncomputable def blochTheta₁ (k : ℝ × ℝ) : ℝ :=
  3 * k.1 / 2 + Real.sqrt 3 * k.2 / 2

private noncomputable def blochTheta₂ (k : ℝ × ℝ) : ℝ :=
  Real.sqrt 3 * k.2

private lemma blochG_eq_sum_cos (k : ℝ × ℝ) :
    blochG k = Real.cos (blochTheta₁ k) + Real.cos (blochTheta₂ k) +
      Real.cos (blochTheta₁ k - blochTheta₂ k) := by
  have hdiff : blochTheta₁ k - blochTheta₂ k = 3 * k.1 / 2 - Real.sqrt 3 * k.2 / 2 := by
    simp only [blochTheta₁, blochTheta₂]; ring
  rw [blochG, hdiff, blochTheta₁, blochTheta₂, Real.cos_add, Real.cos_sub]
  ring

/-- Sharp lower bound `-3 / 2 ≤ blochG k` across the Brillouin zone. -/
theorem neg_three_div_two_le_blochG (k : ℝ × ℝ) : -3 / 2 ≤ blochG k := by
  have hsos : 0 ≤ (1 + Real.cos (blochTheta₁ k) + Real.cos (blochTheta₁ k - blochTheta₂ k)) ^ 2 +
      (Real.sin (blochTheta₁ k) + Real.sin (blochTheta₁ k - blochTheta₂ k)) ^ 2 := by positivity
  have hexp : (1 + Real.cos (blochTheta₁ k) + Real.cos (blochTheta₁ k - blochTheta₂ k)) ^ 2 +
      (Real.sin (blochTheta₁ k) + Real.sin (blochTheta₁ k - blochTheta₂ k)) ^ 2 =
      3 + 2 * blochG k := by
    have hcos : Real.cos (blochTheta₂ k) =
        Real.cos (blochTheta₁ k) * Real.cos (blochTheta₁ k - blochTheta₂ k) +
          Real.sin (blochTheta₁ k) * Real.sin (blochTheta₁ k - blochTheta₂ k) := by
      rw [← Real.cos_sub]
      congr 1
      ring
    rw [blochG_eq_sum_cos, hcos]
    have h1 := Real.sin_sq_add_cos_sq (blochTheta₁ k)
    have h2 := Real.sin_sq_add_cos_sq (blochTheta₁ k - blochTheta₂ k)
    linarith
  linarith

/-- Sharp upper bound `blochG k ≤ 3` across the Brillouin zone. -/
theorem blochG_le_three (k : ℝ × ℝ) : blochG k ≤ 3 := by
  rw [blochG_eq_sum_cos]
  linarith [Real.cos_le_one (blochTheta₁ k), Real.cos_le_one (blochTheta₂ k),
    Real.cos_le_one (blochTheta₁ k - blochTheta₂ k)]

@[simp]
lemma blochG_zero : blochG (0, 0) = 3 := by
  simp [blochG]
  norm_num

/-- Hybridized flat-band dispersion branch `E_{fp}`. -/
noncomputable def bandEfp (t_p t_f t_fp μ_p : ℝ) : ℝ :=
  flatBandEnergy t_p t_f t_fp μ_p

/-- Upper pure-`p` flat-band dispersion branch `E_{p,+} = (3 / 2) t_p - μ_p`. -/
noncomputable def bandEpPlus (t_p μ_p : ℝ) : ℝ :=
  3 / 2 * t_p - μ_p

/-- Upper dispersive honeycomb `p`-band `E_{2,+}(k) = -μ_p + (t_p / 2) √(2 g(k) + 3)`. -/
noncomputable def bandE2Plus (t_p μ_p : ℝ) (k : ℝ × ℝ) : ℝ :=
  -μ_p + (t_p / 2) * Real.sqrt (2 * blochG k + 3)

/-- Lower dispersive honeycomb `p`-band `E_{2,-}(k) = -μ_p - (t_p / 2) √(2 g(k) + 3)`. -/
noncomputable def bandE2Minus (t_p μ_p : ℝ) (k : ℝ × ℝ) : ℝ :=
  -μ_p - (t_p / 2) * Real.sqrt (2 * blochG k + 3)

/-- Hybridized dispersive `f`-`p` band `E_1(k) = -(3 / 2) t_p - μ_p + 2 t_f (g(k) - 3)`. -/
noncomputable def bandE1 (t_p t_f μ_p : ℝ) (k : ℝ × ℝ) : ℝ :=
  -3 * t_p / 2 - μ_p + 2 * t_f * (blochG k - 3)

lemma bandEfp_def (t_p t_f t_fp μ_p : ℝ) :
    bandEfp t_p t_f t_fp μ_p = flatBandEnergy t_p t_f t_fp μ_p := by unfold bandEfp; rfl

lemma bandEpPlus_def (t_p μ_p : ℝ) :
    bandEpPlus t_p μ_p = 3 / 2 * t_p - μ_p := by unfold bandEpPlus; rfl

lemma bandE2Plus_def (t_p μ_p : ℝ) (k : ℝ × ℝ) :
    bandE2Plus t_p μ_p k = -μ_p + (t_p / 2) * Real.sqrt (2 * blochG k + 3) := by
  unfold bandE2Plus; rfl

lemma bandE2Minus_def (t_p μ_p : ℝ) (k : ℝ × ℝ) :
    bandE2Minus t_p μ_p k = -μ_p - (t_p / 2) * Real.sqrt (2 * blochG k + 3) := by
  unfold bandE2Minus; rfl

lemma bandE1_def (t_p t_f μ_p : ℝ) (k : ℝ × ℝ) :
    bandE1 t_p t_f μ_p k = -3 * t_p / 2 - μ_p + 2 * t_f * (blochG k - 3) := by
  unfold bandE1; rfl

/-- For positive hopping amplitudes `t_p, t_f, t_fp > 0`, the hybridized flat band `bandEfp` lies
strictly above all four other bands across the entire Brillouin zone if and only if
`3 * t_p * t_f < t_fp ^ 2`. -/
theorem flatBand_strictly_highest_iff {t_p t_f t_fp : ℝ} (ht_p : 0 < t_p) (ht_f : 0 < t_f)
    (ht_fp : 0 < t_fp) (μ_p : ℝ) :
    (∀ k : ℝ × ℝ,
      bandEpPlus t_p μ_p < bandEfp t_p t_f t_fp μ_p ∧
      bandE2Plus t_p μ_p k < bandEfp t_p t_f t_fp μ_p ∧
      bandE2Minus t_p μ_p k < bandEfp t_p t_f t_fp μ_p ∧
      bandE1 t_p t_f μ_p k < bandEfp t_p t_f t_fp μ_p) ↔
      3 * t_p * t_f < t_fp ^ 2 := by
  constructor
  · intro hall
    have h0 := (hall (0, 0)).1
    rw [bandEpPlus, bandEfp, flatBandEnergy_def] at h0
    have hdiv : 3 * t_p < t_fp ^ 2 / t_f := by linarith
    exact (lt_div_iff₀ ht_f).mp hdiv
  · intro htop k
    have hdiv : 3 * t_p < t_fp ^ 2 / t_f := (lt_div_iff₀ ht_f).mpr htop
    have hEp : bandEpPlus t_p μ_p < bandEfp t_p t_f t_fp μ_p := by
      rw [bandEpPlus, bandEfp, flatBandEnergy_def]; linarith
    have hsqrt_le : Real.sqrt (2 * blochG k + 3) ≤ 3 := by
      have hle9 : 2 * blochG k + 3 ≤ 9 := by linarith [blochG_le_three k]
      calc
        Real.sqrt (2 * blochG k + 3) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt hle9
        _ = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * blochG k + 3) := Real.sqrt_nonneg _
    have hE2p : bandE2Plus t_p μ_p k ≤ bandEpPlus t_p μ_p := by
      rw [bandE2Plus, bandEpPlus]
      nlinarith
    have hE2m : bandE2Minus t_p μ_p k ≤ bandE2Plus t_p μ_p k := by
      rw [bandE2Minus, bandE2Plus]
      nlinarith
    have hE1 : bandE1 t_p t_f μ_p k < bandEfp t_p t_f t_fp μ_p := by
      rw [bandE1, bandEfp, flatBandEnergy_def]
      have hg : blochG k - 3 ≤ 0 := by linarith [blochG_le_three k]
      have hfp_pos : 0 < t_fp ^ 2 / t_f := div_pos (sq_pos_of_pos ht_fp) ht_f
      nlinarith
    exact ⟨hEp, lt_of_le_of_lt hE2p hEp, lt_of_le_of_lt hE2m (lt_of_le_of_lt hE2p hEp), hE1⟩

/-! ### Five-Band Bloch Hamiltonian Matrix (`blochHam`) and Characteristic Polynomial -/

/-- Fundamental Bloch phase factor `ω₁(k) = exp(i k · w₁)` along Bravais vector `w₁`. -/
noncomputable def blochPhase₁ (k : ℝ × ℝ) : ℂ :=
  Complex.exp ((blochTheta₁ k : ℂ) * Complex.I)

/-- Fundamental Bloch phase factor `ω₂(k) = exp(i k · w₂)` along Bravais vector `w₂`. -/
noncomputable def blochPhase₂ (k : ℝ × ℝ) : ℂ :=
  Complex.exp ((blochTheta₂ k : ℂ) * Complex.I)

lemma blochPhase₁_def (k : ℝ × ℝ) :
    blochPhase₁ k = Complex.exp (((3 * k.1 / 2 + Real.sqrt 3 * k.2 / 2 : ℝ) : ℂ) * Complex.I) := by
  unfold blochPhase₁ blochTheta₁; rfl

lemma blochPhase₂_def (k : ℝ × ℝ) :
    blochPhase₂ k = Complex.exp (((Real.sqrt 3 * k.2 : ℝ) : ℂ) * Complex.I) := by
  unfold blochPhase₂ blochTheta₂; rfl

private lemma star_exp_ofReal_mul_I (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma blochPhase₁_mul_star (k : ℝ × ℝ) :
    blochPhase₁ k * star (blochPhase₁ k) = 1 := by
  rw [blochPhase₁, star_exp_ofReal_mul_I, ← Complex.exp_add]
  have hzero : (blochTheta₁ k : ℂ) * Complex.I + -(blochTheta₁ k : ℂ) * Complex.I = 0 := by ring
  rw [hzero, Complex.exp_zero]

private lemma blochPhase₂_mul_star (k : ℝ × ℝ) :
    blochPhase₂ k * star (blochPhase₂ k) = 1 := by
  rw [blochPhase₂, star_exp_ofReal_mul_I, ← Complex.exp_add]
  have hzero : (blochTheta₂ k : ℂ) * Complex.I + -(blochTheta₂ k : ℂ) * Complex.I = 0 := by ring
  rw [hzero, Complex.exp_zero]

private lemma two_mul_cos_ofReal_eq_exp (θ : ℝ) :
    (2 * Real.cos θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) := by
  simp only [Complex.ofReal_cos, Complex.cos]
  ring

private lemma blochG_ofReal_eq_phases (k : ℝ × ℝ) :
    (2 * blochG k : ℂ) =
      blochPhase₁ k + star (blochPhase₁ k) + blochPhase₂ k + star (blochPhase₂ k) +
        blochPhase₁ k * star (blochPhase₂ k) + star (blochPhase₁ k) * blochPhase₂ k := by
  have hg : (2 * blochG k : ℂ) =
      (2 * Real.cos (blochTheta₁ k) : ℂ) + (2 * Real.cos (blochTheta₂ k) : ℂ) +
        (2 * Real.cos (blochTheta₁ k - blochTheta₂ k) : ℂ) := by
    have hr := blochG_eq_sum_cos k
    exact_mod_cast (by linarith :
      2 * blochG k = 2 * Real.cos (blochTheta₁ k) + 2 * Real.cos (blochTheta₂ k) +
        2 * Real.cos (blochTheta₁ k - blochTheta₂ k))
  rw [hg, two_mul_cos_ofReal_eq_exp, two_mul_cos_ofReal_eq_exp, two_mul_cos_ofReal_eq_exp]
  rw [blochPhase₁, blochPhase₂, star_exp_ofReal_mul_I, star_exp_ofReal_mul_I, ofReal_sub]
  have h1 : Complex.exp (((blochTheta₁ k : ℂ) - (blochTheta₂ k : ℂ)) * Complex.I) =
      Complex.exp ((blochTheta₁ k : ℂ) * Complex.I) *
        Complex.exp (-(blochTheta₂ k : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp (-((blochTheta₁ k : ℂ) - (blochTheta₂ k : ℂ)) * Complex.I) =
      Complex.exp (-(blochTheta₁ k : ℂ) * Complex.I) *
        Complex.exp ((blochTheta₂ k : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [h1, h2]
  ring

/-- Five-band Bloch Hamiltonian matrix `H_Bloch(k)` in the basis
`(p_{A,x}, p_{A,y}, p_{B,x}, p_{B,y}, f)` at critical chemical potential
`μ_f = muFCrit t_p t_f t_fp μ_p`. -/
noncomputable def blochHam (t_p t_f t_fp μ_p : ℝ) (k : ℝ × ℝ) : Matrix (Fin 5) (Fin 5) ℂ
  | 0, 0 => -(μ_p : ℂ)
  | 0, 1 => 0
  | 0, 2 => (t_p : ℂ) * (blochPhase₁ k * star (blochPhase₂ k) + (1 + star (blochPhase₂ k)) / 4)
  | 0, 3 => (t_p : ℂ) * ((Real.sqrt 3 : ℝ) * (star (blochPhase₂ k) - 1) / 4)
  | 0, 4 => (t_fp : ℂ) * ((Real.sqrt 3 : ℝ) * blochPhase₁ k * (1 - star (blochPhase₂ k)) / 2)
  | 1, 0 => 0
  | 1, 1 => -(μ_p : ℂ)
  | 1, 2 => (t_p : ℂ) * ((Real.sqrt 3 : ℝ) * (star (blochPhase₂ k) - 1) / 4)
  | 1, 3 => (t_p : ℂ) * (3 * (1 + star (blochPhase₂ k)) / 4)
  | 1, 4 => (t_fp : ℂ) * (1 - blochPhase₁ k * (1 + star (blochPhase₂ k)) / 2)
  | 2, 0 => (t_p : ℂ) * (star (blochPhase₁ k) * blochPhase₂ k + (1 + blochPhase₂ k) / 4)
  | 2, 1 => (t_p : ℂ) * ((Real.sqrt 3 : ℝ) * (blochPhase₂ k - 1) / 4)
  | 2, 2 => -(μ_p : ℂ)
  | 2, 3 => 0
  | 2, 4 => (t_fp : ℂ) * ((Real.sqrt 3 : ℝ) * (1 - blochPhase₂ k) / 2)
  | 3, 0 => (t_p : ℂ) * ((Real.sqrt 3 : ℝ) * (blochPhase₂ k - 1) / 4)
  | 3, 1 => (t_p : ℂ) * (3 * (1 + blochPhase₂ k) / 4)
  | 3, 2 => 0
  | 3, 3 => -(μ_p : ℂ)
  | 3, 4 => (t_fp : ℂ) * (blochPhase₁ k - (1 + blochPhase₂ k) / 2)
  | 4, 0 => (t_fp : ℂ) * ((Real.sqrt 3 : ℝ) * star (blochPhase₁ k) * (1 - blochPhase₂ k) / 2)
  | 4, 1 => (t_fp : ℂ) * (1 - star (blochPhase₁ k) * (1 + blochPhase₂ k) / 2)
  | 4, 2 => (t_fp : ℂ) * ((Real.sqrt 3 : ℝ) * (1 - star (blochPhase₂ k)) / 2)
  | 4, 3 => (t_fp : ℂ) * (star (blochPhase₁ k) - (1 + star (blochPhase₂ k)) / 2)
  | 4, 4 => (2 * t_f * blochG k - muFCrit t_p t_f t_fp μ_p : ℂ)

/-- Hermiticity of the five-band Bloch Hamiltonian `blochHam`. -/
theorem blochHam_isHermitian (t_p t_f t_fp μ_p : ℝ) (k : ℝ × ℝ) :
    (blochHam t_p t_f t_fp μ_p k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochHam, Matrix.conjTranspose_apply, star_div₀]

private noncomputable def polyBlochMat (lam tp tf tfp r s3 u1 v1 u2 v2 g : ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ
  | 0, 0 => lam
  | 0, 1 => 0
  | 0, 2 => -tp * (u1 * v2 + (1 + v2) / 4)
  | 0, 3 => -tp * (s3 * (v2 - 1) / 4)
  | 0, 4 => -tfp * (s3 * u1 * (1 - v2) / 2)
  | 1, 0 => 0
  | 1, 1 => lam
  | 1, 2 => -tp * (s3 * (v2 - 1) / 4)
  | 1, 3 => -tp * (3 * (1 + v2) / 4)
  | 1, 4 => -tfp * (1 - u1 * (1 + v2) / 2)
  | 2, 0 => -tp * (v1 * u2 + (1 + u2) / 4)
  | 2, 1 => -tp * (s3 * (u2 - 1) / 4)
  | 2, 2 => lam
  | 2, 3 => 0
  | 2, 4 => -tfp * (s3 * (1 - u2) / 2)
  | 3, 0 => -tp * (s3 * (u2 - 1) / 4)
  | 3, 1 => -tp * (3 * (1 + u2) / 4)
  | 3, 2 => 0
  | 3, 3 => lam
  | 3, 4 => -tfp * (u1 - (1 + u2) / 2)
  | 4, 0 => -tfp * (s3 * v1 * (1 - u2) / 2)
  | 4, 1 => -tfp * (1 - v1 * (1 + u2) / 2)
  | 4, 2 => -tfp * (s3 * (1 - v2) / 2)
  | 4, 3 => -tfp * (v1 - (1 + v2) / 2)
  | 4, 4 => lam + 3 / 2 * tp - r - 2 * tf * (g - 3)

private noncomputable def scaledPolyMat (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ
  | 0, 0 => 4 * u2 * lam
  | 0, 1 => 0
  | 0, 2 => -tp * (4 * u1 + u2 + 1)
  | 0, 3 => -tp * s3 * (1 - u2)
  | 0, 4 => -2 * tfp * s3 * u1 * (u2 - 1)
  | 1, 0 => 0
  | 1, 1 => 4 * u2 * lam
  | 1, 2 => -tp * s3 * (1 - u2)
  | 1, 3 => -3 * tp * (u2 + 1)
  | 1, 4 => -2 * tfp * (2 * u2 - u1 * (u2 + 1))
  | 2, 0 => -tp * (4 * u2 + u1 * (1 + u2))
  | 2, 1 => -tp * s3 * u1 * (u2 - 1)
  | 2, 2 => 4 * u1 * lam
  | 2, 3 => 0
  | 2, 4 => -2 * tfp * s3 * u1 * (1 - u2)
  | 3, 0 => -tp * s3 * u1 * (u2 - 1)
  | 3, 1 => -3 * tp * u1 * (1 + u2)
  | 3, 2 => 0
  | 3, 3 => 4 * u1 * lam
  | 3, 4 => -2 * tfp * u1 * (2 * u1 - (1 + u2))
  | 4, 0 => -tfp * s3 * u2 * (1 - u2)
  | 4, 1 => -tfp * (2 * u1 * u2 - u2 * (1 + u2))
  | 4, 2 => -tfp * s3 * u1 * (u2 - 1)
  | 4, 3 => -tfp * (2 * u2 - u1 * (u2 + 1))
  | 4, 4 => 2 * u1 * u2 * (lam + 3 / 2 * tp - r) -
      2 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)

private lemma det_fin3 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.det M =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  simp [Matrix.det_fin_two, Fin.succAbove]
  ring

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix.det M =
      M 0 0 * Matrix.det (M.submatrix Fin.succ (Fin.succAbove 0)) -
      M 0 1 * Matrix.det (M.submatrix Fin.succ (Fin.succAbove 1)) +
      M 0 2 * Matrix.det (M.submatrix Fin.succ (Fin.succAbove 2)) -
      M 0 3 * Matrix.det (M.submatrix Fin.succ (Fin.succAbove 3)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private noncomputable def minor3x3 (lam tp tf tfp r s3 u1 u2 : ℂ) (c0 c1 c2 : Fin 5) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => scaledPolyMat lam tp tf tfp r s3 u1 u2 i.succ.succ (![c0, c1, c2] j)

private lemma det_minor3x3 (lam tp tf tfp r s3 u1 u2 : ℂ) (c0 c1 c2 : Fin 5) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 c0 c1 c2) =
      scaledPolyMat lam tp tf tfp r s3 u1 u2 2 c0 *
        (scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c1 *
          scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c2 -
         scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c2 *
          scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c1) -
      scaledPolyMat lam tp tf tfp r s3 u1 u2 2 c1 *
        (scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c0 *
          scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c2 -
         scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c2 *
          scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c0) +
      scaledPolyMat lam tp tf tfp r s3 u1 u2 2 c2 *
        (scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c0 *
          scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c1 -
         scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c1 *
          scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c0) := by
  have hm : minor3x3 lam tp tf tfp r s3 u1 u2 c0 c1 c2 =
      !![scaledPolyMat lam tp tf tfp r s3 u1 u2 2 c0,
         scaledPolyMat lam tp tf tfp r s3 u1 u2 2 c1,
         scaledPolyMat lam tp tf tfp r s3 u1 u2 2 c2;
         scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c0,
         scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c1,
         scaledPolyMat lam tp tf tfp r s3 u1 u2 3 c2;
         scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c0,
         scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c1,
         scaledPolyMat lam tp tf tfp r s3 u1 u2 4 c2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [minor3x3]
  rw [hm, det_fin3]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma det_minor234 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 2 3 4) =
      u1 ^ 3 * u2 * lam ^ 3 * 32 - r * u1 ^ 3 * u2 * lam ^ 2 * 32 +
      tfp ^ 2 * u1 ^ 2 * u2 * lam * 16 + tfp ^ 2 * u1 ^ 2 * u2 ^ 2 * lam * 16 -
      tfp ^ 2 * u1 ^ 3 * lam * 8 - tfp ^ 2 * u1 ^ 3 * u2 * lam * 48 -
      tfp ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 8 + tfp ^ 2 * u1 ^ 4 * lam * 16 +
      tfp ^ 2 * u1 ^ 4 * u2 * lam * 16 + tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * lam * 8 -
      tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 * lam * 16 +
      tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 8 -
      tf * u1 ^ 2 * u2 * lam ^ 2 * 32 - tf * u1 ^ 2 * u2 ^ 2 * lam ^ 2 * 32 -
      tf * u1 ^ 3 * lam ^ 2 * 32 + tf * u1 ^ 3 * u2 * lam ^ 2 * 192 -
      tf * u1 ^ 3 * u2 ^ 2 * lam ^ 2 * 32 - tf * u1 ^ 4 * lam ^ 2 * 32 -
      tf * u1 ^ 4 * u2 * lam ^ 2 * 32 + tp * u1 ^ 3 * u2 * lam ^ 2 * 48 := by
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private lemma det_minor134 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 1 3 4) =
      tfp ^ 2 * s3 * u1 ^ 2 * u2 * lam * 8 - tfp ^ 2 * s3 * u1 ^ 2 * u2 ^ 3 * lam * 8 -
      tfp ^ 2 * s3 * u1 ^ 3 * u2 * lam * 16 + tfp ^ 2 * s3 * u1 ^ 3 * u2 ^ 2 * lam * 16 +
      tp * s3 * u1 ^ 3 * u2 * lam ^ 2 * 8 - tp * s3 * u1 ^ 3 * u2 ^ 2 * lam ^ 2 * 8 -
      tp * r * s3 * u1 ^ 3 * u2 * lam * 8 + tp * r * s3 * u1 ^ 3 * u2 ^ 2 * lam * 8 -
      tp * tfp ^ 2 * s3 * u1 ^ 2 * u2 * 8 + tp * tfp ^ 2 * s3 * u1 ^ 2 * u2 ^ 3 * 8 +
      tp * tfp ^ 2 * s3 * u1 ^ 3 * 4 - tp * tfp ^ 2 * s3 * u1 ^ 3 * u2 * 4 +
      tp * tfp ^ 2 * s3 * u1 ^ 3 * u2 ^ 2 * 4 - tp * tfp ^ 2 * s3 * u1 ^ 3 * u2 ^ 3 * 4 +
      tp * tfp ^ 2 * s3 * u1 ^ 4 * 4 - tp * tfp ^ 2 * s3 * u1 ^ 4 * u2 ^ 2 * 4 -
      tp * tf * s3 * u1 ^ 2 * u2 * lam * 8 + tp * tf * s3 * u1 ^ 2 * u2 ^ 3 * lam * 8 -
      tp * tf * s3 * u1 ^ 3 * lam * 8 + tp * tf * s3 * u1 ^ 3 * u2 * lam * 56 -
      tp * tf * s3 * u1 ^ 3 * u2 ^ 2 * lam * 56 + tp * tf * s3 * u1 ^ 3 * u2 ^ 3 * lam * 8 -
      tp * tf * s3 * u1 ^ 4 * lam * 8 + tp * tf * s3 * u1 ^ 4 * u2 ^ 2 * lam * 8 +
      tp ^ 2 * s3 * u1 ^ 3 * u2 * lam * 12 - tp ^ 2 * s3 * u1 ^ 3 * u2 ^ 2 * lam * 12 := by
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private lemma det_minor124 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 1 2 4) =
      tfp ^ 2 * u1 ^ 2 * u2 * lam * 8 + tfp ^ 2 * u1 ^ 2 * u2 ^ 2 * lam * 16 +
      tfp ^ 2 * u1 ^ 2 * u2 ^ 3 * lam * 8 - tfp ^ 2 * u1 ^ 3 * u2 * lam * 32 -
      tfp ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 32 + tfp ^ 2 * u1 ^ 4 * u2 * lam * 32 +
      tp * u1 ^ 3 * u2 * lam ^ 2 * 24 + tp * u1 ^ 3 * u2 ^ 2 * lam ^ 2 * 24 -
      tp * r * u1 ^ 3 * u2 * lam * 24 - tp * r * u1 ^ 3 * u2 ^ 2 * lam * 24 +
      tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * 4 - tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 * 4 -
      tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * 4 +
      tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 * 4 +
      tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 4 * 4 - tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 4 * u2 * 8 +
      tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 4 * u2 ^ 2 * 4 -
      tp * tf * u1 ^ 2 * u2 * lam * 24 - tp * tf * u1 ^ 2 * u2 ^ 2 * lam * 48 -
      tp * tf * u1 ^ 2 * u2 ^ 3 * lam * 24 - tp * tf * u1 ^ 3 * lam * 24 +
      tp * tf * u1 ^ 3 * u2 * lam * 120 + tp * tf * u1 ^ 3 * u2 ^ 2 * lam * 120 -
      tp * tf * u1 ^ 3 * u2 ^ 3 * lam * 24 - tp * tf * u1 ^ 4 * lam * 24 -
      tp * tf * u1 ^ 4 * u2 * lam * 48 - tp * tf * u1 ^ 4 * u2 ^ 2 * lam * 24 +
      tp ^ 2 * u1 ^ 3 * u2 * lam * 36 + tp ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 36 := by
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private lemma det_minor123 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 1 2 3) =
      tfp * u1 ^ 2 * u2 * lam ^ 2 * 16 + tfp * u1 ^ 2 * u2 ^ 2 * lam ^ 2 * 16 -
      tfp * u1 ^ 3 * u2 * lam ^ 2 * 32 - tp * tfp * u1 ^ 2 * u2 * lam * 24 -
      tp * tfp * u1 ^ 2 * u2 ^ 2 * lam * 24 + tp * tfp * u1 ^ 3 * lam * 12 +
      tp * tfp * u1 ^ 3 * u2 * lam * 24 + tp * tfp * u1 ^ 3 * u2 ^ 2 * lam * 12 -
      tp * tfp * s3 ^ 2 * u1 ^ 3 * lam * 4 + tp * tfp * s3 ^ 2 * u1 ^ 3 * u2 * lam * 8 -
      tp * tfp * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 4 := by
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private noncomputable def minor034A (lam tp tfp r s3 u1 u2 : ℂ) : ℂ :=
  -(tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 * lam * 8) +
  tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 ^ 2 * lam * 16 -
  tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 ^ 3 * lam * 8 -
  tp * u1 ^ 2 * u2 ^ 2 * lam ^ 2 * 32 - tp * u1 ^ 3 * u2 * lam ^ 2 * 8 -
  tp * u1 ^ 3 * u2 ^ 2 * lam ^ 2 * 8 + tp * r * u1 ^ 2 * u2 ^ 2 * lam * 32 +
  tp * r * u1 ^ 3 * u2 * lam * 8 + tp * r * u1 ^ 3 * u2 ^ 2 * lam * 8 -
  tp * tfp ^ 2 * u1 * u2 ^ 2 * 16 - tp * tfp ^ 2 * u1 * u2 ^ 3 * 16 +
  tp * tfp ^ 2 * u1 ^ 2 * u2 * 4 + tp * tfp ^ 2 * u1 ^ 2 * u2 ^ 2 * 40 +
  tp * tfp ^ 2 * u1 ^ 2 * u2 ^ 3 * 4 + tp * tfp ^ 2 * u1 ^ 3 * 2 -
  tp * tfp ^ 2 * u1 ^ 3 * u2 * 2 - tp * tfp ^ 2 * u1 ^ 3 * u2 ^ 2 * 2 +
  tp * tfp ^ 2 * u1 ^ 3 * u2 ^ 3 * 2 - tp * tfp ^ 2 * u1 ^ 4 * 4 -
  tp * tfp ^ 2 * u1 ^ 4 * u2 * 8 - tp * tfp ^ 2 * u1 ^ 4 * u2 ^ 2 * 4

private noncomputable def minor034B (lam tp tf tfp s3 u1 u2 : ℂ) : ℂ :=
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 * 4 -
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 ^ 2 * 8 +
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 ^ 3 * 4 -
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * 2 + tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 * 2 +
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * 2 -
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 * 2 +
  tp * tf * u1 * u2 ^ 2 * lam * 32 + tp * tf * u1 * u2 ^ 3 * lam * 32 +
  tp * tf * u1 ^ 2 * u2 * lam * 40 - tp * tf * u1 ^ 2 * u2 ^ 2 * lam * 176 +
  tp * tf * u1 ^ 2 * u2 ^ 3 * lam * 40 + tp * tf * u1 ^ 3 * lam * 8 -
  tp * tf * u1 ^ 3 * u2 * lam * 8 - tp * tf * u1 ^ 3 * u2 ^ 2 * lam * 8 +
  tp * tf * u1 ^ 3 * u2 ^ 3 * lam * 8 + tp * tf * u1 ^ 4 * lam * 8 +
  tp * tf * u1 ^ 4 * u2 * lam * 16 + tp * tf * u1 ^ 4 * u2 ^ 2 * lam * 8 -
  tp ^ 2 * u1 ^ 2 * u2 ^ 2 * lam * 48 - tp ^ 2 * u1 ^ 3 * u2 * lam * 12 -
  tp ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 12

private lemma det_minor034 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 3 4) =
      minor034A lam tp tfp r s3 u1 u2 + minor034B lam tp tf tfp s3 u1 u2 := by
  dsimp only [minor034A, minor034B]
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private noncomputable def minor014A (lam tp tfp r s3 u1 u2 : ℂ) : ℂ :=
  tp * tfp ^ 2 * u1 * u2 ^ 2 * 8 + tp * tfp ^ 2 * u1 * u2 ^ 3 * 16 +
  tp * tfp ^ 2 * u1 * u2 ^ 4 * 8 + tp * tfp ^ 2 * u1 ^ 2 * u2 * 2 -
  tp * tfp ^ 2 * u1 ^ 2 * u2 ^ 2 * 26 - tp * tfp ^ 2 * u1 ^ 2 * u2 ^ 3 * 26 +
  tp * tfp ^ 2 * u1 ^ 2 * u2 ^ 4 * 2 - tp * tfp ^ 2 * u1 ^ 3 * u2 * 8 +
  tp * tfp ^ 2 * u1 ^ 3 * u2 ^ 2 * 16 - tp * tfp ^ 2 * u1 ^ 3 * u2 ^ 3 * 8 +
  tp * tfp ^ 2 * u1 ^ 4 * u2 * 8 + tp * tfp ^ 2 * u1 ^ 4 * u2 ^ 2 * 8 +
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 * 2 -
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 ^ 2 * 2 -
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 ^ 3 * 2 +
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 2 * u2 ^ 4 * 2 +
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 * 8 -
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * 16 +
  tp * tfp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 * 8 +
  tp ^ 2 * u1 ^ 2 * u2 ^ 2 * lam * 24 + tp ^ 2 * u1 ^ 2 * u2 ^ 3 * lam * 24 +
  tp ^ 2 * u1 ^ 3 * u2 * lam * 6 + tp ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 12 +
  tp ^ 2 * u1 ^ 3 * u2 ^ 3 * lam * 6 - tp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 * lam * 2 +
  tp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * lam * 4 -
  tp ^ 2 * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 * lam * 2 -
  tp ^ 2 * r * u1 ^ 2 * u2 ^ 2 * 24 - tp ^ 2 * r * u1 ^ 2 * u2 ^ 3 * 24 -
  tp ^ 2 * r * u1 ^ 3 * u2 * 6 - tp ^ 2 * r * u1 ^ 3 * u2 ^ 2 * 12 -
  tp ^ 2 * r * u1 ^ 3 * u2 ^ 3 * 6 + tp ^ 2 * r * s3 ^ 2 * u1 ^ 3 * u2 * 2 -
  tp ^ 2 * r * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * 4 + tp ^ 2 * r * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 * 2

private noncomputable def minor014B (tp tf s3 u1 u2 : ℂ) : ℂ :=
  -(tp ^ 2 * tf * u1 * u2 ^ 2 * 24) - tp ^ 2 * tf * u1 * u2 ^ 3 * 48 -
  tp ^ 2 * tf * u1 * u2 ^ 4 * 24 - tp ^ 2 * tf * u1 ^ 2 * u2 * 30 +
  tp ^ 2 * tf * u1 ^ 2 * u2 ^ 2 * 102 + tp ^ 2 * tf * u1 ^ 2 * u2 ^ 3 * 102 -
  tp ^ 2 * tf * u1 ^ 2 * u2 ^ 4 * 30 - tp ^ 2 * tf * u1 ^ 3 * 6 +
  tp ^ 2 * tf * u1 ^ 3 * u2 ^ 2 * 12 - tp ^ 2 * tf * u1 ^ 3 * u2 ^ 4 * 6 -
  tp ^ 2 * tf * u1 ^ 4 * 6 - tp ^ 2 * tf * u1 ^ 4 * u2 * 18 -
  tp ^ 2 * tf * u1 ^ 4 * u2 ^ 2 * 18 - tp ^ 2 * tf * u1 ^ 4 * u2 ^ 3 * 6 +
  tp ^ 2 * tf * s3 ^ 2 * u1 ^ 2 * u2 * 2 - tp ^ 2 * tf * s3 ^ 2 * u1 ^ 2 * u2 ^ 2 * 2 -
  tp ^ 2 * tf * s3 ^ 2 * u1 ^ 2 * u2 ^ 3 * 2 + tp ^ 2 * tf * s3 ^ 2 * u1 ^ 2 * u2 ^ 4 * 2 +
  tp ^ 2 * tf * s3 ^ 2 * u1 ^ 3 * 2 - tp ^ 2 * tf * s3 ^ 2 * u1 ^ 3 * u2 * 16 +
  tp ^ 2 * tf * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * 28 - tp ^ 2 * tf * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 * 16 +
  tp ^ 2 * tf * s3 ^ 2 * u1 ^ 3 * u2 ^ 4 * 2 + tp ^ 2 * tf * s3 ^ 2 * u1 ^ 4 * 2 -
  tp ^ 2 * tf * s3 ^ 2 * u1 ^ 4 * u2 * 2 - tp ^ 2 * tf * s3 ^ 2 * u1 ^ 4 * u2 ^ 2 * 2 +
  tp ^ 2 * tf * s3 ^ 2 * u1 ^ 4 * u2 ^ 3 * 2 + tp ^ 3 * u1 ^ 2 * u2 ^ 2 * 36 +
  tp ^ 3 * u1 ^ 2 * u2 ^ 3 * 36 + tp ^ 3 * u1 ^ 3 * u2 * 9 +
  tp ^ 3 * u1 ^ 3 * u2 ^ 2 * 18 + tp ^ 3 * u1 ^ 3 * u2 ^ 3 * 9 -
  tp ^ 3 * s3 ^ 2 * u1 ^ 3 * u2 * 3 + tp ^ 3 * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 * 6 -
  tp ^ 3 * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 * 3

private lemma det_minor014 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 1 4) =
      minor014A lam tp tfp r s3 u1 u2 + minor014B tp tf s3 u1 u2 := by
  dsimp only [minor014A, minor014B]
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private lemma det_minor013 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 1 3) =
      tp * tfp * u1 * u2 ^ 2 * lam * 16 + tp * tfp * u1 * u2 ^ 3 * lam * 16 +
      tp * tfp * u1 ^ 2 * u2 * lam * 4 - tp * tfp * u1 ^ 2 * u2 ^ 2 * lam * 24 +
      tp * tfp * u1 ^ 2 * u2 ^ 3 * lam * 4 - tp * tfp * u1 ^ 3 * u2 * lam * 8 -
      tp * tfp * u1 ^ 3 * u2 ^ 2 * lam * 8 - tp * tfp * s3 ^ 2 * u1 ^ 2 * u2 * lam * 4 +
      tp * tfp * s3 ^ 2 * u1 ^ 2 * u2 ^ 2 * lam * 8 -
      tp * tfp * s3 ^ 2 * u1 ^ 2 * u2 ^ 3 * lam * 4 -
      tp ^ 2 * tfp * u1 * u2 ^ 2 * 24 - tp ^ 2 * tfp * u1 * u2 ^ 3 * 24 +
      tp ^ 2 * tfp * u1 ^ 2 * u2 * 6 + tp ^ 2 * tfp * u1 ^ 2 * u2 ^ 2 * 12 +
      tp ^ 2 * tfp * u1 ^ 2 * u2 ^ 3 * 6 + tp ^ 2 * tfp * u1 ^ 3 * 3 +
      tp ^ 2 * tfp * u1 ^ 3 * u2 * 9 + tp ^ 2 * tfp * u1 ^ 3 * u2 ^ 2 * 9 +
      tp ^ 2 * tfp * u1 ^ 3 * u2 ^ 3 * 3 + tp ^ 2 * tfp * s3 ^ 2 * u1 ^ 2 * u2 * 2 -
      tp ^ 2 * tfp * s3 ^ 2 * u1 ^ 2 * u2 ^ 2 * 4 +
      tp ^ 2 * tfp * s3 ^ 2 * u1 ^ 2 * u2 ^ 3 * 2 - tp ^ 2 * tfp * s3 ^ 2 * u1 ^ 3 +
      tp ^ 2 * tfp * s3 ^ 2 * u1 ^ 3 * u2 + tp ^ 2 * tfp * s3 ^ 2 * u1 ^ 3 * u2 ^ 2 -
      tp ^ 2 * tfp * s3 ^ 2 * u1 ^ 3 * u2 ^ 3 := by
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private lemma det_minor024 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 2 4) =
      -(tfp ^ 2 * s3 * u1 ^ 2 * u2 * lam * 8) +
      tfp ^ 2 * s3 * u1 ^ 2 * u2 ^ 3 * lam * 8 +
      tfp ^ 2 * s3 * u1 ^ 3 * u2 * lam * 16 -
      tfp ^ 2 * s3 * u1 ^ 3 * u2 ^ 2 * lam * 16 -
      tp * s3 * u1 ^ 3 * u2 * lam ^ 2 * 8 + tp * s3 * u1 ^ 3 * u2 ^ 2 * lam ^ 2 * 8 +
      tp * r * s3 * u1 ^ 3 * u2 * lam * 8 - tp * r * s3 * u1 ^ 3 * u2 ^ 2 * lam * 8 +
      tp * tfp ^ 2 * s3 * u1 ^ 2 * u2 * 8 - tp * tfp ^ 2 * s3 * u1 ^ 2 * u2 ^ 3 * 8 +
      tp * tfp ^ 2 * s3 * u1 ^ 3 * 2 - tp * tfp ^ 2 * s3 * u1 ^ 3 * u2 * 14 +
      tp * tfp ^ 2 * s3 * u1 ^ 3 * u2 ^ 2 * 14 - tp * tfp ^ 2 * s3 * u1 ^ 3 * u2 ^ 3 * 2 -
      tp * tfp ^ 2 * s3 * u1 ^ 4 * 4 + tp * tfp ^ 2 * s3 * u1 ^ 4 * u2 ^ 2 * 4 -
      tp * tfp ^ 2 * s3 ^ 3 * u1 ^ 3 * 2 + tp * tfp ^ 2 * s3 ^ 3 * u1 ^ 3 * u2 * 6 -
      tp * tfp ^ 2 * s3 ^ 3 * u1 ^ 3 * u2 ^ 2 * 6 +
      tp * tfp ^ 2 * s3 ^ 3 * u1 ^ 3 * u2 ^ 3 * 2 +
      tp * tf * s3 * u1 ^ 2 * u2 * lam * 8 - tp * tf * s3 * u1 ^ 2 * u2 ^ 3 * lam * 8 +
      tp * tf * s3 * u1 ^ 3 * lam * 8 - tp * tf * s3 * u1 ^ 3 * u2 * lam * 56 +
      tp * tf * s3 * u1 ^ 3 * u2 ^ 2 * lam * 56 - tp * tf * s3 * u1 ^ 3 * u2 ^ 3 * lam * 8 +
      tp * tf * s3 * u1 ^ 4 * lam * 8 - tp * tf * s3 * u1 ^ 4 * u2 ^ 2 * lam * 8 -
      tp ^ 2 * s3 * u1 ^ 3 * u2 * lam * 12 + tp ^ 2 * s3 * u1 ^ 3 * u2 ^ 2 * lam * 12 := by
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private lemma det_minor012 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 1 2) =
      -(tp * tfp * s3 * u1 ^ 2 * u2 * lam * 8) +
      tp * tfp * s3 * u1 ^ 2 * u2 ^ 3 * lam * 8 -
      tp * tfp * s3 * u1 ^ 3 * u2 * lam * 8 +
      tp * tfp * s3 * u1 ^ 3 * u2 ^ 2 * lam * 8 +
      tp ^ 2 * tfp * s3 * u1 ^ 2 * u2 * 12 -
      tp ^ 2 * tfp * s3 * u1 ^ 2 * u2 ^ 3 * 12 +
      tp ^ 2 * tfp * s3 * u1 ^ 3 * 3 + tp ^ 2 * tfp * s3 * u1 ^ 3 * u2 * 3 -
      tp ^ 2 * tfp * s3 * u1 ^ 3 * u2 ^ 2 * 3 - tp ^ 2 * tfp * s3 * u1 ^ 3 * u2 ^ 3 * 3 -
      tp ^ 2 * tfp * s3 ^ 3 * u1 ^ 3 + tp ^ 2 * tfp * s3 ^ 3 * u1 ^ 3 * u2 * 3 -
      tp ^ 2 * tfp * s3 ^ 3 * u1 ^ 3 * u2 ^ 2 * 3 +
      tp ^ 2 * tfp * s3 ^ 3 * u1 ^ 3 * u2 ^ 3 := by
  rw [det_minor3x3]
  dsimp only [scaledPolyMat]
  ring

private lemma scaledPolyMat_minor0 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 0)) =
      (4 * u2 * lam) * Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 2 3 4) -
      (-tp * s3 * (1 - u2)) * Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 1 3 4) +
      (-3 * tp * (u2 + 1)) * Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 1 2 4) -
      (-2 * tfp * (2 * u2 - u1 * (u2 + 1))) *
        Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 1 2 3) := by
  rw [det_fin4]
  have h0 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 0)).submatrix Fin.succ (Fin.succAbove 0) =
      minor3x3 lam tp tf tfp r s3 u1 u2 2 3 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 0)).submatrix Fin.succ (Fin.succAbove 1) =
      minor3x3 lam tp tf tfp r s3 u1 u2 1 3 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 0)).submatrix Fin.succ (Fin.succAbove 2) =
      minor3x3 lam tp tf tfp r s3 u1 u2 1 2 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 0)).submatrix Fin.succ (Fin.succAbove 3) =
      minor3x3 lam tp tf tfp r s3 u1 u2 1 2 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h0, h1, h2, h3]
  simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceSucc,
    Fin.reduceLT, lt_self_iff_false, ↓reduceIte, scaledPolyMat]

private lemma scaledPolyMat_minor2 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 2)) =
      -(4 * u2 * lam) * Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 3 4) +
      (-3 * tp * (u2 + 1)) * Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 1 4) -
      (-2 * tfp * (2 * u2 - u1 * (u2 + 1))) *
        Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 1 3) := by
  rw [det_fin4]
  have h00 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 2)) 0 0 = 0 := rfl
  have h1 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 2)).submatrix Fin.succ (Fin.succAbove 1) =
      minor3x3 lam tp tf tfp r s3 u1 u2 0 3 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 2)).submatrix Fin.succ (Fin.succAbove 2) =
      minor3x3 lam tp tf tfp r s3 u1 u2 0 1 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 2)).submatrix Fin.succ (Fin.succAbove 3) =
      minor3x3 lam tp tf tfp r s3 u1 u2 0 1 3 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h00, h1, h2, h3]
  simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove,
    Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceSucc,
    Fin.reduceLT, lt_self_iff_false, ↓reduceIte, scaledPolyMat]
  ring

private lemma scaledPolyMat_minor3 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 3)) =
      -(4 * u2 * lam) * Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 2 4) +
      (-tp * s3 * (1 - u2)) * Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 1 4) -
      (-2 * tfp * (2 * u2 - u1 * (u2 + 1))) *
        Matrix.det (minor3x3 lam tp tf tfp r s3 u1 u2 0 1 2) := by
  rw [det_fin4]
  have h00 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 3)) 0 0 = 0 := rfl
  have h1 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 3)).submatrix Fin.succ (Fin.succAbove 1) =
      minor3x3 lam tp tf tfp r s3 u1 u2 0 2 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 3)).submatrix Fin.succ (Fin.succAbove 2) =
      minor3x3 lam tp tf tfp r s3 u1 u2 0 1 4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h3 : ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 3)).submatrix Fin.succ (Fin.succAbove 3) =
      minor3x3 lam tp tf tfp r s3 u1 u2 0 1 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h00, h1, h2, h3]
  simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove,
    Fin.castSucc_one, Fin.reduceCastSucc, Fin.reduceSucc,
    Fin.reduceLT, lt_self_iff_false, ↓reduceIte, scaledPolyMat]
  ring

private lemma scaledPolyMat_minor4 (lam tp tf tfp r s3 u1 u2 : ℂ) :
    Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
      Fin.succ (Fin.succAbove 4)) =
      -(tp * s3 * u1 ^ 2 * u2 ^ 2 * tfp * lam ^ 2 * 96) +
      tp * s3 * u1 ^ 2 * u2 ^ 3 * tfp * lam ^ 2 * 96 -
      tp ^ 2 * s3 * u1 * u2 ^ 2 * tfp * lam * 16 +
      tp ^ 2 * s3 * u1 * u2 ^ 4 * tfp * lam * 16 -
      tp ^ 2 * s3 * u1 ^ 2 * u2 * tfp * lam * 28 +
      tp ^ 2 * s3 * u1 ^ 2 * u2 ^ 2 * tfp * lam * 4 -
      tp ^ 2 * s3 * u1 ^ 2 * u2 ^ 3 * tfp * lam * 4 +
      tp ^ 2 * s3 * u1 ^ 2 * u2 ^ 4 * tfp * lam * 28 -
      tp ^ 2 * s3 * u1 ^ 3 * u2 * tfp * lam * 16 +
      tp ^ 2 * s3 * u1 ^ 3 * u2 ^ 3 * tfp * lam * 16 +
      tp ^ 2 * s3 ^ 3 * u1 ^ 2 * u2 * tfp * lam * 4 -
      tp ^ 2 * s3 ^ 3 * u1 ^ 2 * u2 ^ 2 * tfp * lam * 12 +
      tp ^ 2 * s3 ^ 3 * u1 ^ 2 * u2 ^ 3 * tfp * lam * 12 -
      tp ^ 2 * s3 ^ 3 * u1 ^ 2 * u2 ^ 4 * tfp * lam * 4 +
      tp ^ 3 * s3 * u1 * u2 ^ 2 * tfp * 24 -
      tp ^ 3 * s3 * u1 * u2 ^ 4 * tfp * 24 +
      tp ^ 3 * s3 * u1 ^ 2 * u2 * tfp * 30 +
      tp ^ 3 * s3 * u1 ^ 2 * u2 ^ 2 * tfp * 30 -
      tp ^ 3 * s3 * u1 ^ 2 * u2 ^ 3 * tfp * 30 -
      tp ^ 3 * s3 * u1 ^ 2 * u2 ^ 4 * tfp * 30 +
      tp ^ 3 * s3 * u1 ^ 3 * u2 * tfp * 12 -
      tp ^ 3 * s3 * u1 ^ 3 * u2 ^ 3 * tfp * 12 -
      tp ^ 3 * s3 * u1 ^ 3 * u2 ^ 4 * tfp * 6 +
      tp ^ 3 * s3 * u1 ^ 3 * tfp * 6 -
      tp ^ 3 * s3 ^ 3 * u1 ^ 2 * u2 * tfp * 2 +
      tp ^ 3 * s3 ^ 3 * u1 ^ 2 * u2 ^ 2 * tfp * 6 -
      tp ^ 3 * s3 ^ 3 * u1 ^ 2 * u2 ^ 3 * tfp * 6 +
      tp ^ 3 * s3 ^ 3 * u1 ^ 2 * u2 ^ 4 * tfp * 2 +
      tp ^ 3 * s3 ^ 3 * u1 ^ 3 * u2 * tfp * 4 -
      tp ^ 3 * s3 ^ 3 * u1 ^ 3 * u2 ^ 3 * tfp * 4 +
      tp ^ 3 * s3 ^ 3 * u1 ^ 3 * u2 ^ 4 * tfp * 2 -
      tp ^ 3 * s3 ^ 3 * u1 ^ 3 * tfp * 2 +
      s3 * u1 ^ 2 * u2 ^ 2 * tfp * lam ^ 3 * 64 -
      s3 * u1 ^ 2 * u2 ^ 3 * tfp * lam ^ 3 * 64 := by
  rw [det_fin4]
  simp only [Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove,
    Nat.reduceAdd, Fin.castSucc_zero, Fin.reduceLT, ↓reduceIte, Fin.succAbove_zero,
    Matrix.submatrix_submatrix, det_fin3, Function.comp_apply, Fin.succ_one_eq_two,
    Fin.castSucc_one, Fin.reduceSucc, Fin.reduceCastSucc, zero_lt_one, lt_self_iff_false,
    Fin.lt_one_iff, Fin.reduceEq]
  dsimp only [scaledPolyMat]
  ring_nf

private lemma scaledPolyMat_det (lam tp tf tfp r s3 u1 u2 : ℂ) (hs3 : s3 ^ 2 = 3)
    (hr : tf * r = tfp ^ 2) :
    Matrix.det (scaledPolyMat lam tp tf tfp r s3 u1 u2) =
      (2 * u1 * u2 * lam + 3 * u1 * u2 * tp - 2 * u1 * u2 * r) *
      (2 * lam - 3 * tp) *
      (16 * u1 * u2 * lam ^ 2 -
        4 * tp ^ 2 * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 + 3 * u1 * u2)) *
      (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
        8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)) := by
  have hs3_3 : s3 ^ 3 = 3 * s3 := by linear_combination s3 * hs3
  have hs3_4 : s3 ^ 4 = 9 := by linear_combination (s3 ^ 2 + 3) * hs3
  have hm0 := scaledPolyMat_minor0 lam tp tf tfp r s3 u1 u2
  rw [det_minor234, det_minor134, det_minor124, det_minor123] at hm0
  ring_nf at hm0
  simp only [hs3] at hm0
  have hm2 := scaledPolyMat_minor2 lam tp tf tfp r s3 u1 u2
  rw [det_minor034, det_minor014, det_minor013] at hm2
  dsimp only [minor034A, minor034B, minor014A, minor014B] at hm2
  ring_nf at hm2
  simp only [hs3] at hm2
  have hm3 := scaledPolyMat_minor3 lam tp tf tfp r s3 u1 u2
  rw [det_minor024, det_minor014, det_minor012] at hm3
  dsimp only [minor014A, minor014B] at hm3
  ring_nf at hm3
  simp only [hs3_3] at hm3
  have ha3 : (-tp * s3 * (1 - u2)) *
      Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
        Fin.succ (Fin.succAbove 3)) =
      (-tp + tp * u2) * (s3 * Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
        Fin.succ (Fin.succAbove 3))) := by ring
  have hs3_mul3 := congrArg (s3 * ·) hm3
  ring_nf at hs3_mul3
  simp only [hs3] at hs3_mul3
  have hm4 := scaledPolyMat_minor4 lam tp tf tfp r s3 u1 u2
  ring_nf at hm4
  have ha4 : (-2 * tfp * s3 * u1 * (u2 - 1)) *
      Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
        Fin.succ (Fin.succAbove 4)) =
      (-2 * tfp * u1 * u2 + 2 * tfp * u1) *
        (s3 * Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
          Fin.succ (Fin.succAbove 4))) := by ring
  have hs3_mul4 := congrArg (s3 * ·) hm4
  ring_nf at hs3_mul4
  simp only [hs3_4, hs3] at hs3_mul4
  have hsum : Matrix.det (scaledPolyMat lam tp tf tfp r s3 u1 u2) =
      (4 * u2 * lam) *
        Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
          Fin.succ (Fin.succAbove 0)) +
      (-tp * (4 * u1 + u2 + 1)) *
        Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
          Fin.succ (Fin.succAbove 2)) -
      (-tp * s3 * (1 - u2)) *
        Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
          Fin.succ (Fin.succAbove 3)) +
      (-2 * tfp * s3 * u1 * (u2 - 1)) *
        Matrix.det ((scaledPolyMat lam tp tf tfp r s3 u1 u2).submatrix
          Fin.succ (Fin.succAbove 4)) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    dsimp only [scaledPolyMat]
    norm_num
  have htr : (2 * u1 * u2 * lam + 3 * u1 * u2 * tp - 2 * u1 * u2 * r) *
      (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
        8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)) =
      (2 * u1 * u2 * lam + 3 * u1 * u2 * tp) *
        (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
          8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)) -
      2 * u1 * u2 * r * (8 * u1 * u2 * lam + 12 * u1 * u2 * tp) +
      16 * u1 * u2 * tfp ^ 2 *
        (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2) := by
    calc
      (2 * u1 * u2 * lam + 3 * u1 * u2 * tp - 2 * u1 * u2 * r) *
          (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
            8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2))
          = (2 * u1 * u2 * lam + 3 * u1 * u2 * tp) *
              (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
                8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)) -
            2 * u1 * u2 * r * (8 * u1 * u2 * lam + 12 * u1 * u2 * tp) +
            16 * u1 * u2 * (tf * r) *
              (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2) := by ring
      _ = _ := by rw [hr]
  rw [hsum, hm0, hm2, ha3, hs3_mul3, ha4, hs3_mul4]
  calc
    _ = ((2 * u1 * u2 * lam + 3 * u1 * u2 * tp - 2 * u1 * u2 * r) *
          (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
            8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2))) *
          ((2 * lam - 3 * tp) *
            (16 * u1 * u2 * lam ^ 2 -
              4 * tp ^ 2 *
                (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 + 3 * u1 * u2))) := by
        rw [htr]; ring
    _ = _ := by ring

private lemma polyBlochMat_det (lam tp tf tfp r s3 u1 v1 u2 v2 g : ℂ)
    (hs3 : s3 ^ 2 = 3) (hr : tf * r = tfp ^ 2) (hu1 : u1 * v1 = 1) (hu2 : u2 * v2 = 1)
    (hg : 2 * g = u1 + v1 + u2 + v2 + u1 * v2 + v1 * u2) :
    Matrix.det (polyBlochMat lam tp tf tfp r s3 u1 v1 u2 v2 g) =
      (lam + 3 / 2 * tp - r) *
      (lam - 3 / 2 * tp) *
      (lam ^ 2 - tp ^ 2 / 4 * (2 * g + 3)) *
      (lam + 3 / 2 * tp - 2 * tf * (g - 3)) := by
  have hu1_ne : u1 ≠ 0 := left_ne_zero_of_mul_eq_one hu1
  have hu2_ne : u2 ≠ 0 := left_ne_zero_of_mul_eq_one hu2
  have hv1 : v1 = u1⁻¹ := eq_inv_of_mul_eq_one_right hu1
  have hv2 : v2 = u2⁻¹ := eq_inv_of_mul_eq_one_right hu2
  have hg' : g = (u1 + v1 + u2 + v2 + u1 * v2 + v1 * u2) / 2 := by
    linear_combination (1 / 2 : ℂ) * hg
  let d : Fin 5 → ℂ := ![4 * u2, 4 * u2, 4 * u1, 4 * u1, 2 * u1 * u2]
  have hmat : Matrix.diagonal d * polyBlochMat lam tp tf tfp r s3 u1 v1 u2 v2 g =
      scaledPolyMat lam tp tf tfp r s3 u1 u2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, polyBlochMat, neg_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, scaledPolyMat, d]
    on_goal 21 => rw [hg']
    any_goals rw [hv1]
    any_goals rw [hv2]
    all_goals field_simp [hu1_ne, hu2_ne]
    all_goals ring
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_five,
    scaledPolyMat_det _ _ _ _ _ _ _ _ hs3 hr] at hdet
  have hd0 : d 0 = 4 * u2 := rfl
  have hd1 : d 1 = 4 * u2 := rfl
  have hd2 : d 2 = 4 * u1 := rfl
  have hd3 : d 3 = 4 * u1 := rfl
  have hd4 : d 4 = 2 * u1 * u2 := rfl
  rw [hd0, hd1, hd2, hd3, hd4] at hdet
  have hscale_ne : (512 : ℂ) * u1 ^ 3 * u2 ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu1_ne)) (pow_ne_zero 3 hu2_ne)
  apply mul_left_cancel₀ hscale_ne
  have h2g : u1 * u2 * (2 * g) =
      u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 := by
    calc
      u1 * u2 * (2 * g) = u1 * u2 * (u1 + v1 + u2 + v2 + u1 * v2 + v1 * u2) := by rw [hg]
      _ = u1 ^ 2 * u2 + u2 * (u1 * v1) + u1 * u2 ^ 2 + u1 * (u2 * v2) +
            u1 ^ 2 * (u2 * v2) + u2 ^ 2 * (u1 * v1) := by ring
      _ = u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 := by rw [hu1, hu2]; ring
  have hrhs : (512 : ℂ) * u1 ^ 3 * u2 ^ 3 *
      ((lam + 3 / 2 * tp - r) * (lam - 3 / 2 * tp) *
        (lam ^ 2 - tp ^ 2 / 4 * (2 * g + 3)) * (lam + 3 / 2 * tp - 2 * tf * (g - 3))) =
      (2 * u1 * u2 * lam + 3 * u1 * u2 * tp - 2 * u1 * u2 * r) *
      (2 * lam - 3 * tp) *
      (16 * u1 * u2 * lam ^ 2 -
        4 * tp ^ 2 * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 + 3 * u1 * u2)) *
      (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
        8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)) := by
    have hf3 : 16 * u1 * u2 * (lam ^ 2 - tp ^ 2 / 4 * (2 * g + 3)) =
        16 * u1 * u2 * lam ^ 2 -
          4 * tp ^ 2 * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 + 3 * u1 * u2) := by
      linear_combination -(4 * tp ^ 2) * h2g
    have hf4 : 8 * u1 * u2 * (lam + 3 / 2 * tp - 2 * tf * (g - 3)) =
        8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
          8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2) := by
      linear_combination -(8 * tf) * h2g
    calc
      (512 : ℂ) * u1 ^ 3 * u2 ^ 3 *
          ((lam + 3 / 2 * tp - r) * (lam - 3 / 2 * tp) *
            (lam ^ 2 - tp ^ 2 / 4 * (2 * g + 3)) * (lam + 3 / 2 * tp - 2 * tf * (g - 3)))
          = (2 * u1 * u2 * (lam + 3 / 2 * tp - r)) *
            (2 * (lam - 3 / 2 * tp)) *
            (16 * u1 * u2 * (lam ^ 2 - tp ^ 2 / 4 * (2 * g + 3))) *
            (8 * u1 * u2 * (lam + 3 / 2 * tp - 2 * tf * (g - 3))) := by ring
      _ = (2 * u1 * u2 * lam + 3 * u1 * u2 * tp - 2 * u1 * u2 * r) *
          (2 * lam - 3 * tp) *
          (16 * u1 * u2 * lam ^ 2 -
            4 * tp ^ 2 * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 + 3 * u1 * u2)) *
          (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
            8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)) := by
          rw [hf3, hf4]; ring
  calc
    512 * u1 ^ 3 * u2 ^ 3 * Matrix.det (polyBlochMat lam tp tf tfp r s3 u1 v1 u2 v2 g)
        = (4 * u2) * (4 * u2) * (4 * u1) * (4 * u1) * (2 * u1 * u2) *
            Matrix.det (polyBlochMat lam tp tf tfp r s3 u1 v1 u2 v2 g) := by ring
    _ = (2 * u1 * u2 * lam + 3 * u1 * u2 * tp - 2 * u1 * u2 * r) *
          (2 * lam - 3 * tp) *
          (16 * u1 * u2 * lam ^ 2 -
            4 * tp ^ 2 * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 + 3 * u1 * u2)) *
          (8 * u1 * u2 * lam + 12 * u1 * u2 * tp -
            8 * tf * (u1 ^ 2 * u2 + u2 + u1 * u2 ^ 2 + u1 + u1 ^ 2 + u2 ^ 2 - 6 * u1 * u2)) := hdet
    _ = 512 * u1 ^ 3 * u2 ^ 3 *
          ((lam + 3 / 2 * tp - r) * (lam - 3 / 2 * tp) *
            (lam ^ 2 - tp ^ 2 / 4 * (2 * g + 3)) * (lam + 3 / 2 * tp - 2 * tf * (g - 3))) :=
        hrhs.symm

/-- Exact characteristic polynomial factorization of the five-band Bloch Hamiltonian `blochHam`
into the two flat bands `bandEfp`, `bandEpPlus` and three dispersive bands `bandE2Plus`,
`bandE2Minus`, `bandE1` (`Eq. (9)`). -/
theorem blochHam_charpoly {t_p t_f t_fp μ_p : ℝ} (ht_f : t_f ≠ 0) (k : ℝ × ℝ) (E : ℂ) :
    Matrix.det (E • (1 : Matrix (Fin 5) (Fin 5) ℂ) - blochHam t_p t_f t_fp μ_p k) =
      (E - bandEfp t_p t_f t_fp μ_p) *
      (E - bandEpPlus t_p μ_p) *
      (E - bandE2Plus t_p μ_p k) *
      (E - bandE2Minus t_p μ_p k) *
      (E - bandE1 t_p t_f μ_p k) := by
  set lam : ℂ := E + (μ_p : ℂ)
  set r : ℂ := ((t_fp ^ 2 / t_f : ℝ) : ℂ)
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hr : (t_f : ℂ) * r = (t_fp : ℂ) ^ 2 := by
    have hreal : t_f * (t_fp ^ 2 / t_f) = t_fp ^ 2 := mul_div_cancel₀ (t_fp ^ 2) ht_f
    have hcast : ((t_f * (t_fp ^ 2 / t_f) : ℝ) : ℂ) = ((t_fp ^ 2 : ℝ) : ℂ) :=
      congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
    simpa [r] using hcast
  have hmat : E • (1 : Matrix (Fin 5) (Fin 5) ℂ) - blochHam t_p t_f t_fp μ_p k =
      polyBlochMat lam (t_p : ℂ) (t_f : ℂ) (t_fp : ℂ) r ((Real.sqrt 3 : ℝ) : ℂ)
        (blochPhase₁ k) (star (blochPhase₁ k)) (blochPhase₂ k) (star (blochPhase₂ k))
        (blochG k : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [polyBlochMat, blochHam, muFCrit_def, lam, r]
    ring
  rw [hmat, polyBlochMat_det _ _ _ _ _ _ _ _ _ _ _ hs3 hr
    (blochPhase₁_mul_star k) (blochPhase₂_mul_star k) (blochG_ofReal_eq_phases k)]
  have hsq : (E - bandE2Plus t_p μ_p k) * (E - bandE2Minus t_p μ_p k) =
      lam ^ 2 - (t_p : ℂ) ^ 2 / 4 * (2 * (blochG k : ℂ) + 3) := by
    have hnonneg : 0 ≤ 2 * blochG k + 3 := by linarith [neg_three_div_two_le_blochG k]
    have hsr : ((Real.sqrt (2 * blochG k + 3) : ℝ) : ℂ) ^ 2 = 2 * (blochG k : ℂ) + 3 := by
      norm_cast
      exact Real.sq_sqrt hnonneg
    simp only [bandE2Plus_def, bandE2Minus_def, lam, ofReal_sub, ofReal_add, ofReal_neg,
      ofReal_mul, ofReal_div, ofReal_ofNat]
    linear_combination -((t_p : ℂ) ^ 2 / 4) * hsr
  simp only [bandEfp_def, bandEpPlus_def, bandE1_def, flatBandEnergy_def, lam, r]
  push_cast
  calc
    (E + ↑μ_p + 3 / 2 * ↑t_p - ↑t_fp ^ 2 / ↑t_f) * (E + ↑μ_p - 3 / 2 * ↑t_p) *
        ((E + ↑μ_p) ^ 2 - ↑t_p ^ 2 / 4 * (2 * ↑(blochG k) + 3)) *
        (E + ↑μ_p + 3 / 2 * ↑t_p - 2 * ↑t_f * (↑(blochG k) - 3))
        = (E - (-3 / 2 * ↑t_p - ↑μ_p + ↑t_fp ^ 2 / ↑t_f)) * (E - (3 / 2 * ↑t_p - ↑μ_p)) *
            ((E + ↑μ_p) ^ 2 - ↑t_p ^ 2 / 4 * (2 * ↑(blochG k) + 3)) *
            (E - (-3 * ↑t_p / 2 - ↑μ_p + 2 * ↑t_f * (↑(blochG k) - 3))) := by ring
    _ = (E - (-3 / 2 * ↑t_p - ↑μ_p + ↑t_fp ^ 2 / ↑t_f)) * (E - (3 / 2 * ↑t_p - ↑μ_p)) *
          ((E - bandE2Plus t_p μ_p k) * (E - bandE2Minus t_p μ_p k)) *
          (E - (-3 * ↑t_p / 2 - ↑μ_p + 2 * ↑t_f * (↑(blochG k) - 3))) := by rw [hsq]
    _ = (E - (-3 / 2 * ↑t_p - ↑μ_p + ↑t_fp ^ 2 / ↑t_f)) * (E - (3 / 2 * ↑t_p - ↑μ_p)) *
          (E - bandE2Plus t_p μ_p k) * (E - bandE2Minus t_p μ_p k) *
          (E - (-3 * ↑t_p / 2 - ↑μ_p + 2 * ↑t_f * (↑(blochG k) - 3))) := by ring

end

end Papers.arxiv_2011_10554
