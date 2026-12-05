module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco De Angelis, Marco Behrendt, Liam
   Comerford, Yuanjin Zhang, Michael Beer, "Interval propagation through the discrete Fourier
   transform", arXiv:2012.09778 (v1), https://arxiv.org/abs/2012.09778. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexInterval
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Core Definitions for Interval Propagation through the Discrete Fourier Transform

Core definitions and definitional API for interval-valued signals, the discrete Fourier transform
(DFT), componentwise rectangular bounding boxes, real interval-arithmetic amplitude bounds,
brute-force corner propagation, and iterative convex-hull pruning.

## Main declarations

- `Papers.arxiv_2012_09778.dftWeight`: the DFT twiddle factor $\exp(-i 2\pi k n / N)$.
- `Papers.arxiv_2012_09778.dftCoeff`: the $k$-th DFT coefficient of a real signal of length $N$.
- `Papers.arxiv_2012_09778.IntervalSignal`: a finite sequence of $N$ closed real intervals.
- `Papers.arxiv_2012_09778.InIntervalSignal`: pointwise membership of a real signal in an
  `IntervalSignal`.
- `Papers.arxiv_2012_09778.constPrecisionSignal`: constant-precision interval signal
  $x_n + \xi [-1, 1]$.
- `Papers.arxiv_2012_09778.termBox`: complex rectangular interval enclosing
  $\interx_n \exp(-i 2\pi k n / N)$.
- `Papers.arxiv_2012_09778.boundingBox`: iterative rectangular bounding box of the $k$-th DFT
  coefficient.
- `Papers.arxiv_2012_09778.iaAmplitude`: real interval-arithmetic bound on the $k$-th DFT
  amplitude.
- `Papers.arxiv_2012_09778.bruteForceEndpoints`: finite set of $2^N$ propagated corner sums.
- `Papers.arxiv_2012_09778.IsSelectiveTrace`: iterative convex-hull-preserving endpoint pruning.

## Source correspondence

Formalizes the definitions in `arXiv:2012.09778v1`:
- Section 2 (Equations (1)–(3)): real/complex intervals, interval DFT, amplitude
  spectrum, and constant-precision centered decomposition.
- Section 3 (Equations (4)–(7)): real and complex interval arithmetic via `RealInterval` and
  `ComplexRectInterval`.
- Sections 4–6 (Listings 3–5): brute-force endpoint propagation, selective convex-hull pruning,
  and bounding-box propagation.

## Formalization Notes

In `arXiv:2012.09778v1`, Listing 4 (`Selective`, line 275) contains a typographical index `k*0/N`
in place of `k*n/N` inside the loop over `n`, and Listing 5 (`RigorousBox`, line 300) contains
`intervalsignal[k]` in place of `intervalsignal[n]`. Both definitions here formalize the intended
mathematical recurrences with index `n`.
-/

@[expose] public section

namespace Papers.arxiv_2012_09778

open NumericalAnalysis

/-! ### Twiddle factors and discrete Fourier transform -/

/-- The discrete Fourier transform twiddle factor $\exp(-i 2\pi k n / N)$. -/
noncomputable def dftWeight (N k n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (n : ℝ) / (N : ℝ)))

/-- Unfolding lemma for `dftWeight`. -/
theorem dftWeight_def (N k n : ℕ) :
    dftWeight N k n =
      Complex.exp (-Complex.I * (2 * Real.pi * (k : ℝ) * (n : ℝ) / (N : ℝ))) :=
  rfl

private lemma dftWeight_eq_exp_mul_I (N k n : ℕ) :
    dftWeight N k n =
      Complex.exp (((-(2 * Real.pi * (k : ℝ) * (n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  rw [dftWeight_def]
  congr 1
  push_cast
  ring

/-- Real part of `dftWeight N k n` equals $\cos(2\pi k n / N)$. -/
@[simp]
theorem dftWeight_re (N k n : ℕ) :
    (dftWeight N k n).re = Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (N : ℝ)) := by
  rw [dftWeight_eq_exp_mul_I, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Imaginary part of `dftWeight N k n` equals $-\sin(2\pi k n / N)$. -/
@[simp]
theorem dftWeight_im (N k n : ℕ) :
    (dftWeight N k n).im = -Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) / (N : ℝ)) := by
  rw [dftWeight_eq_exp_mul_I, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- At frequency `k = 0`, every twiddle factor equals `1`. -/
@[simp]
theorem dftWeight_zero_freq (N n : ℕ) : dftWeight N 0 n = 1 := by
  simp [dftWeight_def]

/-- At sample index `n = 0`, every twiddle factor equals `1`. -/
@[simp]
theorem dftWeight_zero_index (N k : ℕ) : dftWeight N k 0 = 1 := by
  simp [dftWeight_def]

/-- Every twiddle factor lies on the unit circle. -/
@[simp]
theorem norm_dftWeight (N k n : ℕ) : ‖dftWeight N k n‖ = 1 := by
  rw [dftWeight_eq_exp_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The $k$-th discrete Fourier transform coefficient of a real signal
$x : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def dftCoeff {N : ℕ} (x : Fin N → ℝ) (k : ℕ) : ℂ :=
  ∑ n : Fin N, (x n : ℂ) * dftWeight N k n

/-- Unfolding lemma for `dftCoeff`. -/
theorem dftCoeff_def {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    dftCoeff x k = ∑ n : Fin N, (x n : ℂ) * dftWeight N k n :=
  rfl

/-- Real part of `dftCoeff x k`. -/
@[simp]
theorem dftCoeff_re {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    (dftCoeff x k).re = ∑ n : Fin N, x n * (dftWeight N k n).re := by
  simp [dftCoeff_def]

/-- Imaginary part of `dftCoeff x k`. -/
@[simp]
theorem dftCoeff_im {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    (dftCoeff x k).im = ∑ n : Fin N, x n * (dftWeight N k n).im := by
  simp [dftCoeff_def]

/-- `dftCoeff` is additive in the input signal. -/
theorem dftCoeff_add {N : ℕ} (x y : Fin N → ℝ) (k : ℕ) :
    dftCoeff (x + y) k = dftCoeff x k + dftCoeff y k := by
  simp [dftCoeff_def, add_mul, Finset.sum_add_distrib]

/-- `dftCoeff` is $\mathbb{R}$-homogeneous in the input signal. -/
theorem dftCoeff_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) (k : ℕ) :
    dftCoeff (c • x) k = (c : ℂ) * dftCoeff x k := by
  simp [dftCoeff_def, Finset.mul_sum, mul_assoc]

/-! ### Interval signals and constant-precision decomposition -/

/-- An interval-valued real signal of length $N$. -/
abbrev IntervalSignal (N : ℕ) : Type := Fin N → RealInterval

/-- Pointwise membership of a real signal $x$ in an interval signal $\interx$. -/
def InIntervalSignal {N : ℕ} (X : IntervalSignal N) (x : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, (X n).mem (x n)

/-- Unfolding lemma for `InIntervalSignal`. -/
theorem inIntervalSignal_def {N : ℕ} (X : IntervalSignal N) (x : Fin N → ℝ) :
    InIntervalSignal X x ↔ ∀ n : Fin N, (X n).mem (x n) :=
  Iff.rfl

/-- Lower-endpoint signal of an `IntervalSignal`. -/
def lowerSignal {N : ℕ} (X : IntervalSignal N) : Fin N → ℝ :=
  fun n ↦ (X n).lo

/-- Upper-endpoint signal of an `IntervalSignal`. -/
def upperSignal {N : ℕ} (X : IntervalSignal N) : Fin N → ℝ :=
  fun n ↦ (X n).hi

/-- The lower-endpoint signal belongs to `X`. -/
theorem lowerSignal_mem {N : ℕ} (X : IntervalSignal N) : InIntervalSignal X (lowerSignal X) :=
  fun n ↦ (X n).mem_lo

/-- The upper-endpoint signal belongs to `X`. -/
theorem upperSignal_mem {N : ℕ} (X : IntervalSignal N) : InIntervalSignal X (upperSignal X) :=
  fun n ↦ (X n).mem_hi

/-- Constant-precision interval signal $x_n + \xi [-1, 1]$ with center signal $x_0$ and precision
$\xi \in \mathbb{R}$. -/
def constPrecisionSignal {N : ℕ} (x₀ : Fin N → ℝ) (ξ : ℝ) : IntervalSignal N :=
  fun n ↦ (RealInterval.singleton (x₀ n)).add (RealInterval.unitInterval.smul ξ)

/-- Unfolding lemma for `constPrecisionSignal`. -/
theorem constPrecisionSignal_def {N : ℕ} (x₀ : Fin N → ℝ) (ξ : ℝ) (n : Fin N) :
    constPrecisionSignal x₀ ξ n =
      (RealInterval.singleton (x₀ n)).add (RealInterval.unitInterval.smul ξ) :=
  rfl

/-- Characterization of membership in `constPrecisionSignal x₀ ξ`. -/
theorem mem_constPrecisionSignal_iff {N : ℕ} (x₀ : Fin N → ℝ) (ξ : ℝ) (x : Fin N → ℝ) :
    InIntervalSignal (constPrecisionSignal x₀ ξ) x ↔
      ∃ δ : Fin N → ℝ, (∀ n, RealInterval.unitInterval.mem (δ n)) ∧ x = x₀ + ξ • δ := by
  constructor
  · intro hx
    have hcomp : ∀ n : Fin N, ∃ d : ℝ, RealInterval.unitInterval.mem d ∧ x n = x₀ n + ξ * d := by
      intro n
      have hn := hx n
      rw [constPrecisionSignal_def, RealInterval.mem_def, RealInterval.add_lo,
        RealInterval.add_hi, RealInterval.singleton_lo, RealInterval.singleton_hi] at hn
      rcases le_total 0 ξ with hξ | hξ
      · rw [RealInterval.smul_lo_of_nonneg hξ, RealInterval.smul_hi_of_nonneg hξ,
          RealInterval.unitInterval_lo, RealInterval.unitInterval_hi] at hn
        rcases eq_or_lt_of_le hξ with rfl | hξpos
        · refine ⟨0, by simp [RealInterval.mem_unitInterval_iff], by linarith⟩
        · refine ⟨(x n - x₀ n) / ξ, ?_, ?_⟩
          · rw [RealInterval.mem_unitInterval_iff, le_div_iff₀ hξpos, div_le_iff₀ hξpos]
            constructor <;> linarith
          · field_simp [ne_of_gt hξpos]
            ring
      · rw [RealInterval.smul_lo_of_nonpos hξ, RealInterval.smul_hi_of_nonpos hξ,
          RealInterval.unitInterval_lo, RealInterval.unitInterval_hi] at hn
        rcases eq_or_lt_of_le hξ with rfl | hξneg
        · refine ⟨0, by simp [RealInterval.mem_unitInterval_iff], by linarith⟩
        · refine ⟨(x n - x₀ n) / ξ, ?_, ?_⟩
          · rw [RealInterval.mem_unitInterval_iff, le_div_iff_of_neg hξneg,
              div_le_iff_of_neg hξneg]
            constructor <;> linarith
          · field_simp [ne_of_lt hξneg]
            ring
    choose δ hδ1 hδ2 using hcomp
    exact ⟨δ, hδ1, funext hδ2⟩
  · rintro ⟨δ, hδ, rfl⟩ n
    rw [constPrecisionSignal_def]
    exact RealInterval.mem_add ((RealInterval.mem_singleton _ _).mpr rfl)
      (RealInterval.mem_smul (hδ n))

/-- Centered-form DFT decomposition for a constant-precision interval signal. -/
theorem dftCoeff_constPrecision {N : ℕ} (x₀ δ : Fin N → ℝ) (ξ : ℝ) (k : ℕ) :
    dftCoeff (x₀ + ξ • δ) k = dftCoeff x₀ k + (ξ : ℂ) * dftCoeff δ k := by
  rw [dftCoeff_add, dftCoeff_smul]

/-! ### Rectangular bounding box and interval-arithmetic amplitude -/

/-- Complex rectangular interval enclosing the product $I \cdot \omega$ for a real interval $I$
and complex weight $\omega$. -/
def termBox (I : RealInterval) (ω : ℂ) : ComplexRectInterval :=
  ⟨I.smul ω.re, I.smul ω.im⟩

/-- Real-part interval of `termBox I ω`. -/
@[simp]
theorem termBox_re (I : RealInterval) (ω : ℂ) : (termBox I ω).re = I.smul ω.re := rfl

/-- Imaginary-part interval of `termBox I ω`. -/
@[simp]
theorem termBox_im (I : RealInterval) (ω : ℂ) : (termBox I ω).im = I.smul ω.im := rfl

/-- Rectangular bounding box accumulated over the first `m` terms of the $k$-th DFT sum. -/
noncomputable def boundingBoxPrefix {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ m : ℕ, m ≤ N → ComplexRectInterval
  | 0, _ => ComplexRectInterval.singleton 0
  | m + 1, hm =>
    (boundingBoxPrefix X k m (Nat.le_of_succ_le hm)).add
      (termBox (X ⟨m, hm⟩) (dftWeight N k m))

/-- Base value of `boundingBoxPrefix` at `m = 0`. -/
@[simp]
theorem boundingBoxPrefix_zero {N : ℕ} (X : IntervalSignal N) (k : ℕ) (h0 : 0 ≤ N) :
    boundingBoxPrefix X k 0 h0 = ComplexRectInterval.singleton 0 :=
  rfl

/-- Inductive step of `boundingBoxPrefix`. -/
@[simp]
theorem boundingBoxPrefix_succ {N : ℕ} (X : IntervalSignal N) (k m : ℕ) (hm : m + 1 ≤ N) :
    boundingBoxPrefix X k (m + 1) hm =
      (boundingBoxPrefix X k m (Nat.le_of_succ_le hm)).add
        (termBox (X ⟨m, hm⟩) (dftWeight N k m)) :=
  rfl

/-- Full complex rectangular bounding box for the $k$-th DFT coefficient (`RigorousBox`). -/
noncomputable def boundingBox {N : ℕ} (X : IntervalSignal N) (k : ℕ) : ComplexRectInterval :=
  boundingBoxPrefix X k N le_rfl

/-- Unfolding lemma for `boundingBox`. -/
theorem boundingBox_def {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    boundingBox X k = boundingBoxPrefix X k N le_rfl :=
  rfl

/-- Real interval-arithmetic amplitude bound
$\sqrt{(\mathrm{Re}\, B_k)^2 + (\mathrm{Im}\, B_k)^2}$ for the $k$-th DFT coefficient. -/
noncomputable def iaAmplitude {N : ℕ} (X : IntervalSignal N) (k : ℕ) : RealInterval :=
  let B := boundingBox X k
  let S := B.re.sq.add B.im.sq
  S.sqrtOfNonneg (add_nonneg B.re.sq_lo_nonneg B.im.sq_lo_nonneg)

/-- Lower endpoint of `iaAmplitude X k`. -/
@[simp]
theorem iaAmplitude_lo {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (iaAmplitude X k).lo =
      Real.sqrt (((boundingBox X k).re.sq.add (boundingBox X k).im.sq).lo) :=
  rfl

/-- Upper endpoint of `iaAmplitude X k`. -/
@[simp]
theorem iaAmplitude_hi {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (iaAmplitude X k).hi =
      Real.sqrt (((boundingBox X k).re.sq.add (boundingBox X k).im.sq).hi) :=
  rfl

/-! ### Brute-force endpoint propagation and selective convex-hull pruning -/

/-- One step of brute-force endpoint propagation, translating every point in `S` by the two
endpoints of `I` scaled by `ω`. -/
noncomputable def bruteForceStep (S : Finset ℂ) (I : RealInterval) (ω : ℂ) : Finset ℂ :=
  by
    classical
    exact S.image (fun z ↦ z + (I.lo : ℂ) * ω) ∪ S.image (fun z ↦ z + (I.hi : ℂ) * ω)

/-- Unfolding lemma for `bruteForceStep`. -/
theorem bruteForceStep_def (S : Finset ℂ) (I : RealInterval) (ω : ℂ) :
    ∃ _ : DecidableEq ℂ,
      bruteForceStep S I ω =
        S.image (fun z ↦ z + (I.lo : ℂ) * ω) ∪ S.image (fun z ↦ z + (I.hi : ℂ) * ω) := by
  classical
  exact ⟨inferInstance, by simp [bruteForceStep]⟩

/-- Membership characterization for `bruteForceStep`. -/
@[simp]
theorem mem_bruteForceStep {S : Finset ℂ} {I : RealInterval} {ω w : ℂ} :
    w ∈ bruteForceStep S I ω ↔
      ∃ z ∈ S, w = z + (I.lo : ℂ) * ω ∨ w = z + (I.hi : ℂ) * ω := by
  classical
  simp only [bruteForceStep, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, hz, Or.inl rfl⟩
    · exact ⟨z, hz, Or.inr rfl⟩
  · rintro ⟨z, hz, rfl | rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩

/-- Brute-force corner sums accumulated over the first `m` samples of `X`. -/
noncomputable def bruteForceEndpointsPrefix {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ m : ℕ, m ≤ N → Finset ℂ
  | 0, _ => {0}
  | m + 1, hm =>
    bruteForceStep (bruteForceEndpointsPrefix X k m (Nat.le_of_succ_le hm))
      (X ⟨m, hm⟩) (dftWeight N k m)

/-- Base value of `bruteForceEndpointsPrefix` at `m = 0`. -/
@[simp]
theorem bruteForceEndpointsPrefix_zero {N : ℕ} (X : IntervalSignal N) (k : ℕ) (h0 : 0 ≤ N) :
    bruteForceEndpointsPrefix X k 0 h0 = {0} :=
  rfl

/-- Inductive step of `bruteForceEndpointsPrefix`. -/
@[simp]
theorem bruteForceEndpointsPrefix_succ {N : ℕ} (X : IntervalSignal N) (k m : ℕ) (hm : m + 1 ≤ N) :
    bruteForceEndpointsPrefix X k (m + 1) hm =
      bruteForceStep (bruteForceEndpointsPrefix X k m (Nat.le_of_succ_le hm))
        (X ⟨m, hm⟩) (dftWeight N k m) :=
  rfl

/-- Full finite set of at most $2^N$ propagated corner sums for the $k$-th DFT coefficient. -/
noncomputable def bruteForceEndpoints {N : ℕ} (X : IntervalSignal N) (k : ℕ) : Finset ℂ :=
  bruteForceEndpointsPrefix X k N le_rfl

/-- Unfolding lemma for `bruteForceEndpoints`. -/
theorem bruteForceEndpoints_def {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    bruteForceEndpoints X k = bruteForceEndpointsPrefix X k N le_rfl :=
  rfl

/-- Predicate specifying that `next` is a valid convex-hull-preserving pruned subset of
`bruteForceStep prev I ω`. -/
def IsHullPrunedStep (prev next : Finset ℂ) (I : RealInterval) (ω : ℂ) : Prop :=
  next ⊆ bruteForceStep prev I ω ∧
    convexHull ℝ (next : Set ℂ) = convexHull ℝ (bruteForceStep prev I ω : Set ℂ)

/-- Unfolding lemma for `IsHullPrunedStep`. -/
theorem isHullPrunedStep_def (prev next : Finset ℂ) (I : RealInterval) (ω : ℂ) :
    IsHullPrunedStep prev next I ω ↔
      next ⊆ bruteForceStep prev I ω ∧
        convexHull ℝ (next : Set ℂ) = convexHull ℝ (bruteForceStep prev I ω : Set ℂ) :=
  Iff.rfl

/-- Predicate specifying that a sequence of finite point sets `H : Fin (N + 1) → Finset ℂ` is a
valid selective-method trace starting from `{0}` and pruning to convex-hull-generating subsets at
each DFT step. -/
def IsSelectiveTrace {N : ℕ} (X : IntervalSignal N) (k : ℕ)
    (H : Fin (N + 1) → Finset ℂ) : Prop :=
  H 0 = {0} ∧
    ∀ (m : ℕ) (hm : m < N),
      IsHullPrunedStep (H ⟨m, Nat.lt_succ_of_lt hm⟩) (H ⟨m + 1, Nat.succ_lt_succ hm⟩)
        (X ⟨m, hm⟩) (dftWeight N k m)

/-- Unfolding lemma for `IsSelectiveTrace`. -/
theorem isSelectiveTrace_def {N : ℕ} (X : IntervalSignal N) (k : ℕ)
    (H : Fin (N + 1) → Finset ℂ) :
    IsSelectiveTrace X k H ↔
      H 0 = {0} ∧
        ∀ (m : ℕ) (hm : m < N),
          IsHullPrunedStep (H ⟨m, Nat.lt_succ_of_lt hm⟩) (H ⟨m + 1, Nat.succ_lt_succ hm⟩)
            (X ⟨m, hm⟩) (dftWeight N k m) :=
  Iff.rfl

end Papers.arxiv_2012_09778
