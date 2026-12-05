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

public import Papers.arxiv_2012_09778.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Bounding-Box Propagation and Interval-Arithmetic Amplitude Bounds

Formalizes the real interval arithmetic rules, the componentwise rectangular bounding-box
propagation (`RigorousBox`), its tightness via extreme corner signals in the brute-force endpoint
set, and the rigorous outer enclosure of the real interval-arithmetic amplitude bound from
`arXiv:2012.09778`. All results are proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2012_09778.smul_eq_ite`: sign-case formula for scalar multiplication of a real
  interval.
- `Papers.arxiv_2012_09778.sq_eq_cases`: three-case formula for squaring a real interval.
- `Papers.arxiv_2012_09778.mem_termBox`: enclosure of $(x : \mathbb{C}) \cdot \omega$ inside
  `termBox I ω`.
- `Papers.arxiv_2012_09778.mem_boundingBox`: rigorous enclosure of `dftCoeff x k` inside
  `boundingBox X k` for every real signal $x \in X$.
- `Papers.arxiv_2012_09778.boundingBox_re_eq_sum`,
  `Papers.arxiv_2012_09778.boundingBox_im_eq_sum`: closed-form endpoint sums for the real and
  imaginary intervals of `boundingBox X k`.
- `Papers.arxiv_2012_09778.exists_corner_re_lo`,
  `Papers.arxiv_2012_09778.exists_corner_re_hi`,
  `Papers.arxiv_2012_09778.exists_corner_im_lo`,
  `Papers.arxiv_2012_09778.exists_corner_im_hi`: attainment of all four rectangular faces of
  `boundingBox X k` by extreme corner signals.
- `Papers.arxiv_2012_09778.boundingBox_re_tight`,
  `Papers.arxiv_2012_09778.boundingBox_im_tight`: equality between the endpoints of
  `boundingBox X k` and the exact infima/suprema of $\mathrm{Re}(\mathcal{F}(x)_k)$ and
  $\mathrm{Im}(\mathcal{F}(x)_k)$ over $x \in X$.
- `Papers.arxiv_2012_09778.boundingBox_encloses_bruteForce`: enclosure of all brute-force
  corner sums in `boundingBox X k` with face attainment by corner endpoints.
- `Papers.arxiv_2012_09778.norm_dftCoeff_mem_iaAmplitude`,
  `Papers.arxiv_2012_09778.iaAmplitude_lo_le_norm`,
  `Papers.arxiv_2012_09778.norm_le_iaAmplitude_hi`: rigorous outer enclosure of the DFT
  amplitude $\|\mathcal{F}(x)_k\|$ inside `iaAmplitude X k`.

## Source correspondence

Formalizes the mathematical properties in `main.tex`:
- Section 3: explicit sign/zero branch
  formulas for interval scalar multiplication and squaring.
- Section 3.1: rigorous outer enclosure of the DFT amplitude via
  real interval arithmetic despite the dependence problem.
- Sections 4 and 6: soundness and exactness
  (tightness) of the bounding box `RigorousBox` enclosing the brute-force corner endpoints.
-/

public section

namespace Papers.arxiv_2012_09778

open NumericalAnalysis

/-! ### Real interval arithmetic branch formulas (Section 3) -/

/-- Explicit sign-case formula for scalar multiplication `I.smul a` of a real interval `I` by a
scalar `a : ℝ`. -/
theorem smul_eq_ite (a : ℝ) (I : RealInterval) :
    I.smul a =
      if hpos : 0 < a then
        ⟨a * I.lo, a * I.hi, mul_le_mul_of_nonneg_left I.le hpos.le⟩
      else if hneg : a < 0 then
        ⟨a * I.hi, a * I.lo, mul_le_mul_of_nonpos_left I.le hneg.le⟩
      else
        RealInterval.singleton 0 := by
  ext <;> split_ifs with hpos hneg
  · exact RealInterval.smul_lo_of_nonneg hpos.le I
  · exact RealInterval.smul_lo_of_nonpos hneg.le I
  · have ha : a = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
    simp [ha]
  · exact RealInterval.smul_hi_of_nonneg hpos.le I
  · exact RealInterval.smul_hi_of_nonpos hneg.le I
  · have ha : a = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
    simp [ha]

/-- Explicit three-case formula for interval squaring `I.sq` according to whether `0 ≤ I.lo`,
`I.hi < 0`, or `0 ∈ I`. -/
theorem sq_eq_cases (I : RealInterval) :
    I.sq =
      if hpos : 0 ≤ I.lo then
        ⟨I.lo ^ 2, I.hi ^ 2, pow_le_pow_left₀ hpos I.le 2⟩
      else if hneg : I.hi < 0 then
        ⟨I.hi ^ 2, I.lo ^ 2, by
          rw [← neg_sq I.hi, ← neg_sq I.lo]
          exact pow_le_pow_left₀ (neg_nonneg.mpr hneg.le) (neg_le_neg I.le) 2⟩
      else
        ⟨0, Max.max (I.lo ^ 2) (I.hi ^ 2), le_trans (sq_nonneg I.lo) (le_max_left _ _)⟩ := by
  ext <;> split_ifs with hpos hneg
  · rw [RealInterval.sq_lo]
    split_ifs with h0
    · have hzero : I.lo = 0 := le_antisymm h0.1 hpos
      simp [hzero]
    · exact min_eq_left (pow_le_pow_left₀ hpos I.le 2)
  · rw [RealInterval.sq_lo]
    split_ifs with h0
    · exfalso; linarith [h0.2]
    · have hhi : I.hi ^ 2 ≤ I.lo ^ 2 := by
        rw [← neg_sq I.hi, ← neg_sq I.lo]
        exact pow_le_pow_left₀ (neg_nonneg.mpr hneg.le) (neg_le_neg I.le) 2
      exact min_eq_right hhi
  · rw [RealInterval.sq_lo]
    split_ifs with h0
    · rfl
    · exfalso
      exact h0 ⟨le_of_not_ge hpos, le_of_not_gt hneg⟩
  · exact max_eq_right (pow_le_pow_left₀ hpos I.le 2)
  · have hhi : I.hi ^ 2 ≤ I.lo ^ 2 := by
      rw [← neg_sq I.hi, ← neg_sq I.lo]
      exact pow_le_pow_left₀ (neg_nonneg.mpr hneg.le) (neg_le_neg I.le) 2
    exact max_eq_left hhi
  · rfl

/-- Endpoint formula for `I.sq` when `0 ≤ I.lo`. -/
theorem sq_of_nonneg {I : RealInterval} (hpos : 0 ≤ I.lo) :
    I.sq.lo = I.lo ^ 2 ∧ I.sq.hi = I.hi ^ 2 := by
  rw [sq_eq_cases]
  split_ifs
  exact ⟨rfl, rfl⟩

/-- Endpoint formula for `I.sq` when `I.hi < 0`. -/
theorem sq_of_neg {I : RealInterval} (hneg : I.hi < 0) :
    I.sq.lo = I.hi ^ 2 ∧ I.sq.hi = I.lo ^ 2 := by
  rw [sq_eq_cases]
  split_ifs with hpos
  · exfalso; linarith [I.le]
  · exact ⟨rfl, rfl⟩

/-- Endpoint formula for `I.sq` when `0 ∈ I`. -/
theorem sq_of_mem_zero {I : RealInterval} (h0 : I.mem 0) :
    I.sq.lo = 0 ∧ I.sq.hi = Max.max (I.lo ^ 2) (I.hi ^ 2) := by
  rw [RealInterval.sq_lo, RealInterval.sq_hi]
  split_ifs with h
  · exact ⟨rfl, rfl⟩
  · exfalso; exact h ⟨h0.1, h0.2⟩

/-! ### Rigorous enclosure and closed-form sums for `boundingBox` -/

/-- Soundness of the single-term complex box `termBox I ω` for `(x : ℂ) * ω` when `x ∈ I`. -/
theorem mem_termBox {I : RealInterval} {x : ℝ} {ω : ℂ} (hx : I.mem x) :
    (termBox I ω).mem ((x : ℂ) * ω) := by
  simp only [ComplexRectInterval.mem_def, termBox_re, termBox_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
  rw [mul_comm x ω.re, mul_comm x ω.im]
  exact ⟨RealInterval.mem_smul hx, RealInterval.mem_smul hx⟩

/-- Prefix enclosure: for every `m ≤ N`, the first `m` terms of `dftCoeff x k` lie inside
`boundingBoxPrefix X k m hm`. -/
theorem mem_boundingBoxPrefix {N : ℕ} {X : IntervalSignal N} {x : Fin N → ℝ}
    (hx : InIntervalSignal X x) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (boundingBoxPrefix X k m hm).mem
        (∑ i : Fin m, (x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : ℂ) * dftWeight N k i.1)
  | 0, h0 => by
      simp [boundingBoxPrefix_zero]
  | m + 1, hm => by
      rw [boundingBoxPrefix_succ, Fin.sum_univ_castSucc]
      refine ComplexRectInterval.mem_add ?_ (mem_termBox (hx ⟨m, hm⟩))
      exact mem_boundingBoxPrefix hx k m (Nat.le_of_succ_le hm)

/-- Rigorous enclosure of the $k$-th DFT coefficient `dftCoeff x k` inside `boundingBox X k` for
every real signal `x` satisfying `InIntervalSignal X x`. -/
theorem mem_boundingBox {N : ℕ} {X : IntervalSignal N} {x : Fin N → ℝ}
    (hx : InIntervalSignal X x) (k : ℕ) :
    (boundingBox X k).mem (dftCoeff x k) := by
  rw [boundingBox_def, dftCoeff_def]
  exact mem_boundingBoxPrefix hx k N le_rfl

private lemma boundingBoxPrefix_re_lo {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (boundingBoxPrefix X k m hm).re.lo =
        ∑ i : Fin m, ((X ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).smul (dftWeight N k i.1).re).lo
  | 0, h0 => by simp
  | m + 1, hm => by
      rw [boundingBoxPrefix_succ, ComplexRectInterval.add_re, RealInterval.add_lo, termBox_re,
        Fin.sum_univ_castSucc]
      exact congrArg (· + _) (boundingBoxPrefix_re_lo X k m (Nat.le_of_succ_le hm))

private lemma boundingBoxPrefix_re_hi {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (boundingBoxPrefix X k m hm).re.hi =
        ∑ i : Fin m, ((X ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).smul (dftWeight N k i.1).re).hi
  | 0, h0 => by simp
  | m + 1, hm => by
      rw [boundingBoxPrefix_succ, ComplexRectInterval.add_re, RealInterval.add_hi, termBox_re,
        Fin.sum_univ_castSucc]
      exact congrArg (· + _) (boundingBoxPrefix_re_hi X k m (Nat.le_of_succ_le hm))

private lemma boundingBoxPrefix_im_lo {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (boundingBoxPrefix X k m hm).im.lo =
        ∑ i : Fin m, ((X ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).smul (dftWeight N k i.1).im).lo
  | 0, h0 => by simp
  | m + 1, hm => by
      rw [boundingBoxPrefix_succ, ComplexRectInterval.add_im, RealInterval.add_lo, termBox_im,
        Fin.sum_univ_castSucc]
      exact congrArg (· + _) (boundingBoxPrefix_im_lo X k m (Nat.le_of_succ_le hm))

private lemma boundingBoxPrefix_im_hi {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (boundingBoxPrefix X k m hm).im.hi =
        ∑ i : Fin m, ((X ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).smul (dftWeight N k i.1).im).hi
  | 0, h0 => by simp
  | m + 1, hm => by
      rw [boundingBoxPrefix_succ, ComplexRectInterval.add_im, RealInterval.add_hi, termBox_im,
        Fin.sum_univ_castSucc]
      exact congrArg (· + _) (boundingBoxPrefix_im_hi X k m (Nat.le_of_succ_le hm))

/-- Explicit finite-sum representation for the real-part endpoints of `boundingBox X k`. -/
theorem boundingBox_re_eq_sum {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (boundingBox X k).re.lo =
      ∑ n : Fin N, Min.min ((dftWeight N k n).re * (X n).lo)
        ((dftWeight N k n).re * (X n).hi) ∧
    (boundingBox X k).re.hi =
      ∑ n : Fin N, Max.max ((dftWeight N k n).re * (X n).lo)
        ((dftWeight N k n).re * (X n).hi) := by
  rw [boundingBox_def]
  exact ⟨boundingBoxPrefix_re_lo X k N le_rfl, boundingBoxPrefix_re_hi X k N le_rfl⟩

/-- Explicit finite-sum representation for the imaginary-part endpoints of `boundingBox X k`. -/
theorem boundingBox_im_eq_sum {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (boundingBox X k).im.lo =
      ∑ n : Fin N, Min.min ((dftWeight N k n).im * (X n).lo)
        ((dftWeight N k n).im * (X n).hi) ∧
    (boundingBox X k).im.hi =
      ∑ n : Fin N, Max.max ((dftWeight N k n).im * (X n).lo)
        ((dftWeight N k n).im * (X n).hi) := by
  rw [boundingBox_def]
  exact ⟨boundingBoxPrefix_im_lo X k N le_rfl, boundingBoxPrefix_im_hi X k N le_rfl⟩

/-! ### Tightness via extreme corner signals and brute-force endpoints -/

private noncomputable def argminEndpoint (I : RealInterval) (c : ℝ) : ℝ :=
  if 0 ≤ c then I.lo else I.hi

private noncomputable def argmaxEndpoint (I : RealInterval) (c : ℝ) : ℝ :=
  if 0 ≤ c then I.hi else I.lo

private lemma argminEndpoint_eq_endpoints (I : RealInterval) (c : ℝ) :
    argminEndpoint I c = I.lo ∨ argminEndpoint I c = I.hi := by
  dsimp [argminEndpoint]
  split_ifs <;> simp

private lemma argmaxEndpoint_eq_endpoints (I : RealInterval) (c : ℝ) :
    argmaxEndpoint I c = I.lo ∨ argmaxEndpoint I c = I.hi := by
  dsimp [argmaxEndpoint]
  split_ifs <;> simp

private lemma argminEndpoint_mem (I : RealInterval) (c : ℝ) :
    I.mem (argminEndpoint I c) := by
  dsimp [argminEndpoint]
  split_ifs
  · exact I.mem_lo
  · exact I.mem_hi

private lemma argmaxEndpoint_mem (I : RealInterval) (c : ℝ) :
    I.mem (argmaxEndpoint I c) := by
  dsimp [argmaxEndpoint]
  split_ifs
  · exact I.mem_hi
  · exact I.mem_lo

private lemma argminEndpoint_mul_eq (I : RealInterval) (c : ℝ) :
    argminEndpoint I c * c = Min.min (c * I.lo) (c * I.hi) := by
  dsimp [argminEndpoint]
  split_ifs with hc
  · rw [mul_comm]
    exact (RealInterval.smul_lo_of_nonneg hc I).symm
  · rw [mul_comm]
    exact (RealInterval.smul_lo_of_nonpos (le_of_not_ge hc) I).symm

private lemma argmaxEndpoint_mul_eq (I : RealInterval) (c : ℝ) :
    argmaxEndpoint I c * c = Max.max (c * I.lo) (c * I.hi) := by
  dsimp [argmaxEndpoint]
  split_ifs with hc
  · rw [mul_comm]
    exact (RealInterval.smul_hi_of_nonneg hc I).symm
  · rw [mul_comm]
    exact (RealInterval.smul_hi_of_nonpos (le_of_not_ge hc) I).symm

/-- Existence of an extreme corner signal attaining `(boundingBox X k).re.lo`. -/
theorem exists_corner_re_lo {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ x : Fin N → ℝ,
      (∀ n, x n = (X n).lo ∨ x n = (X n).hi) ∧
      InIntervalSignal X x ∧
      (dftCoeff x k).re = (boundingBox X k).re.lo := by
  refine ⟨fun n ↦ argminEndpoint (X n) (dftWeight N k n).re,
    fun n ↦ argminEndpoint_eq_endpoints (X n) (dftWeight N k n).re,
    fun n ↦ argminEndpoint_mem (X n) (dftWeight N k n).re, ?_⟩
  rw [dftCoeff_re, (boundingBox_re_eq_sum X k).1]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact argminEndpoint_mul_eq (X n) (dftWeight N k n).re

/-- Existence of an extreme corner signal attaining `(boundingBox X k).re.hi`. -/
theorem exists_corner_re_hi {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ x : Fin N → ℝ,
      (∀ n, x n = (X n).lo ∨ x n = (X n).hi) ∧
      InIntervalSignal X x ∧
      (dftCoeff x k).re = (boundingBox X k).re.hi := by
  refine ⟨fun n ↦ argmaxEndpoint (X n) (dftWeight N k n).re,
    fun n ↦ argmaxEndpoint_eq_endpoints (X n) (dftWeight N k n).re,
    fun n ↦ argmaxEndpoint_mem (X n) (dftWeight N k n).re, ?_⟩
  rw [dftCoeff_re, (boundingBox_re_eq_sum X k).2]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact argmaxEndpoint_mul_eq (X n) (dftWeight N k n).re

/-- Existence of an extreme corner signal attaining `(boundingBox X k).im.lo`. -/
theorem exists_corner_im_lo {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ x : Fin N → ℝ,
      (∀ n, x n = (X n).lo ∨ x n = (X n).hi) ∧
      InIntervalSignal X x ∧
      (dftCoeff x k).im = (boundingBox X k).im.lo := by
  refine ⟨fun n ↦ argminEndpoint (X n) (dftWeight N k n).im,
    fun n ↦ argminEndpoint_eq_endpoints (X n) (dftWeight N k n).im,
    fun n ↦ argminEndpoint_mem (X n) (dftWeight N k n).im, ?_⟩
  rw [dftCoeff_im, (boundingBox_im_eq_sum X k).1]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact argminEndpoint_mul_eq (X n) (dftWeight N k n).im

/-- Existence of an extreme corner signal attaining `(boundingBox X k).im.hi`. -/
theorem exists_corner_im_hi {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∃ x : Fin N → ℝ,
      (∀ n, x n = (X n).lo ∨ x n = (X n).hi) ∧
      InIntervalSignal X x ∧
      (dftCoeff x k).im = (boundingBox X k).im.hi := by
  refine ⟨fun n ↦ argmaxEndpoint (X n) (dftWeight N k n).im,
    fun n ↦ argmaxEndpoint_eq_endpoints (X n) (dftWeight N k n).im,
    fun n ↦ argmaxEndpoint_mem (X n) (dftWeight N k n).im, ?_⟩
  rw [dftCoeff_im, (boundingBox_im_eq_sum X k).2]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact argmaxEndpoint_mul_eq (X n) (dftWeight N k n).im

/-- Tightness of the real-part interval of `boundingBox X k`: its endpoints equal the exact
infimum and supremum of `(dftCoeff x k).re` over all `x` in `X`. -/
theorem boundingBox_re_tight {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (boundingBox X k).re.lo =
      sInf { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ (dftCoeff x k).re = r } ∧
    (boundingBox X k).re.hi =
      sSup { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ (dftCoeff x k).re = r } := by
  set S : Set ℝ := { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ (dftCoeff x k).re = r }
  obtain ⟨x_lo, _, hx_lo, hre_lo⟩ := exists_corner_re_lo X k
  obtain ⟨x_hi, _, hx_hi, hre_hi⟩ := exists_corner_re_hi X k
  have hmem_lo : (boundingBox X k).re.lo ∈ S := ⟨x_lo, hx_lo, hre_lo⟩
  have hmem_hi : (boundingBox X k).re.hi ∈ S := ⟨x_hi, hx_hi, hre_hi⟩
  have hlb : ∀ r ∈ S, (boundingBox X k).re.lo ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    exact ((mem_boundingBox hx k).1).1
  have hub : ∀ r ∈ S, r ≤ (boundingBox X k).re.hi := by
    rintro r ⟨x, hx, rfl⟩
    exact ((mem_boundingBox hx k).1).2
  exact ⟨le_antisymm (le_csInf ⟨_, hmem_lo⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem_lo),
    le_antisymm (le_csSup ⟨_, hub⟩ hmem_hi) (csSup_le ⟨_, hmem_hi⟩ hub)⟩

/-- Tightness of the imaginary-part interval of `boundingBox X k`: its endpoints equal the exact
infimum and supremum of `(dftCoeff x k).im` over all `x` in `X`. -/
theorem boundingBox_im_tight {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (boundingBox X k).im.lo =
      sInf { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ (dftCoeff x k).im = r } ∧
    (boundingBox X k).im.hi =
      sSup { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ (dftCoeff x k).im = r } := by
  set S : Set ℝ := { r : ℝ | ∃ x : Fin N → ℝ, InIntervalSignal X x ∧ (dftCoeff x k).im = r }
  obtain ⟨x_lo, _, hx_lo, him_lo⟩ := exists_corner_im_lo X k
  obtain ⟨x_hi, _, hx_hi, him_hi⟩ := exists_corner_im_hi X k
  have hmem_lo : (boundingBox X k).im.lo ∈ S := ⟨x_lo, hx_lo, him_lo⟩
  have hmem_hi : (boundingBox X k).im.hi ∈ S := ⟨x_hi, hx_hi, him_hi⟩
  have hlb : ∀ r ∈ S, (boundingBox X k).im.lo ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    exact ((mem_boundingBox hx k).2).1
  have hub : ∀ r ∈ S, r ≤ (boundingBox X k).im.hi := by
    rintro r ⟨x, hx, rfl⟩
    exact ((mem_boundingBox hx k).2).2
  exact ⟨le_antisymm (le_csInf ⟨_, hmem_lo⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem_lo),
    le_antisymm (le_csSup ⟨_, hub⟩ hmem_hi) (csSup_le ⟨_, hmem_hi⟩ hub)⟩

private lemma mem_boundingBoxPrefix_of_mem_bruteForcePrefix {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N) {z : ℂ},
      z ∈ bruteForceEndpointsPrefix X k m hm → (boundingBoxPrefix X k m hm).mem z
  | 0, h0, z, hz => by
      rw [bruteForceEndpointsPrefix_zero, Finset.mem_singleton] at hz
      rw [boundingBoxPrefix_zero, ComplexRectInterval.mem_singleton]
      exact hz
  | m + 1, hm, z, hz => by
      rw [bruteForceEndpointsPrefix_succ, mem_bruteForceStep] at hz
      rcases hz with ⟨w, hw, rfl | rfl⟩
      · rw [boundingBoxPrefix_succ]
        exact ComplexRectInterval.mem_add
          (mem_boundingBoxPrefix_of_mem_bruteForcePrefix X k m (Nat.le_of_succ_le hm) hw)
          (mem_termBox (X ⟨m, hm⟩).mem_lo)
      · rw [boundingBoxPrefix_succ]
        exact ComplexRectInterval.mem_add
          (mem_boundingBoxPrefix_of_mem_bruteForcePrefix X k m (Nat.le_of_succ_le hm) hw)
          (mem_termBox (X ⟨m, hm⟩).mem_hi)

private lemma sum_mem_bruteForceEndpointsPrefix {N : ℕ} {X : IntervalSignal N} {x : Fin N → ℝ}
    (hx : ∀ n, x n = (X n).lo ∨ x n = (X n).hi) (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      (∑ i : Fin m, (x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : ℂ) * dftWeight N k i.1) ∈
        bruteForceEndpointsPrefix X k m hm
  | 0, h0 => by
      simp [bruteForceEndpointsPrefix_zero]
  | m + 1, hm => by
      rw [bruteForceEndpointsPrefix_succ, mem_bruteForceStep, Fin.sum_univ_castSucc]
      refine ⟨_, sum_mem_bruteForceEndpointsPrefix hx k m (Nat.le_of_succ_le hm), ?_⟩
      rcases hx ⟨m, hm⟩ with hlo | hhi
      · exact Or.inl (by simp [hlo])
      · exact Or.inr (by simp [hhi])

/-- Every corner signal `x` (choosing `(X n).lo` or `(X n).hi` at each sample) has `dftCoeff x k`
in `bruteForceEndpoints X k`. -/
theorem dftCoeff_mem_bruteForceEndpoints {N : ℕ} {X : IntervalSignal N} {x : Fin N → ℝ}
    (hx : ∀ n, x n = (X n).lo ∨ x n = (X n).hi) (k : ℕ) :
    dftCoeff x k ∈ bruteForceEndpoints X k := by
  rw [bruteForceEndpoints_def, dftCoeff_def]
  exact sum_mem_bruteForceEndpointsPrefix hx k N le_rfl

/-- `boundingBox X k` encloses every point in `bruteForceEndpoints X k`, and four points in
`bruteForceEndpoints X k` attain the four rectangular boundary values `(boundingBox X k).re.lo`,
`(boundingBox X k).re.hi`, `(boundingBox X k).im.lo`, and `(boundingBox X k).im.hi`. -/
theorem boundingBox_encloses_bruteForce {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    (∀ z ∈ bruteForceEndpoints X k, (boundingBox X k).mem z) ∧
      (∃ z ∈ bruteForceEndpoints X k, z.re = (boundingBox X k).re.lo) ∧
      (∃ z ∈ bruteForceEndpoints X k, z.re = (boundingBox X k).re.hi) ∧
      (∃ z ∈ bruteForceEndpoints X k, z.im = (boundingBox X k).im.lo) ∧
      (∃ z ∈ bruteForceEndpoints X k, z.im = (boundingBox X k).im.hi) := by
  obtain ⟨x_re_lo, hcr_lo, _, hre_lo⟩ := exists_corner_re_lo X k
  obtain ⟨x_re_hi, hcr_hi, _, hre_hi⟩ := exists_corner_re_hi X k
  obtain ⟨x_im_lo, hci_lo, _, him_lo⟩ := exists_corner_im_lo X k
  obtain ⟨x_im_hi, hci_hi, _, him_hi⟩ := exists_corner_im_hi X k
  refine ⟨?_, ⟨dftCoeff x_re_lo k, dftCoeff_mem_bruteForceEndpoints hcr_lo k, hre_lo⟩,
    ⟨dftCoeff x_re_hi k, dftCoeff_mem_bruteForceEndpoints hcr_hi k, hre_hi⟩,
    ⟨dftCoeff x_im_lo k, dftCoeff_mem_bruteForceEndpoints hci_lo k, him_lo⟩,
    ⟨dftCoeff x_im_hi k, dftCoeff_mem_bruteForceEndpoints hci_hi k, him_hi⟩⟩
  intro z hz
  rw [boundingBox_def]
  rw [bruteForceEndpoints_def] at hz
  exact mem_boundingBoxPrefix_of_mem_bruteForcePrefix X k N le_rfl hz

/-! ### Rigorous outer enclosure of interval-arithmetic amplitude (Section 3.1) -/

/-- For every real signal `x` in `X`, the $k$-th DFT amplitude `‖dftCoeff x k‖` belongs to the
real interval-arithmetic amplitude enclosure `iaAmplitude X k`. -/
theorem norm_dftCoeff_mem_iaAmplitude {N : ℕ} {X : IntervalSignal N} {x : Fin N → ℝ}
    (hx : InIntervalSignal X x) (k : ℕ) :
    (iaAmplitude X k).mem ‖dftCoeff x k‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hbox := mem_boundingBox hx k
  have hre2 := RealInterval.mem_sq hbox.1
  have him2 := RealInterval.mem_sq hbox.2
  have hsum := RealInterval.mem_add hre2 him2
  exact RealInterval.mem_sqrtOfNonneg
    (add_nonneg (boundingBox X k).re.sq_lo_nonneg (boundingBox X k).im.sq_lo_nonneg) hsum

/-- Lower bound from real interval arithmetic: `(iaAmplitude X k).lo ≤ ‖dftCoeff x k‖`. -/
theorem iaAmplitude_lo_le_norm {N : ℕ} {X : IntervalSignal N} {x : Fin N → ℝ}
    (hx : InIntervalSignal X x) (k : ℕ) :
    (iaAmplitude X k).lo ≤ ‖dftCoeff x k‖ :=
  (norm_dftCoeff_mem_iaAmplitude hx k).1

/-- Upper bound from real interval arithmetic: `‖dftCoeff x k‖ ≤ (iaAmplitude X k).hi`. -/
theorem norm_le_iaAmplitude_hi {N : ℕ} {X : IntervalSignal N} {x : Fin N → ℝ}
    (hx : InIntervalSignal X x) (k : ℕ) :
    ‖dftCoeff x k‖ ≤ (iaAmplitude X k).hi :=
  (norm_dftCoeff_mem_iaAmplitude hx k).2

/-- The lower endpoint of `iaAmplitude X k` is always nonnegative. -/
theorem iaAmplitude_lo_nonneg {N : ℕ} (X : IntervalSignal N) (k : ℕ) :
    0 ≤ (iaAmplitude X k).lo :=
  Real.sqrt_nonneg _

end Papers.arxiv_2012_09778
