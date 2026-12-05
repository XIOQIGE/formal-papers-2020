module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2011_12173.MirrorDescent
public import TauCeti.Topology.Algebra.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Designs, Haar Moments, and Random Quantum Circuits

This module formalizes Section 4, Theorem 2.1, and Appendix A of Daniel Stilck França and
Raul Garcia-Patron, *A game of quantum advantage: linking verification and simulation*
(`arXiv:2011.12173`, `main.tex` L374–378, L502–515, L719–762, L1010–1049):

## Main definitions

* `Papers.arxiv_2011_12173.unitaryHaarMeasure`: normalized Haar probability measure `μ_G`
  on the compact unitary group `U(2^n)`.
* `Papers.arxiv_2011_12173.kronPow`, `twirlChannel`, `twirlChannelLinear`: the `t`-fold
  twirling channel `𝒢^{(t)}_τ(X) = ∫ U^{⊗ t} X (U†)^{⊗ t} dτ`.
* `Papers.arxiv_2011_12173.diamondNorm`: diamond norm `‖Ψ‖_◇ = sup_{‖X‖₁ ≤ 1} ‖(Ψ ⊗ id)(X)‖₁`.
* `Papers.arxiv_2011_12173.IsApproxUnitaryDesign`: `η`-approximate unitary `t`-design in
  diamond norm (`main.tex` L506–509).
* `Papers.arxiv_2011_12173.circuitOutputDist`: computational-basis output distribution
  `ν_U(x) = |⟨x | U | 0^n⟩|²` (`main.tex` L512).

## Main results

* `haar_second_moment`, `haar_fourth_moment`: exact Haar moments
  `𝔼[|⟨x|U|0⟩|²] = 2⁻ⁿ` and `𝔼[|⟨x|U|0⟩|⁴] = 2 / (2^n (2^n + 1))` (`main.tex` L1022).
* `approxTwoDesign_fourth_moment_le`, `approxTwoDesign_expected_renyiTwo_ge`,
  `approxTwoDesign_collision_prob_le`, `approxTwoDesign_shannon_entropy_ge` (Proposition A.1,
  `prop:lowershannon` with repaired `2 + ε`, plus `not_prop_lowershannon_literal_sub` for the
  `2 - ε` typo in `main.tex` L1016).
* `entropy_lower_bound_approxTwoDesign` (Lemma 4.1, `lem:entropycondition`):
  `S(ν_U) ≥ n + log₂(δ) - log₂(3)` with probability at least `1 - δ`.
* `distinguishing_implies_classical_simulation`, `distinguishing_poly_sampling_bound`
  (Theorem 4.1, `thm:distinguishingandsimulating`, and Theorem 2.1, `thm:finite rounds`, plus
  `not_thm_distinguishing_literal_eq` for the `=` vs. `≤` typo in `main.tex` L741).
-/

public section

namespace Papers.arxiv_2011_12173

open Finset Matrix MeasureTheory Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ComplexOrder

/-! ### Output distribution of a unitary circuit -/

/-- The all-zero computational basis string `0^n ∈ {0, 1}^n`. -/
@[expose] def zeroBitString (n : ℕ) : BitString n := fun _ ↦ false

/-- Every coordinate of `zeroBitString n` is `false`. -/
theorem zeroBitString_apply (n : ℕ) (i : Fin n) : zeroBitString n i = false :=
  rfl

/-- Column norm identity for any unitary matrix on `{0, 1}^n`:
`∑ x, ‖U x y‖² = 1`. -/
theorem unitary_sum_sq_norm_col {n : ℕ} (U : Matrix.unitaryGroup (BitString n) ℂ)
    (y : BitString n) :
    ∑ x : BitString n, ‖(U : Matrix (BitString n) (BitString n) ℂ) x y‖ ^ 2 = 1 := by
  have hU : (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
      (U : Matrix (BitString n) (BitString n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have hdiag := congrFun (congrFun hU y) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hc : (star ((U : Matrix (BitString n) (BitString n) ℂ) x y) *
      (U : Matrix (BitString n) (BitString n) ℂ) x y).re =
      ‖(U : Matrix (BitString n) (BitString n) ℂ) x y‖ ^ 2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact hc.symm

/-- Computational-basis output distribution `ν_U(x) = |⟨x | U | 0^n⟩|²` of a unitary `U`
(`main.tex` L512). -/
noncomputable def circuitOutputDist {n : ℕ} (U : Matrix.unitaryGroup (BitString n) ℂ) :
    PMF (BitString n) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (‖(U : Matrix (BitString n) (BitString n) ℂ) x
      (zeroBitString n)‖ ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ sq_nonneg _),
      unitary_sum_sq_norm_col U (zeroBitString n), ENNReal.ofReal_one])

/-- Pointwise real probability of `circuitOutputDist U`. -/
theorem circuitOutputDist_toReal {n : ℕ} (U : Matrix.unitaryGroup (BitString n) ℂ)
    (x : BitString n) :
    (circuitOutputDist U x).toReal =
      ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 := by
  rw [circuitOutputDist, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sq_nonneg _)]

/-! ### Haar probability measure on `U(2^n)` and exact 2nd/4th moments -/

/-- The whole compact unitary group `U(2^n)` as a `PositiveCompacts` set. -/
noncomputable def unitaryPositiveCompacts (n : ℕ) :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (BitString n) ℂ) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Normalized Haar probability measure `μ_G` on the compact unitary group `U(2^n)`. -/
noncomputable def unitaryHaarMeasure (n : ℕ) :
    Measure (Matrix.unitaryGroup (BitString n) ℂ) :=
  Measure.haarMeasure (unitaryPositiveCompacts n)

/-- `unitaryHaarMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_unitaryHaarMeasure (n : ℕ) :
    IsProbabilityMeasure (unitaryHaarMeasure n) :=
  ⟨by
    change Measure.haarMeasure (unitaryPositiveCompacts n) (unitaryPositiveCompacts n) = 1
    exact Measure.haarMeasure_self⟩

/-- `unitaryHaarMeasure n` is left-invariant under multiplication. -/
theorem isMulLeftInvariant_unitaryHaarMeasure (n : ℕ) :
    Measure.IsMulLeftInvariant (unitaryHaarMeasure n) :=
  Measure.isMulLeftInvariant_haarMeasure (unitaryPositiveCompacts n)

/-- Continuity of the `(x, y)` matrix entry on `U(2^n)`. -/
private theorem continuous_unitary_entry {n : ℕ} (x y : BitString n) :
    Continuous (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
      (U : Matrix (BitString n) (BitString n) ℂ) x y) :=
  (continuous_apply y).comp ((continuous_apply x).comp continuous_subtype_val)

/-- Permutation matrix `P_σ ∈ U(2^n)` acting on rows by `(P_σ * U) i j = U (σ i) j`. -/
private def permUnitary {n : ℕ} (σ : Equiv.Perm (BitString n)) :
    Matrix.unitaryGroup (BitString n) ℂ :=
  ⟨Matrix.of fun i j ↦ if j = σ i then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, σ.injective.ne hij]⟩

private theorem permUnitary_mul_apply {n : ℕ} (σ : Equiv.Perm (BitString n))
    (U : Matrix.unitaryGroup (BitString n) ℂ) (i j : BitString n) :
    ((permUnitary σ * U : Matrix.unitaryGroup (BitString n) ℂ) :
      Matrix (BitString n) (BitString n) ℂ) i j =
      (U : Matrix (BitString n) (BitString n) ℂ) (σ i) j := by
  change ((permUnitary σ : Matrix (BitString n) (BitString n) ℂ) *
    (U : Matrix (BitString n) (BitString n) ℂ)) i j = _
  simp [permUnitary, Matrix.mul_apply]

/-- Diagonal phase unitary multiplying row `y` by `c` (`‖c‖ = 1`) and fixing all other rows. -/
private def phaseUnitary {n : ℕ} (y : BitString n) (c : ℂ) (hc : c * star c = 1) :
    Matrix.unitaryGroup (BitString n) ℂ :=
  ⟨Matrix.diagonal (fun i ↦ if i = y then c else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hiy : i = y
      · simp only [hiy, ↓reduceIte, Pi.star_apply, hc]
      · simp [hiy]
    · simp [hij]⟩

private theorem phaseUnitary_mul_apply {n : ℕ} (y : BitString n) (c : ℂ) (hc : c * star c = 1)
    (U : Matrix.unitaryGroup (BitString n) ℂ) (i j : BitString n) :
    ((phaseUnitary y c hc * U : Matrix.unitaryGroup (BitString n) ℂ) :
      Matrix (BitString n) (BitString n) ℂ) i j =
      (if i = y then c else 1) * (U : Matrix (BitString n) (BitString n) ℂ) i j := by
  change (Matrix.diagonal (fun k ↦ if k = y then c else 1) *
    (U : Matrix (BitString n) (BitString n) ℂ)) i j = _
  simp [Matrix.diagonal_mul]

/-- Unitary acting as a `2 × 2` Hadamard gate on coordinates `{x, y}` (`x ≠ y`) and as the
identity on all other coordinates. -/
private noncomputable def hadamardTwoUnitary {n : ℕ} {x y : BitString n} (hxy : x ≠ y) :
    Matrix.unitaryGroup (BitString n) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  ⟨Matrix.of fun i j ↦
      if i = x ∧ j = x then s
      else if i = x ∧ j = y then s
      else if i = y ∧ j = x then s
      else if i = y ∧ j = y then -s
      else if i = j then 1
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs2 : s * s = (2 : ℂ)⁻¹ := by
      have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      dsimp only [s]
      rw [← Complex.ofReal_mul, hr]
      norm_num
    have hsstar : star s = s := Complex.conj_ofReal _
    have hsum_xy (i₀ : BitString n) (hi₀ : i₀ = x ∨ i₀ = y) (j : BitString n) :
        ∑ k : BitString n,
          (if i₀ = x ∧ k = x then s else if i₀ = x ∧ k = y then s
            else if i₀ = y ∧ k = x then s else if i₀ = y ∧ k = y then -s
            else if i₀ = k then 1 else 0) *
          star (if j = x ∧ k = x then s else if j = x ∧ k = y then s
            else if j = y ∧ k = x then s else if j = y ∧ k = y then -s
            else if j = k then 1 else 0) =
          (if i₀ = x then s else s) * star (if j = x then s else if j = y then s else 0) +
          (if i₀ = x then s else -s) * star (if j = x then s else if j = y then -s else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          have hky : k ≠ y := (Finset.mem_erase.mp hk).1
          have hkx : k ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rcases hi₀ with rfl | rfl <;> simp [hkx, hky, hxy, hxy.symm, hkx.symm, hky.symm],
        add_zero]
      rcases hi₀ with h | h
      · rw [h]
        by_cases hjx : j = x
        · rw [hjx]; simp [hxy.symm]
        · by_cases hjy : j = y
          · rw [hjy]; simp [hxy, hxy.symm]
          · simp [hxy, hxy.symm, hjx, hjy]
      · rw [h]
        by_cases hjx : j = x
        · rw [hjx]; simp [hxy, hxy.symm]
        · by_cases hjy : j = y
          · rw [hjy]; simp [hxy, hxy.symm]
          · simp [hxy, hxy.symm, hjx, hjy]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hix : i = x
    · rw [hix, hsum_xy x (Or.inl rfl) j]
      by_cases hjx : j = x
      · rw [hjx]; simp only [↓reduceIte, hsstar, hs2]; ring
      · by_cases hjy : j = y
        · rw [hjy]; simp only [hxy.symm, hxy, ↓reduceIte, star_neg, hsstar, mul_neg]; ring
        · simp [hjx, hjy, Ne.symm hjx]
    · by_cases hiy : i = y
      · rw [hiy, hsum_xy y (Or.inr rfl) j]
        by_cases hjx : j = x
        · rw [hjx]; simp only [hxy.symm, ↓reduceIte, hsstar]; ring
        · by_cases hjy : j = y
          · rw [hjy]
            simp only [hxy.symm, ↓reduceIte, star_neg, hsstar, neg_mul, mul_neg, neg_neg, hs2]
            ring
          · simp [hjx, hjy, Ne.symm hjy]
      · have hterm (k : BitString n) :
            (if i = x ∧ k = x then s else if i = x ∧ k = y then s
              else if i = y ∧ k = x then s else if i = y ∧ k = y then -s
              else if i = k then 1 else 0) = if i = k then 1 else 0 := by
          simp [hix, hiy]
        simp only [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        by_cases hij : i = j
        · rw [hij]; simp [hix, hiy, ← hij]
        · by_cases hjx : j = x
          · rw [hjx]; simp [hix, hiy, Ne.symm hix]
          · by_cases hjy : j = y
            · rw [hjy]; simp [hix, hiy, Ne.symm hiy]
            · simp [hix, hiy, hjx, hjy, hij, Ne.symm hij]⟩

private theorem hadamardTwoUnitary_mul_apply_left {n : ℕ} {x y : BitString n} (hxy : x ≠ y)
    (U : Matrix.unitaryGroup (BitString n) ℂ) (j : BitString n) :
    ((hadamardTwoUnitary hxy * U : Matrix.unitaryGroup (BitString n) ℂ) :
      Matrix (BitString n) (BitString n) ℂ) x j =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((U : Matrix (BitString n) (BitString n) ℂ) x j +
          (U : Matrix (BitString n) (BitString n) ℂ) y j) := by
  change ((hadamardTwoUnitary hxy : Matrix (BitString n) (BitString n) ℂ) *
    (U : Matrix (BitString n) (BitString n) ℂ)) x j = _
  simp only [hadamardTwoUnitary, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)]
  rw [Finset.sum_eq_zero fun k hk ↦ by
    have hky : k ≠ y := (Finset.mem_erase.mp hk).1
    have hkx : k ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hkx, hky, hxy, hkx.symm], add_zero]
  simp only [hxy.symm, and_self, ↓reduceIte, and_false, mul_add]

/-- **Haar second moment** (`main.tex` L1022):
`𝔼_{U ∼ μ_G}[|⟨x | U | 0^n⟩|²] = 2⁻ⁿ`. -/
theorem haar_second_moment (n : ℕ) (x : BitString n) :
    ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2
      ∂(unitaryHaarMeasure n) = ((2 : ℝ) ^ n)⁻¹ := by
  have : IsProbabilityMeasure (unitaryHaarMeasure n) := isProbabilityMeasure_unitaryHaarMeasure n
  have : Measure.IsMulLeftInvariant (unitaryHaarMeasure n) :=
    isMulLeftInvariant_unitaryHaarMeasure n
  have hint (y : BitString n) :
      Integrable (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2)
        (unitaryHaarMeasure n) :=
    ((continuous_unitary_entry y (zeroBitString n)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq (y : BitString n) :
      ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2
        ∂(unitaryHaarMeasure n) =
      ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2
        ∂(unitaryHaarMeasure n) := by
    have hinv := MeasureTheory.integral_mul_left_eq_self
      (μ := unitaryHaarMeasure n)
      (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2)
      (permUnitary (Equiv.swap x y))
    rw [← hinv]
    congr 1
    ext U
    rw [permUnitary_mul_apply, Equiv.swap_apply_left]
  have hsum : ∑ y : BitString n,
      ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2
        ∂(unitaryHaarMeasure n) = 1 := by
    rw [← integral_finsetSum _ (fun y _ ↦ hint y)]
    simp only [unitary_sum_sq_norm_col, integral_const, probReal_univ, smul_eq_mul, mul_one]
  simp only [heq, Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at hsum
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-- Complex norm-fourth expansion used in the Hadamard invariance step for the Haar 4th moment. -/
private theorem norm_add_pow_four (a b : ℂ) :
    ‖a + b‖ ^ 4 = ‖a‖ ^ 4 + ‖b‖ ^ 4 + 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2) +
      2 * (a ^ 2 * (star b) ^ 2).re + 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * (a * star b).re := by
  have h2 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
    have hmul : (a + b) * star (a + b) =
        a * star a + b * star b + (a * star b + star (a * star b)) := by
      simp only [star_add, star_mul, star_star]
      ring
    have hre := congrArg Complex.re hmul
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.add_re,
      Complex.ofReal_re, Complex.conj_re] at hre
    rw [Complex.star_def]
    linarith
  have hsq : ‖a + b‖ ^ 4 = (‖a + b‖ ^ 2) ^ 2 := by ring
  have hcross : 2 * ((a * star b).re) ^ 2 = (a ^ 2 * (star b) ^ 2).re + ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have hre2 : ((a * star b) ^ 2).re = ((a * star b).re) ^ 2 - ((a * star b).im) ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have hns : ‖a * star b‖ ^ 2 = ((a * star b).re) ^ 2 + ((a * star b).im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm : ‖a * star b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      rw [norm_mul, norm_star, mul_pow]
    have hpow : (a * star b) ^ 2 = a ^ 2 * (star b) ^ 2 := by ring
    rw [← hpow, hre2, ← hnorm, hns]
    ring
  rw [hsq, h2]
  linarith

/-- **Haar fourth moment** (`main.tex` L1022):
`𝔼_{U ∼ μ_G}[|⟨x | U | 0^n⟩|⁴] = 2 / (2^n (2^n + 1))`. -/
theorem haar_fourth_moment (n : ℕ) (x : BitString n) :
    ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
      ∂(unitaryHaarMeasure n) = 2 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
  have : IsProbabilityMeasure (unitaryHaarMeasure n) := isProbabilityMeasure_unitaryHaarMeasure n
  have : Measure.IsMulLeftInvariant (unitaryHaarMeasure n) :=
    isMulLeftInvariant_unitaryHaarMeasure n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniq : ∀ y : BitString 0, y = x := fun y ↦ funext fun i ↦ Fin.elim0 i
    have hnorm (U : Matrix.unitaryGroup (BitString 0) ℂ) :
        ‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 2 = 1 := by
      have h := unitary_sum_sq_norm_col U (zeroBitString 0)
      rw [Finset.sum_eq_single x (fun b _ hbx ↦ absurd (huniq b) hbx)
        (fun h ↦ absurd (Finset.mem_univ x) h)] at h
      exact h
    have h4 (U : Matrix.unitaryGroup (BitString 0) ℂ) :
        ‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 4 = 1 := by
      have h := hnorm U
      calc ‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 4
          = (‖(U : Matrix (BitString 0) (BitString 0) ℂ) x (zeroBitString 0)‖ ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h]; norm_num
    simp only [h4, integral_const, probReal_univ, smul_eq_mul, mul_one, pow_zero]
    norm_num
  · let y : BitString n := fun i ↦ !(x i)
    have hxy : x ≠ y := by
      intro h
      have h0 := congrFun h ⟨0, hn⟩
      simp [y] at h0
    let I₄ : ℝ := ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
      ∂(unitaryHaarMeasure n)
    let J : ℝ := ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 *
        ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2
      ∂(unitaryHaarMeasure n)
    have hI₄_eq (a : BitString n) :
        ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 4
          ∂(unitaryHaarMeasure n) = I₄ := by
      dsimp only [I₄]
      have hinv := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4)
        (permUnitary (Equiv.swap x a))
      rw [← hinv]
      congr 1; ext U; rw [permUnitary_mul_apply, Equiv.swap_apply_left]
    have hJ_eq (a b : BitString n) (hab : a ≠ b) :
        ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
            ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
          ∂(unitaryHaarMeasure n) = J := by
      dsimp only [J]
      let σ₁ : Equiv.Perm (BitString n) := Equiv.swap x a
      let b' : BitString n := σ₁.symm b
      have hb'x : b' ≠ x := by
        intro h
        apply hab
        have h1 : σ₁ b' = σ₁ x := congrArg σ₁ h
        simpa [b', σ₁] using h1.symm
      let σ : Equiv.Perm (BitString n) := σ₁ * Equiv.swap y b'
      have hσx : σ x = a := by
        have hxy' : x ≠ y := hxy
        have hxb' : x ≠ b' := hb'x.symm
        simp [σ, Equiv.swap_apply_of_ne_of_ne hxy' hxb', σ₁]
      have hσy : σ y = b := by
        simp [σ, b']
      have hinv := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 *
          ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2)
        (permUnitary σ)
      rw [← hinv]
      congr 1; ext U; rw [permUnitary_mul_apply, permUnitary_mul_apply, hσx, hσy]
    -- Step 1: 2^n * I₄ + 2^n * (2^n - 1) * J = 1
    have hsum_rel : (2 : ℝ) ^ n * I₄ + (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * J = 1 := by
      have hint_pair (a b : BitString n) :
          Integrable (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
            ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2)
            (unitaryHaarMeasure n) :=
        (((continuous_unitary_entry a (zeroBitString n)).norm.pow 2).mul
          ((continuous_unitary_entry b (zeroBitString n)).norm.pow 2)
          ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsq_one : ∫ U, (∑ a : BitString n,
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2) ^ 2
          ∂(unitaryHaarMeasure n) = 1 := by
        simp only [unitary_sum_sq_norm_col, one_pow, integral_const, probReal_univ,
          smul_eq_mul, mul_one]
      have hexpand : ∫ U, (∑ a : BitString n,
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2) ^ 2
          ∂(unitaryHaarMeasure n) =
          ∑ a : BitString n, ∑ b : BitString n,
            ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) := by
        have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
            (∑ a : BitString n,
              ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2) ^ 2 =
            ∑ a : BitString n, ∑ b : BitString n,
              ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
        simp_rw [hpt]
        rw [integral_finsetSum _ (fun a _ ↦
          integrable_finsetSum _ (fun b _ ↦ hint_pair a b))]
        refine Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ (fun b _ ↦ hint_pair a b)
      rw [hexpand] at hsq_one
      have hinner (a : BitString n) :
          ∑ b : BitString n,
            ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) = I₄ + ((2 : ℝ) ^ n - 1) * J := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
            ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) = I₄ := by
          rw [← hI₄_eq a]; congr 1; ext U; ring
        have hoff : ∑ b ∈ Finset.univ.erase a,
            ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) a (zeroBitString n)‖ ^ 2 *
              ‖(U : Matrix (BitString n) (BitString n) ℂ) b (zeroBitString n)‖ ^ 2
            ∂(unitaryHaarMeasure n) = ((2 : ℝ) ^ n - 1) * J := by
          rw [Finset.sum_congr rfl (fun b hb ↦ hJ_eq a b (Finset.mem_erase.mp hb).1.symm)]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
            Finset.card_univ, card_bitString, nsmul_eq_mul]
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
          rw [Nat.cast_sub h1]
          push_cast
          ring
        rw [hdiag, hoff]
      simp_rw [hinner] at hsq_one
      simp only [Finset.sum_const, Finset.card_univ, card_bitString, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat] at hsq_one
      linarith
    -- Step 2: Phase invariance kills cross terms; Hadamard invariance yields I₄ = 2 * J
    have hcross1 :
        ∫ U, (‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
            ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
            ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
              star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re
          ∂(unitaryHaarMeasure n) = 0 := by
      have hneg := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          (‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
            ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
          ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re)
        (phaseUnitary y (-1) (by simp))
      have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
          (‖((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
            ‖((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
          (((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
            star (((phaseUnitary y (-1) (by simp) * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re =
          -((‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
              ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
            ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
              star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re) := by
        simp only [phaseUnitary_mul_apply, hxy, ↓reduceIte, one_mul, neg_mul, norm_neg,
          star_neg, mul_neg, Complex.neg_re]
      simp_rw [hpt, integral_neg] at hneg
      linarith
    have hcross2 :
        ∫ U, ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re
          ∂(unitaryHaarMeasure n) = 0 := by
      have hi_unit : Complex.I * star Complex.I = 1 := by simp
      have hneg := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re)
        (phaseUnitary y Complex.I hi_unit)
      have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
          (((phaseUnitary y Complex.I hi_unit * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star (((phaseUnitary y Complex.I hi_unit * U : Matrix.unitaryGroup (BitString n) ℂ) :
              Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re =
          -(((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re) := by
        simp only [phaseUnitary_mul_apply, hxy, ↓reduceIte, one_mul, star_mul,
          Complex.star_def, Complex.conj_I]
        have halg : (U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
            ((starRingEnd ℂ) ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) *
              -Complex.I) ^ 2 =
            -((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
              (starRingEnd ℂ)
                ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2) := by
          ring_nf
          simp only [Complex.I_sq]
          ring
        rw [halg, Complex.neg_re]
      simp_rw [hpt, integral_neg] at hneg
      linarith
    have hI₄_two_J : I₄ = 2 * J := by
      have hhad := MeasureTheory.integral_mul_left_eq_self (μ := unitaryHaarMeasure n)
        (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4)
        (hadamardTwoUnitary hxy)
      let f₁ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
      let f₂ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 4
      let f₃ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        4 * (‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 *
          ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2)
      let f₄ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        2 * ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) ^ 2 *
          star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)) ^ 2).re
      let f₅ (U : Matrix.unitaryGroup (BitString n) ℂ) : ℝ :=
        4 * ((‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 2 +
          ‖(U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n)‖ ^ 2) *
          ((U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n) *
            star ((U : Matrix (BitString n) (BitString n) ℂ) y (zeroBitString n))).re)
      have hint1 : Integrable f₁ (unitaryHaarMeasure n) :=
        ((continuous_unitary_entry x (zeroBitString n)).norm.pow 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable f₂ (unitaryHaarMeasure n) :=
        ((continuous_unitary_entry y (zeroBitString n)).norm.pow 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint3 : Integrable f₃ (unitaryHaarMeasure n) :=
        ((((continuous_unitary_entry x (zeroBitString n)).norm.pow 2).mul
          ((continuous_unitary_entry y (zeroBitString n)).norm.pow 2)).const_mul 4
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint4 : Integrable f₄ (unitaryHaarMeasure n) :=
        ((Complex.continuous_re.comp (((continuous_unitary_entry x (zeroBitString n)).pow 2).mul
          ((continuous_star.comp (continuous_unitary_entry y (zeroBitString n))).pow 2))
          ).const_mul 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint5 : Integrable f₅ (unitaryHaarMeasure n) :=
        (((((continuous_unitary_entry x (zeroBitString n)).norm.pow 2).add
          ((continuous_unitary_entry y (zeroBitString n)).norm.pow 2)).mul
          (Complex.continuous_re.comp ((continuous_unitary_entry x (zeroBitString n)).mul
            (continuous_star.comp (continuous_unitary_entry y (zeroBitString n)))))).const_mul 4
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
          ‖((hadamardTwoUnitary hxy * U : Matrix.unitaryGroup (BitString n) ℂ) :
            Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 =
          (4 : ℝ)⁻¹ * (f₁ U + f₂ U + f₃ U + f₄ U + f₅ U) := by
        dsimp only [f₁, f₂, f₃, f₄, f₅]
        rw [hadamardTwoUnitary_mul_apply_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow,
          norm_add_pow_four]
        have hs4 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = (4 : ℝ)⁻¹ := by
          rw [inv_pow]
          have : (Real.sqrt 2) ^ 4 = 4 := by
            calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
              _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
              _ = 4 := by norm_num
          rw [this]
        rw [hs4]
        ring
      have hsum_int : ∫ U, (f₁ U + f₂ U + f₃ U + f₄ U + f₅ U) ∂(unitaryHaarMeasure n) =
          (∫ U, f₁ U ∂(unitaryHaarMeasure n)) + (∫ U, f₂ U ∂(unitaryHaarMeasure n)) +
          (∫ U, f₃ U ∂(unitaryHaarMeasure n)) + (∫ U, f₄ U ∂(unitaryHaarMeasure n)) +
          (∫ U, f₅ U ∂(unitaryHaarMeasure n)) := by
        have h12 : Integrable (fun U ↦ f₁ U + f₂ U) (unitaryHaarMeasure n) := hint1.add hint2
        have h123 : Integrable (fun U ↦ f₁ U + f₂ U + f₃ U) (unitaryHaarMeasure n) :=
          h12.add hint3
        have h1234 : Integrable (fun U ↦ f₁ U + f₂ U + f₃ U + f₄ U) (unitaryHaarMeasure n) :=
          h123.add hint4
        rw [integral_add h1234 hint5, integral_add h123 hint4, integral_add h12 hint3,
          integral_add hint1 hint2]
      have hf1 : ∫ U, f₁ U ∂(unitaryHaarMeasure n) = I₄ := rfl
      have hf2 : ∫ U, f₂ U ∂(unitaryHaarMeasure n) = I₄ := hI₄_eq y
      have hf3 : ∫ U, f₃ U ∂(unitaryHaarMeasure n) = 4 * J := by
        change ∫ U, 4 * _ ∂(unitaryHaarMeasure n) = 4 * J
        rw [integral_const_mul]
      have hf4 : ∫ U, f₄ U ∂(unitaryHaarMeasure n) = 0 := by
        change ∫ U, 2 * _ ∂(unitaryHaarMeasure n) = 0
        rw [integral_const_mul, hcross2, mul_zero]
      have hf5 : ∫ U, f₅ U ∂(unitaryHaarMeasure n) = 0 := by
        change ∫ U, 4 * _ ∂(unitaryHaarMeasure n) = 0
        rw [integral_const_mul, hcross1, mul_zero]
      simp_rw [hpt] at hhad
      rw [integral_const_mul, hsum_int, hf1, hf2, hf3, hf4, hf5] at hhad
      change (4 : ℝ)⁻¹ * (I₄ + I₄ + 4 * J + 0 + 0) = I₄ at hhad
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) := by positivity
    rw [eq_div_iff hpos.ne']
    change I₄ * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) = 2
    have hrew : (2 : ℝ) ^ n * I₄ + (2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1) * J =
        J * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
      rw [hI₄_two_J]; ring
    rw [hrew] at hsum_rel
    rw [hI₄_two_J]
    linarith

/-! ### `t`-fold twirling channel, diamond norm, and approximate unitary designs -/

/-- `t`-fold tensor power `U^{⊗ t}` acting on `Fin t → ι`. -/
@[expose] def kronPow {ι : Type*} (t : ℕ) (U : Matrix ι ι ℂ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun y x ↦ ∏ k : Fin t, U (y k) (x k)

/-- `t`-fold twirling channel `𝒢^{(t)}_τ(X) = ∫ U^{⊗ t} X (U†)^{⊗ t} dτ` (`main.tex` L504). -/
noncomputable def twirlChannel {n : ℕ} (t : ℕ)
    (τ : Measure (Matrix.unitaryGroup (BitString n) ℂ))
    (X : Matrix (Fin t → BitString n) (Fin t → BitString n) ℂ) :
    Matrix (Fin t → BitString n) (Fin t → BitString n) ℂ :=
  Matrix.of fun y z ↦
    ∫ U, (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * X *
      (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z ∂τ

/-- Continuity of the matrix entries of `U ↦ U^{⊗ t} X (U†)^{⊗ t}`. -/
private theorem continuous_twirl_entry {n : ℕ} (t : ℕ)
    (X : Matrix (Fin t → BitString n) (Fin t → BitString n) ℂ)
    (y z : Fin t → BitString n) :
    Continuous (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
      (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * X *
        (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z) := by
  have hkron (a b : Fin t → BitString n) :
      Continuous (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        kronPow t (U : Matrix (BitString n) (BitString n) ℂ) a b) :=
    continuous_finsetProd Finset.univ fun k _ ↦ continuous_unitary_entry (a k) (b k)
  have hrew : (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
      (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * X *
        (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z) =
      fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        ∑ b, (∑ a, kronPow t (U : Matrix (BitString n) (BitString n) ℂ) y a * X a b) *
          star (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) z b) := by
    ext U
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hrew]
  refine continuous_finsetSum Finset.univ fun b _ ↦
    Continuous.mul ?_ (continuous_star.comp (hkron z b))
  exact continuous_finsetSum Finset.univ fun a _ ↦ (hkron y a).mul continuous_const

/-- The `t`-fold twirling channel as a `ℂ`-linear map on `Matrix (Fin t → BitString n) ... ℂ`
for any finite measure `τ`. -/
noncomputable def twirlChannelLinear {n : ℕ} (t : ℕ)
    (τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)) [IsFiniteMeasure τ] :
    Matrix (Fin t → BitString n) (Fin t → BitString n) ℂ →ₗ[ℂ]
      Matrix (Fin t → BitString n) (Fin t → BitString n) ℂ where
  toFun := twirlChannel t τ
  map_add' X Y := by
    ext y z
    simp only [twirlChannel, Matrix.of_apply, Matrix.add_apply]
    have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
        (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * (X + Y) *
          (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z =
        (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * X *
          (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z +
        (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * Y *
          (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    simp_rw [hpt]
    exact integral_add
      ((continuous_twirl_entry t X y z).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_twirl_entry t Y y z).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c X := by
    ext y z
    simp only [twirlChannel, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
        (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * (c • X) *
          (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z =
        c * (kronPow t (U : Matrix (BitString n) (BitString n) ℂ) * X *
          (kronPow t (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) y z := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hpt]
    exact integral_const_mul c _

/-- Action of `Ψ ⊗ id` on `Matrix (ι × ι) (ι × ι) ℂ` for a linear superoperator `Ψ`. -/
@[expose] def tensorIdMap {ι : Type*} (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (X : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q ↦ Ψ (Matrix.of fun a b ↦ X (a, p.2) (b, q.2)) p.1 q.1

/-- Diamond norm `‖Ψ‖_◇ = sup_{‖X‖₁ ≤ 1} ‖(Ψ ⊗ id)(X)‖₁` (`main.tex` L508). -/
noncomputable def diamondNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧ r = (tensorIdMap Ψ X).traceNorm}

/-- Entrywise bound `‖A i i‖ ≤ A.traceNorm` for any complex matrix `A`. -/
theorem norm_diag_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i : ι) : ‖A i i‖ ≤ A.traceNorm := by
  let u : ℂ := if A i i = 0 then 1 else A i i / (‖A i i‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases h : A i i = 0
    · simp [u, h]
    · simp only [u, h, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
  have hu_star : star u * u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
    norm_num
  have hu_pair : (star u * A i i).re = ‖A i i‖ := by
    by_cases h : A i i = 0
    · simp [u, h]
    · simp only [u, h, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
      have hmul : (starRingEnd ℂ) (A i i) / (‖A i i‖ : ℂ) * A i i =
          (A i i * (starRingEnd ℂ) (A i i)) / (‖A i i‖ : ℂ) := by ring
      rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖A i i‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h
      have hdiv : ((‖A i i‖ ^ 2 : ℝ) : ℂ) / (‖A i i‖ : ℂ) = (‖A i i‖ : ℂ) := by
        rw [← Complex.ofReal_div]
        congr 1
        field_simp [hne]
      rw [hdiv, Complex.ofReal_re]
  let U₁ : Matrix ι ι ℂ := Matrix.diagonal (fun j ↦ if j = i then u else 1)
  let U₂ : Matrix ι ι ℂ := Matrix.diagonal (fun j ↦ if j = i then u else -1)
  have hU₁ : U₁ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    simp only [U₁, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · simp only [hai, ↓reduceIte, Pi.star_apply, hu_star]
      · simp [hai]
    · simp [hab]
  have hU₂ : U₂ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    simp only [U₂, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · simp only [hai, ↓reduceIte, Pi.star_apply, hu_star]
      · simp [hai]
    · simp [hab]
  have hb₁ := Matrix.re_trace_conjTranspose_mul_le_traceNorm A U₁ hU₁
  have hb₂ := Matrix.re_trace_conjTranspose_mul_le_traceNorm A U₂ hU₂
  have havg : (U₁ᴴ * A).trace.re + (U₂ᴴ * A).trace.re = 2 * ‖A i i‖ := by
    simp only [U₁, U₂, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.trace,
      Matrix.diag_apply, Complex.re_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.star_apply, ↓reduceIte, hu_pair]; ring
    · intro j _ hji
      simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  linarith

/-- Finite triangle inequality for `Matrix.traceNorm`. -/
private theorem traceNorm_finsetSum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (F : κ → Matrix ι ι ℂ) :
    (∑ k ∈ s, F k).traceNorm ≤ ∑ k ∈ s, (F k).traceNorm := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.traceNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Entrywise bound `‖X p q‖ ≤ X.traceNorm` via permutation to the diagonal. -/
private theorem norm_entry_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (p q : ι) : ‖X p q‖ ≤ X.traceNorm := by
  let P : Matrix ι ι ℂ := Matrix.of fun a b ↦ if b = Equiv.swap p q a then 1 else 0
  have hP : P ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, (Equiv.swap p q).injective.ne hab]
  have hPX : (P * X) q q = X p q := by
    simp [P, Matrix.mul_apply, Equiv.swap_apply_right]
  have htn : (P * X).traceNorm = X.traceNorm :=
    Matrix.traceNorm_isometry_mul (Matrix.mem_unitaryGroup_iff'.mp hP) X
  calc ‖X p q‖ = ‖(P * X) q q‖ := by rw [hPX]
    _ ≤ (P * X).traceNorm := norm_diag_le_traceNorm (P * X) q
    _ = X.traceNorm := htn

/-- The set in `diamondNorm Ψ` is bounded above (finite-dimensional continuity / triangle bound). -/
private theorem bddAbove_diamondNorm_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    BddAbove {r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧
      r = (tensorIdMap Ψ X).traceNorm} := by
  let E (p q : ι × ι) : Matrix (ι × ι) (ι × ι) ℂ :=
    Matrix.of fun a b ↦ if a = p ∧ b = q then 1 else 0
  let e (u v : ι) : Matrix ι ι ℂ := Matrix.of fun r' c' ↦ if r' = u ∧ c' = v then 1 else 0
  refine ⟨∑ p : ι × ι, ∑ q : ι × ι, (tensorIdMap Ψ (E p q)).traceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  have hdecomp : tensorIdMap Ψ X =
      ∑ p : ι × ι, ∑ q : ι × ι, X p q • tensorIdMap Ψ (E p q) := by
    ext a b
    simp only [tensorIdMap, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hXsub : (Matrix.of fun u v ↦ X (u, a.2) (v, b.2)) =
        ∑ u : ι, ∑ v : ι, X (u, a.2) (v, b.2) • e u v := by
      ext u v
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, e, smul_eq_mul]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro v' _ hv'; simp [Ne.symm hv']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun v' _ ↦ by simp [Ne.symm hu']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hXsub, map_sum]
    simp_rw [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hkill (u v : ι) :
        ∑ a2 : ι, ∑ b2 : ι, X (u, a2) (v, b2) *
          Ψ (Matrix.of fun r' c' ↦ E (u, a2) (v, b2) (r', a.2) (c', b.2)) a.1 b.1 =
        X (u, a.2) (v, b.2) * Ψ (e u v) a.1 b.1 := by
      rw [Finset.sum_eq_single a.2]
      · rw [Finset.sum_eq_single b.2]
        · have heq : (Matrix.of fun r' c' ↦ E (u, a.2) (v, b.2) (r', a.2) (c', b.2)) = e u v := by
            ext r' c'; simp [E, e]
          rw [heq]
        · intro b2 _ hb2
          have hz : (Matrix.of fun r' c' ↦ E (u, a.2) (v, b2) (r', a.2) (c', b.2)) = 0 := by
            ext r' c'; simp [E, Ne.symm hb2]
          rw [hz, map_zero, Matrix.zero_apply, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a2 _ ha2
        refine Finset.sum_eq_zero fun b2 _ ↦ ?_
        have hz : (Matrix.of fun r' c' ↦ E (u, a2) (v, b2) (r', a.2) (c', b.2)) = 0 := by
          ext r' c'; simp [E, Ne.symm ha2]
        rw [hz, map_zero, Matrix.zero_apply, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ∑ u : ι, ∑ v : ι, X (u, a.2) (v, b.2) * Ψ (e u v) a.1 b.1
        = ∑ u : ι, ∑ v : ι, ∑ a2 : ι, ∑ b2 : ι, X (u, a2) (v, b2) *
            Ψ (Matrix.of fun r' c' ↦ E (u, a2) (v, b2) (r', a.2) (c', b.2)) a.1 b.1 :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ (hkill u v).symm
      _ = ∑ u : ι, ∑ a2 : ι, ∑ v : ι, ∑ b2 : ι, X (u, a2) (v, b2) *
            Ψ (Matrix.of fun r' c' ↦ E (u, a2) (v, b2) (r', a.2) (c', b.2)) a.1 b.1 :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  rw [hdecomp]
  refine (traceNorm_finsetSum_le Finset.univ
    (fun p ↦ ∑ q : ι × ι, X p q • tensorIdMap Ψ (E p q))).trans ?_
  refine Finset.sum_le_sum fun p _ ↦ ?_
  refine (traceNorm_finsetSum_le Finset.univ
    (fun q ↦ X p q • tensorIdMap Ψ (E p q))).trans ?_
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [Matrix.traceNorm_smul]
  exact mul_le_of_le_one_left (Matrix.traceNorm_nonneg _)
    ((norm_entry_le_traceNorm X p q).trans hX)

/-- For any input `X` with `X.traceNorm ≤ 1`, `(Ψ X).traceNorm ≤ diamondNorm Ψ`. -/
theorem traceNorm_apply_le_diamondNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) (hX : X.traceNorm ≤ 1) :
    (Ψ X).traceNorm ≤ diamondNorm Ψ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let V : Matrix (ι × ι) ι ℂ := Matrix.of fun p j ↦ if p.1 = j ∧ p.2 = i₀ then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext a b
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i₀]
      · by_cases hab : a = b <;> simp [hab]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; refine Finset.sum_eq_zero fun m _ ↦ by simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Y : Matrix (ι × ι) (ι × ι) ℂ := V * X * Vᴴ
  have hY_apply (p q : ι × ι) : Y p q = if p.2 = i₀ ∧ q.2 = i₀ then X p.1 q.1 else 0 := by
    simp only [Y, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hp : p.2 = i₀
    · by_cases hq : q.2 = i₀
      · simp only [hp, hq, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single q.1]
        · rw [Finset.sum_eq_single p.1]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hp, hq, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by simp
    · simp only [hp, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by simp
  have hY_tn : Y.traceNorm ≤ 1 := by
    rw [Matrix.traceNorm_isometry_conj hV]
    exact hX
  have hmap : tensorIdMap Ψ Y = V * Ψ X * Vᴴ := by
    ext p q
    have hVΨ : (V * Ψ X * Vᴴ) p q = if p.2 = i₀ ∧ q.2 = i₀ then Ψ X p.1 q.1 else 0 := by
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hp : p.2 = i₀
      · by_cases hq : q.2 = i₀
        · simp only [hp, hq, and_true, ↓reduceIte]
          rw [Finset.sum_eq_single q.1]
          · rw [Finset.sum_eq_single p.1]
            · simp
            · intro k _ hk; simp [hk.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hp, hq, and_false, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ ↦ by simp
      · simp only [hp, false_and, ↓reduceIte]
        exact Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hVΨ, tensorIdMap, Matrix.of_apply]
    by_cases hpq : p.2 = i₀ ∧ q.2 = i₀
    · have hsub : (Matrix.of fun a b : ι ↦ Y (a, p.2) (b, q.2)) = X := by
        ext a b; simp only [Matrix.of_apply, hY_apply, hpq, and_self, ↓reduceIte]
      rw [hsub]
      simp [hpq]
    · have hsub : (Matrix.of fun a b : ι ↦ Y (a, p.2) (b, q.2)) = 0 := by
        ext a b; simp only [Matrix.of_apply, hY_apply, hpq, ↓reduceIte, Matrix.zero_apply]
      rw [hsub, map_zero, Matrix.zero_apply]
      simp [hpq]
  have hmem : (Ψ X).traceNorm ∈ {r : ℝ | ∃ Z : Matrix (ι × ι) (ι × ι) ℂ,
      Z.traceNorm ≤ 1 ∧ r = (tensorIdMap Ψ Z).traceNorm} :=
    ⟨Y, hY_tn, by rw [hmap, Matrix.traceNorm_isometry_conj hV]⟩
  exact le_csSup (bddAbove_diamondNorm_set Ψ) hmem

/-- A probability measure `τ` on `U(2^n)` is an `η`-approximate unitary `t`-design
(`main.tex` L506–509) if `‖𝒢^{(t)}_τ - 𝒢^{(t)}_{μ_G}‖_◇ ≤ η`. -/
structure IsApproxUnitaryDesign (n t : ℕ) (η : ℝ)
    (τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)) : Prop where
  /-- `τ` is a probability measure on `U(2^n)`. -/
  isProb : IsProbabilityMeasure τ
  /-- The `t`-fold twirling channel of `τ` is `η`-close to the Haar twirl in diamond norm. -/
  diamond_le :
    diamondNorm (@twirlChannelLinear n t τ ⟨isProb.measure_univ.trans_lt ENNReal.one_lt_top⟩ -
      @twirlChannelLinear n t (unitaryHaarMeasure n)
        ⟨(isProbabilityMeasure_unitaryHaarMeasure n).measure_univ.trans_lt ENNReal.one_lt_top⟩) ≤ η

/-- The Haar measure itself is an `η`-approximate `t`-design for every `η ≥ 0`. -/
theorem isApproxUnitaryDesign_haar (n t : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    IsApproxUnitaryDesign n t η (unitaryHaarMeasure n) where
  isProb := isProbabilityMeasure_unitaryHaarMeasure n
  diamond_le := by
    rw [sub_self]
    refine csSup_le ⟨0, ⟨0, by simp [Matrix.traceNorm_zero], by
      have hz : tensorIdMap
          (0 : Matrix (Fin t → BitString n) (Fin t → BitString n) ℂ →ₗ[ℂ] _) 0 = 0 := by
        ext p q; simp [tensorIdMap]
      simp [hz, Matrix.traceNorm_zero]⟩⟩ ?_
    rintro r ⟨X, _, rfl⟩
    have hz : tensorIdMap
        (0 : Matrix (Fin t → BitString n) (Fin t → BitString n) ℂ →ₗ[ℂ] _) X = 0 := by
      ext p q; simp [tensorIdMap]
    rw [hz, Matrix.traceNorm_zero]
    exact hη

/-! ### Proposition A.1 (`prop:lowershannon`) and Lemma 4.1 (`lem:entropycondition`) -/

/-- Fourth-moment bound for an `(ε * 2^{-(2n+1)})`-approximate 2-design (`main.tex` L1026):
`𝔼_τ[|⟨x | U | 0^n⟩|⁴] ≤ (2 + ε) / (2^n (2^n + 1))`. -/
theorem approxTwoDesign_fourth_moment_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) (x : BitString n) :
    ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 ∂τ ≤
      (2 + ε) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
  have : IsProbabilityMeasure τ := hτ.isProb
  have : IsProbabilityMeasure (unitaryHaarMeasure n) := isProbabilityMeasure_unitaryHaarMeasure n
  let z₀ : Fin 2 → BitString n := fun _ ↦ zeroBitString n
  let zx : Fin 2 → BitString n := fun _ ↦ x
  let E₀ : Matrix (Fin 2 → BitString n) (Fin 2 → BitString n) ℂ :=
    Matrix.of fun a b ↦ if a = z₀ ∧ b = z₀ then 1 else 0
  have hE₀_psd : E₀.PosSemidef := by
    let row : Matrix Unit (Fin 2 → BitString n) ℂ := Matrix.of fun _ b ↦ if b = z₀ then 1 else 0
    have hfac : E₀ = rowᴴ * row := by
      ext a b
      simp only [E₀, row, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_unique]
      by_cases ha : a = z₀ <;> by_cases hb : b = z₀ <;> simp [ha, hb]
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self row
  have hE₀_herm : E₀.IsHermitian := hE₀_psd.isHermitian
  have hE₀_tn : E₀.traceNorm ≤ 1 := by
    have htr : E₀.trace.re = 1 := by
      simp [E₀, Matrix.trace, Matrix.diag_apply]
    have hsq : E₀.traceNorm = E₀.trace.re := by
      rw [hE₀_herm.traceNorm_eq_sum_abs_eigenvalues]
      have htr_eig : E₀.trace.re = ∑ i, hE₀_herm.eigenvalues i := by
        rw [hE₀_herm.trace_eq_sum_eigenvalues]
        simp [Complex.re_sum]
      rw [htr_eig]
      refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hE₀_psd.eigenvalues_nonneg i)
    rw [hsq, htr]
  have htwirl_diag (μ : Measure (Matrix.unitaryGroup (BitString n) ℂ)) [IsProbabilityMeasure μ] :
      ((twirlChannelLinear 2 μ E₀) zx zx).re =
        ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 ∂μ := by
    simp only [twirlChannelLinear, LinearMap.coe_mk, AddHom.coe_mk, twirlChannel, Matrix.of_apply]
    have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
        (kronPow 2 (U : Matrix (BitString n) (BitString n) ℂ) * E₀ *
          (kronPow 2 (U : Matrix (BitString n) (BitString n) ℂ))ᴴ) zx zx =
          ((‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E₀, Matrix.of_apply]
      rw [Finset.sum_eq_single z₀]
      · rw [Finset.sum_eq_single z₀]
        · simp only [and_self, ↓reduceIte, mul_one, kronPow, Matrix.of_apply, Fin.prod_univ_two,
            zx, z₀]
          let w : ℂ := (U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)
          have h1 : w * w * star (w * w) = ((‖w‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
            rw [star_mul, show w * w * (star w * star w) = (w * star w) ^ 2 by ring,
              Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          change w * w * star (w * w) = ((‖w‖ ^ 4 : ℝ) : ℂ)
          rw [h1]
          push_cast
          ring
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        have hz : ∑ m : Fin 2 → BitString n,
            kronPow 2 (U : Matrix (BitString n) (BitString n) ℂ) zx m *
            (if m = z₀ ∧ k = z₀ then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun m _ ↦ by simp [hk]
        rw [hz, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt]
    have hint : Integrable (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        ((‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 : ℝ) : ℂ)) μ :=
      (Complex.continuous_ofReal.comp
        ((continuous_unitary_entry x (zeroBitString n)).norm.pow 4)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have hdiff : ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 ∂τ -
      ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
        ∂(unitaryHaarMeasure n) ≤
      ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹ := by
    let Δ := (twirlChannelLinear 2 τ - twirlChannelLinear 2 (unitaryHaarMeasure n)) E₀
    have hre : (Δ zx zx).re =
        ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 ∂τ -
        ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
          ∂(unitaryHaarMeasure n) := by
      simp only [Δ, LinearMap.sub_apply, Matrix.sub_apply, Complex.sub_re, htwirl_diag]
    calc ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 ∂τ -
          ∫ U, ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4
            ∂(unitaryHaarMeasure n)
        = (Δ zx zx).re := hre.symm
      _ ≤ ‖Δ zx zx‖ := Complex.re_le_norm _
      _ ≤ Δ.traceNorm := norm_diag_le_traceNorm Δ zx
      _ ≤ diamondNorm (twirlChannelLinear 2 τ - twirlChannelLinear 2 (unitaryHaarMeasure n)) :=
          traceNorm_apply_le_diamondNorm _ E₀ hE₀_tn
      _ ≤ ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹ := hτ.diamond_le
  have hdenom : (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) ≤ (2 : ℝ) ^ (2 * n + 1) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hpow : (2 : ℝ) ^ (2 * n + 1) = 2 * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
      rw [pow_succ, two_mul, pow_add]; ring
    nlinarith
  have hinv : ((2 : ℝ) ^ (2 * n + 1))⁻¹ ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))⁻¹ :=
    inv_anti₀ (by positivity) hdenom
  have hhaar := haar_fourth_moment n x
  have hbound : ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹ ≤ ε / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hε
  rw [add_div]
  linarith

/-- Expected collision probability bound (`main.tex` L1038):
`𝔼_τ[∑ x, ν_U(x)²] ≤ (2 + ε) / (2^n + 1)`. -/
theorem approxTwoDesign_expected_collision_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    ∫ U, (∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2) ∂τ ≤
      (2 + ε) / ((2 : ℝ) ^ n + 1) := by
  have : IsProbabilityMeasure τ := hτ.isProb
  have hint (x : BitString n) :
      Integrable (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        (circuitOutputDist U x).toReal ^ 2) τ := by
    have hpt : (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦ (circuitOutputDist U x).toReal ^ 2) =
        fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 := by
      ext U; rw [circuitOutputDist_toReal]; ring
    rw [hpt]
    exact ((continuous_unitary_entry x (zeroBitString n)).norm.pow 4
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun x _ ↦ hint x)]
  have hterm (x : BitString n) :
      ∫ U, (circuitOutputDist U x).toReal ^ 2 ∂τ ≤
        (2 + ε) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1)) := by
    have hpt : (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦ (circuitOutputDist U x).toReal ^ 2) =
        fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 := by
      ext U; rw [circuitOutputDist_toReal]; ring
    rw [hpt]
    exact approxTwoDesign_fourth_moment_le hε hτ x
  calc ∑ x : BitString n, ∫ U, (circuitOutputDist U x).toReal ^ 2 ∂τ
      ≤ ∑ _x : BitString n, ((2 + ε) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (2 : ℝ) ^ n * ((2 + ε) / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))) := by simp
    _ = (2 + ε) / ((2 : ℝ) ^ n + 1) := by
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        have h21 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
        field_simp [h2, h21]

/-- Expected 2-Rényi entropy lower bound (`main.tex` L1042):
`𝔼_τ[S₂(ν_U)] ≥ n - log₂(2 + ε)`. -/
theorem approxTwoDesign_expected_renyiTwo_ge {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    (n : ℝ) - Real.logb 2 (2 + ε) ≤ ∫ U, renyiTwoEntropy (circuitOutputDist U) ∂τ := by
  have : IsProbabilityMeasure τ := hτ.isProb
  let C : ℝ := (2 + ε) / ((2 : ℝ) ^ n + 1)
  have hC_pos : 0 < C := by positivity
  let f : Matrix.unitaryGroup (BitString n) ℂ → ℝ :=
    fun U ↦ ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2
  have hf_pos (U : Matrix.unitaryGroup (BitString n) ℂ) : 0 < f U := by
    obtain ⟨x₀, hx₀⟩ := (circuitOutputDist U).support_nonempty
    have hx₀_pos : 0 < (circuitOutputDist U x₀).toReal :=
      ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _)
    exact lt_of_lt_of_le (sq_pos_of_pos hx₀_pos)
      (Finset.single_le_sum (f := fun x ↦ (circuitOutputDist U x).toReal ^ 2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ x₀))
  have hf_cont : Continuous f := by
    have heq : f = fun U : Matrix.unitaryGroup (BitString n) ℂ ↦ ∑ x : BitString n,
        ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 := by
      ext U; simp only [f, circuitOutputDist_toReal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact continuous_finsetSum Finset.univ fun x _ ↦
      (continuous_unitary_entry x (zeroBitString n)).norm.pow 4
  have hlog_int : Integrable (fun U ↦ Real.log (f U)) τ :=
    (Continuous.log hf_cont fun U ↦ (hf_pos U).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf_int : Integrable f τ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt (U : Matrix.unitaryGroup (BitString n) ℂ) :
      Real.log (f U) ≤ Real.log C + (f U / C - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf_pos U) hC_pos)
    rw [Real.log_div (hf_pos U).ne' hC_pos.ne'] at h
    linarith
  have hint_le : ∫ U, Real.log (f U) ∂τ ≤ Real.log C := by
    have hdiv_int : Integrable (fun U ↦ f U / C) τ := hf_int.div_const C
    have hsub_int : Integrable (fun U ↦ f U / C - 1) τ := hdiv_int.sub (integrable_const 1)
    have h1 := integral_mono hlog_int ((integrable_const (Real.log C)).add hsub_int) hpt
    simp only [Pi.add_apply] at h1
    have h2 : ∫ U, (Real.log C + (f U / C - 1)) ∂τ = Real.log C + ((∫ U, f U ∂τ) / C - 1) := by
      rw [integral_add (integrable_const _) hsub_int,
        integral_sub hdiv_int (integrable_const 1), integral_div, integral_const,
        integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
    rw [h2] at h1
    have hcoll := approxTwoDesign_expected_collision_le hε hτ
    have hdiv_le : (∫ U, f U ∂τ) / C ≤ 1 := (div_le_one hC_pos).mpr hcoll
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrenyi_int : ∫ U, renyiTwoEntropy (circuitOutputDist U) ∂τ =
      -(∫ U, Real.log (f U) ∂τ) / Real.log 2 := by
    simp only [renyiTwoEntropy_eq_neg_logb, Real.logb, neg_div]
    rw [integral_neg, integral_div]
  rw [hrenyi_int]
  have hlogC : Real.log C ≤ Real.log (2 + ε) - (n : ℝ) * Real.log 2 := by
    have hle : C ≤ (2 + ε) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    calc Real.log C ≤ Real.log ((2 + ε) / (2 : ℝ) ^ n) := Real.log_le_log hC_pos hle
      _ = Real.log (2 + ε) - (n : ℝ) * Real.log 2 := by
          rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
  rw [Real.logb, le_div_iff₀ hlog2]
  have hsub : ((n : ℝ) - Real.log (2 + ε) / Real.log 2) * Real.log 2 =
      (n : ℝ) * Real.log 2 - Real.log (2 + ε) := by
    field_simp [hlog2.ne']
  rw [hsub]
  linarith

/-- Collision probability tail bound (`main.tex` Eq. `equ:normdesign`, L1046):
`ℙ_τ(∑ x, ν_U(x)² ≥ (2 + ε) / (δ * 2^n)) ≤ δ`. -/
theorem approxTwoDesign_collision_prob_le {n : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    τ.real {U | (2 + ε) / (δ * (2 : ℝ) ^ n) ≤
      ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2} ≤ δ := by
  have : IsProbabilityMeasure τ := hτ.isProb
  let f : Matrix.unitaryGroup (BitString n) ℂ → ℝ :=
    fun U ↦ ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2
  have hf_nn : 0 ≤ᵐ[τ] f := Filter.Eventually.of_forall fun U ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hf_int : Integrable f τ := by
    have heq : f = fun U : Matrix.unitaryGroup (BitString n) ℂ ↦ ∑ x : BitString n,
        ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 := by
      ext U; simp only [f, circuitOutputDist_toReal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]
    exact (continuous_finsetSum Finset.univ fun x _ ↦
      (continuous_unitary_entry x (zeroBitString n)).norm.pow 4).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nn hf_int
    ((2 + ε) / (δ * (2 : ℝ) ^ n))
  have hcoll := approxTwoDesign_expected_collision_le hε hτ
  have hle : (2 + ε) / ((2 : ℝ) ^ n + 1) ≤ (2 + ε) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hpos : 0 < (2 + ε) / (δ * (2 : ℝ) ^ n) := by positivity
  have hprod : (2 + ε) / (δ * (2 : ℝ) ^ n) * τ.real {U | (2 + ε) / (δ * (2 : ℝ) ^ n) ≤ f U} ≤
      (2 + ε) / (2 : ℝ) ^ n := hmarkov.trans (hcoll.trans hle)
  have hmul : (2 + ε) / (δ * (2 : ℝ) ^ n) * δ = (2 + ε) / (2 : ℝ) ^ n := by
    field_simp [hδ.ne', (show (2 : ℝ) ^ n ≠ 0 by positivity)]
  rw [← hmul] at hprod
  exact le_of_mul_le_mul_left hprod hpos

/-- High-probability 2-Rényi entropy lower bound (`main.tex` Eq. `equ:small_collision`, L873):
with probability at least `1 - δ`, `S₂(ν_U) ≥ n - log₂(2 + ε) + log₂(δ)`. -/
theorem approxTwoDesign_renyiTwo_ge_prob {n : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    1 - δ ≤ τ.real {U | (n : ℝ) - Real.logb 2 (2 + ε) + Real.logb 2 δ ≤
      renyiTwoEntropy (circuitOutputDist U)} := by
  have : IsProbabilityMeasure τ := hτ.isProb
  let A : Set (Matrix.unitaryGroup (BitString n) ℂ) :=
    {U | (2 + ε) / (δ * (2 : ℝ) ^ n) ≤ ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2}
  let B : Set (Matrix.unitaryGroup (BitString n) ℂ) :=
    {U | (n : ℝ) - Real.logb 2 (2 + ε) + Real.logb 2 δ ≤ renyiTwoEntropy (circuitOutputDist U)}
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
        ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2) := by
      have heq : (fun U : Matrix.unitaryGroup (BitString n) ℂ ↦
          ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2) =
          fun U : Matrix.unitaryGroup (BitString n) ℂ ↦ ∑ x : BitString n,
            ‖(U : Matrix (BitString n) (BitString n) ℂ) x (zeroBitString n)‖ ^ 4 := by
        ext U; simp only [circuitOutputDist_toReal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]
      exact continuous_finsetSum Finset.univ fun x _ ↦
        (continuous_unitary_entry x (zeroBitString n)).norm.pow 4
    exact isClosed_le continuous_const hcont |>.measurableSet
  have hsub : Aᶜ ⊆ B := by
    intro U hU
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hU
    have hiff := renyiTwoEntropy_ge_iff_sum_sq_le n (circuitOutputDist U)
      (c := (2 + ε) / δ) (by positivity)
    have hlog : Real.logb 2 ((2 + ε) / δ) = Real.logb 2 (2 + ε) - Real.logb 2 δ :=
      Real.logb_div (by linarith) hδ.ne'
    have hle : ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2 ≤
        ((2 + ε) / δ) * ((2 : ℝ) ^ n)⁻¹ := by
      calc ∑ x : BitString n, (circuitOutputDist U x).toReal ^ 2
          ≤ (2 + ε) / (δ * (2 : ℝ) ^ n) := hU.le
        _ = ((2 + ε) / δ) * ((2 : ℝ) ^ n)⁻¹ := by
            field_simp [hδ.ne', (show (2 : ℝ) ^ n ≠ 0 by positivity)]
    have hrenyi := hiff.mpr hle
    rw [hlog] at hrenyi
    simp only [Set.mem_ofPred_eq, B]
    linarith
  have hcompl : τ.real Aᶜ = 1 - τ.real A := by
    rw [probReal_compl_eq_one_sub hA_meas]
  have hA_le := approxTwoDesign_collision_prob_le hε hδ hτ
  calc 1 - δ ≤ 1 - τ.real A := by linarith
    _ = τ.real Aᶜ := hcompl.symm
    _ ≤ τ.real B := measureReal_mono hsub

/-- **Proposition A.1** (`prop:lowershannon`, `main.tex` L1013–1049, with the repaired `2 + ε`
matching `main.tex` L748, L1038–1046): for an `(ε * 2^{-(2n+1)})`-approximate 2-design `τ`,
with probability at least `1 - δ`, `S(ν_U) ≥ n - log₂(2 + ε) + log₂(δ)`. -/
theorem approxTwoDesign_shannon_entropy_ge {n : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    1 - δ ≤ τ.real {U | (n : ℝ) - Real.logb 2 (2 + ε) + Real.logb 2 δ ≤
      PMF.entropy (circuitOutputDist U)} := by
  have : IsProbabilityMeasure τ := hτ.isProb
  refine (approxTwoDesign_renyiTwo_ge_prob hε hδ hτ).trans ?_
  exact measureReal_mono fun U hU ↦ le_trans hU (renyiTwoEntropy_le_shannon (circuitOutputDist U))

/-- Counterexample to the literal `2 - ε` sign typo in Proposition A.1 (`main.tex` L1016):
for `n = 1`, `ε = 7 / 4`, `δ = 1 / 2`, the Haar measure is an `(ε * 2⁻³)`-approximate 2-design,
yet `1 - log₂(2 - 7/4) + log₂(1/2) = 2 > 1 ≥ S(ν_U)`, so the event has probability `0 < 1 - δ`. -/
theorem not_prop_lowershannon_literal_sub :
    ∃ (n : ℕ) (ε δ : ℝ) (τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)),
      0 < ε ∧ ε < 2 ∧ 0 < δ ∧ δ < 1 ∧
      IsApproxUnitaryDesign n 2 (ε * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ ∧
      τ.real {U | (n : ℝ) - Real.logb 2 (2 - ε) + Real.logb 2 δ ≤
        PMF.entropy (circuitOutputDist U)} < 1 - δ := by
  refine ⟨1, 7 / 4, 1 / 2, unitaryHaarMeasure 1, by norm_num, by norm_num, by norm_num,
    by norm_num, isApproxUnitaryDesign_haar 1 2 (by positivity), ?_⟩
  have hlog1 : Real.logb 2 (2 - 7 / 4 : ℝ) = -2 := by
    have h : (2 - 7 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [h, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlog2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  have hempty : {U : Matrix.unitaryGroup (BitString 1) ℂ |
      (1 : ℝ) - Real.logb 2 (2 - 7 / 4) + Real.logb 2 (1 / 2) ≤
      PMF.entropy (circuitOutputDist U)} = ∅ := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hlog1, hlog2]
    have hle := shannon_le_numQubits 1 (circuitOutputDist U)
    push_cast at hle
    linarith
  have hpush : {U : Matrix.unitaryGroup (BitString 1) ℂ |
      ((1 : ℕ) : ℝ) - Real.logb 2 (2 - 7 / 4) + Real.logb 2 (1 / 2) ≤
      PMF.entropy (circuitOutputDist U)} = ∅ := by
    simpa only [Nat.cast_one] using hempty
  rw [hpush, measureReal_empty]
  norm_num

/-- **Lemma 4.1** (`lem:entropycondition`, `main.tex` L723–731):
For a `2^{-(2n+1)}`-approximate 2-design `τ`, with probability at least `1 - δ`,
`S(ν_U) ≥ n + log₂(δ) - log₂(3)`. -/
theorem entropy_lower_bound_approxTwoDesign {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    1 - δ ≤ τ.real {U | (n : ℝ) + Real.logb 2 δ - Real.logb 2 3 ≤
      PMF.entropy (circuitOutputDist U)} := by
  have hτ' : IsApproxUnitaryDesign n 2 (1 * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ := by
    simpa only [one_mul] using hτ
  have h := approxTwoDesign_shannon_entropy_ge (ε := 1) (by norm_num) hδ hτ'
  convert h using 2
  ext U
  simp only [Set.mem_ofPred_eq]
  have h3 : (2 : ℝ) + 1 = 3 := by norm_num
  rw [h3]
  constructor <;> intro hle <;> linarith

/-! ### Theorem 4.1 (`thm:distinguishingandsimulating`) and Theorem 2.1 (`thm:finite rounds`) -/

/-- **Theorem 4.1 & Theorem 2.1** (`thm:distinguishingandsimulating`, `thm:finite rounds`,
`main.tex` L374–378, L733–762, with repaired `≤` in Eq. `equ:outputgood`):
For a `2^{-(2n+1)}`-approximate 2-design `τ`, `ε > 0`, and `δ > 0`, with probability at least
`1 - δ` over `U ∼ τ`, the output distribution `ν_U` satisfies:
1. `S(ν_U ‖ 𝒰) ≤ log₂(3) - log₂(δ)`.
2. For any valid sequence of `t` distinguishing functions `f_0, …, f_{t-1} : {0, 1}^n → [0, 1]`
   with gap `≥ ε`, `‖ν_U - μ_t‖_{TV} ≤ √(2(log₂(3) - log₂(δ) - t ε² / 16))` and
   `t ≤ 16 ε⁻² (log₂(3) - log₂(δ))`, and rejection sampling from `μ_t` needs at most
   `M_t ≤ exp(4 (log₂(3) - log₂(δ)) / ε)` expected trials.
3. For any sound distinguisher oracle, Algorithm 1 halts in at most
   `t ≤ 16 ε⁻² (log₂(3) - log₂(δ))` rounds with `‖μ_t - ν_U‖_{TV} ≤ ε` and expected
   rejection-sampling trials `M_t ≤ exp(4 (log₂(3) - log₂(δ)) / ε)`. -/
theorem distinguishing_implies_classical_simulation {n : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    1 - δ ≤ τ.real {U |
      klBits (circuitOutputDist U) (uniformBitString n) ≤ Real.logb 2 3 - Real.logb 2 δ ∧
      (∀ (t : ℕ) (f : ℕ → BitString n → ℝ),
        (∀ i < t, ∀ x, f i x ∈ Set.Icc (0 : ℝ) 1) →
        (∀ i < t, ε ≤ expectVal (mirrorDescentDist ε f i) (f i) -
          expectVal (circuitOutputDist U) (f i)) →
        dist (circuitOutputDist U) (mirrorDescentDist ε f t) ≤
          Real.sqrt (2 * (Real.logb 2 3 - Real.logb 2 δ - (t : ℝ) * (ε ^ 2 / 16))) ∧
        (t : ℝ) ≤ 16 * (Real.logb 2 3 - Real.logb 2 δ) / ε ^ 2 ∧
        mirrorDescentM ε f t ≤ Real.exp (4 * (Real.logb 2 3 - Real.logb 2 δ) / ε)) ∧
      (∀ oracle : PMF (BitString n) → Option (BitString n → ℝ),
        (∀ μ g, oracle μ = some g →
          (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
          ε ≤ expectVal μ g - expectVal (circuitOutputDist U) g) →
        (∀ μ, oracle μ = none →
          ∀ g : BitString n → ℝ, (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
            expectVal μ g - expectVal (circuitOutputDist U) g < ε) →
        ∃ (t : ℕ) (f : ℕ → BitString n → ℝ),
          (t : ℝ) ≤ 16 * (Real.logb 2 3 - Real.logb 2 δ) / ε ^ 2 ∧
          dist (mirrorDescentDist ε f t) (circuitOutputDist U) ≤ ε ∧
          mirrorDescentM ε f t ≤ Real.exp (4 * (Real.logb 2 3 - Real.logb 2 δ) / ε))} := by
  have : IsProbabilityMeasure τ := hτ.isProb
  refine (entropy_lower_bound_approxTwoDesign hδ hτ).trans ?_
  refine measureReal_mono fun U hU ↦ ?_
  have hkl_le : klBits (circuitOutputDist U) (uniformBitString n) ≤
      Real.logb 2 3 - Real.logb 2 δ := by
    rw [klBits_uniformBitString]
    simp only [Set.mem_ofPred_eq] at hU
    linarith
  refine ⟨hkl_le, ?_, ?_⟩
  · intro t f hf hdist
    have htv := mirrorDescent_tvDist_le (circuitOutputDist U) hε.le f t hf hdist
    have hsteps := mirrorDescent_steps_le (circuitOutputDist U) hε f t hf hdist
    have hrej := (rejectionSampling_expectedTrials_le hε.le f t hf).2.2
    have ht_bound : (t : ℝ) ≤ 16 * (Real.logb 2 3 - Real.logb 2 δ) / ε ^ 2 :=
      hsteps.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε))
    have hexp_arg : (ε / 4) * (t : ℝ) ≤ 4 * (Real.logb 2 3 - Real.logb 2 δ) / ε := by
      calc (ε / 4) * (t : ℝ)
          ≤ (ε / 4) * (16 * (Real.logb 2 3 - Real.logb 2 δ) / ε ^ 2) :=
            mul_le_mul_of_nonneg_left ht_bound (by positivity)
        _ = 4 * (Real.logb 2 3 - Real.logb 2 δ) / ε := by
            field_simp [hε.ne']
            ring
    refine ⟨?_, ht_bound, hrej.trans (Real.exp_le_exp.mpr hexp_arg)⟩
    rw [dist_comm]
    exact htv.trans (Real.sqrt_le_sqrt (by linarith))
  · intro oracle hsound hcomplete
    have hterm := mirrorDescent_terminates_tvDist_le (circuitOutputDist U) hε oracle hsound
      hcomplete
    let T := Nat.ceil (16 * klBits (circuitOutputDist U) (uniformBitString n) / ε ^ 2) + 1
    let res := runMirrorDescent ε oracle T
    have hsteps : (res.1 : ℝ) ≤ 16 * (Real.logb 2 3 - Real.logb 2 δ) / ε ^ 2 :=
      hterm.1.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε))
    have hrej := (rejectionSampling_expectedTrials_le hε.le res.2 res.1
      (fun i hi ↦ (hterm.2.1 i hi).1)).2.2
    have hexp_arg : (ε / 4) * (res.1 : ℝ) ≤ 4 * (Real.logb 2 3 - Real.logb 2 δ) / ε := by
      calc (ε / 4) * (res.1 : ℝ)
          ≤ (ε / 4) * (16 * (Real.logb 2 3 - Real.logb 2 δ) / ε ^ 2) :=
            mul_le_mul_of_nonneg_left hsteps (by positivity)
        _ = 4 * (Real.logb 2 3 - Real.logb 2 δ) / ε := by
            field_simp [hε.ne']
            ring
    exact ⟨res.1, res.2, hsteps, hterm.2.2, hrej.trans (Real.exp_le_exp.mpr hexp_arg)⟩

/-- Explicit polynomial-in-`n` rejection-sampling bound when `ε = Ω((log n)⁻¹)` (`main.tex` L743):
if `c / log n ≤ ε` (`0 < c`, `2 ≤ n`, `0 < δ ≤ 1`), then
`exp(4 (log₂(3) - log₂(δ)) / ε) ≤ n ^ (4 (log₂(3) - log₂(δ)) / c)`. -/
theorem distinguishing_poly_sampling_bound {n : ℕ} (hn : 2 ≤ n) {ε δ c : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c) (hε_lb : c / Real.log n ≤ ε) :
    Real.exp (4 * (Real.logb 2 3 - Real.logb 2 δ) / ε) ≤
      (n : ℝ) ^ (4 * (Real.logb 2 3 - Real.logb 2 δ) / c) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hc hlogn_pos) hε_lb
  have hnum_nn : 0 ≤ 4 * (Real.logb 2 3 - Real.logb 2 δ) := by
    have h1 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
    have h2 : Real.logb 2 δ ≤ 0 := Real.logb_nonpos (by norm_num) hδ0.le hδ1
    linarith
  have harg : 4 * (Real.logb 2 3 - Real.logb 2 δ) / ε ≤
      (4 * (Real.logb 2 3 - Real.logb 2 δ) / c) * Real.log n := by
    have hinv : ε⁻¹ ≤ Real.log n / c := by
      rw [inv_le_iff_one_le_mul₀ hε_pos]
      have hmul := (div_le_iff₀ hlogn_pos).mp hε_lb
      rw [div_mul_eq_mul_div, one_le_div hc]
      linarith
    calc 4 * (Real.logb 2 3 - Real.logb 2 δ) / ε
        = 4 * (Real.logb 2 3 - Real.logb 2 δ) * ε⁻¹ := div_eq_mul_inv _ _
      _ ≤ 4 * (Real.logb 2 3 - Real.logb 2 δ) * (Real.log n / c) :=
          mul_le_mul_of_nonneg_left hinv hnum_nn
      _ = (4 * (Real.logb 2 3 - Real.logb 2 δ) / c) * Real.log n := by ring
  rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
  exact Real.exp_le_exp.mpr harg

/-- Counterexample to the literal `=` sign (instead of `≤`) in Eq. `equ:outputgood` of Theorem 4.1
(`main.tex` L741): at `t = 0` with `δ = 1 / 2`, `dist ν_U μ_0 ≤ 1` whereas
`√(2 (log₂ 3 - log₂ (1 / 2))) > 1`, so equality cannot hold for any unitary `U`. -/
theorem not_thm_distinguishing_literal_eq (n : ℕ) (U : Matrix.unitaryGroup (BitString n) ℂ)
    (ε : ℝ) (f : ℕ → BitString n → ℝ) :
    dist (circuitOutputDist U) (mirrorDescentDist ε f 0) ≠
      Real.sqrt (2 * (Real.logb 2 3 - Real.logb 2 (1 / 2) - (0 : ℕ) * (ε ^ 2 / 16))) := by
  intro heq
  have hle : dist (circuitOutputDist U) (mirrorDescentDist ε f 0) ≤ 1 := PMF.dist_le_one _ _
  have hlog2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  have hlog3 : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hgt : 1 <
      Real.sqrt (2 * (Real.logb 2 3 - Real.logb 2 (1 / 2) - (0 : ℕ) * (ε ^ 2 / 16))) := by
    rw [hlog2, Nat.cast_zero, zero_mul, sub_zero]
    have harg : (1 : ℝ) < 2 * (Real.logb 2 3 - -1) := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * (Real.logb 2 3 - -1)) := Real.sqrt_lt_sqrt (by norm_num) harg
  linarith

end Papers.arxiv_2011_12173
