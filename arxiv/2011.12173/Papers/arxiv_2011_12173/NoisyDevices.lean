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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import Papers.arxiv_2011_12173.DepolarizingChannel
public import Papers.arxiv_2011_12173.MirrorDescent
public import Papers.arxiv_2011_12173.Preliminaries
public import Papers.arxiv_2011_12173.UnitaryDesigns
import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_12173.DepolarizingSDPI
import Papers.arxiv_2011_12173.MatrixLogResolvent

/-!
# Noisy Devices, Strong Data Processing, and Mirror Descent Complexity

This module formalizes Section 6 and the corresponding Section 2 results of
Daniel Stilck França and Raul Garcia-Patron, *A game of quantum advantage: linking verification
and simulation* (`arXiv:2011.12173`, `main.tex` L406–426, L491, L901–998):

## Main definitions

* `Papers.arxiv_2011_12173.quantumRelativeEntropyBits`: base-2 quantum relative entropy
  `D(ρ ‖ σ) = S(ρ ‖ σ) / log 2`.
* `Papers.arxiv_2011_12173.QuantumChannel`: Kraus-represented CPTP quantum channel on `n` qubits,
  together with `QuantumChannel.apply`, `QuantumChannel.IsDoublyStochastic`,
  `localDepolarizingChannel`, and `computationalMeasureChannel`.
* `Papers.arxiv_2011_12173.SatisfiesSDPI`: Definition 6.1 (`main.tex` L917–922), strong data
  processing inequality with contraction `α` with respect to `I / 2^n`.
* `Papers.arxiv_2011_12173.zeroState`, `Papers.arxiv_2011_12173.noisyCircuitState`,
  `Papers.arxiv_2011_12173.noisyCircuitOutputDist`: noisy `n`-qubit circuit state and
  computational-basis outcome distribution `ν` (`main.tex` Eq. `equ:noisyoutput`, L939–948).

## Main results

* `not_literal_kernel_inclusion_at_zero_state`: counterexample showing that the reversed kernel
  inclusion `kern ρ ⊂ kern σ` in `main.tex` L491 fails for `ρ = |0⟩⟨0|` and `σ = I / 2` despite
  finite relative entropy `D(|0⟩⟨0| ‖ I / 2) = 1`.
* `localDepolarizingChannel_satisfiesSDPI`: unconditional SDPI for the `n`-qubit local
  depolarizing channel (`main.tex` L929–932, proved via `localDepolarizing_sdpi`).
* `klBits_noisyCircuitOutputDist_le`: exponential relative-entropy decay
  `D(ν ‖ 𝒰) ≤ (1 - α)^{D + 1} n` (`main.tex` L989).
* `noisy_circuit_mirrorDescent_complexity`: Theorem 6.1 (`thm:complexitynoise`, `main.tex`
  L950–960).
* `noisy_circuit_localDepolarizing_complexity`: Theorem 2.3 (`thm:complexitynoise_intro`,
  `main.tex` L406–417) and Eq. (`equ:localdeplogsobo`, L996).
* `noisy_maxCut_gibbs_approximation`: Example 2.3 (`main.tex` L420–426) for noisy MAXCUT.
-/

public section

namespace Papers.arxiv_2011_12173

open Matrix Cslib.Quantum Cslib.Probability
open scoped BigOperators ComplexOrder

/-! ### Base-2 quantum relative entropy and computational-basis states -/

/-- Base-2 quantum relative entropy `D(ρ ‖ σ) = S(ρ ‖ σ) / log 2` (`main.tex` L491). -/
@[expose] noncomputable def quantumRelativeEntropyBits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  relativeEntropyReal ρ σ / Real.log 2

/-- The `n`-qubit computational basis ket `|0^n⟩ ∈ ℂ^{2^n}`. -/
@[expose] noncomputable def zeroBasisVec (n : ℕ) : EuclideanSpace ℂ (BitString n) :=
  WithLp.toLp 2 (fun x ↦ if x = zeroBitString n then (1 : ℂ) else 0)

/-- The `n`-qubit all-zero pure density matrix `|0^n⟩⟨0^n|`. -/
@[expose] noncomputable def zeroState (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  pureState (zeroBasisVec n)

/-- Diagonal matrix representation of `zeroState n`. -/
theorem zeroState_eq_diagonal (n : ℕ) :
    zeroState n = Matrix.diagonal (fun x : BitString n ↦
      ((if x = zeroBitString n then (1 : ℝ) else 0) : ℂ)) := by
  ext x y
  simp only [zeroState, pureState_apply, zeroBasisVec, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = zeroBitString n <;> simp [hx]
  · by_cases hx : x = zeroBitString n <;> by_cases hy : y = zeroBitString n <;>
      simp [hxy, hx, hy, eq_comm]

/-- `zeroState n` is a valid density matrix. -/
theorem isDensityMatrix_zeroState (n : ℕ) : IsDensityMatrix (zeroState n) := by
  refine isDensityMatrix_pureState ?_
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ x : BitString n, ‖(zeroBasisVec n).ofLp x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (zeroBitString n)]
    · simp [zeroBasisVec]
    · intro x _ hx; simp [zeroBasisVec, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_one]

/-- Natural-log quantum relative entropy `S(|0^n⟩⟨0^n| ‖ I / 2^n) = n * log 2`. -/
theorem relativeEntropyReal_zeroState_maxMixed (n : ℕ) :
    relativeEntropyReal (zeroState n) (maxMixed n) = (n : ℝ) * Real.log 2 := by
  rw [relativeEntropyReal_maxMixed_eq_normTrace (isDensityMatrix_zeroState n),
    normTrace_eq_card_inv_mul_trace_re, zeroState_eq_diagonal]
  have hsmul : (2 : ℝ) ^ n •
      Matrix.diagonal (fun x : BitString n ↦ ((if x = zeroBitString n then (1 : ℝ) else 0) : ℂ)) =
      Matrix.diagonal (fun x : BitString n ↦
        (((if x = zeroBitString n then (2 : ℝ) ^ n else 0 : ℝ)) : ℂ)) := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x = zeroBitString n <;> simp [hx]
    · simp [hxy]
  rw [hsmul, cfc_diagonal_ofReal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  have hsum : ∑ x : BitString n,
      ((((if x = zeroBitString n then (2 : ℝ) ^ n else 0 : ℝ) : ℂ) *
        (Real.log (if x = zeroBitString n then (2 : ℝ) ^ n else 0) : ℂ)).re) =
      (2 : ℝ) ^ n * Real.log ((2 : ℝ) ^ n) := by
    rw [Finset.sum_eq_single (zeroBitString n)]
    · rw [ite_eq_left rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
    · intro x _ hx
      rw [ite_eq_right hx, Complex.ofReal_zero, zero_mul, Complex.zero_re]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hsum, hcard, Real.log_pow]
  field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]

/-- Base-2 quantum relative entropy `D(|0^n⟩⟨0^n| ‖ I / 2^n) = n` (`main.tex` L989). -/
theorem quantumRelativeEntropyBits_zeroState_maxMixed (n : ℕ) :
    quantumRelativeEntropyBits (zeroState n) (maxMixed n) = (n : ℝ) := by
  rw [quantumRelativeEntropyBits, relativeEntropyReal_zeroState_maxMixed]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Counterexample to the reversed kernel inclusion `kern ρ ⊂ kern σ` printed in `main.tex` L491:
for `ρ = |0⟩⟨0|` and `σ = I / 2` on 1 qubit, `ker ρ` is not contained in `ker σ` (since `|1⟩`
lies in `ker ρ \ ker σ`), yet `SupportLE ρ σ` (`ker σ ⊆ ker ρ`) holds and the quantum relative
entropy `S(ρ ‖ σ) = log 2` is finite (1 bit). -/
theorem not_literal_kernel_inclusion_at_zero_state :
    ∃ (ρ σ : Matrix (BitString 1) (BitString 1) ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      ¬ (∀ v : BitString 1 → ℂ, ρ *ᵥ v = 0 → σ *ᵥ v = 0) ∧
      SupportLE ρ σ ∧
      relativeEntropy ρ σ = ((Real.log 2 : ℝ) : WithTop ℝ) := by
  refine ⟨zeroState 1, maxMixed 1, isDensityMatrix_zeroState 1, isDensityMatrix_maxMixed 1,
    ?_, supportLE_maxMixed (zeroState 1), ?_⟩
  · intro hrev
    let v : BitString 1 → ℂ := fun x ↦ if x = zeroBitString 1 then 0 else 1
    have hρv : zeroState 1 *ᵥ v = 0 := by
      ext x
      rw [zeroState_eq_diagonal, Matrix.mulVec_diagonal]
      by_cases hx : x = zeroBitString 1 <;> simp [v, hx]
    have hσv := hrev v hρv
    let x1 : BitString 1 := fun _ ↦ true
    have hx1 : x1 ≠ zeroBitString 1 := by
      intro h
      have h0 := congrFun h 0
      simp [x1, zeroBitString_apply] at h0
    have hval := congrFun hσv x1
    simp only [maxMixed_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Pi.zero_apply, Complex.real_smul, pow_one, v, ite_eq_right hx1, mul_one] at hval
    norm_num at hval
  · rw [relativeEntropy_of_supportLE (supportLE_maxMixed _),
      relativeEntropyReal_zeroState_maxMixed]
    simp

/-! ### Kraus-represented CPTP channels and Definition 6.1 (SDPI) -/

/-- A completely positive trace-preserving (CPTP) quantum channel on `n` qubits, specified by a
finite family of Kraus operators `K_a ∈ M_{2^n}(ℂ)` satisfying `∑_a K_aᴴ K_a = I`. -/
structure QuantumChannel (n : ℕ) where
  /-- Number of Kraus operators in the representation. -/
  numKraus : ℕ
  /-- Kraus operators `K_a ∈ M_{2^n}(ℂ)`. -/
  kraus : Fin numKraus → Matrix (BitString n) (BitString n) ℂ
  /-- Trace-preservation identity `∑_a K_aᴴ K_a = I`. -/
  tracePreserving : ∑ a : Fin numKraus, (kraus a)ᴴ * kraus a = 1

/-- Action of a Kraus-represented CPTP channel `Φ(M) = ∑_a K_a M K_aᴴ`. -/
@[expose] noncomputable def QuantumChannel.apply {n : ℕ} (Φ : QuantumChannel n)
    (M : Matrix (BitString n) (BitString n) ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ a : Fin Φ.numKraus, Φ.kraus a * M * (Φ.kraus a)ᴴ

/-- Every CPTP channel preserves density matrices. -/
theorem QuantumChannel.isDensityMatrix_apply {n : ℕ} (Φ : QuantumChannel n)
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.apply ρ) := by
  constructor
  · rw [QuantumChannel.apply]
    refine Finset.sum_induction _ (fun A : Matrix (BitString n) (BitString n) ℂ ↦ A.PosSemidef)
      (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun a _ ↦ ?_
    exact hρ.posSemidef.mul_mul_conjTranspose_same (Φ.kraus a)
  · rw [QuantumChannel.apply, Matrix.trace_sum]
    have hterm (a : Fin Φ.numKraus) :
        (Φ.kraus a * ρ * (Φ.kraus a)ᴴ).trace = ((Φ.kraus a)ᴴ * Φ.kraus a * ρ).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, Φ.tracePreserving, Matrix.one_mul,
      hρ.trace_eq_one]

/-- A CPTP channel is doubly stochastic (unital) if `Φ(I) = I` (`main.tex` L918). -/
@[expose] def QuantumChannel.IsDoublyStochastic {n : ℕ} (Φ : QuantumChannel n) : Prop :=
  Φ.apply 1 = 1

/-- Every doubly stochastic channel fixes the maximally mixed state `I / 2^n`. -/
theorem QuantumChannel.apply_maxMixed {n : ℕ} {Φ : QuantumChannel n}
    (hΦ : Φ.IsDoublyStochastic) : Φ.apply (maxMixed n) = maxMixed n := by
  simp only [QuantumChannel.apply, maxMixed_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.smul_sum]
  rw [show ∑ a : Fin Φ.numKraus, Φ.kraus a * 1 * (Φ.kraus a)ᴴ = Φ.apply 1 from rfl, hΦ]

/-- Data processing inequality for any doubly stochastic Kraus channel against `maxMixed n`. -/
theorem QuantumChannel.relativeEntropyBits_maxMixed_le {n : ℕ} {Φ : QuantumChannel n}
    (hΦ : Φ.IsDoublyStochastic) {ρ : Matrix (BitString n) (BitString n) ℂ}
    (hρ : IsDensityMatrix ρ) :
    quantumRelativeEntropyBits (Φ.apply ρ) (maxMixed n) ≤
      quantumRelativeEntropyBits ρ (maxMixed n) := by
  have hdpi := relativeEntropy_kraus_le Finset.univ Φ.kraus Φ.tracePreserving
    hρ.posSemidef (maxMixed_posDef n).posSemidef
  change relativeEntropy (Φ.apply ρ) (Φ.apply (maxMixed n)) ≤ relativeEntropy ρ (maxMixed n) at hdpi
  rw [QuantumChannel.apply_maxMixed hΦ, relativeEntropy_of_supportLE (supportLE_maxMixed _),
    relativeEntropy_of_supportLE (supportLE_maxMixed _)] at hdpi
  have hreal : relativeEntropyReal (Φ.apply ρ) (maxMixed n) ≤
      relativeEntropyReal ρ (maxMixed n) := by
    exact_mod_cast hdpi
  exact div_le_div_of_nonneg_right hreal (Real.log_pos (by norm_num)).le

/-- **Definition 6.1** (`main.tex` L917–922): a doubly stochastic channel `Φ` satisfies a strong
data processing inequality (SDPI) with contraction `α` with respect to `I / 2^n` if
`D(Φ(ρ) ‖ I / 2^n) ≤ (1 - α) D(ρ ‖ I / 2^n)` for every `n`-qubit density matrix `ρ`. -/
@[expose] def SatisfiesSDPI {n : ℕ} (Φ : QuantumChannel n) (α : ℝ) : Prop :=
  Φ.IsDoublyStochastic ∧
    ∀ ρ : Matrix (BitString n) (BitString n) ℂ, IsDensityMatrix ρ →
      quantumRelativeEntropyBits (Φ.apply ρ) (maxMixed n) ≤
        (1 - α) * quantumRelativeEntropyBits ρ (maxMixed n)

/-- Canonical `QuantumChannel` packaging of the `n`-qubit local depolarizing channel `Φ_p^{⊗ n}`
for `p ∈ [0, 1]`. -/
noncomputable def localDepolarizingChannel (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuantumChannel n where
  numKraus := Fintype.card (BitString n × BitString n)
  kraus k :=
    let ab := (Fintype.equivFin (BitString n × BitString n)).symm k
    (Real.sqrt (localDepolarizingWeight p ab.1 ab.2) : ℂ) • pauliString ab.1 ab.2
  tracePreserving := by
    let e := Fintype.equivFin (BitString n × BitString n)
    have hsum := Fintype.sum_equiv e.symm
      (fun k : Fin (Fintype.card (BitString n × BitString n)) ↦
        (((Real.sqrt (localDepolarizingWeight p (e.symm k).1 (e.symm k).2) : ℂ) •
            pauliString (e.symm k).1 (e.symm k).2)ᴴ *
          ((Real.sqrt (localDepolarizingWeight p (e.symm k).1 (e.symm k).2) : ℂ) •
            pauliString (e.symm k).1 (e.symm k).2)))
      (fun ab : BitString n × BitString n ↦
        (((Real.sqrt (localDepolarizingWeight p ab.1 ab.2) : ℂ) • pauliString ab.1 ab.2)ᴴ *
          ((Real.sqrt (localDepolarizingWeight p ab.1 ab.2) : ℂ) • pauliString ab.1 ab.2)))
      fun _ ↦ rfl
    rw [hsum]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (localDepolarizingWeight_nonneg hp0 hp1 _ _)]
    have hUU (ab : BitString n × BitString n) :
        (pauliString ab.1 ab.2)ᴴ * pauliString ab.1 ab.2 = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup ab.1 ab.2)
    simp_rw [hUU, ← Finset.sum_smul, Fintype.sum_prod_type, ← Complex.ofReal_sum,
      sum_localDepolarizingWeight, Complex.ofReal_one, one_smul]

/-- `(localDepolarizingChannel n p hp0 hp1).apply M = localDepolarizing n p M`. -/
theorem localDepolarizingChannel_apply {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (M : Matrix (BitString n) (BitString n) ℂ) :
    (localDepolarizingChannel n p hp0 hp1).apply M = localDepolarizing n p M := by
  let e := Fintype.equivFin (BitString n × BitString n)
  have hsum := Fintype.sum_equiv e.symm
    (fun k : Fin (Fintype.card (BitString n × BitString n)) ↦
      ((Real.sqrt (localDepolarizingWeight p (e.symm k).1 (e.symm k).2) : ℂ) •
          pauliString (e.symm k).1 (e.symm k).2) * M *
        ((Real.sqrt (localDepolarizingWeight p (e.symm k).1 (e.symm k).2) : ℂ) •
          pauliString (e.symm k).1 (e.symm k).2)ᴴ)
    (fun ab : BitString n × BitString n ↦
      ((Real.sqrt (localDepolarizingWeight p ab.1 ab.2) : ℂ) • pauliString ab.1 ab.2) * M *
        ((Real.sqrt (localDepolarizingWeight p ab.1 ab.2) : ℂ) • pauliString ab.1 ab.2)ᴴ)
    fun _ ↦ rfl
  change ∑ k : Fin (Fintype.card (BitString n × BitString n)),
      ((Real.sqrt (localDepolarizingWeight p (e.symm k).1 (e.symm k).2) : ℂ) •
          pauliString (e.symm k).1 (e.symm k).2) * M *
        ((Real.sqrt (localDepolarizingWeight p (e.symm k).1 (e.symm k).2) : ℂ) •
          pauliString (e.symm k).1 (e.symm k).2)ᴴ = localDepolarizing n p M
  rw [hsum, Fintype.sum_prod_type, localDepolarizing_eq_sum_pauli]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (localDepolarizingWeight_nonneg hp0 hp1 a b)]
  rfl

/-- Unconditional SDPI for the `n`-qubit local depolarizing channel (`main.tex` L929–932):
`localDepolarizingChannel n p` satisfies Definition 6.1 with contraction `α = 2p - p²`
(`1 - α = (1 - p)²`). -/
theorem localDepolarizingChannel_satisfiesSDPI {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    SatisfiesSDPI (localDepolarizingChannel n p hp0 hp1) (2 * p - p ^ 2) := by
  refine ⟨?_, fun ρ hρ ↦ ?_⟩
  · rw [QuantumChannel.IsDoublyStochastic, localDepolarizingChannel_apply, localDepolarizing_one]
  · rw [localDepolarizingChannel_apply, quantumRelativeEntropyBits, quantumRelativeEntropyBits,
      show 1 - (2 * p - p ^ 2) = (1 - p) ^ 2 by ring, mul_div_assoc']
    exact div_le_div_of_nonneg_right (localDepolarizing_sdpi hp0 hp1 hρ)
      (Real.log_pos (by norm_num)).le

/-! ### Computational-basis measurement channel and classical KL bridge -/

/-- The quantum-to-classical computational-basis measurement channel
`M(ρ) = ∑_x |x⟩⟨x| ρ |x⟩⟨x|` (`main.tex` L943). -/
noncomputable def computationalMeasureChannel (n : ℕ) : QuantumChannel n where
  numKraus := Fintype.card (BitString n)
  kraus k :=
    let x := (Fintype.equivFin (BitString n)).symm k
    Matrix.single x x (1 : ℂ)
  tracePreserving := by
    let e := Fintype.equivFin (BitString n)
    have hsum := Fintype.sum_equiv e.symm
      (fun k : Fin (Fintype.card (BitString n)) ↦
        (Matrix.single (e.symm k) (e.symm k) (1 : ℂ))ᴴ *
          Matrix.single (e.symm k) (e.symm k) (1 : ℂ))
      (fun x : BitString n ↦ (Matrix.single x x (1 : ℂ))ᴴ * Matrix.single x x (1 : ℂ))
      fun _ ↦ rfl
    rw [hsum]
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkx : k = x <;> simp [hkx, hx]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hix : x = i
      · subst hix
        by_cases hkx : k = x <;> simp [hkx, hij]
      · simp [hix]

/-- `computationalMeasureChannel n` projects a matrix onto its diagonal. -/
theorem computationalMeasureChannel_apply {n : ℕ} (M : Matrix (BitString n) (BitString n) ℂ) :
    (computationalMeasureChannel n).apply M = Matrix.diagonal (fun x ↦ M x x) := by
  let e := Fintype.equivFin (BitString n)
  have hsum := Fintype.sum_equiv e.symm
    (fun k : Fin (Fintype.card (BitString n)) ↦
      Matrix.single (e.symm k) (e.symm k) (1 : ℂ) * M *
        (Matrix.single (e.symm k) (e.symm k) (1 : ℂ))ᴴ)
    (fun x : BitString n ↦
      Matrix.single x x (1 : ℂ) * M * (Matrix.single x x (1 : ℂ))ᴴ)
    fun _ ↦ rfl
  change ∑ k : Fin (Fintype.card (BitString n)),
      Matrix.single (e.symm k) (e.symm k) (1 : ℂ) * M *
        (Matrix.single (e.symm k) (e.symm k) (1 : ℂ))ᴴ = Matrix.diagonal (fun x ↦ M x x)
  rw [hsum]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkx : x = j
    · subst hkx; simp [Ne.symm hij]
    · simp [hkx]

/-- `computationalMeasureChannel n` is doubly stochastic. -/
theorem computationalMeasureChannel_isDoublyStochastic (n : ℕ) :
    (computationalMeasureChannel n).IsDoublyStochastic := by
  rw [QuantumChannel.IsDoublyStochastic, computationalMeasureChannel_apply]
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Diagonal entries of a positive semidefinite complex matrix are real and nonnegative. -/
private theorem posSemidef_diag_nonneg {n : ℕ} {ρ : Matrix (BitString n) (BitString n) ℂ}
    (hρ : ρ.PosSemidef) (x : BitString n) : 0 ≤ (ρ x x).re ∧ (ρ x x).im = 0 := by
  have hle := hρ.dotProduct_mulVec_nonneg (Pi.single x (1 : ℂ))
  have heq : star (Pi.single x (1 : ℂ)) ⬝ᵥ (ρ *ᵥ Pi.single x (1 : ℂ)) = ρ x x := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [heq] at hle
  exact ⟨(Complex.le_def.mp hle).1, (Complex.le_def.mp hle).2.symm⟩

/-- Computational-basis measurement outcome distribution `ν(x) = ρ_{x, x}` of a
density matrix `ρ`. -/
noncomputable def measuredDist {n : ℕ} {ρ : Matrix (BitString n) (BitString n) ℂ}
    (hρ : IsDensityMatrix ρ) : PMF (BitString n) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (ρ x x).re) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (posSemidef_diag_nonneg hρ.posSemidef x).1)]
    have htr : ∑ x : BitString n, (ρ x x).re = 1 := by
      have h := congrArg Complex.re hρ.trace_eq_one
      simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using h
    rw [htr, ENNReal.ofReal_one])

/-- Pointwise probability `(measuredDist hρ x).toReal = (ρ x x).re`. -/
theorem measuredDist_toReal {n : ℕ} {ρ : Matrix (BitString n) (BitString n) ℂ}
    (hρ : IsDensityMatrix ρ) (x : BitString n) :
    (measuredDist hρ x).toReal = (ρ x x).re := by
  rw [measuredDist, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (posSemidef_diag_nonneg hρ.posSemidef x).1]

/-- Exact equality between classical relative entropy `D(ν ‖ 𝒰)` of the measured distribution and
quantum relative entropy `D(M(ρ) ‖ I / 2^n)` (`main.tex` L972). -/
theorem klBits_measuredDist_eq_quantumRelativeEntropyBits {n : ℕ}
    {ρ : Matrix (BitString n) (BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    klBits (measuredDist hρ) (uniformBitString n) =
      quantumRelativeEntropyBits ((computationalMeasureChannel n).apply ρ) (maxMixed n) := by
  have hMρ_dm : IsDensityMatrix ((computationalMeasureChannel n).apply ρ) :=
    (computationalMeasureChannel n).isDensityMatrix_apply hρ
  have hdiag : (computationalMeasureChannel n).apply ρ =
      Matrix.diagonal (fun x : BitString n ↦ ((ρ x x).re : ℂ)) := by
    rw [computationalMeasureChannel_apply]
    ext i j
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact Complex.ext rfl (posSemidef_diag_nonneg hρ.posSemidef i).2
    · simp [hij]
  have hsmul : (2 : ℝ) ^ n • ((computationalMeasureChannel n).apply ρ) =
      Matrix.diagonal (fun x : BitString n ↦ (((2 : ℝ) ^ n * (ρ x x).re : ℝ) : ℂ)) := by
    rw [hdiag]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul, Complex.ofReal_mul]
    by_cases hij : i = j <;> simp [hij]
  have hnats : klNats (measuredDist hρ) (uniformBitString n) =
      relativeEntropyReal ((computationalMeasureChannel n).apply ρ) (maxMixed n) := by
    rw [relativeEntropyReal_maxMixed_eq_normTrace hMρ_dm, normTrace_eq_card_inv_mul_trace_re, hsmul,
      cfc_diagonal_ofReal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hcard, Finset.mul_sum, klNats_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re, measuredDist_toReal, uniformBitString_toReal]
    rw [div_inv_eq_mul, mul_comm ((ρ x x).re) ((2 : ℝ) ^ n)]
    field_simp [(by positivity : (2 : ℝ) ^ n ≠ 0)]
  rw [klBits_eq_div_log_two, quantumRelativeEntropyBits, hnats]

/-! ### Noisy circuit output distribution and Theorem 6.1 / Theorem 2.3 -/

/-- Unitary conjugation preserves quantum relative entropy against `maxMixed n`
(`main.tex` L985). -/
theorem quantumRelativeEntropyBits_conj_unitary {n : ℕ}
    (U : Matrix.unitaryGroup (BitString n) ℂ) {ρ : Matrix (BitString n) (BitString n) ℂ}
    (hρ : IsDensityMatrix ρ) :
    quantumRelativeEntropyBits
        ((U : Matrix (BitString n) (BitString n) ℂ) * ρ *
          (U : Matrix (BitString n) (BitString n) ℂ)ᴴ)
        (maxMixed n) =
      quantumRelativeEntropyBits ρ (maxMixed n) := by
  have hU_iso : (U : Matrix (BitString n) (BitString n) ℂ)ᴴ *
      (U : Matrix (BitString n) (BitString n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have hU_max : (U : Matrix (BitString n) (BitString n) ℂ) * maxMixed n *
      (U : Matrix (BitString n) (BitString n) ℂ)ᴴ = maxMixed n := by
    simp only [maxMixed_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      unitary_mul_conjTranspose U]
  have hre := relativeEntropy_conj_isometry hU_iso hρ.posSemidef (maxMixed_posDef n).posSemidef
  rw [hU_max, relativeEntropy_of_supportLE (supportLE_maxMixed _),
    relativeEntropy_of_supportLE (supportLE_maxMixed _)] at hre
  have hreal : relativeEntropyReal
        ((U : Matrix (BitString n) (BitString n) ℂ) * ρ *
          (U : Matrix (BitString n) (BitString n) ℂ)ᴴ)
        (maxMixed n) =
      relativeEntropyReal ρ (maxMixed n) := by
    exact_mod_cast hre
  rw [quantumRelativeEntropyBits, quantumRelativeEntropyBits, hreal]

/-- Pre-measurement state `Φ ∘ 𝒰_D ∘ Φ ∘ ⋯ ∘ 𝒰_1 ∘ Φ(|0^n⟩⟨0^n|)` of a depth-`D` noisy circuit
affected by noise channel `Φ` before and after each unitary layer (`main.tex` L939, L977). -/
noncomputable def noisyCircuitState {n : ℕ} (Φ : QuantumChannel n) :
    (D : ℕ) → (Fin D → Matrix.unitaryGroup (BitString n) ℂ) →
      Matrix (BitString n) (BitString n) ℂ
  | 0, _ => Φ.apply (zeroState n)
  | D + 1, U =>
      let prev := noisyCircuitState Φ D (fun i ↦ U i.castSucc)
      let UD := (U (Fin.last D) : Matrix (BitString n) (BitString n) ℂ)
      Φ.apply (UD * prev * UDᴴ)

/-- `noisyCircuitState Φ D U` is a valid `n`-qubit density matrix. -/
theorem isDensityMatrix_noisyCircuitState {n : ℕ} (Φ : QuantumChannel n) :
    ∀ (D : ℕ) (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ),
      IsDensityMatrix (noisyCircuitState Φ D U)
  | 0, _ => Φ.isDensityMatrix_apply (isDensityMatrix_zeroState n)
  | D + 1, U =>
      Φ.isDensityMatrix_apply
        ((isDensityMatrix_noisyCircuitState Φ D (fun i ↦ U i.castSucc)).conj_unitary
          (U (Fin.last D)).2)

/-- Measured noisy circuit state `T(|0^n⟩⟨0^n|) = M(noisyCircuitState Φ D U)` (`main.tex` L947). -/
noncomputable def noisyCircuitMeasuredState {n : ℕ} (Φ : QuantumChannel n) (D : ℕ)
    (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  (computationalMeasureChannel n).apply (noisyCircuitState Φ D U)

/-- Outcome probability distribution `ν` of the depth-`D` noisy circuit (`main.tex` Eq.
`equ:noisyoutput`, L939). -/
noncomputable def noisyCircuitOutputDist {n : ℕ} (Φ : QuantumChannel n) (D : ℕ)
    (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ) : PMF (BitString n) :=
  measuredDist (isDensityMatrix_noisyCircuitState Φ D U)

/-- Relative entropy contraction along a depth-`D` noisy circuit (`main.tex` L975–989):
`D(noisyCircuitState Φ D U ‖ I / 2^n) ≤ (1 - α)^{D + 1} n`. -/
theorem quantumRelativeEntropyBits_noisyCircuitState_le {n : ℕ} {Φ : QuantumChannel n} {α : ℝ}
    (hΦ : SatisfiesSDPI Φ α) (hα : α ≤ 1) :
    ∀ (D : ℕ) (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ),
      quantumRelativeEntropyBits (noisyCircuitState Φ D U) (maxMixed n) ≤
        (1 - α) ^ (D + 1) * (n : ℝ)
  | 0, _ => by
      rw [noisyCircuitState, pow_one]
      simpa only [quantumRelativeEntropyBits_zeroState_maxMixed] using
        hΦ.2 (zeroState n) (isDensityMatrix_zeroState n)
  | D + 1, U => by
      rw [noisyCircuitState]
      let prev := noisyCircuitState Φ D (fun i ↦ U i.castSucc)
      have hprev_dm : IsDensityMatrix prev :=
        isDensityMatrix_noisyCircuitState Φ D (fun i ↦ U i.castSucc)
      have hconj_dm : IsDensityMatrix
          ((U (Fin.last D) : Matrix (BitString n) (BitString n) ℂ) * prev *
            (U (Fin.last D) : Matrix (BitString n) (BitString n) ℂ)ᴴ) :=
        hprev_dm.conj_unitary (U (Fin.last D)).2
      calc quantumRelativeEntropyBits
            (Φ.apply ((U (Fin.last D) : Matrix (BitString n) (BitString n) ℂ) * prev *
              (U (Fin.last D) : Matrix (BitString n) (BitString n) ℂ)ᴴ))
            (maxMixed n)
          ≤ (1 - α) * quantumRelativeEntropyBits
              ((U (Fin.last D) : Matrix (BitString n) (BitString n) ℂ) * prev *
                (U (Fin.last D) : Matrix (BitString n) (BitString n) ℂ)ᴴ)
              (maxMixed n) := hΦ.2 _ hconj_dm
        _ = (1 - α) * quantumRelativeEntropyBits prev (maxMixed n) := by
            rw [quantumRelativeEntropyBits_conj_unitary (U (Fin.last D)) hprev_dm]
        _ ≤ (1 - α) * ((1 - α) ^ (D + 1) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (quantumRelativeEntropyBits_noisyCircuitState_le hΦ hα D (fun i ↦ U i.castSucc))
              (sub_nonneg.mpr hα)
        _ = (1 - α) ^ (D + 2) * (n : ℝ) := by ring

/-- Classical relative entropy decay for the noisy circuit outcome distribution (`main.tex` L989):
`D(ν ‖ 𝒰) ≤ (1 - α)^{D + 1} n`. -/
theorem klBits_noisyCircuitOutputDist_le {n : ℕ} {Φ : QuantumChannel n} {α : ℝ}
    (hΦ : SatisfiesSDPI Φ α) (hα : α ≤ 1) (D : ℕ)
    (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ) :
    klBits (noisyCircuitOutputDist Φ D U) (uniformBitString n) ≤ (1 - α) ^ (D + 1) * (n : ℝ) := by
  rw [noisyCircuitOutputDist, klBits_measuredDist_eq_quantumRelativeEntropyBits]
  exact (QuantumChannel.relativeEntropyBits_maxMixed_le
    (computationalMeasureChannel_isDoublyStochastic n)
    (isDensityMatrix_noisyCircuitState Φ D U)).trans
    (quantumRelativeEntropyBits_noisyCircuitState_le hΦ hα D U)

/-- **Theorem 6.1** (`thm:complexitynoise`, `main.tex` L950–960):
Let `ν` be the outcome distribution of a depth-`D` noisy `n`-qubit circuit affected by a doubly
stochastic channel `Φ` satisfying an SDPI with contraction `α ≤ 1`, and let
`f_1, …, f_k : {0, 1}^n → [0, 1]` and `ε > 0`. Then mirror descent converges in
`t ≤ 16 (1 - α)^{D + 1} n / ε²` iterations to a Gibbs distribution `μ_t` matching every
`𝔼_ν(f_i)` within `ε`, and rejection sampling from `μ_t` with uniform proposal has valid
acceptance probabilities `≤ 1` and expected trials at most
`exp (4 (1 - α)^{D + 1} n / ε)`. -/
theorem noisy_circuit_mirrorDescent_complexity {n : ℕ} {Φ : QuantumChannel n} {α : ℝ}
    (hΦ : SatisfiesSDPI Φ α) (hα : α ≤ 1) (D : ℕ)
    (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ)
    {k : ℕ} (f : Fin k → BitString n → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (seq : ℕ → BitString n → ℝ),
      (t : ℝ) ≤ 16 * ((1 - α) ^ (D + 1) * (n : ℝ)) / ε ^ 2 ∧
      (∀ j < t, ∃ i : Fin k, seq j = f i ∨ seq j = fun x ↦ 1 - f i x) ∧
      (∀ i : Fin k, |expectVal (noisyCircuitOutputDist Φ D U) (f i) -
        expectVal (mirrorDescentDist ε seq t) (f i)| ≤ ε) ∧
      (∀ x : BitString n, rejectionRatio (mirrorDescentDist ε seq t) (uniformBitString n)
        (mirrorDescentM ε seq t) x ≤ 1) ∧
      mirrorDescentM ε seq t ≤ Real.exp (4 * (1 - α) ^ (D + 1) * (n : ℝ) / ε) := by
  obtain ⟨t, seq, ht_kl, hseq_mem, hseq_Icc, hmatch⟩ :=
    mirrorDescent_finset_converges (noisyCircuitOutputDist Φ D U) hε f hf
  have hkl := klBits_noisyCircuitOutputDist_le hΦ hα D U
  have ht_bound : (t : ℝ) ≤ 16 * ((1 - α) ^ (D + 1) * (n : ℝ)) / ε ^ 2 := by
    refine ht_kl.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkl (by norm_num)) (sq_nonneg ε)
  obtain ⟨hrat, _, hM_exp⟩ := rejectionSampling_expectedTrials_le hε.le seq t hseq_Icc
  have hM_bound : mirrorDescentM ε seq t ≤ Real.exp (4 * (1 - α) ^ (D + 1) * (n : ℝ) / ε) := by
    refine hM_exp.trans (Real.exp_le_exp.mpr ?_)
    have hmul : (ε / 4) * (t : ℝ) ≤ (ε / 4) * (16 * ((1 - α) ^ (D + 1) * (n : ℝ)) / ε ^ 2) :=
      mul_le_mul_of_nonneg_left ht_bound (by positivity)
    have hsimp : (ε / 4) * (16 * ((1 - α) ^ (D + 1) * (n : ℝ)) / ε ^ 2) =
        4 * (1 - α) ^ (D + 1) * (n : ℝ) / ε := by
      field_simp [hε.ne']
      ring
    linarith
  exact ⟨t, seq, ht_bound, hseq_mem, hmatch, hrat, hM_bound⟩

/-- **Theorem 2.3** (`thm:complexitynoise_intro`, `main.tex` L406–417) and
**Eq. (`equ:localdeplogsobo`, `main.tex` L996)**:
Unconditional specialization of Theorem 6.1 to an `n`-qubit depth-`D` noisy circuit under local
depolarizing noise `Φ_p^{⊗ n}` with rate `p ∈ [0, 1]`. Mirror descent converges in at most
`16 (1 - p)^{2D + 2} n / ε²` iterations, and rejection sampling from `μ_t` requires at most
`exp (4 (1 - p)^{2D + 2} n / ε)` expected evaluations. -/
theorem noisy_circuit_localDepolarizing_complexity {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (D : ℕ) (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ)
    {k : ℕ} (f : Fin k → BitString n → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ) (seq : ℕ → BitString n → ℝ),
      (t : ℝ) ≤ 16 * ((1 - p) ^ (2 * D + 2) * (n : ℝ)) / ε ^ 2 ∧
      (∀ j < t, ∃ i : Fin k, seq j = f i ∨ seq j = fun x ↦ 1 - f i x) ∧
      (∀ i : Fin k, |expectVal (noisyCircuitOutputDist (localDepolarizingChannel n p hp0 hp1) D U)
          (f i) - expectVal (mirrorDescentDist ε seq t) (f i)| ≤ ε) ∧
      (∀ x : BitString n, rejectionRatio (mirrorDescentDist ε seq t) (uniformBitString n)
        (mirrorDescentM ε seq t) x ≤ 1) ∧
      mirrorDescentM ε seq t ≤ Real.exp (4 * (1 - p) ^ (2 * D + 2) * (n : ℝ) / ε) := by
  have hsdpi := localDepolarizingChannel_satisfiesSDPI (n := n) hp0 hp1
  have hα : 2 * p - p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - p)]
  have hpow : (1 - (2 * p - p ^ 2)) ^ (D + 1) = (1 - p) ^ (2 * D + 2) := by
    rw [show 1 - (2 * p - p ^ 2) = (1 - p) ^ 2 by ring, ← pow_mul, show 2 * (D + 1) = 2 * D + 2 by
      ring]
  obtain ⟨t, seq, ht, hmem, hmatch, hrat, hM⟩ :=
    noisy_circuit_mirrorDescent_complexity hsdpi hα D U f hf hε
  rw [hpow] at ht hM
  exact ⟨t, seq, ht, hmem, hmatch, hrat, hM⟩

/-- **Example 2.3** (*MAXCUT continued — noisy circuits*, `main.tex` L420–426):
For a graph `G` on `n` vertices with maximum degree at most `Δ` (`0 < n * Δ`) and a depth-`D`
quantum circuit affected by local depolarizing noise of rate `p ∈ [0, 1]`, mirror descent produces
a Gibbs distribution `μ_t(x) ∝ exp (β f_G(x))` with `|β| ≤ 4 (1 - p)^{2D + 2} n / ε` whose
expected MAXCUT value matches the noisy device within `ε`, and rejection sampling from `μ_t`
requires at most `exp (4 (1 - p)^{2D + 2} n / ε)` expected evaluations. -/
theorem noisy_maxCut_gibbs_approximation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) (hnΔ : 0 < n * Δ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D : ℕ)
    (U : Fin D → Matrix.unitaryGroup (BitString n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (β : ℝ) (μ : PMF (BitString n)),
      μ = gibbsDist (fun x ↦ -(β * maxCutFn G Δ x)) ∧
      |β| ≤ 4 * (1 - p) ^ (2 * D + 2) * (n : ℝ) / ε ∧
      |expectVal (noisyCircuitOutputDist (localDepolarizingChannel n p hp0 hp1) D U)
          (maxCutFn G Δ) - expectVal μ (maxCutFn G Δ)| ≤ ε := by
  let f : Fin 1 → BitString n → ℝ := fun _ ↦ maxCutFn G Δ
  have hf : ∀ (i : Fin 1) (x : BitString n), f i x ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ x ↦ maxCutFn_mem_Icc G hdeg hnΔ x
  obtain ⟨t, seq, ht, hmem, hmatch, _, _⟩ :=
    noisy_circuit_localDepolarizing_complexity hp0 hp1 D U f hf hε
  -- Each mirror-descent step uses either `f_G` or `1 - f_G`; summing gives `-β f_G(x) + c`.
  let sgn : ℕ → ℝ := fun j ↦ if seq j = maxCutFn G Δ then 1 else -1
  let β : ℝ := -((ε / 4) * ∑ j ∈ Finset.range t, sgn j)
  let c : ℝ := (ε / 4) * ∑ j ∈ Finset.range t, if seq j = maxCutFn G Δ then (0 : ℝ) else 1
  have hH_eq (x : BitString n) :
      mirrorDescentHamiltonian ε seq t x = -(β * maxCutFn G Δ x) + c := by
    simp only [mirrorDescentHamiltonian_eq_sum, β, c, sgn]
    have hsum : ∑ j ∈ Finset.range t, seq j x =
        (∑ j ∈ Finset.range t, if seq j = maxCutFn G Δ then (1 : ℝ) else -1) * maxCutFn G Δ x +
          ∑ j ∈ Finset.range t, if seq j = maxCutFn G Δ then (0 : ℝ) else 1 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨_, hseqj⟩ := hmem j (Finset.mem_range.mp hj)
      rcases hseqj with h1 | h2
      · rw [ite_eq_left h1, ite_eq_left h1, h1]; ring
      · by_cases heq : seq j = maxCutFn G Δ
        · rw [ite_eq_left heq, ite_eq_left heq, heq]; ring
        · rw [ite_eq_right heq, ite_eq_right heq, h2]; ring
    rw [hsum]; ring
  have hμ_eq : mirrorDescentDist ε seq t = gibbsDist (fun x ↦ -(β * maxCutFn G Δ x)) := by
    ext x
    have hZ : partitionFun (mirrorDescentHamiltonian ε seq t) =
        Real.exp (-c) * partitionFun (fun y ↦ -(β * maxCutFn G Δ y)) := by
      simp only [partitionFun_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hH_eq y, ← Real.exp_add]; congr 1; ring
    have hexp_x : Real.exp (-mirrorDescentHamiltonian ε seq t x) =
        Real.exp (-c) * Real.exp (-(-(β * maxCutFn G Δ x))) := by
      rw [hH_eq x, ← Real.exp_add]; congr 1; ring
    have hre : (mirrorDescentDist ε seq t x).toReal =
        (gibbsDist (fun y ↦ -(β * maxCutFn G Δ y)) x).toReal := by
      rw [mirrorDescentDist_eq_gibbs, gibbsDist_toReal, gibbsDist_toReal, hZ, hexp_x,
        mul_div_mul_left _ _ (Real.exp_pos _).ne']
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hre
  have hβ_le : |β| ≤ 4 * (1 - p) ^ (2 * D + 2) * (n : ℝ) / ε := by
    have habs : |∑ j ∈ Finset.range t, sgn j| ≤ (t : ℝ) := by
      calc |∑ j ∈ Finset.range t, sgn j|
          ≤ ∑ j ∈ Finset.range t, |sgn j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _j ∈ Finset.range t, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [sgn]; split_ifs <;> norm_num
        _ = (t : ℝ) := by simp
    have h1 : |β| ≤ (ε / 4) * (t : ℝ) := by
      rw [show |β| = (ε / 4) * |∑ j ∈ Finset.range t, sgn j| by
        simp only [β, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < ε / 4)]]
      exact mul_le_mul_of_nonneg_left habs (by positivity)
    have h2 : (ε / 4) * (t : ℝ) ≤ 4 * (1 - p) ^ (2 * D + 2) * (n : ℝ) / ε := by
      have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ε / 4)
      have hsimp : (ε / 4) * (16 * ((1 - p) ^ (2 * D + 2) * (n : ℝ)) / ε ^ 2) =
          4 * (1 - p) ^ (2 * D + 2) * (n : ℝ) / ε := by
        field_simp [hε.ne']; ring
      linarith
    exact h1.trans h2
  refine ⟨β, mirrorDescentDist ε seq t, hμ_eq, hβ_le, hmatch 0⟩

end Papers.arxiv_2011_12173
