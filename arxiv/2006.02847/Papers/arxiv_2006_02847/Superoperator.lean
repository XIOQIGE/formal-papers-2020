module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Leonardo Taglialegne,
   "Quantum Markov Chain Semantics for Quip-E Programs", arXiv:2006.02847,
   https://arxiv.org/abs/2006.02847. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart

/-!
# Quantum Superoperators and Elementary Channels

This module formalizes the finite-dimensional quantum state and superoperator foundations from
Section 2.1 and Section 2.3 of Anticoli and Taglialegne, *Quantum Markov Chain Semantics for
Quip-E Programs* (`arXiv:2006.02847`, `main.tex:115-190`, `302-320`).

## Main definitions

* `Papers.arxiv_2006_02847.SuperOp`: completely positive linear maps
  `Matrix ι ι ℂ →CP Matrix ι ι ℂ`, modeling $\mathcal{S}(\mathcal{H})$.
* `Papers.arxiv_2006_02847.SuperOp.IsTracePreserving`,
  `Papers.arxiv_2006_02847.SuperOp.IsTraceNonincreasing`: trace-preserving and
  trace-nonincreasing predicates on superoperators.
* `Papers.arxiv_2006_02847.TraceNonincreasingSuperOp`: completely positive trace-nonincreasing
  superoperators, modeling $\mathcal{S}^{\mathcal{I}}(\mathcal{H})$.
* `Papers.arxiv_2006_02847.SuperOp.Le`, `Ge`, `Equiv`: the trace-probability preorder
  $\lesssim$, $\gtrsim$, $\eqsim$ on superoperators (`main.tex:318`, `345`).
* `Papers.arxiv_2006_02847.SuperOp.conj`, `unitarySuperOp`, `placedGateSuperOp`,
  `projMatrix`, `measSuperOp`, `pauliXGate`, `pauliXSuperOp`, `resetSuperOp`: Kraus
  conjugation, unitary, computational-basis measurement, Pauli-$X$, and qubit reset channels.

## Main results

* `Papers.arxiv_2006_02847.SuperOp.map_isHermitian`, `map_posSemidef`, `map_isDensityMatrix`:
  completely positive maps preserve Hermiticity and positivity, and trace-preserving ones preserve
  density matrices (`main.tex:164-175`).
* `Papers.arxiv_2006_02847.TraceNonincreasingSuperOp.trace_re_mem_Icc`: for any
  $\mathcal{E} \in \mathcal{S}^{\mathcal{I}}(\mathcal{H})$ and density matrix $\rho$,
  $\mathrm{tr}(\mathcal{E}(\rho)) \in [0, 1]$ (`main.tex:313-315`).
* `Papers.arxiv_2006_02847.isTracePreserving_measSuperOp_add`: the sum
  $\mathcal{M}_0^k + \mathcal{M}_1^k$ of single-qubit measurement superoperators is
  trace-preserving (`main.tex:464`).
* `Papers.arxiv_2006_02847.measSuperOp_add_ne_id`: counterexample on $|+\rangle\langle+|$
  showing $\mathcal{M}_0^k + \mathcal{M}_1^k \neq \mathcal{I}$ for $n \ge 1$ (clarifying the
  proof step in `main.tex:464`).
* `Papers.arxiv_2006_02847.resetSuperOp_singleQubit_eq`,
  `pauliXSuperOp_comp_resetSuperOp_singleQubit_eq`: single-qubit `reset_at` initializes any
  density matrix to $|0\rangle\langle 0|$, and `reset_at` followed by `X_at` initializes it to
  $|1\rangle\langle 1|$ (`main.tex:287-291`).
-/

public section

namespace Papers.arxiv_2006_02847

open Matrix Finset
open scoped MatrixOrder CStarAlgebra ComplexOrder Matrix.Norms.L2Operator

section MatrixTraceAux

variable {ι : Type*} [Fintype ι]

/-- The trace of a positive semidefinite complex matrix has nonnegative real part. -/
theorem posSemidef_trace_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : 0 ≤ A i i := hA.diag_nonneg
  exact (Complex.le_def.mp hdiag).1

/-- The trace of a positive semidefinite complex matrix has zero imaginary part. -/
theorem posSemidef_trace_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A.trace.im = 0 := by
  rw [Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdiag : 0 ≤ A i i := hA.diag_nonneg
  exact (Complex.le_def.mp hdiag).2.symm

/-- The trace of a positive semidefinite complex matrix is the real coercion of its real part. -/
theorem posSemidef_trace_eq_ofReal_re {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    A.trace = (A.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_trace_im_eq_zero hA]

/-- A positive semidefinite complex matrix with zero real trace is the zero matrix. -/
theorem eq_zero_of_posSemidef_trace_re_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (htr : A.trace.re = 0) : A = 0 := by
  classical
  have hdiag : ∀ i : ι, A i i = 0 := by
    have hsum : ∑ i : ι, (A i i).re = 0 := by
      simpa [Matrix.trace, Complex.re_sum] using htr
    have hre : ∀ i ∈ (Finset.univ : Finset ι), (A i i).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        (Complex.le_def.mp (hA.diag_nonneg (i := i))).1).mp hsum
    intro i
    apply Complex.ext
    · exact hre i (Finset.mem_univ i)
    · exact (Complex.le_def.mp (hA.diag_nonneg (i := i))).2.symm
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hBzero : B = 0 := by
    ext k j
    have hsum0 : ∑ r : ι, ‖B r j‖ ^ 2 = 0 := by
      have hj := hdiag j
      rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply] at hj
      have hre := congrArg Complex.re hj
      simp only [Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
        Complex.zero_re] at hre
      have hconv : ∀ r : ι, ((‖B r j‖ : ℂ) ^ 2).re = ‖B r j‖ ^ 2 := fun r => by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      simpa [hconv] using hre
    have hterm : ‖B k j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hsum0 k (Finset.mem_univ k)
    have hnorm : ‖B k j‖ = 0 := by nlinarith
    exact norm_eq_zero.mp hnorm
  rw [hB, hBzero, star_zero, mul_zero]

/-- For a nonzero positive semidefinite complex matrix, the real part of its trace is positive. -/
theorem posSemidef_trace_re_pos {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hne : A ≠ 0) :
    0 < A.trace.re :=
  lt_of_le_of_ne (posSemidef_trace_re_nonneg hA) fun h =>
    hne (eq_zero_of_posSemidef_trace_re_eq_zero hA h.symm)

/-- Normalizing a nonzero positive semidefinite complex matrix by its trace yields a density
matrix. -/
theorem isDensityMatrix_smul_inv_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hne : A ≠ 0) :
    Cslib.Quantum.IsDensityMatrix (((A.trace.re⁻¹ : ℝ) : ℂ) • A) := by
  have hpos : 0 < A.trace.re := posSemidef_trace_re_pos hA hne
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (A.trace.re⁻¹ : ℝ) := inv_nonneg.mpr hpos.le
    have hsmul : (((A.trace.re⁻¹ : ℝ) : ℂ) • A) = (A.trace.re⁻¹ : ℝ) • A := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact hA.smul hnn
  · rw [Matrix.trace_smul, smul_eq_mul]
    have htr : A.trace = (A.trace.re : ℂ) := posSemidef_trace_eq_ofReal_re hA
    conv_lhs => arg 2; rw [htr]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

end MatrixTraceAux

/-- Every complex matrix is a complex linear combination of four positive semidefinite matrices, so
a complex-linear functional vanishing on all positive semidefinite matrices vanishes everywhere. -/
private theorem eq_zero_of_posSemidef_linear {ι : Type*} [Finite ι]
    {f : Matrix ι ι ℂ →ₗ[ℂ] ℂ}
    (hf : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → f ρ = 0) (A : Matrix ι ι ℂ) : f A = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x, hx, -, hA⟩ := CStarAlgebra.exists_sum_four_nonneg A
  rw [hA, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, hf (x i) (hx i).posSemidef, smul_zero]

/-! ### Completely positive superoperators $\mathcal{S}(\mathcal{H})$ -/

/-- A **quantum superoperator** over $\mathbb{C}^\iota$, i.e., a completely positive complex-linear
map on `Matrix ι ι ℂ`, modeling $\mathcal{S}(\mathcal{H})$ (`main.tex:306-309`). -/
@[ext]
structure SuperOp (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The underlying Mathlib completely positive map `Matrix ι ι ℂ →CP Matrix ι ι ℂ`. -/
  toCP : Matrix ι ι ℂ →CP Matrix ι ι ℂ

namespace SuperOp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : FunLike (SuperOp ι) (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  coe ℰ := ℰ.toCP
  coe_injective ℰ₁ ℰ₂ h := by
    cases ℰ₁; cases ℰ₂
    congr 1
    exact DFunLike.coe_injective h

instance : LinearMapClass (SuperOp ι) ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  map_add ℰ := map_add ℰ.toCP
  map_smulₛₗ ℰ := map_smulₛₗ ℰ.toCP

/-- The underlying linear map of a superoperator. -/
def toLinearMap (ℰ : SuperOp ι) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ℰ.toCP.toLinearMap

@[simp]
theorem toLinearMap_apply (ℰ : SuperOp ι) (ρ : Matrix ι ι ℂ) : ℰ.toLinearMap ρ = ℰ ρ := by
  rfl

/-- Construct a superoperator from a linear map that is `n`-positive for every `n`. -/
noncomputable def ofIsNPositive (φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hφ : ∀ n : ℕ, TauCeti.IsNPositive n φ) : SuperOp ι :=
  ⟨CompletelyPositiveMap.ofIsNPositive φ hφ⟩

@[simp]
theorem ofIsNPositive_apply (φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hφ : ∀ n : ℕ, TauCeti.IsNPositive n φ) (ρ : Matrix ι ι ℂ) :
    ofIsNPositive φ hφ ρ = φ ρ :=
  congrFun (CompletelyPositiveMap.coe_ofIsNPositive φ hφ) ρ

/-- Every superoperator is completely positive on `n × n` block matrices. -/
theorem map_cstarMatrix_nonneg (ℰ : SuperOp ι) {n : Type*} [Fintype n]
    (M : CStarMatrix n n (Matrix ι ι ℂ)) (hM : 0 ≤ M) : 0 ≤ M.map ℰ :=
  ℰ.toCP.map_cstarMatrix_nonneg M hM

/-- Every superoperator preserves positive semidefiniteness (`main.tex:176`). -/
theorem map_posSemidef (ℰ : SuperOp ι) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (ℰ ρ).PosSemidef := by
  have h : (0 : Matrix ι ι ℂ) ≤ ℰ.toCP ρ := by
    simpa only [map_zero] using OrderHomClass.mono ℰ.toCP hρ.nonneg
  exact h.posSemidef

/-- Every superoperator preserves conjugate transpose (`star`). -/
theorem map_conjTranspose (ℰ : SuperOp ι) (A : Matrix ι ι ℂ) : ℰ Aᴴ = (ℰ A)ᴴ :=
  (ℰ.toCP.isNPositive 1).map_star Nat.zero_lt_one A

/-- Every superoperator preserves Hermiticity (`main.tex:169`). -/
theorem map_isHermitian (ℰ : SuperOp ι) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (ℰ A).IsHermitian := by
  change (ℰ A)ᴴ = ℰ A
  rw [← ℰ.map_conjTranspose, hA.eq]

/-- The zero superoperator. -/
noncomputable def zero : SuperOp ι :=
  ofIsNPositive 0 fun n => TauCeti.IsNPositive.zero n

/-- The identity superoperator $\mathcal{I}$. -/
noncomputable def id : SuperOp ι :=
  ofIsNPositive LinearMap.id fun n => TauCeti.IsNPositive.id n

/-- Sum of two superoperators. -/
noncomputable def add (ℰ ℱ : SuperOp ι) : SuperOp ι :=
  ofIsNPositive (ℰ.toCP.toLinearMap + ℱ.toCP.toLinearMap) fun n =>
    (ℰ.toCP.isNPositive n).add (ℱ.toCP.isNPositive n)

/-- Composition of two superoperators. -/
noncomputable def comp (ℱ ℰ : SuperOp ι) : SuperOp ι :=
  ofIsNPositive (ℱ.toCP.toLinearMap.comp ℰ.toCP.toLinearMap) fun n =>
    (ℱ.toCP.isNPositive n).comp (ℰ.toCP.isNPositive n)

noncomputable instance : Zero (SuperOp ι) := ⟨SuperOp.zero⟩
noncomputable instance : Add (SuperOp ι) := ⟨SuperOp.add⟩

@[simp]
theorem zero_apply (ρ : Matrix ι ι ℂ) : (0 : SuperOp ι) ρ = 0 := by
  change SuperOp.zero ρ = 0
  simp [SuperOp.zero]

@[simp]
theorem id_apply (ρ : Matrix ι ι ℂ) : (SuperOp.id : SuperOp ι) ρ = ρ := by
  simp [SuperOp.id]

@[simp]
theorem add_apply (ℰ ℱ : SuperOp ι) (ρ : Matrix ι ι ℂ) : (ℰ + ℱ) ρ = ℰ ρ + ℱ ρ := by
  change (SuperOp.add ℰ ℱ) ρ = _
  rw [SuperOp.add, ofIsNPositive_apply]
  rfl

@[simp]
theorem comp_apply (ℱ ℰ : SuperOp ι) (ρ : Matrix ι ι ℂ) : (ℱ.comp ℰ) ρ = ℱ (ℰ ρ) := by
  rw [SuperOp.comp, ofIsNPositive_apply]
  rfl

noncomputable instance : AddCommMonoid (SuperOp ι) where
  add_assoc ℰ₁ ℰ₂ ℰ₃ := by
    apply DFunLike.ext; intro ρ; simp [add_assoc]
  zero_add ℰ := by
    apply DFunLike.ext; intro ρ; simp
  add_zero ℰ := by
    apply DFunLike.ext; intro ρ; simp
  add_comm ℰ₁ ℰ₂ := by
    apply DFunLike.ext; intro ρ; simp [add_comm]
  nsmul := nsmulRec

@[simp]
theorem sum_apply {α : Type*} (s : Finset α) (f : α → SuperOp ι) (ρ : Matrix ι ι ℂ) :
    (∑ a ∈ s, f a) ρ = ∑ a ∈ s, f a ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Elementary Kraus conjugation linear map $\rho \mapsto K \rho K^\dagger$. -/
def conjLinearMap (K : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := K * ρ * Kᴴ
  map_add' ρ₁ ρ₂ := by simp [mul_add, add_mul]
  map_smul' c ρ := by simp

/-- Kraus conjugation $\rho \mapsto K \rho K^\dagger$ is `n`-positive for every `n`. -/
theorem isNPositive_conjLinearMap (K : Matrix ι ι ℂ) (n : ℕ) :
    TauCeti.IsNPositive n (conjLinearMap K) := by
  rw [TauCeti.isNPositive_iff]
  intro M hM
  rw [StarOrderedRing.nonneg_iff] at hM
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hM
  · rintro _ ⟨B, rfl⟩
    let C : CStarMatrix (Fin n) (Fin n) (Matrix ι ι ℂ) := B.map fun X => X * Kᴴ
    have hEq : (star B * B).map (conjLinearMap K) = star C * C := by
      ext i j
      simp only [CStarMatrix.map_apply, conjLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
        CStarMatrix.star_eq_conjTranspose, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
        C, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    rw [hEq]
    exact star_mul_self_nonneg C
  · have hzero : (0 : CStarMatrix (Fin n) (Fin n) (Matrix ι ι ℂ)).map (conjLinearMap K) = 0 := by
      ext i j; simp [CStarMatrix.zero_apply]
    rw [hzero]
  · intro M₁ M₂ _ _ h₁ h₂
    have hadd : (M₁ + M₂).map (conjLinearMap K) =
        M₁.map (conjLinearMap K) + M₂.map (conjLinearMap K) := by
      ext i j; simp [CStarMatrix.add_apply]
    rw [hadd]
    exact add_nonneg h₁ h₂

/-- Elementary Kraus conjugation superoperator $\mathcal{E}_K(\rho) = K \rho K^\dagger$. -/
noncomputable def conj (K : Matrix ι ι ℂ) : SuperOp ι :=
  ofIsNPositive (conjLinearMap K) (isNPositive_conjLinearMap K)

@[simp]
theorem conj_apply (K ρ : Matrix ι ι ℂ) : conj K ρ = K * ρ * Kᴴ := by
  simp [conj, conjLinearMap]

@[simp]
theorem conj_one : conj (1 : Matrix ι ι ℂ) = SuperOp.id := by
  apply DFunLike.ext; intro ρ; simp

theorem conj_mul (K₁ K₂ : Matrix ι ι ℂ) : conj (K₁ * K₂) = (conj K₁).comp (conj K₂) := by
  apply DFunLike.ext; intro ρ
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Trace preservation, trace non-increasingness, and superoperator order -/

/-- A superoperator $\mathcal{E}$ is **trace-preserving** if $\mathrm{tr}(\mathcal{E}(\rho))
= \mathrm{tr}(\rho)$ for all $\rho$ (`main.tex:171`, `328`). -/
def IsTracePreserving (ℰ : SuperOp ι) : Prop :=
  ∀ ρ : Matrix ι ι ℂ, (ℰ ρ).trace = ρ.trace

/-- Semantic application of `IsTracePreserving`. -/
theorem IsTracePreserving.trace_eq {ℰ : SuperOp ι} (h : ℰ.IsTracePreserving)
    (ρ : Matrix ι ι ℂ) : (ℰ ρ).trace = ρ.trace :=
  h ρ

/-- Characterization of `IsTracePreserving`. -/
theorem isTracePreserving_iff (ℰ : SuperOp ι) :
    ℰ.IsTracePreserving ↔ ∀ ρ : Matrix ι ι ℂ, (ℰ ρ).trace = ρ.trace :=
  Iff.rfl

/-- A superoperator $\mathcal{E}$ is **trace-nonincreasing** if
$\mathrm{tr}(\mathcal{E}(\rho)) \le \mathrm{tr}(\rho)$ for all positive semidefinite
$\rho$, characterizing $\mathcal{S}^{\mathcal{I}}(\mathcal{H})$ (`main.tex:310-315`). -/
def IsTraceNonincreasing (ℰ : SuperOp ι) : Prop :=
  ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → (ℰ ρ).trace.re ≤ ρ.trace.re

/-- A superoperator is trace-nonincreasing if and only if its trace on every density matrix is at
most `1` (`main.tex:313-315`). -/
theorem isTraceNonincreasing_iff_forall_isDensityMatrix (ℰ : SuperOp ι) :
    ℰ.IsTraceNonincreasing ↔
      ∀ ρ : Matrix ι ι ℂ, Cslib.Quantum.IsDensityMatrix ρ → (ℰ ρ).trace.re ≤ 1 := by
  constructor
  · intro h ρ hρ
    have hle := h ρ hρ.posSemidef
    simpa [hρ.trace_eq_one] using hle
  · intro h ρ hρ
    by_cases h0 : ρ = 0
    · subst h0; simp
    · have hpos : 0 < ρ.trace.re := posSemidef_trace_re_pos hρ h0
      have hdens := isDensityMatrix_smul_inv_trace hρ h0
      have h1 := h _ hdens
      rw [map_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at hmul

/-- A superoperator is trace-preserving if and only if it preserves trace on all positive
semidefinite matrices. -/
theorem isTracePreserving_iff_forall_posSemidef (ℰ : SuperOp ι) :
    ℰ.IsTracePreserving ↔ ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → (ℰ ρ).trace = ρ.trace := by
  constructor
  · intro h ρ _; exact h ρ
  · intro h ρ
    let diff : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap ι ℂ ℂ).comp ℰ.toLinearMap - Matrix.traceLinearMap ι ℂ ℂ
    have hzero : diff ρ = 0 := eq_zero_of_posSemidef_linear (fun σ hσ => by
      simp [diff, h σ hσ]) ρ
    simp only [diff, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.traceLinearMap_apply,
      toLinearMap_apply] at hzero
    exact sub_eq_zero.mp hzero

/-- Every trace-preserving superoperator is trace-nonincreasing. -/
theorem IsTracePreserving.isTraceNonincreasing {ℰ : SuperOp ι} (h : ℰ.IsTracePreserving) :
    ℰ.IsTraceNonincreasing := fun ρ _ => by
  rw [h ρ]

/-- A trace-preserving superoperator maps density matrices to density matrices
(`main.tex:164-175`). -/
theorem IsTracePreserving.map_isDensityMatrix {ℰ : SuperOp ι} (h : ℰ.IsTracePreserving)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (ℰ ρ) :=
  ⟨ℰ.map_posSemidef hρ.posSemidef, by rw [h ρ, hρ.trace_eq_one]⟩

/-- The identity superoperator is trace-preserving. -/
theorem isTracePreserving_id : (SuperOp.id : SuperOp ι).IsTracePreserving := fun _ => by
  simp

/-- Composition of trace-preserving superoperators is trace-preserving. -/
theorem IsTracePreserving.comp {ℱ ℰ : SuperOp ι} (hℱ : ℱ.IsTracePreserving)
    (hℰ : ℰ.IsTracePreserving) : (ℱ.comp ℰ).IsTracePreserving := fun ρ => by
  simp [hℱ (ℰ ρ), hℰ ρ]

/-- The zero superoperator is trace-nonincreasing. -/
theorem isTraceNonincreasing_zero : (0 : SuperOp ι).IsTraceNonincreasing := fun ρ hρ => by
  simpa using posSemidef_trace_re_nonneg hρ

/-- Composition of trace-nonincreasing superoperators is trace-nonincreasing. -/
theorem IsTraceNonincreasing.comp {ℱ ℰ : SuperOp ι} (hℱ : ℱ.IsTraceNonincreasing)
    (hℰ : ℰ.IsTraceNonincreasing) : (ℱ.comp ℰ).IsTraceNonincreasing := fun ρ hρ => by
  rw [comp_apply]
  exact (hℱ (ℰ ρ) (ℰ.map_posSemidef hρ)).trans (hℰ ρ hρ)

/-- A Kraus sum $\sum_{a \in s} \mathcal{E}_{K_a}$ is trace-preserving whenever
$\sum_{a \in s} K_a^\dagger K_a = I$ (`main.tex:183-189`). -/
theorem isTracePreserving_sum_conj {α : Type*} (s : Finset α) (K : α → Matrix ι ι ℂ)
    (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1) : (∑ a ∈ s, conj (K a)).IsTracePreserving := by
  intro ρ
  rw [sum_apply, Matrix.trace_sum]
  calc
    ∑ a ∈ s, (conj (K a) ρ).trace
        = ∑ a ∈ s, ((K a)ᴴ * K a * ρ).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [conj_apply, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ a ∈ s, (K a)ᴴ * K a) * ρ).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [hK, one_mul]

/-- A Kraus conjugation $\mathcal{E}_K$ is trace-nonincreasing whenever $K^\dagger K \le I$
(i.e., $I - K^\dagger K$ is positive semidefinite). -/
theorem isTraceNonincreasing_conj {K : Matrix ι ι ℂ} (hK : (1 - Kᴴ * K).PosSemidef) :
    (conj K).IsTraceNonincreasing := by
  intro ρ hρ
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hdiff : ((1 - Kᴴ * K) * ρ).trace = ρ.trace - (conj K ρ).trace := by
    rw [sub_mul, one_mul, Matrix.trace_sub, conj_apply, Matrix.trace_mul_cycle K ρ Kᴴ,
      Matrix.mul_assoc]
  have hpsd : (B * (1 - Kᴴ * K) * Bᴴ).PosSemidef := hK.mul_mul_conjTranspose_same B
  have htr_eq : ((1 - Kᴴ * K) * ρ).trace = (B * (1 - Kᴴ * K) * Bᴴ).trace := by
    rw [hB, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc]
  have hnn : 0 ≤ (ρ.trace - (conj K ρ).trace).re := by
    rw [← hdiff, htr_eq]
    exact posSemidef_trace_re_nonneg hpsd
  rw [Complex.sub_re] at hnn
  linarith

/-- Each measurement operator $M_a$ in a complete measurement family $\sum_{a \in s} M_a^\dagger M_a
= I$ induces a trace-nonincreasing superoperator $\mathcal{E}_{M_a}$ (`main.tex:183-189`). -/
theorem isTraceNonincreasing_conj_of_sum_eq_one {α : Type*} (s : Finset α)
    (M : α → Matrix ι ι ℂ) (hM : ∑ a ∈ s, (M a)ᴴ * M a = 1) {a : α} (ha : a ∈ s) :
    (conj (M a)).IsTraceNonincreasing := by
  classical
  refine isTraceNonincreasing_conj ?_
  have hsplit : 1 - (M a)ᴴ * M a = ∑ b ∈ s.erase a, (M b)ᴴ * M b := by
    rw [← hM, ← Finset.add_sum_erase _ _ ha, add_sub_cancel_left]
  rw [hsplit]
  induction (s.erase a) using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
  | insert b t hb ih =>
    rw [Finset.sum_insert hb]
    exact (Matrix.posSemidef_conjTranspose_mul_self (M b)).add ih

/-- A unitary matrix $U$ induces a trace-preserving superoperator $\mathcal{E}_U(\rho) = U \rho
U^\dagger$ (`main.tex:179-180`). -/
theorem isTracePreserving_conj_unitary (U : Matrix.unitaryGroup ι ℂ) :
    (conj (U : Matrix ι ι ℂ)).IsTracePreserving := by
  intro ρ
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [conj_apply, Matrix.trace_mul_cycle, hU, one_mul]

/-- The superoperator trace-probability preorder $\mathcal{E} \lesssim \mathcal{F}$:
$\mathrm{tr}(\mathcal{E}(\rho)) \le \mathrm{tr}(\mathcal{F}(\rho))$ for every density
matrix $\rho$ (`main.tex:318`). -/
def Le (ℰ ℱ : SuperOp ι) : Prop :=
  ∀ ρ : Matrix ι ι ℂ, Cslib.Quantum.IsDensityMatrix ρ → (ℰ ρ).trace.re ≤ (ℱ ρ).trace.re

/-- The reversed superoperator preorder $\mathcal{E} \gtrsim \mathcal{F}$ (`main.tex:345`). -/
def Ge (ℰ ℱ : SuperOp ι) : Prop :=
  ℱ.Le ℰ

/-- Trace-probability equivalence $\mathcal{E} \eqsim \mathcal{F}$ (`main.tex:345`). -/
def Equiv (ℰ ℱ : SuperOp ι) : Prop :=
  ℰ.Le ℱ ∧ ℱ.Le ℰ

theorem Le.refl (ℰ : SuperOp ι) : ℰ.Le ℰ := fun _ _ => le_rfl

theorem Le.trans {ℰ₁ ℰ₂ ℰ₃ : SuperOp ι} (h₁ : ℰ₁.Le ℰ₂) (h₂ : ℰ₂.Le ℰ₃) : ℰ₁.Le ℰ₃ :=
  fun ρ hρ => (h₁ ρ hρ).trans (h₂ ρ hρ)

/-- $\mathcal{E} \lesssim \mathcal{F}$ holds on all density matrices if and only if it holds on all
positive semidefinite operators. -/
theorem le_iff_forall_posSemidef (ℰ ℱ : SuperOp ι) :
    ℰ.Le ℱ ↔ ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → (ℰ ρ).trace.re ≤ (ℱ ρ).trace.re := by
  constructor
  · intro h ρ hρ
    by_cases h0 : ρ = 0
    · subst h0; simp
    · have hpos : 0 < ρ.trace.re := posSemidef_trace_re_pos hρ h0
      have h1 := h _ (isDensityMatrix_smul_inv_trace hρ h0)
      rw [map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        zero_mul, sub_zero] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, one_mul] at hmul
  · intro h ρ hρ; exact h ρ hρ.posSemidef

end SuperOp

/-! ### Trace-nonincreasing superoperators $\mathcal{S}^{\mathcal{I}}(\mathcal{H})$ -/

/-- A **trace-nonincreasing superoperator** in $\mathcal{S}^{\mathcal{I}}(\mathcal{H})$
(`main.tex:310-316`). -/
@[ext]
structure TraceNonincreasingSuperOp (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The underlying completely positive linear map. -/
  toSuperOp : SuperOp ι
  /-- Trace non-increasingness on positive semidefinite operators. -/
  isTraceNonincreasing : toSuperOp.IsTraceNonincreasing

namespace TraceNonincreasingSuperOp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : FunLike (TraceNonincreasingSuperOp ι) (Matrix ι ι ℂ) (Matrix ι ι ℂ) where
  coe ℰ := ℰ.toSuperOp
  coe_injective ℰ₁ ℰ₂ h := by
    cases ℰ₁; cases ℰ₂
    congr 1
    exact DFunLike.coe_injective h

@[simp]
theorem coe_toSuperOp_apply (ℰ : TraceNonincreasingSuperOp ι) (ρ : Matrix ι ι ℂ) :
    ℰ.toSuperOp ρ = ℰ ρ := by
  rfl

/-- The zero element of $\mathcal{S}^{\mathcal{I}}(\mathcal{H})$. -/
noncomputable def zero : TraceNonincreasingSuperOp ι :=
  ⟨0, SuperOp.isTraceNonincreasing_zero⟩

noncomputable instance : Zero (TraceNonincreasingSuperOp ι) := ⟨zero⟩

/-- The identity superoperator $\mathcal{I} \in \mathcal{S}^{\mathcal{I}}(\mathcal{H})$. -/
noncomputable def id : TraceNonincreasingSuperOp ι :=
  ⟨SuperOp.id, SuperOp.isTracePreserving_id.isTraceNonincreasing⟩

/-- Composition in $\mathcal{S}^{\mathcal{I}}(\mathcal{H})$. -/
noncomputable def comp (ℱ ℰ : TraceNonincreasingSuperOp ι) : TraceNonincreasingSuperOp ι :=
  ⟨ℱ.toSuperOp.comp ℰ.toSuperOp, ℱ.isTraceNonincreasing.comp ℰ.isTraceNonincreasing⟩

@[simp]
theorem toSuperOp_zero : (0 : TraceNonincreasingSuperOp ι).toSuperOp = 0 := by
  rfl

@[simp]
theorem toSuperOp_id : (TraceNonincreasingSuperOp.id : TraceNonincreasingSuperOp ι).toSuperOp =
    SuperOp.id := by
  rfl

@[simp]
theorem toSuperOp_comp (ℱ ℰ : TraceNonincreasingSuperOp ι) :
    (ℱ.comp ℰ).toSuperOp = ℱ.toSuperOp.comp ℰ.toSuperOp := by
  rfl

@[simp]
theorem zero_apply (ρ : Matrix ι ι ℂ) : (0 : TraceNonincreasingSuperOp ι) ρ = 0 := by
  change (0 : SuperOp ι) ρ = 0
  exact SuperOp.zero_apply ρ

@[simp]
theorem id_apply (ρ : Matrix ι ι ℂ) : (TraceNonincreasingSuperOp.id :
    TraceNonincreasingSuperOp ι) ρ = ρ := by
  change (SuperOp.id : SuperOp ι) ρ = ρ
  exact SuperOp.id_apply ρ

@[simp]
theorem comp_apply (ℱ ℰ : TraceNonincreasingSuperOp ι) (ρ : Matrix ι ι ℂ) :
    (ℱ.comp ℰ) ρ = ℱ (ℰ ρ) := by
  change (ℱ.toSuperOp.comp ℰ.toSuperOp) ρ = ℱ.toSuperOp (ℰ.toSuperOp ρ)
  exact SuperOp.comp_apply ℱ.toSuperOp ℰ.toSuperOp ρ

/-- For any $\mathcal{E} \in \mathcal{S}^{\mathcal{I}}(\mathcal{H})$ and density matrix $\rho$,
the trace probability $\mathrm{tr}(\mathcal{E}(\rho))$ is real and lies in $[0, 1]$
(`main.tex:313-315`). -/
theorem trace_re_mem_Icc (ℰ : TraceNonincreasingSuperOp ι) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (ℰ ρ).trace.re ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨posSemidef_trace_re_nonneg (ℰ.toSuperOp.map_posSemidef hρ.posSemidef), ?_⟩
  exact (SuperOp.isTraceNonincreasing_iff_forall_isDensityMatrix ℰ.toSuperOp).mp
    ℰ.isTraceNonincreasing ρ hρ

/-- The imaginary part of $\mathrm{tr}(\mathcal{E}(\rho))$ vanishes on density matrices. -/
theorem trace_im_eq_zero (ℰ : TraceNonincreasingSuperOp ι) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) : (ℰ ρ).trace.im = 0 :=
  posSemidef_trace_im_eq_zero (ℰ.toSuperOp.map_posSemidef hρ.posSemidef)

/-- When $\mathrm{tr}(\mathcal{E}(\rho)) > 0$, normalizing $\mathcal{E}(\rho)$ by its trace
produces a density matrix (`main.tex:186`). -/
theorem isDensityMatrix_postState (ℰ : TraceNonincreasingSuperOp ι) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hpos : 0 < (ℰ ρ).trace.re) :
    Cslib.Quantum.IsDensityMatrix ((((ℰ ρ).trace.re⁻¹ : ℝ) : ℂ) • ℰ ρ) := by
  have hpsd := ℰ.toSuperOp.map_posSemidef hρ.posSemidef
  have hne : ℰ ρ ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact isDensityMatrix_smul_inv_trace hpsd hne

end TraceNonincreasingSuperOp

/-! ### Unitary, Measurement, Pauli-$X$, and Reset Channels on `n` Qubits -/

/-- The unitary superoperator $\mathcal{E}_U(\rho) = U \rho U^\dagger$ (`main.tex:179-180`). -/
noncomputable def unitarySuperOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : TraceNonincreasingSuperOp ι :=
  ⟨SuperOp.conj (U : Matrix ι ι ℂ), (SuperOp.isTracePreserving_conj_unitary U).isTraceNonincreasing⟩

theorem unitarySuperOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitarySuperOp U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by
  change SuperOp.conj (U : Matrix ι ι ℂ) ρ = _
  exact SuperOp.conj_apply _ ρ

/-- Every unitary superoperator is trace-preserving (`main.tex:462`). -/
theorem isTracePreserving_unitarySuperOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : (unitarySuperOp U).toSuperOp.IsTracePreserving :=
  SuperOp.isTracePreserving_conj_unitary U

/-- The superoperator $\mathcal{U}_{i_1,\dots,i_j}$ associated to a placed gate on `n` qubits
(`main.tex:387-390`, `402`). -/
noncomputable def placedGateSuperOp {n : ℕ} (g : Cslib.Quantum.PlacedGate n) :
    TraceNonincreasingSuperOp (Fin n → Bool) :=
  unitarySuperOp g.matrix

/-- Every placed-gate superoperator is trace-preserving (`main.tex:462`). -/
theorem isTracePreserving_placedGateSuperOp {n : ℕ} (g : Cslib.Quantum.PlacedGate n) :
    (placedGateSuperOp g).toSuperOp.IsTracePreserving :=
  isTracePreserving_unitarySuperOp g.matrix

/-- Standard-basis projector $M_b^k$ onto outcome `b` on qubit `k` of an `n`-qubit register
(`main.tex:386-391`). -/
def projMatrix {n : ℕ} (k : Fin n) (b : Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => if x k = b then 1 else 0

theorem projMatrix_apply {n : ℕ} (k : Fin n) (b : Bool) (x y : Fin n → Bool) :
    projMatrix k b x y = if x = y then (if x k = b then 1 else 0) else 0 := by
  simp [projMatrix, Matrix.diagonal_apply]

theorem projMatrix_conjTranspose {n : ℕ} (k : Fin n) (b : Bool) :
    (projMatrix k b)ᴴ = projMatrix k b := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; by_cases hx : x k = b <;> simp [projMatrix_apply, Matrix.conjTranspose_apply, hx]
  · simp [projMatrix_apply, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

theorem projMatrix_mul_self {n : ℕ} (k : Fin n) (b : Bool) :
    projMatrix k b * projMatrix k b = projMatrix k b := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [projMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [projMatrix, hxy]

theorem projMatrix_add {n : ℕ} (k : Fin n) :
    projMatrix k false + projMatrix k true = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    cases hx : x k <;> simp [projMatrix, hx]
  · simp [projMatrix, hxy]

theorem projMatrix_complete {n : ℕ} (k : Fin n) :
    (projMatrix k false)ᴴ * projMatrix k false + (projMatrix k true)ᴴ * projMatrix k true = 1 := by
  rw [projMatrix_conjTranspose, projMatrix_conjTranspose, projMatrix_mul_self, projMatrix_mul_self,
    projMatrix_add]

/-- The single-qubit computational-basis measurement superoperator $\mathcal{M}_b^k$ on qubit `k`
for outcome `b ∈ {false, true}` (`main.tex:386-391`, `399`, `405`). -/
noncomputable def measSuperOp {n : ℕ} (k : Fin n) (b : Bool) :
    TraceNonincreasingSuperOp (Fin n → Bool) :=
  ⟨SuperOp.conj (projMatrix k b), by
    have hsum : ∑ c ∈ (Finset.univ : Finset Bool), (projMatrix k c)ᴴ * projMatrix k c = 1 := by
      simpa [add_comm] using projMatrix_complete k
    exact SuperOp.isTraceNonincreasing_conj_of_sum_eq_one Finset.univ (projMatrix k) hsum
      (Finset.mem_univ b)⟩

theorem measSuperOp_apply {n : ℕ} (k : Fin n) (b : Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    measSuperOp k b ρ = projMatrix k b * ρ * projMatrix k b := by
  change SuperOp.conj (projMatrix k b) ρ = _
  rw [SuperOp.conj_apply, projMatrix_conjTranspose]

/-- Entrywise action of the single-qubit computational-basis measurement superoperator
$\mathcal{M}_b^k$: it keeps `(x, y)` entries with `x k = b` and `y k = b`, and zeroes all
others. -/
theorem measSuperOp_entry {n : ℕ} (k : Fin n) (b : Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    measSuperOp k b ρ x y = if x k = b ∧ y k = b then ρ x y else 0 := by
  rw [measSuperOp_apply]
  by_cases hx : x k = b <;> by_cases hy : y k = b <;>
    simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hx, hy]

/-- The sum $\mathcal{M}_0^k + \mathcal{M}_1^k$ of the two measurement superoperators on qubit `k`
is trace-preserving (`main.tex:464`). -/
theorem isTracePreserving_measSuperOp_add {n : ℕ} (k : Fin n) :
    ((measSuperOp k false).toSuperOp + (measSuperOp k true).toSuperOp).IsTracePreserving := by
  have hsum : ∑ c ∈ (Finset.univ : Finset Bool), (projMatrix k c)ᴴ * projMatrix k c = 1 := by
    simpa [add_comm] using projMatrix_complete k
  have htp := SuperOp.isTracePreserving_sum_conj (Finset.univ : Finset Bool) (projMatrix k) hsum
  simpa [measSuperOp, add_comm] using htp

/-- Counterexample to the proof-step equality $\sum_i \mathcal{M}_i^k = \mathcal{I}$ stated in the
proof of Lemma 3.1 (`main.tex:464`): on any `n`-qubit register with $n \ge 1$, the dephasing sum
$\mathcal{M}_0^k + \mathcal{M}_1^k$ zeroes off-diagonal coherences on $|+\rangle\langle+|$ (with
qubit `k` in $|+\rangle$ and other qubits in $|0\rangle$), so it is strictly distinct from the
identity superoperator $\mathcal{I}$ even though it is trace-preserving. -/
theorem measSuperOp_add_ne_id {n : ℕ} (k : Fin n) :
    (measSuperOp k false).toSuperOp + (measSuperOp k true).toSuperOp ≠ SuperOp.id := by
  intro heq
  let x₀ : Fin n → Bool := fun _ => false
  let x₁ : Fin n → Bool := Function.update x₀ k true
  let ψ : Cslib.Quantum.Qubits n :=
    WithLp.toLp 2 fun x =>
      if x = x₀ ∨ x = x₁ then ((Real.sqrt 2)⁻¹ : ℝ) else 0
  let ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Cslib.Quantum.pureState ψ
  have happ := congrFun (congrArg DFunLike.coe heq) ρ
  have hentry := congrFun (congrFun happ x₀) x₁
  have h01 : (projMatrix k false * ρ * projMatrix k false) x₀ x₁ = 0 := by
    simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, x₀, x₁]
  have h11 : (projMatrix k true * ρ * projMatrix k true) x₀ x₁ = 0 := by
    simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, x₀, x₁]
  have hpos : ρ x₀ x₁ ≠ 0 := by
    simp only [ρ, Cslib.Quantum.pureState_apply, ψ, true_or, or_true, ite_true,
      Complex.star_def, Complex.conj_ofReal, ne_eq, mul_eq_zero, or_self, Complex.ofReal_eq_zero,
      inv_eq_zero]
    exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [SuperOp.add_apply, SuperOp.id_apply, Matrix.add_apply] at hentry
  change (measSuperOp k false ρ) x₀ x₁ + (measSuperOp k true ρ) x₀ x₁ = ρ x₀ x₁ at hentry
  rw [measSuperOp_apply, measSuperOp_apply, h01, h11, add_zero] at hentry
  exact hpos hentry.symm

/-- The placed single-qubit Pauli-$X$ gate `X_at q_k` on qubit `k` (`main.tex:387`, `399`). -/
noncomputable def pauliXGate {n : ℕ} (k : Fin n) : Cslib.Quantum.PlacedGate n where
  arity := 1
  gate := Cslib.Quantum.Gate.not
  wires := ⟨fun _ => k, fun i j _ => Subsingleton.elim i j⟩

/-- The single-qubit Pauli-$X$ superoperator $\mathcal{X}_k$ on qubit `k`. -/
noncomputable def pauliXSuperOp {n : ℕ} (k : Fin n) : TraceNonincreasingSuperOp (Fin n → Bool) :=
  placedGateSuperOp (pauliXGate k)

theorem pauliXSuperOp_eq_placedGateSuperOp {n : ℕ} (k : Fin n) :
    pauliXSuperOp k = placedGateSuperOp (pauliXGate k) := by
  rfl

/-- Matrix entries of `(pauliXGate k).matrix`: it flips qubit `k` and preserves all other qubits. -/
theorem pauliXGate_matrix_apply {n : ℕ} (k : Fin n) (y x : Fin n → Bool) :
    ((pauliXGate k).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = Function.update x k (!x k) then 1 else 0 := by
  let w : Fin 1 ↪ Fin n := ⟨fun _ => k, fun i j _ => Subsingleton.elim i j⟩
  have hplace : (pauliXGate k).matrix = Cslib.Quantum.place w Cslib.Quantum.Gate.not := rfl
  rw [hplace, Cslib.Quantum.place_apply]
  have hnot_apply : ∀ a b : Fin 1 → Bool,
      (Cslib.Quantum.Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) a b =
        if a = fun _ => !b 0 then 1 else 0 := fun a b => by
    unfold Cslib.Quantum.Gate.not Cslib.Quantum.Gate.ofInvolutive
    rw [Cslib.Quantum.Gate.ofPerm_apply]
    rfl
  rw [hnot_apply]
  have hw : w 0 = k := rfl
  by_cases hy : y = Function.update x k (!x k)
  · subst hy
    have hcond : ∀ j : Fin n, (¬∃ i : Fin 1, w i = j) →
        Function.update x k (!x k) j = x j := by
      intro j hj
      exact Function.update_of_ne (fun h => hj ⟨0, h.symm⟩) (!x k) x
    have hfun : (Function.update x k (!x k)) ∘ w =
        fun _ : Fin 1 => !((x ∘ w) 0) := by
      funext i; fin_cases i
      change Function.update x k (!x k) (w 0) = !x (w 0)
      rw [hw, Function.update_self]
    rw [ite_eq_left_iff.mpr fun h => (h hcond).elim,
      ite_eq_left_iff.mpr fun h => (h hfun).elim,
      ite_eq_left_iff.mpr fun h => (h rfl).elim]
  · rw [ite_eq_right_iff.mpr fun h => (hy h).elim]
    by_cases hcond : ∀ j : Fin n, (¬∃ i : Fin 1, w i = j) → y j = x j
    · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
      refine ite_eq_right_iff.mpr fun hfun => ?_
      exfalso
      apply hy
      funext j
      by_cases hjk : j = k
      · subst hjk
        have h0 : y (w 0) = !x (w 0) := congrFun hfun 0
        rw [hw] at h0
        simpa [Function.update_self] using h0
      · rw [Function.update_of_ne hjk]
        exact hcond j fun ⟨i, hi⟩ => hjk hi.symm
    · exact ite_eq_right_iff.mpr fun h => (hcond h).elim

/-- The combined qubit-reset channel $\mathcal{M}_0^k + \mathcal{X}_k \circ \mathcal{M}_1^k$
implemented by `reset_at q_k` (`main.tex:287-291`, `386-388`, `523-550`). -/
noncomputable def resetSuperOp {n : ℕ} (k : Fin n) : SuperOp (Fin n → Bool) :=
  (measSuperOp k false).toSuperOp +
    (pauliXSuperOp k).toSuperOp.comp (measSuperOp k true).toSuperOp

/-- The qubit-reset channel is trace-preserving. -/
theorem isTracePreserving_resetSuperOp {n : ℕ} (k : Fin n) :
    (resetSuperOp k).IsTracePreserving := by
  intro ρ
  rw [resetSuperOp, SuperOp.add_apply, SuperOp.comp_apply, Matrix.trace_add, pauliXSuperOp,
    isTracePreserving_placedGateSuperOp (pauliXGate k), ← Matrix.trace_add, ← SuperOp.add_apply]
  exact isTracePreserving_measSuperOp_add k ρ

/-- On a single qubit, `reset_at q` maps every density matrix $\rho$ to $|0\rangle\langle 0|$
(`main.tex:287-289`). -/
theorem resetSuperOp_singleQubit_eq {ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    resetSuperOp (0 : Fin 1) ρ =
      Cslib.Quantum.pureState (Cslib.Quantum.ket (fun _ : Fin 1 => false)) := by
  have hx : ∀ x : Fin 1 → Bool,
      x = (fun _ => false) ∨ x = (fun _ => true) := fun x => by
    cases hx0 : x 0
    · left; funext i; fin_cases i; exact hx0
    · right; funext i; fin_cases i; exact hx0
  have htr : ρ (fun _ => false) (fun _ => false) + ρ (fun _ => true) (fun _ => true) = 1 := by
    have h := hρ.trace_eq_one
    rw [Matrix.trace] at h
    have hsum := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
      (fun x : Fin 1 → Bool => ρ x x) (fun b : Bool => ρ (fun _ => b) (fun _ => b)) (fun x => by
        have hxeq : x = fun _ => x 0 := by funext i; fin_cases i; rfl
        conv_lhs => rw [hxeq]
        rfl)
    simp only [Matrix.diag_apply] at h
    rw [hsum, Fintype.sum_bool, add_comm] at h
    exact h
  have hft : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h =>
    Bool.false_ne_true (congrFun h 0)
  have hreset : ∀ a b, resetSuperOp (0 : Fin 1) ρ a b =
      (measSuperOp 0 false ρ) a b + (pauliXSuperOp 0 (measSuperOp 0 true ρ)) a b := fun a b => by
    simp [resetSuperOp]
  have hXentry : ∀ a b : Fin 1 → Bool,
      (((pauliXGate (0 : Fin 1)).matrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        (projMatrix (0 : Fin 1) true * ρ * projMatrix (0 : Fin 1) true) *
        ((pauliXGate (0 : Fin 1)).matrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ) a b =
        if a = (fun _ => false) ∧ b = (fun _ => false) then
          ρ (fun _ => true) (fun _ => true)
        else 0 := by
    intro a b
    have hpt : ∀ u v : Fin 1 → Bool,
        (projMatrix (0 : Fin 1) true * ρ * projMatrix (0 : Fin 1) true) u v =
          if u = (fun _ => true) ∧ v = (fun _ => true) then
            ρ (fun _ => true) (fun _ => true)
          else 0 := fun u v => by
      rcases hx u with rfl | rfl <;> rcases hx v with rfl | rfl <;>
        simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hft]
    simp only [Matrix.mul_apply, hpt, Matrix.conjTranspose_apply, pauliXGate_matrix_apply]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
    · rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
      · have hupd : Function.update (fun _ : Fin 1 => true) 0 false = (fun _ : Fin 1 => false) := by
          funext i; fin_cases i; simp
        rcases hx a with rfl | rfl <;> rcases hx b with rfl | rfl <;> simp [hupd, hft.symm]
      · intro w _ hw; simp [hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z _ hz
      have h0 : ∑ w : Fin 1 → Bool,
          (if a = Function.update w 0 !w 0 then (1 : ℂ) else 0) *
            (if w = (fun _ => true) ∧ z = (fun _ => true) then
              ρ (fun _ => true) (fun _ => true) else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        simp [hz]
      rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ext x y
  rw [hreset, measSuperOp_apply, pauliXSuperOp, placedGateSuperOp, unitarySuperOp_apply,
    measSuperOp_apply, hXentry]
  rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl
  · simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, htr,
      Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  · simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hft.symm,
      Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  · simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hft.symm,
      Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  · simp [projMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hft.symm,
      Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]

/-- On a single qubit, `reset_at q` followed by `X_at q` maps every density matrix $\rho$ to
$|1\rangle\langle 1|$ (`main.tex:290-291`). -/
theorem pauliXSuperOp_comp_resetSuperOp_singleQubit_eq
    {ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ((pauliXSuperOp (0 : Fin 1)).toSuperOp.comp (resetSuperOp 0)) ρ =
      Cslib.Quantum.pureState (Cslib.Quantum.ket (fun _ : Fin 1 => true)) := by
  rw [SuperOp.comp_apply, resetSuperOp_singleQubit_eq hρ]
  change pauliXSuperOp 0 (Cslib.Quantum.pureState (Cslib.Quantum.ket (fun _ => false))) = _
  rw [pauliXSuperOp, placedGateSuperOp, unitarySuperOp_apply]
  have hx : ∀ x : Fin 1 → Bool,
      x = (fun _ => false) ∨ x = (fun _ => true) := fun x => by
    cases hx0 : x 0
    · left; funext i; fin_cases i; exact hx0
    · right; funext i; fin_cases i; exact hx0
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliXGate_matrix_apply,
    Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
  · rw [Finset.sum_eq_single (fun _ : Fin 1 => false)]
    · have ht : Function.update (fun _ : Fin 1 => false) 0 true = (fun _ : Fin 1 => true) := by
        funext i; fin_cases i; simp
      rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl <;> simp [ht]
    · intro w _ hw; simp [hw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz; simp [hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

end Papers.arxiv_2006_02847
