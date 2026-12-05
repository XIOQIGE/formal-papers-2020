/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiv Akshar Yadavalli, Ravi Kunjwal,
   "Contextuality in entanglement-assisted one-shot classical communication", arXiv:2006.00469
   (v4), https://arxiv.org/abs/2006.00469, DOI: https://doi.org/10.22331/q-2022-10-13-839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_00469.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# General Entanglement-Assisted Protocol, Contextuality, and Nonlocal Games

Formalization of Sections 3–5 and Appendices A–B of Yadavalli–Kunjwal,
*"Contextuality in entanglement-assisted one-shot classical communication"* (`arXiv:2006.00469v4`,
compiled source `ctxvsccarxivv6.tex`):
- Quantum realizations (`QuantumRealization`), effective/post-processed Bob POVMs, reduced states
  (`reducedA`, `reducedB`), steered unnormalized ensembles (`steeredUnnorm`), nonsignalling
  behaviors (`toBipartiteBehavior`), Bob's steered operational model (`toOperationalPM`), and
  one-shot protocol correspondence (`toProtocolData`);
- Classical, preparation noncontextuality, and local causality bounds (`S ≤ S_Cl^max`) and the
  saturation characterization (Section 4);
- Appendix A (`isLocallyCausal_of_isPrepNoncontextual_bob`): preparation noncontextuality on Bob's
  wing of any nonsignalling behavior implies local causality;
- Section 5 & Appendix B: `NonlocalGame`, Proposition 1 (`nonlocalgamexistence_protocol`,
  `nonlocalgamexistence_quantumRealization`), and Theorem 1 (`isomorphism_of_isNoSignalling`,
  `isomorphism_quantumRealization`, `isomorphism_quantumTriplet`).
-/

public section

namespace Papers.arxiv_2006_00469

open Matrix ProbabilityTheory InformationTheory
open scoped Kronecker

section MatrixHelpers

open scoped ComplexOrder

private lemma re_trace_mul_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Complex.re (A * B).trace := by
  classical
  have h := Matrix.PosSemidef.trace_conjTranspose_mul_mul_mul_nonneg hA hB (1 : Matrix n n ℂ)
  simpa using (Complex.le_def.mp h).1

private lemma kronecker_sum_left {l m n p ι : Type*} {s : Finset ι}
    (A : ι → Matrix l m ℂ) (B : Matrix n p ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, r⟩
  rw [kronecker_apply]
  simp only [Matrix.sum_apply, Finset.sum_mul, kronecker_apply]

private lemma kronecker_sum_right {l m n p ι : Type*} {s : Finset ι}
    (A : Matrix l m ℂ) (B : ι → Matrix n p ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  ext ⟨i, k⟩ ⟨j, r⟩
  rw [kronecker_apply]
  simp only [Matrix.sum_apply, Finset.mul_sum, kronecker_apply]

private lemma partialTraceLeft_sum {m n ι : Type*} [Fintype m] {s : Finset ι}
    (Y : ι → Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft (∑ i ∈ s, Y i) = ∑ i ∈ s, partialTraceLeft (Y i) := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private lemma partialTraceLeft_kronecker_one_mul_comm {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y) =
      partialTraceLeft (Y * (A ⊗ₖ (1 : Matrix n n ℂ))) := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma re_trace_mul_kronecker_eq_partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    ((A ⊗ₖ B) * Y).trace = (B * partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y)).trace := by
  classical
  have hmul : A ⊗ₖ B = ((1 : Matrix m m ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix n n ℂ)) := by
    simpa using mul_kronecker_mul (1 : Matrix m m ℂ) A B (1 : Matrix n n ℂ)
  rw [hmul, Matrix.mul_assoc, ← trace_partialTraceLeft, partialTraceLeft_one_kronecker_mul]

private lemma re_trace_kronecker_one_mul_eq_partialTraceRight {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y).trace = (A * partialTraceRight Y).trace := by
  rw [← trace_partialTraceRight, partialTraceRight_kronecker_one_mul]

end MatrixHelpers

section QuantumRealizationSec

open scoped ComplexOrder MatrixOrder

variable {Msg X Y V O H_A H_B : Type*}
  [Fintype Msg] [Fintype X] [Fintype Y] [Fintype V] [Fintype O]
  [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]

namespace QuantumRealization

/-- Bob's effective POVM `\mathbb{M}'_y = ∑_v p(v|y) M_v` before classical post-processing.
Paper correspondence: Section 3.1, `ctxvsccarxivv6.tex:161-164`. -/
@[expose]
noncomputable def effectiveBobPOVM (q : QuantumRealization Msg X Y V O H_A H_B)
    (y : Y) (z : O) : Matrix H_B H_B ℂ :=
  ∑ v : V, q.bobSettingProb y v • q.bobPOVM v z

@[simp]
lemma effectiveBobPOVM_apply (q : QuantumRealization Msg X Y V O H_A H_B) (y : Y) (z : O) :
    q.effectiveBobPOVM y z = ∑ v : V, q.bobSettingProb y v • q.bobPOVM v z := rfl

/-- Bob's effective measurement `{M'_y(z)}_{z ∈ O}` is a POVM for every `y ∈ Y`. -/
theorem effectiveBobPOVM_isPOVM (q : QuantumRealization Msg X Y V O H_A H_B) (y : Y) :
    IsPOVM (q.effectiveBobPOVM y) := by
  rw [isPOVM_iff]
  refine ⟨fun z ↦ posSemidef_sum _ fun v _ ↦
    ((q.bobPOVM_isPOVM v).1 z).smul (q.bobSettingProb_kernel.nonneg y v), ?_⟩
  simp_rw [effectiveBobPOVM_apply]; rw [Finset.sum_comm]
  have hsum : ∑ v : V, ∑ z : O, q.bobSettingProb y v • q.bobPOVM v z =
      ∑ v : V, q.bobSettingProb y v • (1 : Matrix H_B H_B ℂ) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.smul_sum, (q.bobPOVM_isPOVM v).2]
  rw [hsum, ← Finset.sum_smul, q.bobSettingProb_kernel.sum_eq_one y, one_smul]

/-- Bob's post-processed POVM `\mathbb{M}^{(B)}_y` obtained by coarse-graining `z ↦ g(z, y)`.
Paper correspondence: Section 3.1, `ctxvsccarxivv6.tex:161-164`. -/
@[expose]
noncomputable def postProcBobPOVM [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (y : Y) (m' : Msg) : Matrix H_B H_B ℂ :=
  ∑ z : O, if q.decode z y = m' then q.effectiveBobPOVM y z else 0

@[simp]
lemma postProcBobPOVM_apply [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (y : Y) (m' : Msg) :
    q.postProcBobPOVM y m' =
      ∑ z : O, if q.decode z y = m' then q.effectiveBobPOVM y z else 0 := rfl

/-- Bob's post-processed measurement `{E^{(y)}_{m'}}_{m' ∈ Msg}` is a POVM for every `y ∈ Y`. -/
theorem postProcBobPOVM_isPOVM [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (y : Y) :
    IsPOVM (q.postProcBobPOVM y) := by
  rw [isPOVM_iff]
  refine ⟨fun m' ↦ posSemidef_sum _ fun z _ ↦ ?_, ?_⟩
  · split_ifs
    · exact (q.effectiveBobPOVM_isPOVM y).1 z
    · exact PosSemidef.zero
  · simp_rw [postProcBobPOVM_apply]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans (q.effectiveBobPOVM_isPOVM y).2
    rw [Finset.sum_ite_eq Finset.univ (q.decode z y) (fun _ ↦ q.effectiveBobPOVM y z)]
    simp only [Finset.mem_univ, ↓reduceIte]

/-- Alice's reduced density matrix `ρ_A = Tr_B(ρ_AB)`.
Paper correspondence: Section 3.1, `ctxvsccarxivv6.tex:161`. -/
@[expose]
def reducedA (q : QuantumRealization Msg X Y V O H_A H_B) : Matrix H_A H_A ℂ :=
  partialTraceRight q.state

lemma reducedA_def (q : QuantumRealization Msg X Y V O H_A H_B) :
    q.reducedA = partialTraceRight q.state := rfl

/-- `ρ_A = Tr_B(ρ_AB)` is a density matrix. -/
theorem reducedA_isDensityMatrix (q : QuantumRealization Msg X Y V O H_A H_B) :
    q.reducedA.IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨q.state_density.posSemidef.partialTraceRight,
    (trace_partialTraceRight q.state).trans q.state_density.trace⟩

/-- Bob's reduced density matrix `ρ_B = Tr_A(ρ_AB)`.
Paper correspondence: Section 4.2, `ctxvsccarxivv6.tex:209`. -/
@[expose]
def reducedB (q : QuantumRealization Msg X Y V O H_A H_B) : Matrix H_B H_B ℂ :=
  partialTraceLeft q.state

lemma reducedB_def (q : QuantumRealization Msg X Y V O H_A H_B) :
    q.reducedB = partialTraceLeft q.state := rfl

/-- `ρ_B = Tr_A(ρ_AB)` is a density matrix. -/
theorem reducedB_isDensityMatrix (q : QuantumRealization Msg X Y V O H_A H_B) :
    q.reducedB.IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨q.state_density.posSemidef.partialTraceLeft,
    (trace_partialTraceLeft q.state).trans q.state_density.trace⟩

/-- Unnormalized steered state `σ_{x|m} = Tr_A((E^{(m)}_x ⊗ I) ρ_AB)` on Bob's system.
Paper correspondence: Section 4.2 & Appendix A, `ctxvsccarxivv6.tex:209,643-660`. -/
@[expose]
def steeredUnnorm (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (x : X) : Matrix H_B H_B ℂ :=
  partialTraceLeft ((q.alicePOVM m x ⊗ₖ (1 : Matrix H_B H_B ℂ)) * q.state)

@[simp]
lemma steeredUnnorm_apply (q : QuantumRealization Msg X Y V O H_A H_B) (m : Msg) (x : X) :
    q.steeredUnnorm m x =
      partialTraceLeft ((q.alicePOVM m x ⊗ₖ (1 : Matrix H_B H_B ℂ)) * q.state) := rfl

/-- Every unnormalized steered operator `σ_{x|m}` is positive semidefinite. -/
theorem steeredUnnorm_posSemidef (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (x : X) : (q.steeredUnnorm m x).PosSemidef := by
  let S : Matrix H_A H_A ℂ := CFC.sqrt (q.alicePOVM m x)
  have hE : (q.alicePOVM m x).PosSemidef := (q.alicePOVM_isPOVM m).1 x
  have hSS : S * S = q.alicePOVM m x := CFC.sqrt_mul_sqrt_self _ hE.nonneg
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hK : (S ⊗ₖ (1 : Matrix H_B H_B ℂ))ᴴ = S ⊗ₖ (1 : Matrix H_B H_B ℂ) := by
    rw [conjTranspose_kronecker, hS_herm.eq, conjTranspose_one]
  have h1 : (1 : Matrix H_B H_B ℂ) = 1 * 1 := (Matrix.one_mul _).symm
  have hEq : q.steeredUnnorm m x = partialTraceLeft
      ((S ⊗ₖ (1 : Matrix H_B H_B ℂ)) * q.state * (S ⊗ₖ (1 : Matrix H_B H_B ℂ))ᴴ) := by
    rw [hK]
    conv_lhs =>
      rw [steeredUnnorm_apply, ← hSS, h1, mul_kronecker_mul, Matrix.mul_assoc,
        partialTraceLeft_kronecker_one_mul_comm]
  rw [hEq]
  exact (q.state_density.posSemidef.mul_mul_conjTranspose_same _).partialTraceLeft

/-- Operational steering / no-signalling identity on Bob's side: `∑ x, σ_{x|m} = ρ_B` for all `m`.
Paper correspondence: Section 4.2, `ctxvsccarxivv6.tex:209`. -/
theorem sum_steeredUnnorm (q : QuantumRealization Msg X Y V O H_A H_B) (m : Msg) :
    ∑ x : X, q.steeredUnnorm m x = q.reducedB := by
  simp_rw [steeredUnnorm_apply]
  rw [← partialTraceLeft_sum, ← Finset.sum_mul, ← kronecker_sum_left,
    (q.alicePOVM_isPOVM m).2, one_kronecker_one, Matrix.one_mul, reducedB_def]

/-- Alice's outcome distribution `p(x | m) = Tr(E^{(m)}_x ρ_A)`.
Paper correspondence: Section 3.1, `ctxvsccarxivv6.tex:161`. -/
@[expose]
def aliceProb (q : QuantumRealization Msg X Y V O H_A H_B) (m : Msg) (x : X) : ℝ :=
  Complex.re ((q.alicePOVM m x * q.reducedA).trace)

@[simp]
lemma aliceProb_apply (q : QuantumRealization Msg X Y V O H_A H_B) (m : Msg) (x : X) :
    q.aliceProb m x = Complex.re ((q.alicePOVM m x * q.reducedA).trace) := rfl

/-- `p(x | m) = Re Tr((E^{(m)}_x ⊗ I) ρ_AB)`. -/
theorem aliceProb_eq_re_trace_kronecker (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (x : X) : q.aliceProb m x =
      Complex.re (((q.alicePOVM m x ⊗ₖ (1 : Matrix H_B H_B ℂ)) * q.state).trace) := by
  rw [aliceProb_apply, reducedA_def, re_trace_kronecker_one_mul_eq_partialTraceRight]

/-- `p(x | m) = Re Tr(σ_{x|m})`. -/
theorem aliceProb_eq_re_trace_steeredUnnorm (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (x : X) : q.aliceProb m x = Complex.re (q.steeredUnnorm m x).trace := by
  rw [aliceProb_eq_re_trace_kronecker, steeredUnnorm_apply, trace_partialTraceLeft]

/-- Alice's measurement probabilities `p(x | m)` form a discrete Markov kernel. -/
theorem aliceProb_kernel (q : QuantumRealization Msg X Y V O H_A H_B) :
    IsDiscreteMarkovKernel q.aliceProb := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun m x ↦ re_trace_mul_nonneg ((q.alicePOVM_isPOVM m).1 x)
    q.reducedA_isDensityMatrix.posSemidef, fun m ↦ ?_⟩
  simp_rw [aliceProb_apply]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, (q.alicePOVM_isPOVM m).2, Matrix.one_mul,
    q.reducedA_isDensityMatrix.trace, Complex.one_re]

/-- Bipartite joint probability `p(x, m' | m, y) = Tr((E^{(m)}_x ⊗ E^{(y)}_{m'}) ρ_AB)`.
Paper correspondence: Sections 3.1 and 4.3, `ctxvsccarxivv6.tex:161-169,245-247`. -/
@[expose]
noncomputable def jointProb [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (y : Y) (x : X) (m' : Msg) : ℝ :=
  Complex.re (((q.alicePOVM m x ⊗ₖ q.postProcBobPOVM y m') * q.state).trace)

@[simp]
lemma jointProb_apply [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (y : Y) (x : X) (m' : Msg) : q.jointProb m y x m' =
      Complex.re (((q.alicePOVM m x ⊗ₖ q.postProcBobPOVM y m') * q.state).trace) := rfl

/-- `p(x, m' | m, y) = Re Tr(E^{(y)}_{m'} σ_{x|m})`. -/
theorem jointProb_eq_re_trace_steeredUnnorm [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (m : Msg) (y : Y) (x : X) (m' : Msg) :
    q.jointProb m y x m' = Complex.re ((q.postProcBobPOVM y m' * q.steeredUnnorm m x).trace) := by
  rw [jointProb_apply, re_trace_mul_kronecker_eq_partialTraceLeft, steeredUnnorm_apply]

/-- Decomposition of `p(x, m' | m, y)` in terms of `p(v | y)`, `bobPOVM`, and `decode`.
Paper correspondence: Section 3.1, `ctxvsccarxivv6.tex:161-164`. -/
theorem jointProb_eq_sum_bobSettingProb [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (m : Msg) (y : Y) (x : X) (m' : Msg) :
    q.jointProb m y x m' = ∑ v : V, q.bobSettingProb y v * ∑ z : O, if q.decode z y = m'
      then Complex.re ((q.bobPOVM v z * q.steeredUnnorm m x).trace) else 0 := by
  rw [jointProb_eq_re_trace_steeredUnnorm, postProcBobPOVM_apply]
  simp_rw [Finset.sum_mul, trace_sum, Complex.re_sum]
  have h1 : ∀ z : O, Complex.re (((if q.decode z y = m' then q.effectiveBobPOVM y z else 0) *
        q.steeredUnnorm m x).trace) = ∑ v : V, q.bobSettingProb y v *
      if q.decode z y = m' then
        Complex.re ((q.bobPOVM v z * q.steeredUnnorm m x).trace) else 0 := by
    intro z; split_ifs with h
    · rw [effectiveBobPOVM_apply, Finset.sum_mul, trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by simp [trace_smul, Complex.real_smul]
    · simp
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [Finset.mul_sum]

/-- Nonnegativity of `q.jointProb`. -/
theorem jointProb_nonneg [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (y : Y) (x : X) (m' : Msg) : 0 ≤ q.jointProb m y x m' := by
  rw [jointProb_apply]
  exact re_trace_mul_nonneg
    (((q.alicePOVM_isPOVM m).1 x).kronecker ((q.postProcBobPOVM_isPOVM y).1 m'))
    q.state_density.posSemidef

/-- Marginalization over Bob's guess `m'` recovers `p(x | m)` independently of `y`. -/
theorem sum_jointProb_msg [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (y : Y) (x : X) : ∑ m' : Msg, q.jointProb m y x m' = q.aliceProb m x := by
  simp_rw [jointProb_apply]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← kronecker_sum_right,
    (q.postProcBobPOVM_isPOVM y).2, aliceProb_eq_re_trace_kronecker]

/-- Marginalization over Alice's outcome `x` gives `Re Tr(E^{(y)}_{m'} ρ_B)`, free of `m`. -/
theorem sum_jointProb_input [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (y : Y) (m' : Msg) :
    ∑ x : X, q.jointProb m y x m' = Complex.re ((q.postProcBobPOVM y m' * q.reducedB).trace) := by
  simp_rw [jointProb_eq_re_trace_steeredUnnorm]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, q.sum_steeredUnnorm m]

/-- Joint normalization `∑_{(x, m')} p(x, m' | m, y) = 1`. -/
theorem sum_jointProb_eq_one [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (y : Y) : ∑ p : X × Msg, q.jointProb m y p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [q.sum_jointProb_msg m y, q.aliceProb_kernel.sum_eq_one m]

/-- Counterfactual Bell bipartite behavior induced by a `QuantumRealization`. -/
noncomputable def toBipartiteBehavior [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) : BipartiteBehavior Msg Y X Msg where
  prob := q.jointProb
  prob_dist m y := isProbDist_iff.mpr
    ⟨fun p ↦ q.jointProb_nonneg m y p.1 p.2, q.sum_jointProb_eq_one m y⟩

@[simp]
lemma toBipartiteBehavior_prob [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (y : Y) (x : X) (m' : Msg) :
    q.toBipartiteBehavior.prob m y x m' = q.jointProb m y x m' := by rfl

/-- The counterfactual behavior of any quantum realization satisfies no-signalling. -/
theorem isNoSignalling_toBipartiteBehavior [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) : IsNoSignalling q.toBipartiteBehavior := by
  refine ⟨fun m y y' x ↦ ?_, fun m m' y b ↦ ?_⟩ <;>
    simp only [toBipartiteBehavior_prob, q.sum_jointProb_msg, q.sum_jointProb_input]

/-- Operational prepare-and-measure model on Bob's system induced by Alice's steered ensembles.
Paper correspondence: Section 4.2, `ctxvsccarxivv6.tex:209`. -/
noncomputable def toOperationalPM [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) : OperationalPM Msg X Y Msg where
  joint y m m' x := q.jointProb m y x m'
  sourceProb := q.aliceProb
  sourceProb_dist m := q.aliceProb_kernel m
  joint_nonneg y m m' x := q.jointProb_nonneg m y x m'
  sum_joint_left y m x := q.sum_jointProb_msg m y x

@[simp]
lemma toOperationalPM_joint [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (y : Y) (m : Msg) (m' : Msg) (x : X) :
    q.toOperationalPM.joint y m m' x = q.jointProb m y x m' := by rfl

@[simp]
lemma toOperationalPM_sourceProb [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (m : Msg) (x : X) : q.toOperationalPM.sourceProb m x = q.aliceProb m x := by rfl

/-- Operational preparation equivalence `m₁ ≃ m₂` holds for all messages `m₁, m₂ ∈ Msg` on Bob's
steered ensembles. Paper correspondence: Section 4.2, `ctxvsccarxivv6.tex:209`. -/
theorem sourceEquiv_toOperationalPM [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (m₁ m₂ : Msg) :
    SourceEquiv q.toOperationalPM m₁ m₂ := fun y m' ↦ by
  simp only [toOperationalPM_joint, q.sum_jointProb_input]

/-- Conditional guess distribution `p(m' | y, m, x)` induced by a quantum realization. -/
@[expose]
noncomputable def bobGuessProb [DecidableEq Msg] [Nonempty Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B)
    (y : Y) (m : Msg) (x : X) (m' : Msg) : ℝ :=
  if q.aliceProb m x = 0 then (if m' = Classical.arbitrary Msg then 1 else 0)
  else q.jointProb m y x m' / q.aliceProb m x

@[simp]
lemma bobGuessProb_apply [DecidableEq Msg] [Nonempty Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (y : Y) (m : Msg) (x : X) (m' : Msg) :
    q.bobGuessProb y m x m' =
      if q.aliceProb m x = 0 then (if m' = Classical.arbitrary Msg then 1 else 0)
      else q.jointProb m y x m' / q.aliceProb m x := rfl

theorem bobGuessProb_kernel [DecidableEq Msg] [Nonempty Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) :
    IsDiscreteMarkovKernel (fun ymx : Y × Msg × X ↦ q.bobGuessProb ymx.1 ymx.2.1 ymx.2.2) := by
  intro ⟨y, m, x⟩; dsimp only
  by_cases h0 : q.aliceProb m x = 0
  · have hf : q.bobGuessProb y m x = fun m' ↦ if m' = Classical.arbitrary Msg then 1 else 0 :=
      funext fun m' ↦ by simp only [bobGuessProb_apply, h0, ↓reduceIte]
    rw [hf]; exact isProbDist_ite_eq (Classical.arbitrary Msg)
  · rw [isProbDist_iff]
    refine ⟨fun m' ↦ ?_, ?_⟩
    · simp only [bobGuessProb_apply, h0, ↓reduceIte]
      exact div_nonneg (q.jointProb_nonneg m y x m') (q.aliceProb_kernel.nonneg m x)
    · simp only [bobGuessProb_apply, h0, ↓reduceIte]
      rw [← Finset.sum_div, q.sum_jointProb_msg, div_self h0]

theorem aliceProb_mul_bobGuessProb [DecidableEq Msg] [Nonempty Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (m : Msg) (y : Y) (x : X) (m' : Msg) :
    q.aliceProb m x * q.bobGuessProb y m x m' = q.jointProb m y x m' := by
  rw [bobGuessProb_apply]
  by_cases h0 : q.aliceProb m x = 0
  · have hsum : ∑ k : Msg, q.jointProb m y x k = 0 := by rw [q.sum_jointProb_msg, h0]
    have hj0 : q.jointProb m y x m' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ q.jointProb_nonneg m y x k).mp hsum m'
        (Finset.mem_univ m')
    simp only [h0, ↓reduceIte, zero_mul, hj0]
  · simp only [h0, ↓reduceIte, mul_div_cancel₀ _ h0]

/-- `ProtocolData` realized by a `QuantumRealization`, prior `msgPrior`, and channel `channel`.
Paper correspondence: Section 3.1, `ctxvsccarxivv6.tex:161-169`. -/
noncomputable def toProtocolData [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) : ProtocolData Msg X Y :=
  let _ : Nonempty Msg := hPrior.nonempty
  { msgPrior := msgPrior, msgPrior_dist := hPrior, channel := channel, channel_kernel := hChannel
    aliceProb := q.aliceProb, aliceProb_kernel := q.aliceProb_kernel
    bobGuessProb := q.bobGuessProb, bobGuessProb_kernel := q.bobGuessProb_kernel }

@[simp]
lemma toProtocolData_msgPrior [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) :
    (q.toProtocolData msgPrior hPrior channel hChannel).msgPrior = msgPrior := by rfl

@[simp]
lemma toProtocolData_channel [DecidableEq Msg] (q : QuantumRealization Msg X Y V O H_A H_B)
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) :
    (q.toProtocolData msgPrior hPrior channel hChannel).channel = channel := by rfl

@[simp]
lemma toProtocolData_jointBehavior [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel)
    (m : Msg) (y : Y) (x : X) (m' : Msg) :
    (q.toProtocolData msgPrior hPrior channel hChannel).jointBehavior m y x m' =
      q.jointProb m y x m' := by
  have _ : Nonempty Msg := hPrior.nonempty; exact q.aliceProb_mul_bobGuessProb m y x m'

/-- Eq. (6) for a `QuantumRealization`: `oneShotSuccess` expressed via `q.jointProb`. -/
theorem oneShotSuccess_toProtocolData [DecidableEq Msg]
    (q : QuantumRealization Msg X Y V O H_A H_B) (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) :
    oneShotSuccess (q.toProtocolData msgPrior hPrior channel hChannel) =
      ∑ m : Msg, msgPrior m * ∑ x : X, ∑ y : Y, channel x y *
        ∑ m' : Msg, q.jointProb m y x m' * (if m = m' then 1 else 0) := by
  have _ : Nonempty Msg := hPrior.nonempty
  rw [oneShotSuccess_def]; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  dsimp only [toProtocolData]
  rw [← q.aliceProb_mul_bobGuessProb m y x m']
  ring

/-- Construction of a `QuantumRealization` from a triplet `(ρ_AB, M_A, M_B)` without auxiliary
measurement mixing or post-processing (Theorem 1 setting). -/
noncomputable def ofTriplet
    (state : Matrix (H_A × H_B) (H_A × H_B) ℂ) (hState : state.IsDensityMatrix)
    (alicePOVM : Msg → X → Matrix H_A H_A ℂ) (hAlice : ∀ m, IsPOVM (alicePOVM m))
    (bobPOVM : Y → Msg → Matrix H_B H_B ℂ) (hBob : ∀ y, IsPOVM (bobPOVM y)) :
    QuantumRealization Msg X Y Y Msg H_A H_B where
  state := state
  state_density := hState
  alicePOVM := alicePOVM
  alicePOVM_isPOVM := hAlice
  bobSettingProb := by classical exact fun y v ↦ if v = y then 1 else 0
  bobSettingProb_kernel := by classical intro y; exact isProbDist_ite_eq y
  bobPOVM := bobPOVM
  bobPOVM_isPOVM := hBob
  decode m' _ := m'

lemma ofTriplet_postProcBobPOVM [DecidableEq Msg]
    (state : Matrix (H_A × H_B) (H_A × H_B) ℂ) (hState : state.IsDensityMatrix)
    (alicePOVM : Msg → X → Matrix H_A H_A ℂ) (hAlice : ∀ m, IsPOVM (alicePOVM m))
    (bobPOVM : Y → Msg → Matrix H_B H_B ℂ) (hBob : ∀ y, IsPOVM (bobPOVM y))
    (y : Y) (m' : Msg) :
    (ofTriplet state hState alicePOVM hAlice bobPOVM hBob).postProcBobPOVM y m' = bobPOVM y m' := by
  classical
  simp [postProcBobPOVM_apply, effectiveBobPOVM_apply, ofTriplet]

lemma ofTriplet_jointProb [DecidableEq Msg]
    (state : Matrix (H_A × H_B) (H_A × H_B) ℂ) (hState : state.IsDensityMatrix)
    (alicePOVM : Msg → X → Matrix H_A H_A ℂ) (hAlice : ∀ m, IsPOVM (alicePOVM m))
    (bobPOVM : Y → Msg → Matrix H_B H_B ℂ) (hBob : ∀ y, IsPOVM (bobPOVM y))
    (m : Msg) (y : Y) (x : X) (m' : Msg) :
    (ofTriplet state hState alicePOVM hAlice bobPOVM hBob).jointProb m y x m' =
      Complex.re (((alicePOVM m x ⊗ₖ bobPOVM y m') * state).trace) := by
  rw [jointProb_apply, ofTriplet_postProcBobPOVM]; rfl

end QuantumRealization

end QuantumRealizationSec

section ClassicalAndPNCBounds

section BehaviorAndDet

variable {Msg X Y : Type*} [Fintype Msg] [Fintype Y]

/-- Counterfactual bipartite behavior induced by a `ProtocolData`. -/
def ProtocolData.toBipartiteBehavior [Fintype X] (P : ProtocolData Msg X Y) :
    BipartiteBehavior Msg Y X Msg where
  prob := P.jointBehavior
  prob_dist m y := by
    rw [isProbDist_iff]
    refine ⟨fun ⟨x, m'⟩ ↦ ?_, ?_⟩
    · rw [P.jointBehavior_eq]
      exact mul_nonneg (P.aliceProb_kernel.nonneg m x) (P.bobGuessProb_kernel.nonneg (y, m, x) m')
    · rw [Fintype.sum_prod_type]
      have hb : ∀ x : X, ∑ m' : Msg, P.bobGuessProb y m x m' = 1 :=
        fun x ↦ P.bobGuessProb_kernel.sum_eq_one (y, m, x)
      simp_rw [P.jointBehavior_eq, ← Finset.mul_sum, hb, mul_one, P.aliceProb_kernel.sum_eq_one m]

@[simp]
lemma ProtocolData.toBipartiteBehavior_prob [Fintype X]
    (P : ProtocolData Msg X Y) (m : Msg) (y : Y) (x : X) (m' : Msg) :
    P.toBipartiteBehavior.prob m y x m' = P.jointBehavior m y x m' := by rfl

lemma QuantumRealization.toProtocolData_toBipartiteBehavior [Fintype X] [DecidableEq Msg]
    {V O H_A H_B : Type*} [Fintype V] [Fintype O] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_B] [DecidableEq H_B] (q : QuantumRealization Msg X Y V O H_A H_B)
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) :
    (q.toProtocolData msgPrior hPrior channel hChannel).toBipartiteBehavior =
      q.toBipartiteBehavior := by
  have _ : Nonempty Msg := hPrior.nonempty
  dsimp only [ProtocolData.toBipartiteBehavior, QuantumRealization.toBipartiteBehavior]
  congr 1; funext m y x m'
  exact q.aliceProb_mul_bobGuessProb m y x m'

/-- Operational prepare-and-measure model on Bob's system induced by a `ProtocolData`. -/
def ProtocolData.toOperationalPM [Fintype X] (P : ProtocolData Msg X Y) :
    OperationalPM Msg X Y Msg where
  joint y m m' x := P.jointBehavior m y x m'
  sourceProb := P.aliceProb
  sourceProb_dist := P.aliceProb_kernel
  joint_nonneg y m m' x := by
    rw [P.jointBehavior_eq]
    exact mul_nonneg (P.aliceProb_kernel.nonneg m x) (P.bobGuessProb_kernel.nonneg (y, m, x) m')
  sum_joint_left y m x := by
    have hb : ∑ m' : Msg, P.bobGuessProb y m x m' = 1 :=
      P.bobGuessProb_kernel.sum_eq_one (y, m, x)
    simp_rw [P.jointBehavior_eq, ← Finset.mul_sum, hb, mul_one]

@[simp]
lemma ProtocolData.toOperationalPM_joint [Fintype X] (P : ProtocolData Msg X Y)
    (y : Y) (m m' : Msg) (x : X) :
    P.toOperationalPM.joint y m m' x = P.jointBehavior m y x m' := by rfl

@[simp]
lemma ProtocolData.toOperationalPM_sourceProb [Fintype X] (P : ProtocolData Msg X Y)
    (m : Msg) (x : X) : P.toOperationalPM.sourceProb m x = P.aliceProb m x := by rfl

lemma QuantumRealization.sourceEquiv_toProtocolData_toOperationalPM [Fintype X] [DecidableEq Msg]
    {V O H_A H_B : Type*} [Fintype V] [Fintype O] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_B] [DecidableEq H_B] (q : QuantumRealization Msg X Y V O H_A H_B)
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) (m₁ m₂ : Msg) :
    SourceEquiv (q.toProtocolData msgPrior hPrior channel hChannel).toOperationalPM m₁ m₂ := by
  have _ : Nonempty Msg := hPrior.nonempty
  intro y m'
  simp only [ProtocolData.toOperationalPM_joint, toProtocolData_jointBehavior,
    q.sum_jointProb_input]

/-- One-shot success probability of a general bipartite behavior `beh` with prior `msgPrior`
and channel `N`. -/
@[expose]
def behaviorOneShotSuccess [Fintype X] [DecidableEq Msg] (msgPrior : Msg → ℝ) (N : X → Y → ℝ)
    (beh : BipartiteBehavior Msg Y X Msg) : ℝ :=
  ∑ m : Msg, msgPrior m * ∑ x : X, ∑ y : Y, N x y *
    ∑ m' : Msg, beh.prob m y x m' * (if m = m' then 1 else 0)

lemma behaviorOneShotSuccess_def [Fintype X] [DecidableEq Msg] (msgPrior : Msg → ℝ) (N : X → Y → ℝ)
    (beh : BipartiteBehavior Msg Y X Msg) : behaviorOneShotSuccess msgPrior N beh =
      ∑ m : Msg, msgPrior m * ∑ x : X, ∑ y : Y, N x y *
        ∑ m' : Msg, beh.prob m y x m' * (if m = m' then 1 else 0) := rfl

/-- One-shot success probability of `beh` under the uniform message prior (Section 5, Eq. (16),
`ctxvsccarxivv6.tex:283-285`). -/
@[expose]
noncomputable def behOneShotSuccess [Fintype X] [DecidableEq Msg] (N : X → Y → ℝ)
    (beh : BipartiteBehavior Msg Y X Msg) : ℝ :=
  behaviorOneShotSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N beh

lemma behOneShotSuccess_def [Fintype X] [DecidableEq Msg] (N : X → Y → ℝ)
    (beh : BipartiteBehavior Msg Y X Msg) : behOneShotSuccess N beh =
      behaviorOneShotSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N beh := rfl

lemma behaviorOneShotSuccess_toBipartiteBehavior [Fintype X] [DecidableEq Msg]
    (P : ProtocolData Msg X Y) :
    behaviorOneShotSuccess P.msgPrior P.channel P.toBipartiteBehavior = oneShotSuccess P := by
  simp_rw [behaviorOneShotSuccess_def, oneShotSuccess_def, ProtocolData.toBipartiteBehavior_prob,
    P.jointBehavior_eq, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun m' _ ↦ by ring

lemma classicalDetSuccess_le_classicalMaxSuccess [Finite X] [DecidableEq Msg]
    (msgPrior : Msg → ℝ) (channel : X → Y → ℝ) (fA : Msg → X) (fB : Y → Msg) :
    classicalDetSuccess msgPrior channel fA fB ≤ classicalMaxSuccess msgPrior channel := by
  rw [classicalMaxSuccess_def]
  exact le_ciSup (Finite.bddAbove_range fun c : (Msg → X) × (Y → Msg) ↦
    classicalDetSuccess msgPrior channel c.1 c.2) (fA, fB)

/-- Existence of an optimal deterministic classical strategy `(fA, fB)` attaining `S_Cl^max`. -/
theorem exists_optimal_classicalDetStrategy [Finite X] [DecidableEq Msg] [Nonempty Msg]
    [Nonempty X] (msgPrior : Msg → ℝ) (channel : X → Y → ℝ) :
    ∃ (fA : Msg → X) (fB : Y → Msg),
      classicalDetSuccess msgPrior channel fA fB = classicalMaxSuccess msgPrior channel := by
  obtain ⟨⟨fA, fB⟩, hmax⟩ := Finite.exists_max
    (fun c : (Msg → X) × (Y → Msg) ↦ classicalDetSuccess msgPrior channel c.1 c.2)
  exact ⟨fA, fB, le_antisymm (classicalDetSuccess_le_classicalMaxSuccess _ _ _ _)
    (by rw [classicalMaxSuccess_def]; exact ciSup_le hmax)⟩

end BehaviorAndDet

variable {Msg X Y Λ : Type*} [Fintype Msg] [Fintype X] [Fintype Y]

private lemma sum_kernel_le_max {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {p : ι → α → ℝ} (hp : IsDiscreteMarkovKernel p) (w : ι → α → ℝ) :
    ∃ f : ι → α, ∑ i : ι, ∑ a : α, p i a * w i a ≤ ∑ i : ι, w i (f i) := by
  choose f hf using fun i : ι ↦
    Finset.exists_max_image (Finset.univ : Finset α) (w i) Finset.univ_nonempty
  refine ⟨f, Finset.sum_le_sum fun i _ ↦ ?_⟩
  calc ∑ a : α, p i a * w i a
      ≤ ∑ a : α, p i a * w i (f i) := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left ((hf i).2 a (Finset.mem_univ a)) (hp.nonneg i a)
    _ = w i (f i) := by rw [← Finset.sum_mul, hp.sum_eq_one i, one_mul]

/-- Every Markov classical strategy satisfies `S_Cl ≤ S_Cl^max`
(Section 4.1, Eqs. (8)–(10), `ctxvsccarxivv6.tex:191-205`). -/
theorem classicalStrategySuccess_le_classicalMaxSuccess [DecidableEq Msg]
    {msgPrior : Msg → ℝ} (hPrior : IsProbDist msgPrior)
    {channel : X → Y → ℝ} (_hChannel : IsDiscreteMarkovKernel channel)
    {aliceStrat : Msg → X → ℝ} (hA : IsDiscreteMarkovKernel aliceStrat)
    {bobStrat : Y → Msg → ℝ} (hB : IsDiscreteMarkovKernel bobStrat) :
    classicalStrategySuccess msgPrior channel aliceStrat bobStrat ≤
      classicalMaxSuccess msgPrior channel := by
  have _ : Nonempty Msg := hPrior.nonempty
  have _ : Nonempty X := (hA (Classical.arbitrary Msg)).nonempty
  let wY (y : Y) (m' : Msg) : ℝ :=
    ∑ m : Msg, msgPrior m * (∑ x : X, aliceStrat m x * channel x y) * (if m = m' then 1 else 0)
  obtain ⟨fB, hfB⟩ := sum_kernel_le_max hB wY
  let wX (m : Msg) (x : X) : ℝ := msgPrior m * ∑ y : Y, channel x y * (if m = fB y then 1 else 0)
  obtain ⟨fA, hfA⟩ := sum_kernel_le_max hA wX
  have h1 : classicalStrategySuccess msgPrior channel aliceStrat bobStrat =
      ∑ y : Y, ∑ m' : Msg, bobStrat y m' * wY y m' := by
    rw [classicalStrategySuccess_def]; dsimp only [wY]; simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => enter [2, m]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, y, 2, m]; rw [Finset.sum_comm]
    conv_lhs => enter [2, y]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun m' _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ y : Y, wY y (fB y) = ∑ m : Msg, ∑ x : X, aliceStrat m x * wX m x := by
    dsimp only [wY, wX]; simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have h3 : ∑ m : Msg, wX m (fA m) = classicalDetSuccess msgPrior channel fA fB := rfl
  linarith [h1, hfB, h2, hfA, h3, classicalDetSuccess_le_classicalMaxSuccess msgPrior channel fA fB]

private lemma ont_pnc_decompose {Src SOut Meas MOut Λ : Type*}
    [Fintype SOut] [Fintype MOut] [Fintype Λ]
    {op : OperationalPM Src SOut Meas MOut} (ont : OntologicalModel op Λ)
    (hPNC : IsPrepNoncontextual ont) (hEq : ∀ s₁ s₂ : Src, SourceEquiv op s₁ s₂) (s₀ : Src) :
    IsProbDist (fun lam ↦ ∑ s : SOut, ont.muJoint s₀ lam s) ∧
    (∀ s₁ : Src, ∀ lam : Λ, ∑ s : SOut, ont.muJoint s₁ lam s =
      ∑ s : SOut, ont.muJoint s₀ lam s) ∧
    ∃ pSrc : Λ → Src → SOut → ℝ, (∀ lam : Λ, IsDiscreteMarkovKernel (pSrc lam)) ∧
      (∀ lam : Λ, ∀ s₁ : Src, ∀ s : SOut,
        (∑ s' : SOut, ont.muJoint s₀ lam s') * pSrc lam s₁ s = ont.muJoint s₁ lam s) := by
  classical
  have _ : Nonempty SOut := (op.sourceProb_dist s₀).nonempty
  let sOut₀ : SOut := Classical.arbitrary SOut
  let pLam : Λ → ℝ := fun lam ↦ ∑ s : SOut, ont.muJoint s₀ lam s
  have hpLam_eq : ∀ s₁ : Src, ∀ lam : Λ, ∑ s : SOut, ont.muJoint s₁ lam s = pLam lam :=
    fun s₁ lam ↦ hPNC s₁ s₀ (hEq s₁ s₀) lam
  have hpLam_dist : IsProbDist pLam := by
    rw [isProbDist_iff]
    refine ⟨fun lam ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg
      (ont.muCond_kernel.nonneg (s₀, s) lam) ((op.sourceProb_dist s₀).nonneg s), ?_⟩
    simp_rw [pLam, OntologicalModel.muJoint_def]; rw [Finset.sum_comm]
    calc ∑ s : SOut, ∑ lam : Λ, ont.muCond s₀ s lam * op.sourceProb s₀ s
        = ∑ s : SOut, op.sourceProb s₀ s * ∑ lam : Λ, ont.muCond s₀ s lam :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = 1 := by simp [ont.muCond_kernel.sum_eq_one (s₀, _), (op.sourceProb_dist s₀).sum_eq_one]
  let pSrc : Λ → Src → SOut → ℝ := fun lam s₁ s ↦
    if pLam lam = 0 then (if s = sOut₀ then 1 else 0) else ont.muJoint s₁ lam s / pLam lam
  refine ⟨hpLam_dist, hpLam_eq, pSrc, fun lam s₁ ↦ ?_, fun lam s₁ s ↦ ?_⟩
  · by_cases h0 : pLam lam = 0
    · simp only [pSrc, h0, ↓reduceIte]; exact isProbDist_ite_eq sOut₀
    · simp only [pSrc, h0, ↓reduceIte]; rw [isProbDist_iff]
      refine ⟨fun s ↦ div_nonneg (mul_nonneg (ont.muCond_kernel.nonneg (s₁, s) lam)
        ((op.sourceProb_dist s₁).nonneg s)) (hpLam_dist.nonneg lam), ?_⟩
      rw [← Finset.sum_div, hpLam_eq s₁ lam, div_self h0]
  · change pLam lam * pSrc lam s₁ s = ont.muJoint s₁ lam s
    dsimp only [pSrc]
    by_cases h0 : pLam lam = 0
    · simp only [h0, ↓reduceIte]
      have hsum : ∑ s' : SOut, ont.muJoint s₁ lam s' = 0 := by rw [hpLam_eq s₁ lam, h0]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ mul_nonneg
        (ont.muCond_kernel.nonneg (s₁, s') lam) ((op.sourceProb_dist s₁).nonneg s')).mp
        hsum s (Finset.mem_univ s)
      dsimp only at hz; rw [← OntologicalModel.muJoint_def] at hz
      rw [zero_mul, hz]
    · simp only [h0, ↓reduceIte]
      exact mul_div_cancel₀ (ont.muJoint s₁ lam s) h0

private lemma ont_oneShotSuccess_eq_sum [DecidableEq Msg] [Fintype Λ]
    (P : ProtocolData Msg X Y) (ont : OntologicalModel P.toOperationalPM Λ)
    {pLam : Λ → ℝ} {pAlice : Λ → Msg → X → ℝ}
    (hmul : ∀ lam : Λ, ∀ m : Msg, ∀ x : X, pLam lam * pAlice lam m x = ont.muJoint m lam x) :
    oneShotSuccess P = ∑ lam : Λ, pLam lam *
      classicalStrategySuccess P.msgPrior P.channel (pAlice lam) (fun y m' ↦ ont.xi y lam m') := by
  rw [oneShotSuccess_def]; simp_rw [classicalStrategySuccess_def, Finset.mul_sum]
  have hrep : ∀ m x y m', P.msgPrior m * (P.aliceProb m x * (P.channel x y *
        (P.bobGuessProb y m x m' * (if m = m' then 1 else 0)))) =
      ∑ lam : Λ, pLam lam * (P.msgPrior m * (pAlice lam m x * (P.channel x y *
        (ont.xi y lam m' * (if m = m' then 1 else 0))))) := by
    intro m x y m'
    have ho := ont.reproduces y m m' x
    simp only [ProtocolData.toOperationalPM_joint, P.jointBehavior_eq,
      ProtocolData.toOperationalPM_sourceProb] at ho
    calc P.msgPrior m * (P.aliceProb m x * (P.channel x y *
          (P.bobGuessProb y m x m' * (if m = m' then 1 else 0))))
        = P.msgPrior m * (P.channel x y * ((P.aliceProb m x * P.bobGuessProb y m x m') *
            (if m = m' then 1 else 0))) := by ring
      _ = P.msgPrior m * (P.channel x y * ((∑ lam : Λ, ont.xi y lam m' *
            (ont.muCond m x lam * P.aliceProb m x)) * (if m = m' then 1 else 0))) := by rw [ho]
      _ = ∑ lam : Λ, pLam lam * (P.msgPrior m * (pAlice lam m x * (P.channel x y *
            (ont.xi y lam m' * (if m = m' then 1 else 0))))) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          have hmj : ont.muCond m x lam * P.aliceProb m x = pLam lam * pAlice lam m x :=
            (hmul lam m x).symm
          rw [hmj]; ring
  simp_rw [hrep]
  conv_lhs => enter [2, m, 2, x, 2, y]; rw [Finset.sum_comm]
  conv_lhs => enter [2, m, 2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, m]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Under preparation noncontextuality on Bob's steered ensembles (`SourceEquiv` across messages),
any `ProtocolData` one-shot success probability decomposes as a convex mixture of classical
strategies over the ontic states `λ ∈ Λ` (Section 4.2, Eq. (11)). -/
theorem pnc_oneShotSuccess_eq [DecidableEq Msg] [Fintype Λ]
    (P : ProtocolData Msg X Y) (ont : OntologicalModel P.toOperationalPM Λ)
    (hPNC : IsPrepNoncontextual ont) (hEq : ∀ m₁ m₂ : Msg, SourceEquiv P.toOperationalPM m₁ m₂) :
    ∃ (pLam : Λ → ℝ) (pAlice : Λ → Msg → X → ℝ), IsProbDist pLam ∧
      (∀ lam : Λ, IsDiscreteMarkovKernel (pAlice lam)) ∧
      (∀ m : Msg, ∀ lam : Λ, ∑ x : X, ont.muJoint m lam x = pLam lam) ∧
      (∀ lam : Λ, ∀ m : Msg, ∀ x : X, pLam lam * pAlice lam m x = ont.muJoint m lam x) ∧
      oneShotSuccess P = ∑ lam : Λ, pLam lam *
        classicalStrategySuccess P.msgPrior P.channel
          (pAlice lam) (fun y m' ↦ ont.xi y lam m') := by
  have _ : Nonempty Msg := P.msgPrior_dist.nonempty
  obtain ⟨hpLam_dist, hpLam_eq, pAlice, hpAlice_kernel, hpAlice_mul⟩ :=
    ont_pnc_decompose ont hPNC hEq (Classical.arbitrary Msg)
  exact ⟨_, pAlice, hpLam_dist, hpAlice_kernel, hpLam_eq, hpAlice_mul,
    ont_oneShotSuccess_eq_sum P ont hpAlice_mul⟩

/-- Preparation noncontextuality upper bound `S ≤ S_Cl^max` (Section 4.2). -/
theorem pnc_oneShotSuccess_le_classicalMaxSuccess [DecidableEq Msg] [Fintype Λ]
    (P : ProtocolData Msg X Y) (ont : OntologicalModel P.toOperationalPM Λ)
    (hPNC : IsPrepNoncontextual ont) (hEq : ∀ m₁ m₂ : Msg, SourceEquiv P.toOperationalPM m₁ m₂) :
    oneShotSuccess P ≤ classicalMaxSuccess P.msgPrior P.channel := by
  obtain ⟨pLam, pAlice, hpLam, hpAlice, _, _, hEqSum⟩ := pnc_oneShotSuccess_eq P ont hPNC hEq
  rw [hEqSum]
  calc ∑ lam : Λ, pLam lam *
        classicalStrategySuccess P.msgPrior P.channel (pAlice lam) (fun y m' ↦ ont.xi y lam m')
      ≤ ∑ lam : Λ, pLam lam * classicalMaxSuccess P.msgPrior P.channel :=
        Finset.sum_le_sum fun lam _ ↦ mul_le_mul_of_nonneg_left
          (classicalStrategySuccess_le_classicalMaxSuccess P.msgPrior_dist P.channel_kernel
            (hpAlice lam) (fun y ↦ ont.xi_kernel (y, lam))) (hpLam.nonneg lam)
    _ = classicalMaxSuccess P.msgPrior P.channel := by
        rw [← Finset.sum_mul, hpLam.sum_eq_one, one_mul]

/-- Necessary and sufficient support characterization for saturating `S_PNC = S_Cl^max`
(Section 4.2, Eq. (12), `ctxvsccarxivv6.tex:233-239`). -/
theorem pnc_saturation_iff [DecidableEq Msg] [Fintype Λ]
    (P : ProtocolData Msg X Y) (ont : OntologicalModel P.toOperationalPM Λ)
    {pLam : Λ → ℝ} (hpLam : IsProbDist pLam)
    {pAlice : Λ → Msg → X → ℝ} (hpAlice : ∀ lam, IsDiscreteMarkovKernel (pAlice lam))
    (hEqSum : oneShotSuccess P = ∑ lam : Λ, pLam lam *
      classicalStrategySuccess P.msgPrior P.channel (pAlice lam) (fun y m' ↦ ont.xi y lam m')) :
    oneShotSuccess P = classicalMaxSuccess P.msgPrior P.channel ↔ ∀ lam : Λ, 0 < pLam lam →
      classicalStrategySuccess P.msgPrior P.channel (pAlice lam) (fun y m' ↦ ont.xi y lam m') =
        classicalMaxSuccess P.msgPrior P.channel := by
  let val (lam : Λ) : ℝ :=
    classicalStrategySuccess P.msgPrior P.channel (pAlice lam) (fun y m' ↦ ont.xi y lam m')
  have hle : ∀ lam : Λ, val lam ≤ classicalMaxSuccess P.msgPrior P.channel := fun lam ↦
    classicalStrategySuccess_le_classicalMaxSuccess P.msgPrior_dist P.channel_kernel
      (hpAlice lam) (fun y ↦ ont.xi_kernel (y, lam))
  have hdiff : classicalMaxSuccess P.msgPrior P.channel - oneShotSuccess P =
      ∑ lam : Λ, pLam lam * (classicalMaxSuccess P.msgPrior P.channel - val lam) := by
    rw [hEqSum, Finset.sum_congr rfl fun lam _ ↦ mul_sub (pLam lam) _ _, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hpLam.sum_eq_one, one_mul]
  constructor
  · intro hsat lam hpos
    have hz : ∑ lam' : Λ, pLam lam' * (classicalMaxSuccess P.msgPrior P.channel - val lam') = 0 :=
      by linarith [hdiff, hsat]
    have ht := (Finset.sum_eq_zero_iff_of_nonneg fun lam' _ ↦
      mul_nonneg (hpLam.nonneg lam') (sub_nonneg.mpr (hle lam'))).mp hz lam (Finset.mem_univ lam)
    rcases mul_eq_zero.mp ht with h0 | _
    · exact absurd h0 hpos.ne'
    · linarith
  · intro hopt
    have hz : ∑ lam : Λ, pLam lam * (classicalMaxSuccess P.msgPrior P.channel - val lam) = 0 :=
      Finset.sum_eq_zero fun lam _ ↦ by
        rcases eq_or_lt_of_le (hpLam.nonneg lam) with h0 | hpos
        · rw [← h0, zero_mul]
        · dsimp only [val]; rw [hopt lam hpos, sub_self, mul_zero]
    linarith [hdiff, hz]

/-- If a unique ontic state `λ_max` attains `S_Cl^max`, then any saturating preparation
noncontextual ontological model deterministically samples `λ_max` (`μ(λ | m) = δ_{λ, λ_max}` and
on positive-probability outcomes `0 < P.aliceProb m x`, `p(λ | m, x) = δ_{λ, λ_max}` and
`P.bobGuessProb y m x m' = ξ(m' | y, λ_max)`)
(Section 4.2, Eq. (12), `ctxvsccarxivv6.tex:233-239`; positivity guard repairs `L238`). -/
theorem pnc_saturation_unique [DecidableEq Msg] [Fintype Λ] [DecidableEq Λ]
    (P : ProtocolData Msg X Y) (ont : OntologicalModel P.toOperationalPM Λ)
    (hPNC : IsPrepNoncontextual ont) (hEq : ∀ m₁ m₂ : Msg, SourceEquiv P.toOperationalPM m₁ m₂)
    (hsat : oneShotSuccess P = classicalMaxSuccess P.msgPrior P.channel)
    (m₀ : Msg) {pAlice : Λ → Msg → X → ℝ} (hpAlice : ∀ lam, IsDiscreteMarkovKernel (pAlice lam))
    (hmul : ∀ lam m x, (∑ x' : X, ont.muJoint m₀ lam x') * pAlice lam m x = ont.muJoint m lam x)
    (lamMax : Λ) (hunique : ∀ lam : Λ,
      classicalStrategySuccess P.msgPrior P.channel (pAlice lam) (fun y m' ↦ ont.xi y lam m') =
        classicalMaxSuccess P.msgPrior P.channel → lam = lamMax) :
    (∀ m : Msg, ∀ lam : Λ, ∑ x : X, ont.muJoint m lam x = if lam = lamMax then 1 else 0) ∧
    (∀ m : Msg, ∀ x : X, ∀ lam : Λ, 0 < P.aliceProb m x →
      ont.muCond m x lam = if lam = lamMax then 1 else 0) ∧
    (∀ y : Y, ∀ m : Msg, ∀ x : X, ∀ m' : Msg, 0 < P.aliceProb m x →
      P.bobGuessProb y m x m' = ont.xi y lamMax m') := by
  let pLam : Λ → ℝ := fun lam ↦ ∑ x' : X, ont.muJoint m₀ lam x'
  obtain ⟨hpLam, hpLam_eq, _⟩ := ont_pnc_decompose ont hPNC hEq m₀
  have hEqSum := ont_oneShotSuccess_eq_sum P ont hmul
  have hopt := (pnc_saturation_iff P ont hpLam hpAlice hEqSum).mp hsat
  have hpLam_zero : ∀ lam : Λ, lam ≠ lamMax → pLam lam = 0 := fun lam hne ↦ by
    by_contra hnz
    exact hne (hunique lam (hopt lam (lt_of_le_of_ne (hpLam.nonneg lam) (Ne.symm hnz))))
  have hpLam_delta : ∀ lam : Λ, pLam lam = if lam = lamMax then 1 else 0 := by
    intro lam; split_ifs with h
    · subst h; have h1 := hpLam.sum_eq_one
      rw [← Finset.add_sum_erase Finset.univ pLam (Finset.mem_univ lam)] at h1
      have hrest : ∑ lam' ∈ Finset.univ.erase lam, pLam lam' = 0 :=
        Finset.sum_eq_zero fun lam' hmem ↦ hpLam_zero lam' (Finset.ne_of_mem_erase hmem)
      linarith
    · exact hpLam_zero lam h
  have hmuCond_zero : ∀ m x lam, 0 < P.aliceProb m x → lam ≠ lamMax →
      ont.muCond m x lam = 0 := by
    intro m x lam hx hne
    have hle : ont.muJoint m lam x ≤ ∑ x' : X, ont.muJoint m lam x' :=
      Finset.single_le_sum (fun x' _ ↦ mul_nonneg (ont.muCond_kernel.nonneg (m, x') lam)
        (P.aliceProb_kernel.nonneg m x')) (Finset.mem_univ x)
    have h0 : ∑ x' : X, ont.muJoint m lam x' = 0 := by
      rw [hpLam_eq m lam]; change pLam lam = 0; rw [hpLam_delta lam]; simp [hne]
    have hj0 : ont.muJoint m lam x = 0 := le_antisymm (h0 ▸ hle)
      (mul_nonneg (ont.muCond_kernel.nonneg (m, x) lam) (P.aliceProb_kernel.nonneg m x))
    rw [OntologicalModel.muJoint_def, ProtocolData.toOperationalPM_sourceProb] at hj0
    exact (mul_eq_zero.mp hj0).resolve_right hx.ne'
  have hmuCond_delta : ∀ m x lam, 0 < P.aliceProb m x →
      ont.muCond m x lam = if lam = lamMax then 1 else 0 := by
    intro m x lam hx; split_ifs with h
    · subst h; have hsum1 := ont.muCond_kernel.sum_eq_one (m, x)
      rw [← Finset.add_sum_erase Finset.univ (ont.muCond m x) (Finset.mem_univ lam)] at hsum1
      have hrest : ∑ lam' ∈ Finset.univ.erase lam, ont.muCond m x lam' = 0 :=
        Finset.sum_eq_zero fun lam' hmem ↦ hmuCond_zero m x lam' hx (Finset.ne_of_mem_erase hmem)
      linarith
    · exact hmuCond_zero m x lam hx h
  refine ⟨fun m lam ↦ (hpLam_eq m lam).trans (hpLam_delta lam), hmuCond_delta, ?_⟩
  intro y m x m' hx
  have hrep := ont.reproduces y m m' x
  simp only [ProtocolData.toOperationalPM_joint, P.jointBehavior_eq,
    ProtocolData.toOperationalPM_sourceProb] at hrep
  have hsum : P.aliceProb m x * P.bobGuessProb y m x m' = P.aliceProb m x * ont.xi y lamMax m' := by
    rw [hrep]
    calc ∑ lam : Λ, ont.xi y lam m' * (ont.muCond m x lam * P.aliceProb m x)
        = ∑ lam : Λ, if lam = lamMax then P.aliceProb m x * ont.xi y lamMax m' else 0 :=
          Finset.sum_congr rfl fun lam _ ↦ by
            rw [hmuCond_delta m x lam hx]; split_ifs with h
            · subst h; ring
            · ring
      _ = P.aliceProb m x * ont.xi y lamMax m' := by simp
  exact mul_left_cancel₀ hx.ne' hsum

/-- Achieving `S_PNC^max = S_Cl^max`: existence of a preparation noncontextual protocol saturating
`S_Cl^max` (Section 4.2, `ctxvsccarxivv6.tex:231-239`). -/
theorem exists_pnc_protocol_eq_classicalMaxSuccess [DecidableEq Msg] [Nonempty X]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) :
    ∃ (P : ProtocolData Msg X Y) (ont : OntologicalModel P.toOperationalPM Unit),
      P.msgPrior = msgPrior ∧ P.channel = channel ∧
      (∀ m₁ m₂ : Msg, SourceEquiv P.toOperationalPM m₁ m₂) ∧
      IsPrepNoncontextual ont ∧ oneShotSuccess P = classicalMaxSuccess msgPrior channel := by
  classical
  have _ : Nonempty Msg := hPrior.nonempty
  obtain ⟨fA, fB, hmax⟩ := exists_optimal_classicalDetStrategy msgPrior channel
  let P : ProtocolData Msg X Y :=
    { msgPrior := msgPrior, msgPrior_dist := hPrior, channel := channel, channel_kernel := hChannel
      aliceProb := fun m x ↦ if x = fA m then 1 else 0
      aliceProb_kernel := fun m ↦ isProbDist_ite_eq (fA m)
      bobGuessProb := fun y _ _ m' ↦ if m' = fB y then 1 else 0
      bobGuessProb_kernel := fun ⟨y, _, _⟩ ↦ isProbDist_ite_eq (fB y) }
  let ont : OntologicalModel P.toOperationalPM Unit :=
    { muCond := fun _ _ _ ↦ 1, muCond_kernel := fun _ ↦ isProbDist_const_one
      xi := fun y _ m' ↦ if m' = fB y then 1 else 0
      xi_kernel := fun ⟨y, _⟩ ↦ isProbDist_ite_eq (fB y)
      reproduces := fun y m m' x ↦ by
        simp only [ProtocolData.toOperationalPM_joint, ProtocolData.toOperationalPM_sourceProb, P]
        by_cases hx : x = fA m <;> by_cases hm' : m' = fB y <;> simp [hx, hm'] }
  refine ⟨P, ont, rfl, rfl, fun m₁ m₂ y m' ↦ by simp [P],
    fun m₁ m₂ _ _ ↦ by simp [ont, OntologicalModel.muJoint_def, P], ?_⟩
  rw [oneShotSuccess_def, ← hmax, classicalDetSuccess_def]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg _ (by simp [P])

end ClassicalAndPNCBounds

section LocalCausalityAndAppA

variable {Msg X Y S T A B Λ : Type*}

/-- Any locally causal bipartite behavior satisfies `behaviorOneShotSuccess ≤ S_Cl^max`
(Section 4.3, Eqs. (13)–(15)). -/
theorem behaviorOneShotSuccess_le_classicalMaxSuccess_of_isLocallyCausal
    [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq Msg]
    {msgPrior : Msg → ℝ} (hPrior : IsProbDist msgPrior)
    {channel : X → Y → ℝ} (hChannel : IsDiscreteMarkovKernel channel)
    {beh : BipartiteBehavior Msg Y X Msg} (hLC : IsLocallyCausal beh) :
    behaviorOneShotSuccess msgPrior channel beh ≤ classicalMaxSuccess msgPrior channel := by
  obtain ⟨Ω, _, pΩ, pA, pB, hpΩ, hpA, hpB, hfac⟩ := hLC
  have hrewrite : behaviorOneShotSuccess msgPrior channel beh =
      ∑ ω : Ω, pΩ ω * classicalStrategySuccess msgPrior channel
        (fun m x ↦ pA m ω x) (fun y m' ↦ pB y ω m') := by
    rw [behaviorOneShotSuccess_def]
    simp_rw [classicalStrategySuccess_def, hfac]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs => enter [2, m, 2, x, 2, y]; rw [Finset.sum_comm]
    conv_lhs => enter [2, m, 2, x]; rw [Finset.sum_comm]
    conv_lhs => enter [2, m]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun m' _ ↦ by ring
  rw [hrewrite]
  calc ∑ ω : Ω, pΩ ω * classicalStrategySuccess msgPrior channel
        (fun m x ↦ pA m ω x) (fun y m' ↦ pB y ω m')
      ≤ ∑ ω : Ω, pΩ ω * classicalMaxSuccess msgPrior channel :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (classicalStrategySuccess_le_classicalMaxSuccess hPrior hChannel
            (fun m ↦ hpA (m, ω)) (fun y ↦ hpB (y, ω))) (hpΩ.nonneg ω)
    _ = classicalMaxSuccess msgPrior channel := by rw [← Finset.sum_mul, hpΩ.sum_eq_one, one_mul]

/-- Any protocol whose counterfactual behavior is locally causal satisfies `S ≤ S_Cl^max`
(Section 4.3, Eq. (15)). -/
theorem oneShotSuccess_le_classicalMaxSuccess_of_isLocallyCausal
    [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq Msg]
    (P : ProtocolData Msg X Y) (hLC : IsLocallyCausal P.toBipartiteBehavior) :
    oneShotSuccess P ≤ classicalMaxSuccess P.msgPrior P.channel := by
  rw [← behaviorOneShotSuccess_toBipartiteBehavior]
  exact behaviorOneShotSuccess_le_classicalMaxSuccess_of_isLocallyCausal
    P.msgPrior_dist P.channel_kernel hLC

/-- Operational prepare-and-measure model on Bob's wing induced by a nonsignalling bipartite
behavior `beh` (Appendix A, `ctxvsccarxivv6.tex:643-660`). -/
def toBobOperationalPM [Fintype A] [Fintype B]
    (beh : BipartiteBehavior S T A B) (hNS : IsNoSignalling beh) (t₀ : T) :
    OperationalPM S A T B where
  joint t s b a := beh.prob s t a b
  sourceProb s a := ∑ b : B, beh.prob s t₀ a b
  sourceProb_dist s := by
    rw [isProbDist_iff]
    refine ⟨fun a ↦ Finset.sum_nonneg fun b _ ↦ (beh.prob_dist s t₀).nonneg (a, b), ?_⟩
    simpa [Fintype.sum_prod_type] using (beh.prob_dist s t₀).sum_eq_one
  joint_nonneg t s b a := (beh.prob_dist s t).nonneg (a, b)
  sum_joint_left t s a := hNS.1 s t t₀ a

@[simp]
lemma toBobOperationalPM_joint [Fintype A] [Fintype B] (beh : BipartiteBehavior S T A B)
    (hNS : IsNoSignalling beh) (t₀ : T) (t : T) (s : S) (b : B) (a : A) :
    (toBobOperationalPM beh hNS t₀).joint t s b a = beh.prob s t a b := by rfl

@[simp]
lemma toBobOperationalPM_sourceProb [Fintype A] [Fintype B] (beh : BipartiteBehavior S T A B)
    (hNS : IsNoSignalling beh) (t₀ : T) (s : S) (a : A) :
    (toBobOperationalPM beh hNS t₀).sourceProb s a = ∑ b : B, beh.prob s t₀ a b := by rfl

/-- No-signalling from Alice to Bob gives operational equivalence across all source settings `s`
on Bob's wing (Appendix A, `ctxvsccarxivv6.tex:643-660`). -/
theorem sourceEquiv_toBobOperationalPM [Fintype A] [Fintype B]
    (beh : BipartiteBehavior S T A B) (hNS : IsNoSignalling beh) (t₀ : T) (s₁ s₂ : S) :
    SourceEquiv (toBobOperationalPM beh hNS t₀) s₁ s₂ := fun t b ↦ hNS.2 s₁ s₂ t b

/-- Appendix A (`pncimplieslc`): If Bob's induced prepare-and-measure scenario of a nonsignalling
bipartite behavior admits a preparation-noncontextual ontological model, then the bipartite
behavior is locally causal (`ctxvsccarxivv6.tex:639-660`, Eqs. (55)–(57)). -/
theorem isLocallyCausal_of_isPrepNoncontextual_bob [Fintype A] [Fintype B] [Nonempty S] [Fintype Λ]
    (beh : BipartiteBehavior S T A B) (hNS : IsNoSignalling beh) (t₀ : T)
    (ont : OntologicalModel (toBobOperationalPM beh hNS t₀) Λ) (hPNC : IsPrepNoncontextual ont) :
    IsLocallyCausal beh := by
  obtain ⟨hpLam_dist, _, pA, hpA_kernel, hpA_mul⟩ := ont_pnc_decompose ont hPNC
    (sourceEquiv_toBobOperationalPM beh hNS t₀) (Classical.arbitrary S)
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fintype.equivFin Λ).symm
  refine ⟨Fin (Fintype.card Λ), inferInstance, _ ∘ e, fun s ω a ↦ pA (e ω) s a,
    fun t ω b ↦ ont.xi t (e ω) b, hpLam_dist.comp_equiv e, fun ⟨s, ω⟩ ↦ hpA_kernel (e ω) s,
    fun ⟨t, ω⟩ ↦ ont.xi_kernel (t, e ω), fun s t a b ↦ ?_⟩
  have hrep := ont.reproduces t s b a
  rw [toBobOperationalPM_joint] at hrep; rw [hrep]
  trans ∑ lam : Λ, pA lam s a * ont.xi t lam b *
      (∑ a' : A, ont.muJoint (Classical.arbitrary S) lam a')
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    change ont.xi t lam b * ont.muJoint s lam a = _
    rw [← hpA_mul lam s a]; ring
  · exact (Fintype.sum_equiv e _ (fun lam ↦ pA lam s a * ont.xi t lam b *
      (∑ a' : A, ont.muJoint (Classical.arbitrary S) lam a')) fun _ ↦ rfl).symm

end LocalCausalityAndAppA

section NonlocalGamesAndTheorem1

variable {Msg X Y S T A B : Type*}

/-- Any locally causal behavior has winning probability at most `G.localMaxWinProb`. -/
theorem NonlocalGame.winProb_le_localMaxWinProb_of_isLocallyCausal
    [Fintype S] [Fintype T] [Fintype A] [Fintype B]
    (G : NonlocalGame S T A B) {beh : BipartiteBehavior S T A B} (hLC : IsLocallyCausal beh) :
    G.winProb beh ≤ G.localMaxWinProb := by
  classical
  obtain ⟨Ω, _, pΩ, pA, pB, hpΩ, hpA, hpB, hfac⟩ := hLC
  have _ : Nonempty Ω := hpΩ.nonempty
  have _ : Nonempty S := G.questionPrior_dist.nonempty.map Prod.fst
  have _ : Nonempty T := G.questionPrior_dist.nonempty.map Prod.snd
  have _ : Nonempty A := (hpA (Classical.arbitrary S, Classical.arbitrary Ω)).nonempty
  have _ : Nonempty B := (hpB (Classical.arbitrary T, Classical.arbitrary Ω)).nonempty
  have homega : ∀ ω : Ω, ∑ st : S × T, G.questionPrior st * ∑ ab : A × B,
      (pA st.1 ω ab.1 * pB st.2 ω ab.2) * G.payoff ab.1 ab.2 st.1 st.2 ≤ G.localMaxWinProb := by
    intro ω
    let wB (t : T) (b : B) : ℝ :=
      ∑ s : S, G.questionPrior (s, t) * ∑ a : A, pA s ω a * G.payoff a b s t
    obtain ⟨fB, hfB⟩ := sum_kernel_le_max (fun t : T ↦ hpB (t, ω)) wB
    let wA (s : S) (a : A) : ℝ := ∑ t : T, G.questionPrior (s, t) * G.payoff a (fB t) s t
    obtain ⟨fA, hfA⟩ := sum_kernel_le_max (fun s : S ↦ hpA (s, ω)) wA
    have h1 : ∑ st : S × T, G.questionPrior st * ∑ ab : A × B,
          (pA st.1 ω ab.1 * pB st.2 ω ab.2) * G.payoff ab.1 ab.2 st.1 st.2 =
        ∑ t : T, ∑ b : B, pB t ω b * wB t b := by
      simp_rw [Fintype.sum_prod_type]; dsimp only [wB]; simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, t, 2, s]; rw [Finset.sum_comm]
      conv_lhs => enter [2, t]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have h2 : ∑ t : T, wB t (fB t) = ∑ s : S, ∑ a : A, pA s ω a * wA s a := by
      dsimp only [wB, wA]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      conv_lhs => enter [2, s]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun t _ ↦ by ring
    have h3 : ∑ s : S, wA s (fA s) = G.detWinProb fA fB := by
      rw [NonlocalGame.detWinProb_def, Fintype.sum_prod_type]
    have h4 : G.detWinProb fA fB ≤ G.localMaxWinProb := by
      rw [NonlocalGame.localMaxWinProb_def]
      exact le_ciSup
        (Finite.bddAbove_range fun strat : (S → A) × (T → B) ↦ G.detWinProb strat.1 strat.2)
        (fA, fB)
    linarith [h1, hfB, h2, hfA, h3, h4]
  have hrew : G.winProb beh = ∑ ω : Ω, pΩ ω * ∑ st : S × T, G.questionPrior st * ∑ ab : A × B,
      (pA st.1 ω ab.1 * pB st.2 ω ab.2) * G.payoff ab.1 ab.2 st.1 st.2 := by
    rw [NonlocalGame.winProb_def]; simp_rw [hfac, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, st]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun st _ ↦
      Finset.sum_congr rfl fun ab _ ↦ by ring
  rw [hrew]
  calc ∑ ω : Ω, pΩ ω * ∑ st : S × T, G.questionPrior st * ∑ ab : A × B,
        (pA st.1 ω ab.1 * pB st.2 ω ab.2) * G.payoff ab.1 ab.2 st.1 st.2
      ≤ ∑ ω : Ω, pΩ ω * G.localMaxWinProb :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (homega ω) (hpΩ.nonneg ω)
    _ = G.localMaxWinProb := by rw [← Finset.sum_mul, hpΩ.sum_eq_one, one_mul]

/-- Probabilistic nonlocal game constructed from `(msgPrior, channel)` for Proposition 1
(`nonlocalgamexistence`): referee samples `(m, y)` with probability `p(m) / |Y|` and accepts with
probability `N(y | x) δ_{m, m'}` (`∈ [0, 1]`). -/
noncomputable def channelNonlocalGame [Fintype Msg] [Fintype Y] [DecidableEq Msg]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) [Nonempty Y] :
    NonlocalGame Msg Y X Msg where
  questionPrior my := msgPrior my.1 * (Fintype.card Y : ℝ)⁻¹
  questionPrior_dist := by
    rw [isProbDist_iff]
    refine ⟨fun my ↦ mul_nonneg (hPrior.nonneg my.1) (by positivity), ?_⟩
    have hy : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hPrior.sum_eq_one, one_mul, mul_inv_cancel₀ hy]
  payoff x m' m y := channel x y * (if m = m' then 1 else 0)
  payoff_nonneg x m' m y := by split_ifs <;> simp [hChannel.nonneg x y]
  payoff_le_one x m' m y := by split_ifs <;> simp [hChannel.le_one x y]

@[simp]
lemma channelNonlocalGame_questionPrior [Fintype Msg] [Fintype Y] [DecidableEq Msg]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) [Nonempty Y]
    (my : Msg × Y) :
    (channelNonlocalGame msgPrior hPrior channel hChannel).questionPrior my =
      msgPrior my.1 * (Fintype.card Y : ℝ)⁻¹ := by rfl

@[simp]
lemma channelNonlocalGame_payoff [Fintype Msg] [Fintype Y] [DecidableEq Msg]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) [Nonempty Y]
    (x : X) (m' m : Msg) (y : Y) :
    (channelNonlocalGame msgPrior hPrior channel hChannel).payoff x m' m y =
      channel x y * (if m = m' then 1 else 0) := by rfl

lemma channelNonlocalGame_winProb [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq Msg]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) [Nonempty Y]
    (beh : BipartiteBehavior Msg Y X Msg) :
    (channelNonlocalGame msgPrior hPrior channel hChannel).winProb beh =
      (Fintype.card Y : ℝ)⁻¹ * behaviorOneShotSuccess msgPrior channel beh := by
  rw [NonlocalGame.winProb_def, behaviorOneShotSuccess_def, Fintype.sum_prod_type]
  simp_rw [channelNonlocalGame_questionPrior, channelNonlocalGame_payoff, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun m' _ ↦ by ring

lemma channelNonlocalGame_localMaxWinProb [Fintype Msg] [Finite X] [Fintype Y] [DecidableEq Msg]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) [Nonempty Y] [Nonempty X] :
    (channelNonlocalGame msgPrior hPrior channel hChannel).localMaxWinProb =
      (Fintype.card Y : ℝ)⁻¹ * classicalMaxSuccess msgPrior channel := by
  have _ : Nonempty Msg := hPrior.nonempty
  have hdet : ∀ (fA : Msg → X) (fB : Y → Msg),
      (channelNonlocalGame msgPrior hPrior channel hChannel).detWinProb fA fB =
        (Fintype.card Y : ℝ)⁻¹ * classicalDetSuccess msgPrior channel fA fB := by
    intro fA fB
    rw [NonlocalGame.detWinProb_def, classicalDetSuccess_def, Fintype.sum_prod_type]
    simp_rw [channelNonlocalGame_questionPrior, channelNonlocalGame_payoff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  obtain ⟨fA, fB, hmax⟩ := exists_optimal_classicalDetStrategy msgPrior channel
  rw [NonlocalGame.localMaxWinProb_def]
  apply le_antisymm
  · refine ciSup_le fun strat ↦ ?_
    rw [hdet strat.1 strat.2]
    exact mul_le_mul_of_nonneg_left
      (classicalDetSuccess_le_classicalMaxSuccess msgPrior channel strat.1 strat.2) (by positivity)
  · rw [← hmax, ← hdet fA fB]
    exact le_ciSup (Finite.bddAbove_range fun strat : (Msg → X) × (Y → Msg) ↦
      (channelNonlocalGame msgPrior hPrior channel hChannel).detWinProb strat.1 strat.2) (fA, fB)

/-- Proposition 1 (`nonlocalgamexistence`, Section 5, `ctxvsccarxivv6.tex:272-274`):
for every channel `N` and message prior `p`, the `[0, 1]` fractional-payoff nonlocal game
`channelNonlocalGame` gives `S > S_Cl^max ↔ W > W_local^max` (whereas `ctxvsccarxivv6.tex:278`
leaves generic binary `{0, 1}`-predicate constructions open). -/
theorem nonlocalgamexistence_protocol [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq Msg]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) [Nonempty X] [Nonempty Y] :
    ∃ G : NonlocalGame Msg Y X Msg, ∀ P : ProtocolData Msg X Y,
      P.msgPrior = msgPrior → P.channel = channel →
      (oneShotSuccess P > classicalMaxSuccess msgPrior channel ↔
        G.winProb P.toBipartiteBehavior > G.localMaxWinProb) := by
  refine ⟨channelNonlocalGame msgPrior hPrior channel hChannel, fun P hm hc ↦ ?_⟩
  rw [channelNonlocalGame_winProb, channelNonlocalGame_localMaxWinProb,
    ← hm, ← hc, behaviorOneShotSuccess_toBipartiteBehavior]
  exact (mul_lt_mul_iff_right₀ (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))).symm

/-- Proposition 1 specialization to a `QuantumRealization`. -/
theorem nonlocalgamexistence_quantumRealization [Fintype Msg] [Fintype X] [Fintype Y]
    [DecidableEq Msg] {V O H_A H_B : Type*} [Fintype V] [Fintype O]
    [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    (msgPrior : Msg → ℝ) (hPrior : IsProbDist msgPrior)
    (channel : X → Y → ℝ) (hChannel : IsDiscreteMarkovKernel channel) [Nonempty X] [Nonempty Y] :
    ∃ G : NonlocalGame Msg Y X Msg, ∀ q : QuantumRealization Msg X Y V O H_A H_B,
      (oneShotSuccess (q.toProtocolData msgPrior hPrior channel hChannel) >
        classicalMaxSuccess msgPrior channel ↔
        G.winProb q.toBipartiteBehavior > G.localMaxWinProb) := by
  obtain ⟨G, hG⟩ := nonlocalgamexistence_protocol msgPrior hPrior channel hChannel
  refine ⟨G, fun q ↦ ?_⟩
  simpa [QuantumRealization.toProtocolData_toBipartiteBehavior] using
    hG (q.toProtocolData msgPrior hPrior channel hChannel) rfl rfl

/-- Deterministic bipartite behavior induced by local functions `(fA : Msg → X, fB : Y → Msg)`. -/
def detBehavior [Fintype Msg] [Fintype X] [DecidableEq X] [DecidableEq Msg]
    (fA : Msg → X) (fB : Y → Msg) : BipartiteBehavior Msg Y X Msg where
  prob m y x m' := if x = fA m ∧ m' = fB y then 1 else 0
  prob_dist m y := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by split_ifs <;> positivity, ?_⟩
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : X, ∑ m' : Msg, (if x = fA m ∧ m' = fB y then (1 : ℝ) else 0) =
        if x = fA m then 1 else 0 := fun x ↦ by by_cases hx : x = fA m <;> simp [hx]
    simp_rw [h1]; simp

@[simp]
lemma detBehavior_prob [Fintype Msg] [Fintype X] [DecidableEq X] [DecidableEq Msg]
    (fA : Msg → X) (fB : Y → Msg) (m : Msg) (y : Y) (x : X) (m' : Msg) :
    (detBehavior fA fB).prob m y x m' = if x = fA m ∧ m' = fB y then 1 else 0 := by rfl

lemma isNoSignalling_detBehavior [Fintype Msg] [Fintype X]
    [DecidableEq X] [DecidableEq Msg] (fA : Msg → X) (fB : Y → Msg) :
    IsNoSignalling (detBehavior fA fB) := by
  refine ⟨fun m y y' x ↦ ?_, fun m m' y b ↦ ?_⟩
  · by_cases hx : x = fA m <;> simp [hx]
  · by_cases hb : b = fB y <;> simp [hb]

/-- Combinatorial `{0, 1}`-valued nonlocal game of Eq. (17) for a channel `N`
(Section 5, `ctxvsccarxivv6.tex:288-293`). -/
noncomputable def channelCombNonlocalGame [Fintype Msg] [Fintype Y] [DecidableEq Msg]
    [Nonempty Msg] [Nonempty Y] (N : X → Y → ℝ) : NonlocalGame Msg Y X Msg where
  questionPrior _ := (Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹
  questionPrior_dist := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    have hm : (Fintype.card Msg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hy : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    field_simp [hm, hy]
  payoff x m' m y := by classical exact if 0 < N x y then (if m = m' then 1 else 0) else 1
  payoff_nonneg x m' m y := by classical split_ifs <;> positivity
  payoff_le_one x m' m y := by classical split_ifs <;> norm_num

lemma channelCombNonlocalGame_winProb [Fintype Msg] [Fintype X] [Fintype Y] [DecidableEq Msg]
    [Nonempty Msg] [Nonempty Y] (N : X → Y → ℝ) (beh : BipartiteBehavior Msg Y X Msg) :
    (channelCombNonlocalGame (Msg := Msg) N).winProb beh = nonlocalGameWinProb N beh := by
  classical
  rw [NonlocalGame.winProb_def, nonlocalGameWinProb_def, Fintype.sum_prod_type]
  simp_rw [channelCombNonlocalGame, ← Finset.mul_sum]; congr 1
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m' _ ↦ Finset.sum_comm

/-- Appendix B, Eq. (62) (`bellpnc`): exact affine identity relating `nonlocalGameWinProb`
and `behOneShotSuccess` for any nonsignalling behavior over a `k`-regular output-uniform channel
(`ctxvsccarxivv6.tex:686-690`). -/
theorem nonlocalGameWinProb_eq_of_isKRegularOutputUniform
    [Fintype Msg] [Nonempty Msg] [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Msg]
    {N : X → Y → ℝ} {k : ℕ} (hN : IsKRegularOutputUniform N k)
    {beh : BipartiteBehavior Msg Y X Msg} (hNS : IsNoSignalling beh) :
    nonlocalGameWinProb N beh =
      1 - (k : ℝ) / Fintype.card Y + ((k : ℝ) / Fintype.card Y) * behOneShotSuccess N beh := by
  classical
  have hy_pos : 0 < Fintype.card Y := lt_of_lt_of_le hN.1
    ((hN.2 (Classical.arbitrary X)).1 ▸ Finset.card_le_univ _)
  have _ : Nonempty Y := Fintype.card_pos_iff.mp hy_pos
  have hy_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy_pos.ne'
  have hm_ne : (Fintype.card Msg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let y₀ : Y := Classical.arbitrary Y
  have hsupport_mul : ∀ x y, (k : ℝ) * N x y = if 0 < N x y then 1 else 0 := fun x y ↦ by
    by_cases hy : y ∈ outputSupport N x
    · have heq : N x y = (k : ℝ)⁻¹ := by simpa [hy] using (hN.2 x).2 y
      simp [heq, hN.1, hN.1.ne']
    · have heq : N x y = 0 := by simpa [hy] using (hN.2 x).2 y
      simp [heq]
  have hcompl_card : ∀ x : X,
      ∑ y : Y, (if 0 < N x y then (0 : ℝ) else 1) = (Fintype.card Y : ℝ) - k := by
    intro x
    have hsplit : ∀ y : Y, (if 0 < N x y then (0 : ℝ) else (1 : ℝ)) =
        1 - (if 0 < N x y then 1 else 0) := fun y ↦ by split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun y : Y ↦ 0 < N x y).card = k := by
      simpa only [mem_outputSupport] using (hN.2 x).1
    rw [hcard]
  have hterm1 : ∑ m : Msg, ∑ m' : Msg, ∑ x : X, ∑ y : Y,
        beh.prob m y x m' * (if 0 < N x y then (if m = m' then (1 : ℝ) else 0) else 0) =
      (k : ℝ) * ∑ m : Msg, ∑ x : X, ∑ y : Y, N x y *
        ∑ m' : Msg, beh.prob m y x m' * (if m = m' then 1 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc (k : ℝ), hsupport_mul x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    by_cases hpos : 0 < N x y <;> simp [hpos]
  have hterm2 : ∑ m : Msg, ∑ m' : Msg, ∑ x : X, ∑ y : Y,
        beh.prob m y x m' * (if 0 < N x y then (0 : ℝ) else 1) =
      (Fintype.card Msg : ℝ) * ((Fintype.card Y : ℝ) - k) := by
    calc ∑ m : Msg, ∑ m' : Msg, ∑ x : X, ∑ y : Y,
          beh.prob m y x m' * (if 0 < N x y then (0 : ℝ) else 1)
        = ∑ m : Msg, ∑ x : X, (∑ m' : Msg, beh.prob m y₀ x m') *
            ∑ y : Y, (if 0 < N x y then (0 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => enter [2, x]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_mul, hNS.1 m y y₀ x]
      _ = (Fintype.card Msg : ℝ) * ((Fintype.card Y : ℝ) - k) := by
          simp_rw [hcompl_card, ← Finset.sum_mul]
          have h1 : ∀ m : Msg, ∑ x : X, ∑ m' : Msg, beh.prob m y₀ x m' = 1 := fun m ↦ by
            simpa [Fintype.sum_prod_type] using (beh.prob_dist m y₀).sum_eq_one
          simp [h1]
  rw [nonlocalGameWinProb_def, behOneShotSuccess_def, behaviorOneShotSuccess_def]
  have hsplit : ∀ m m' : Msg, ∀ x : X, ∀ y : Y,
      beh.prob m y x m' * (if 0 < N x y then (if m = m' then (1 : ℝ) else 0) else 1) =
        beh.prob m y x m' * (if 0 < N x y then (if m = m' then 1 else 0) else 0) +
        beh.prob m y x m' * (if 0 < N x y then 0 else 1) := fun m m' x y ↦ by split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, hterm1, hterm2, ← Finset.mul_sum]
  field_simp [hm_ne, hy_ne]; ring

private lemma sum_detBehavior_mul {Msg X Y : Type*} [Fintype Msg] [Fintype X]
    [DecidableEq X] [DecidableEq Msg] (fA : Msg → X) (fB : Y → Msg) (m : Msg) (y : Y)
    (g : X → Msg → ℝ) :
    ∑ m' : Msg, ∑ x : X, (detBehavior fA fB).prob m y x m' * g x m' = g (fA m) (fB y) := by
  have h1 : ∀ m' : Msg, ∑ x : X, (detBehavior fA fB).prob m y x m' * g x m' =
      if m' = fB y then g (fA m) (fB y) else 0 := fun m' ↦ by
    by_cases hm' : m' = fB y <;> simp [hm']
  simp_rw [h1]; simp

/-- Appendix B, Eq. (64): exact affine identity relating `bellLocalMaxWinProb` and
`classicalMaxSuccess` for a `k`-regular output-uniform channel under uniform message prior
(`ctxvsccarxivv6.tex:696-700`). -/
theorem bellLocalMaxWinProb_eq_of_isKRegularOutputUniform
    [Fintype Msg] [Nonempty Msg] [Finite X] [Nonempty X] [Fintype Y] [DecidableEq Msg]
    {N : X → Y → ℝ} {k : ℕ} (hN : IsKRegularOutputUniform N k) :
    bellLocalMaxWinProb Msg N =
      1 - (k : ℝ) / Fintype.card Y + ((k : ℝ) / Fintype.card Y) *
        classicalMaxSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hc_nonneg : 0 ≤ (k : ℝ) / Fintype.card Y := by positivity
  have hdet_game : ∀ (fA : Msg → X) (fB : Y → Msg),
      ((Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
        ∑ m : Msg, ∑ y : Y, (if 0 < N (fA m) y then (if m = fB y then (1 : ℝ) else 0) else 1) =
      nonlocalGameWinProb N (detBehavior fA fB) := by
    intro fA fB; rw [nonlocalGameWinProb_def]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_rhs => enter [2, m']; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sum_detBehavior_mul]
  have hdet_comm : ∀ (fA : Msg → X) (fB : Y → Msg),
      behOneShotSuccess N (detBehavior fA fB) =
        classicalDetSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N fA fB := by
    intro fA fB
    rw [behOneShotSuccess_def, behaviorOneShotSuccess_def, classicalDetSuccess_def]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [Finset.mul_sum, mul_left_comm (N _ y)]
    rw [Finset.sum_comm, sum_detBehavior_mul]
  have hpt : ∀ c : (Msg → X) × (Y → Msg),
      ((Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) *
        ∑ m : Msg, ∑ y : Y, (if 0 < N (c.1 m) y then (if m = c.2 y then (1 : ℝ) else 0) else 1) =
      1 - (k : ℝ) / Fintype.card Y + ((k : ℝ) / Fintype.card Y) *
        classicalDetSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N c.1 c.2 := by
    intro ⟨fA, fB⟩
    rw [hdet_game fA fB, nonlocalGameWinProb_eq_of_isKRegularOutputUniform hN
      (isNoSignalling_detBehavior fA fB), hdet_comm fA fB]
  obtain ⟨fA, fB, hmax⟩ := exists_optimal_classicalDetStrategy
    (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N
  rw [bellLocalMaxWinProb_def]
  apply le_antisymm
  · refine ciSup_le fun c ↦ ?_
    rw [hpt c]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (classicalDetSuccess_le_classicalMaxSuccess _ _ _ _) hc_nonneg) _
  · rw [← hmax, ← hpt (fA, fB)]
    exact le_ciSup (Finite.bddAbove_range fun strat : (Msg → X) × (Y → Msg) ↦
      ((Fintype.card Msg : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) * ∑ m : Msg, ∑ y : Y,
        if 0 < N (strat.1 m) y then (if m = strat.2 y then (1 : ℝ) else 0) else 1) (fA, fB)

/-- Theorem 1 (`isomorphism`, Section 5 & Appendix B, `ctxvsccarxivv6.tex:305-320,662-705`)
for an arbitrary nonsignalling bipartite behavior `beh` over a `k`-regular output-uniform
channel `N`: `S > S_Cl^max ↔ S_Bell > S_local^max` and `S = 1 ↔ S_Bell = 1`. -/
theorem isomorphism_of_isNoSignalling
    [Fintype Msg] [Nonempty Msg] [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Msg]
    {N : X → Y → ℝ} {k : ℕ} (hN : IsKRegularOutputUniform N k)
    {beh : BipartiteBehavior Msg Y X Msg} (hNS : IsNoSignalling beh) :
    (behOneShotSuccess N beh > classicalMaxSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N ↔
      nonlocalGameWinProb N beh > bellLocalMaxWinProb Msg N) ∧
    (behOneShotSuccess N beh = 1 ↔ nonlocalGameWinProb N beh = 1) := by
  have hy_pos : 0 < Fintype.card Y := lt_of_lt_of_le hN.1
    ((hN.2 (Classical.arbitrary X)).1 ▸ Finset.card_le_univ _)
  have hc_pos : 0 < (k : ℝ) / Fintype.card Y :=
    div_pos (Nat.cast_pos.mpr hN.1) (Nat.cast_pos.mpr hy_pos)
  rw [nonlocalGameWinProb_eq_of_isKRegularOutputUniform hN hNS,
    bellLocalMaxWinProb_eq_of_isKRegularOutputUniform hN]
  refine ⟨?_, ?_⟩
  · simp only [gt_iff_lt, add_lt_add_iff_left]
    exact (mul_lt_mul_iff_right₀ hc_pos).symm
  · constructor
    · intro h; rw [h, mul_one]; ring
    · intro h
      have h0 : ((k : ℝ) / Fintype.card Y) * (behOneShotSuccess N beh - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hc0 | h1
      · exact absurd hc0 hc_pos.ne'
      · linarith

/-- Theorem 1 specialization to any `QuantumRealization` with uniform message prior. -/
theorem isomorphism_quantumRealization
    [Fintype Msg] [Nonempty Msg] [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Msg]
    {V O H_A H_B : Type*} [Fintype V] [Fintype O] [Fintype H_A] [DecidableEq H_A]
    [Fintype H_B] [DecidableEq H_B]
    {N : X → Y → ℝ} {k : ℕ} (hN : IsKRegularOutputUniform N k)
    (q : QuantumRealization Msg X Y V O H_A H_B)
    (hPrior : IsProbDist (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹)) :
    (oneShotSuccess (q.toProtocolData _ hPrior N hN.isDiscreteMarkovKernel) >
        classicalMaxSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N ↔
      nonlocalGameWinProb N q.toBipartiteBehavior > bellLocalMaxWinProb Msg N) ∧
    (oneShotSuccess (q.toProtocolData _ hPrior N hN.isDiscreteMarkovKernel) = 1 ↔
      nonlocalGameWinProb N q.toBipartiteBehavior = 1) := by
  have hs : oneShotSuccess (q.toProtocolData _ hPrior N hN.isDiscreteMarkovKernel) =
      behOneShotSuccess N q.toBipartiteBehavior := by
    rw [← behaviorOneShotSuccess_toBipartiteBehavior,
      QuantumRealization.toProtocolData_toBipartiteBehavior]
    rfl
  rw [hs]
  exact isomorphism_of_isNoSignalling hN q.isNoSignalling_toBipartiteBehavior

/-- Theorem 1 specialization directly to a triplet `(ρ_AB, M_A, M_B)` as stated in Section 5
(`ctxvsccarxivv6.tex:305-319`). -/
theorem isomorphism_quantumTriplet
    [Fintype Msg] [Nonempty Msg] [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Msg]
    {H_A H_B : Type*} [Fintype H_A] [DecidableEq H_A] [Fintype H_B] [DecidableEq H_B]
    {N : X → Y → ℝ} {k : ℕ} (hN : IsKRegularOutputUniform N k)
    (state : Matrix (H_A × H_B) (H_A × H_B) ℂ) (hState : state.IsDensityMatrix)
    (alicePOVM : Msg → X → Matrix H_A H_A ℂ) (hAlice : ∀ m, IsPOVM (alicePOVM m))
    (bobPOVM : Y → Msg → Matrix H_B H_B ℂ) (hBob : ∀ y, IsPOVM (bobPOVM y))
    (hPrior : IsProbDist (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹)) :
    let q := QuantumRealization.ofTriplet state hState alicePOVM hAlice bobPOVM hBob
    (oneShotSuccess (q.toProtocolData _ hPrior N hN.isDiscreteMarkovKernel) >
        classicalMaxSuccess (fun _ : Msg ↦ (Fintype.card Msg : ℝ)⁻¹) N ↔
      nonlocalGameWinProb N q.toBipartiteBehavior > bellLocalMaxWinProb Msg N) ∧
    (oneShotSuccess (q.toProtocolData _ hPrior N hN.isDiscreteMarkovKernel) = 1 ↔
      nonlocalGameWinProb N q.toBipartiteBehavior = 1) :=
  isomorphism_quantumRealization hN _ hPrior

end NonlocalGamesAndTheorem1

end Papers.arxiv_2006_00469
