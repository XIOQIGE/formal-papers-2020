module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2006_02539.TimeDoubling

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Arg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Permutation Matrix Representation, Off-Diagonal Series Expansion, and LCU Decomposition

This module formalizes Sections 2.1, 2.2, 3.1, 3.2, and Appendix E of Kalev & Hen
(`arXiv:2006.02539`):

* Permutation Matrix Representation (PMR) `H = D₀ + ∑_{i=1}^M D_i P_i` (Eq. (1)), with existence
  for arbitrary finite Hermitian matrices (both on `Fin N` via cyclic shifts and on `n`-qubit spaces
  `Fin n → Bool` via Pauli-`X` strings from `CslibFrontier.Foundations.Quantum.PauliTwirl`).
* Exact power expansion of `H^n` in terms of complete homogeneous symmetric polynomials and
  exact off-diagonal series expansion of `e^{-i H t}` in terms of exponential divided differences
  (Eqs. (2)–(9)).
* Exact decoupling `e^{-i H Δt} = U_od(Δt) · e^{-i D₀ Δt}` (Eq. (10)), unitarity of `U_od` for
  Hermitian `H`, and time-slicing `e^{-i H t} = (e^{-i H (t / r)})^r`.
* LCU representation of `U_od(Δt)` as a convex-weighted sum of unitary matrices
  `U_{i_q}^{(k)} = P_{i_q} Φ_{i_q}^{(k)}` (Eqs. (11)–(14)) via unit-disk two-phase decomposition.
* Alternative pure-phase generalized permutation representation of `H` (Appendix E, Eq. (61)).

## Main definitions

* `Papers.arxiv_2006_02539.PMRHamiltonian`: permutation matrix representation of a Hamiltonian.
* `Papers.arxiv_2006_02539.matrixMaxNorm`: entrywise max-norm `‖A‖_max = max_{i,j} |A_{ij}|`.
* `Papers.arxiv_2006_02539.PMRHamiltonian.offDiagTerm`,
  `Papers.arxiv_2006_02539.PMRHamiltonian.offDiagEvol`: order-`q` off-diagonal matrix term and
  full off-diagonal evolution operator `U_od(Δt)`.
* `Papers.arxiv_2006_02539.PMRHamiltonian.betaCoeff`,
  `Papers.arxiv_2006_02539.PMRHamiltonian.lcuPhaseUnitary`,
  `Papers.arxiv_2006_02539.PMRHamiltonian.lcuUnitary`: normalized complex amplitudes and
  unitary terms in the LCU decomposition.
* `Papers.arxiv_2006_02539.PMRHamiltonian.altGenPerm`: unitary generalized permutations of
  Appendix E.

## Main results

* `exists_pmr_of_isHermitian_fin`, `exists_pmr_of_isHermitian_qubits`: PMR existence on `Fin N`
  and `n`-qubit registers (Section 2.1).
* `PMRHamiltonian.hamiltonian_pow_apply`: exact multinomial/homog-polynomial formula for
  `(H^n)_{yz}`.
* `PMRHamiltonian.exp_neg_I_mul_hamiltonian_apply`: exact off-diagonal series expansion of
  `e^{-i H t}` (Eqs. (3)–(9)).
* `PMRHamiltonian.exp_eq_offDiagEvol_mul_exp_diag`: exact decoupling
  `e^{-i Δt H} = U_od e^{-i Δt D₀}` (Eq. (10)).
* `PMRHamiltonian.offDiagTerm_eq_lcu_sum`: exact LCU decomposition of each order-`q` term into
  explicit unitaries `U_{i_q}^{(k)}` (Eqs. (11)–(14)).
* `PMRHamiltonian.hamiltonian_eq_alt_genPerm`: Appendix E generalized permutation decomposition.
-/

public section

namespace Papers.arxiv_2006_02539

open Matrix Finset BigOperators

/-! ### Entrywise matrix max-norm and unit-disk two-phase decomposition -/

/-- Entrywise max-norm `‖A‖_max = max_{i, j} ‖A i j‖` of a finite complex matrix (Section 3.1). -/
noncomputable def matrixMaxNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ((Finset.univ.sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊ : NNReal) : ℝ)

/-- The matrix max-norm is nonnegative. -/
theorem matrixMaxNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ matrixMaxNorm A :=
  NNReal.coe_nonneg _

/-- Every matrix entry is bounded in norm by `matrixMaxNorm A`. -/
theorem norm_apply_le_matrixMaxNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ matrixMaxNorm A := by
  exact_mod_cast Finset.le_sup (f := fun p : ι × ι ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))

/-- Characterization of upper bounds on `matrixMaxNorm A`. -/
theorem matrixMaxNorm_le_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r) :
    matrixMaxNorm A ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := by
  constructor
  · intro h i j
    exact (norm_apply_le_matrixMaxNorm A i j).trans h
  · intro h
    lift r to NNReal using hr
    unfold matrixMaxNorm
    exact_mod_cast
      Finset.sup_le fun (p : ι × ι) _ ↦ (by exact_mod_cast h p.1 p.2 : ‖A p.1 p.2‖₊ ≤ r)

/-- For a diagonal matrix, every diagonal entry is bounded by its max-norm, and `matrixMaxNorm`
is bounded by `r ≥ 0` iff every diagonal entry has norm `≤ r`. -/
theorem matrixMaxNorm_diagonal_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    matrixMaxNorm (Matrix.diagonal d) ≤ r ↔ ∀ z, ‖d z‖ ≤ r := by
  rw [matrixMaxNorm_le_iff hr]
  constructor
  · intro h z
    simpa [Matrix.diagonal_apply_eq] using h z z
  · intro h i j
    by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal_apply_eq] using h i
    · simp [Matrix.diagonal_apply_ne _ hij, hr]

/-- Argument angle `χ(z)` in the two-phase representation `z = cos(φ) e^{i χ}` of a unit-disk
complex number (Eq. (12)). -/
noncomputable def phaseChi (z : ℂ) : ℝ :=
  Complex.arg z

/-- Amplitude angle `φ(z) = arccos ‖z‖` in the two-phase representation `z = cos(φ) e^{i χ}`
(Eq. (12)). -/
noncomputable def phasePhi (z : ℂ) : ℝ :=
  Real.arccos ‖z‖

/-- Any complex number `z` with `‖z‖ ≤ 1` decomposes as the average of two unit-modulus phases
`z = (1 / 2) (e^{i (χ + φ)} + e^{i (χ - φ)})` (Section 3.2, Eq. (12); Appendix E). -/
theorem eq_half_exp_add_exp_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z = (1 / 2 : ℂ) *
      (Complex.exp (Complex.I * ((phaseChi z + phasePhi z : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((phaseChi z - phasePhi z : ℝ) : ℂ))) := by
  have hcos : Real.cos (phasePhi z) = ‖z‖ :=
    Real.cos_arccos (by linarith [norm_nonneg z]) hz
  have hpolar : (‖z‖ : ℂ) * Complex.exp (Complex.I * (phaseChi z : ℂ)) = z := by
    simpa [phaseChi, mul_comm] using Complex.norm_mul_exp_arg_mul_I z
  have hsum :
      Complex.exp (Complex.I * ((phaseChi z + phasePhi z : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((phaseChi z - phasePhi z : ℝ) : ℂ)) =
      2 * (Real.cos (phasePhi z) : ℂ) * Complex.exp (Complex.I * (phaseChi z : ℂ)) := by
    have h1 : Complex.exp (Complex.I * ((phaseChi z + phasePhi z : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (phaseChi z : ℂ)) *
          Complex.exp ((phasePhi z : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((phaseChi z - phasePhi z : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (phaseChi z : ℂ)) *
          Complex.exp (-(phasePhi z : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, ← mul_add, Complex.ofReal_cos, Complex.cos]
    ring
  rw [hsum, hcos, ← mul_assoc]
  have hhalf : (1 / 2 : ℂ) * (2 * (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by ring
  rw [hhalf, hpolar]

/-- Exponential of a skew-Hermitian matrix `-i t A` (with `A` Hermitian and `t : ℝ`) is unitary. -/
theorem exp_neg_I_mul_hermitian_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar :
      star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • A) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      hA.eq]
    congr 1
    simp [star_mul, mul_comm]
  have hcomm : Commute ((-Complex.I * (t : ℂ)) • A) ((Complex.I * (t : ℂ)) • A) :=
    (Commute.refl A).smul_left _ |>.smul_right _
  rw [hstar, ← Matrix.exp_add_of_commute _ _ hcomm]
  have hzero : (-Complex.I * (t : ℂ)) • A + (Complex.I * (t : ℂ)) • A = 0 := by
    rw [← add_smul]
    simp
  rw [hzero, NormedSpace.exp_zero]

/-- Time-slicing identity for time-independent Hamiltonians (Section 3.2):
for `r ≥ 1`, `e^{-i t H} = (e^{-i (t / r) H})^r`. -/
theorem exp_time_slicing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (t : ℝ) {r : ℕ} (hr : r ≠ 0) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) =
      (NormedSpace.exp ((-Complex.I * ((t / (r : ℝ) : ℝ) : ℂ)) • H)) ^ r := by
  rw [← Matrix.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  push_cast
  field_simp [hrC]

/-! ### Permutation Matrix Representation (PMR) of a Hamiltonian (Section 2.1) -/

/-- A Permutation Matrix Representation (PMR) of a Hamiltonian `H = D₀ + ∑_{i=1}^M D_i P_i`
in the computational basis `{|z⟩}_{z ∈ ι}` (Section 2.1, Eq. (1) of `arXiv:2006.02539`). -/
@[ext]
structure PMRHamiltonian (ι : Type*) (M : ℕ) where
  /-- Diagonal energies `E_z = ⟨z | D₀ | z⟩` in the computational basis. -/
  diagEnergy : ι → ℝ
  /-- Off-diagonal diagonal-matrix entries `d_i(z) = ⟨z | D_i | z⟩` for `i : Fin M`. -/
  offDiagCoeff : Fin M → ι → ℂ
  /-- Fixed-point-free basis permutations `σ_i` with `P_i |z⟩ = |σ_i z⟩`. -/
  perm : Fin M → Equiv.Perm ι
  /-- Each off-diagonal permutation has no fixed points (zero diagonal). -/
  fixed_point_free : ∀ i z, perm i z ≠ z

namespace PMRHamiltonian

variable {ι : Type*} {M : ℕ}

/-- The principal diagonal component `D₀ = diag(E_z)`. -/
noncomputable def diagMatrix [DecidableEq ι] (H : PMRHamiltonian ι M) : Matrix ι ι ℂ :=
  Matrix.diagonal fun z ↦ (H.diagEnergy z : ℂ)

/-- The `i`-th diagonal matrix `D_i = diag(d_i(z))` (`i = 1, …, M`). -/
noncomputable def offDiagMatrix [DecidableEq ι] (H : PMRHamiltonian ι M) (i : Fin M) :
    Matrix ι ι ℂ :=
  Matrix.diagonal (H.offDiagCoeff i)

/-- The `i`-th permutation matrix `P_i` mapping `|z⟩ ↦ |σ_i z⟩`, given by `(σ_i)⁻¹.permMatrix ℂ`. -/
noncomputable def permMatrix [DecidableEq ι] (H : PMRHamiltonian ι M) (i : Fin M) :
    Matrix ι ι ℂ :=
  (H.perm i)⁻¹.permMatrix ℂ

/-- Matrix entries of `P_i`: `(P_i)_{y, z} = 1` iff `y = σ_i z`. -/
@[simp]
theorem permMatrix_apply [DecidableEq ι] (H : PMRHamiltonian ι M) (i : Fin M) (y z : ι) :
    H.permMatrix i y z = if y = H.perm i z then 1 else 0 := by
  unfold permMatrix
  by_cases h : y = H.perm i z
  · subst h
    simp [Equiv.Perm.permMatrix]
  · have h' : (H.perm i).symm y ≠ z := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [Equiv.Perm.permMatrix, h, h']

/-- Every off-diagonal permutation matrix `P_i` has zero diagonal (`fixed_point_free`). -/
theorem permMatrix_diag_eq_zero [DecidableEq ι] (H : PMRHamiltonian ι M) (i : Fin M) (z : ι) :
    H.permMatrix i z z = 0 := by
  rw [permMatrix_apply, ite_eq_right (fun h ↦ (H.fixed_point_free i z h.symm).elim)]

/-- Every permutation matrix `P_i` is unitary. -/
theorem permMatrix_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (i : Fin M) :
    H.permMatrix i ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permMatrix,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Matrix entries of `D_i P_i`: `(D_i P_i)_{y, z} = d_i(y)` if `y = σ_i z`, else `0`. -/
theorem offDiagMatrix_mul_permMatrix_apply [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (i : Fin M) (y z : ι) :
    (H.offDiagMatrix i * H.permMatrix i) y z =
      if y = H.perm i z then H.offDiagCoeff i y else 0 := by
  rw [offDiagMatrix, Matrix.diagonal_mul, permMatrix_apply]
  split_ifs <;> simp

/-- The full Hamiltonian `H = D₀ + ∑_{i=1}^M D_i P_i` (Eq. (1)). -/
noncomputable def hamiltonian [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) :
    Matrix ι ι ℂ :=
  H.diagMatrix + ∑ i : Fin M, H.offDiagMatrix i * H.permMatrix i

/-- Diagonal formula for `diagMatrix`. -/
theorem diagMatrix_eq_diagonal [DecidableEq ι] (H : PMRHamiltonian ι M) :
    H.diagMatrix = Matrix.diagonal fun z ↦ (H.diagEnergy z : ℂ) := by
  rfl

/-- Diagonal formula for `offDiagMatrix`. -/
theorem offDiagMatrix_eq_diagonal [DecidableEq ι] (H : PMRHamiltonian ι M) (i : Fin M) :
    H.offDiagMatrix i = Matrix.diagonal (H.offDiagCoeff i) := by
  rfl

/-- Expansion formula for `hamiltonian`. -/
theorem hamiltonian_eq [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) :
    H.hamiltonian = H.diagMatrix + ∑ i : Fin M, H.offDiagMatrix i * H.permMatrix i := by
  rfl

/-- The diagonal matrix `D₀` is Hermitian (since `E_z ∈ ℝ`). -/
theorem isHermitian_diagMatrix [DecidableEq ι] (H : PMRHamiltonian ι M) :
    H.diagMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun z ↦ by simp)

/-- The diagonal evolution operator `e^{-i Δt D₀}` is diagonal with entries `e^{-i Δt E_z}`. -/
theorem exp_diagMatrix_eq_diagonal [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.diagMatrix) =
      Matrix.diagonal (fun z ↦ Complex.exp (-Complex.I * (t : ℂ) * (H.diagEnergy z : ℂ))) := by
  let v : ι → ℂ := fun z ↦ -Complex.I * (t : ℂ) * (H.diagEnergy z : ℂ)
  have hsmul : (-Complex.I * (t : ℂ)) • H.diagMatrix = Matrix.diagonal v := by
    ext y z
    by_cases hyz : y = z
    · subst hyz; simp [diagMatrix, v]
    · simp [diagMatrix, hyz]
  rw [hsmul, Matrix.exp_diagonal]
  congr 1
  funext z
  have hexp_v : NormedSpace.exp v z = ∑' n : ℕ, ((n.factorial : ℚ)⁻¹ : ℚ) • (v ^ n) z := by
    rw [congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := ι → ℂ)) v]
    have hs : Summable fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • v ^ n := by
      rw [Pi.summable]
      intro w
      refine (NormedSpace.expSeries_div_summable (v w)).congr fun n ↦ ?_
      simp [Pi.smul_apply, Pi.pow_apply, Rat.smul_def, div_eq_inv_mul]
    have heval := hs.hasSum.map (AddMonoidHom.mk' (fun f : ι → ℂ ↦ f z) (fun _ _ ↦ rfl))
      (continuous_apply z)
    exact heval.tsum_eq.symm
  rw [hexp_v, Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := ℂ)) (v z)]
  refine tsum_congr fun n ↦ ?_
  simp [Pi.pow_apply]

/-- The diagonal evolution operator `e^{-i Δt D₀}` is unitary. -/
theorem exp_diagMatrix_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.diagMatrix) ∈ Matrix.unitaryGroup ι ℂ :=
  exp_neg_I_mul_hermitian_mem_unitaryGroup H.isHermitian_diagMatrix t

/-- Matrix entries of `H`: `(H)_{y, z} = E_z δ_{yz} + ∑_{i : y = σ_i z} d_i(y)`. -/
theorem hamiltonian_apply [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) (y z : ι) :
    H.hamiltonian y z =
      (if y = z then (H.diagEnergy z : ℂ) else 0) +
        ∑ i : Fin M, if y = H.perm i z then H.offDiagCoeff i y else 0 := by
  by_cases hyz : y = z
  · subst hyz
    simp only [hamiltonian, diagMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq,
      Matrix.sum_apply, offDiagMatrix_mul_permMatrix_apply, ↓reduceIte]
  · simp only [hamiltonian, diagMatrix, Matrix.add_apply, Matrix.diagonal_apply_ne _ hyz,
      Matrix.sum_apply, offDiagMatrix_mul_permMatrix_apply, hyz, ↓reduceIte]

/-! ### Existence of PMR decompositions for arbitrary finite Hermitian matrices (Section 2.1) -/

/-- Any Hermitian matrix on `Fin N` admits a Permutation Matrix Representation `H = D₀ + ∑ D_i P_i`
using the `N - 1` nontrivial cyclic-shift permutations (Section 2.1, line 93). -/
theorem exists_pmr_of_isHermitian_fin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) :
    ∃ H : PMRHamiltonian (Fin N) (N - 1), H.hamiltonian = A := by
  cases N with
  | zero =>
    refine ⟨⟨fun z ↦ z.elim0, fun _ z ↦ z.elim0, fun _ ↦ Equiv.refl _, fun _ z ↦ z.elim0⟩, ?_⟩
    ext y; exact y.elim0
  | succ n =>
    have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    let shift : Fin n → Equiv.Perm (Fin (n + 1)) := fun i ↦
      Equiv.addRight (⟨i.1 + 1, by omega⟩ : Fin (n + 1))
    have hfp : ∀ (i : Fin n) (z : Fin (n + 1)), shift i z ≠ z := by
      intro i z heq
      simp only [shift, Equiv.coe_addRight, add_eq_left] at heq
      have hv := congrArg Fin.val heq
      simp at hv
    refine ⟨{
      diagEnergy := fun z ↦ (A z z).re
      offDiagCoeff := fun i y ↦ A y ((shift i)⁻¹ y)
      perm := shift
      fixed_point_free := hfp
    }, ?_⟩
    ext y z
    rw [hamiltonian_apply]
    by_cases hyz : y = z
    · subst hyz
      have hre : ((A y y).re : ℂ) = A y y := by
        have hdiag := congrFun (congrFun hA y) y
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
        exact Complex.conj_eq_iff_re.mp hdiag
      have hsum0 : ∑ i : Fin n,
          (if y = shift i y then A y ((shift i)⁻¹ y) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          ite_eq_right (fun h ↦ (hfp i y h.symm).elim)
      rw [ite_eq_left rfl]
      dsimp only
      exact (congrArg₂ (· + ·) hre hsum0).trans (add_zero _)
    · simp only [hyz, ↓reduceIte, zero_add]
      let diff : Fin (n + 1) := y - z
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hyz
      have hdiff_pos : 0 < diff.1 := Nat.pos_of_ne_zero (fun h ↦ hdiff_ne (Fin.ext h))
      let i₀ : Fin n := ⟨diff.1 - 1, by omega⟩
      have hi₀_eq : y = shift i₀ z := by
        have hmk : (⟨i₀.1 + 1, by omega⟩ : Fin (n + 1)) = diff := by
          ext; simp only [i₀]; omega
        simp only [shift, Equiv.coe_addRight, hmk, diff, add_sub_cancel]
      refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
      · intro i _ hne
        refine ite_eq_right fun heq ↦ False.elim (hne ?_)
        have h1 : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = (⟨i₀.1 + 1, by omega⟩ : Fin (n + 1)) := by
          have : z + ⟨i.1 + 1, by omega⟩ = z + ⟨i₀.1 + 1, by omega⟩ := by
            simpa [shift] using heq.symm.trans hi₀_eq
          exact add_left_cancel this
        ext
        have := congrArg Fin.val h1
        simp only at this
        omega
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
      · rw [ite_eq_left hi₀_eq]
        have hinv : (shift i₀)⁻¹ y = z := by
          rw [hi₀_eq, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        rw [hinv]

/-- Any Hermitian matrix on an `n`-qubit system (`Fin n → Bool`) admits a Permutation Matrix
Representation using the `2^n - 1` nontrivial Pauli-`X` string permutations `X^a` (`a ≠ 0`)
(Section 2.1, line 93). -/
theorem exists_pmr_of_isHermitian_qubits {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA : A.IsHermitian) :
    ∃ H : PMRHamiltonian (Fin n → Bool) (2 ^ n - 1),
      H.hamiltonian = A ∧
        ∀ i : Fin (2 ^ n - 1), ∃ a : Fin n → Bool, a ≠ 0 ∧
          H.permMatrix i = Cslib.Quantum.pauliXPow a := by
  let nzType := {a : Fin n → Bool // a ≠ 0}
  have hcard : Fintype.card nzType = 2 ^ n - 1 := by
    have hfull : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    have hzero : Fintype.card {a : Fin n → Bool // a = 0} = 1 :=
      Fintype.card_unique
    rw [Fintype.card_subtype_compl, hfull, hzero]
  let e : Fin (2 ^ n - 1) ≃ nzType := (Fintype.equivFinOfCardEq hcard).symm
  let σ : Fin (2 ^ n - 1) → Equiv.Perm (Fin n → Bool) := fun i ↦ Equiv.addRight (e i).1
  have hfp : ∀ i z, σ i z ≠ z := by
    intro i z heq
    have h0 : (e i).1 = 0 := by
      have : z + (e i).1 = z + 0 := by simpa [σ] using heq
      exact add_left_cancel this
    exact (e i).2 h0
  refine ⟨{
    diagEnergy := fun z ↦ (A z z).re
    offDiagCoeff := fun i y ↦ A y (y + (e i).1)
    perm := σ
    fixed_point_free := hfp
  }, ?_, ?_⟩
  · ext y z
    rw [hamiltonian_apply]
    by_cases hyz : y = z
    · subst hyz
      have hre : ((A y y).re : ℂ) = A y y := by
        have hdiag := congrFun (congrFun hA y) y
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
        exact Complex.conj_eq_iff_re.mp hdiag
      have hsum0 : ∑ i : Fin (2 ^ n - 1),
          (if y = σ i y then A y (y + (e i).1) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun h ↦ (hfp i y h.symm).elim)
      simp [hre, hsum0]
    · simp only [hyz, ↓reduceIte, zero_add]
      let a : Fin n → Bool := y + z
      have hself : ∀ u : Fin n → Bool, u + u = 0 := fun u ↦ by
        funext k; simp only [Pi.add_apply, Pi.zero_apply]; cases u k <;> rfl
      have ha : a ≠ 0 := by
        intro h0
        apply hyz
        calc
          y = y + (z + z) := by rw [hself z, add_zero]
          _ = a + z := by rw [add_assoc]
          _ = z := by rw [h0, zero_add]
      let i₀ : Fin (2 ^ n - 1) := e.symm ⟨a, ha⟩
      have hi₀_val : (e i₀).1 = a := by simp [i₀]
      have hi₀_eq : y = σ i₀ z := by
        simp only [σ, Equiv.coe_addRight, hi₀_val]
        calc
          y = y + (z + z) := by rw [hself z, add_zero]
          _ = a + z := by rw [add_assoc]
          _ = z + a := add_comm a z
      refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
      · intro i _ hne
        refine ite_eq_right fun heq ↦ False.elim (hne ?_)
        have heq_a : (e i).1 = a := by
          have : z + (e i).1 = z + a := by simpa [σ, hi₀_val] using heq.symm.trans hi₀_eq
          exact add_left_cancel this
        apply e.injective
        exact Subtype.ext (heq_a.trans hi₀_val.symm)
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
      · rw [ite_eq_left hi₀_eq, hi₀_val]
        have hya : y + a = z := by
          dsimp only [a]; rw [← add_assoc, hself y, zero_add]
        rw [hya]
  · intro i
    refine ⟨(e i).1, (e i).2, ?_⟩
    ext y z
    rw [permMatrix_apply, Cslib.Quantum.pauliXPow_apply]
    have hself : ∀ u : Fin n → Bool, u + u = 0 := fun u ↦ by
      funext k; simp only [Pi.add_apply, Pi.zero_apply]; cases u k <;> rfl
    have hiff : y = σ i z ↔ z = y + (e i).1 := by
      simp only [σ, Equiv.coe_addRight]
      constructor
      · rintro rfl; rw [add_assoc, hself, add_zero]
      · rintro rfl; rw [add_assoc, hself, add_zero]
    exact if_congr hiff rfl rfl

/-! ### Permutation sequences, basis walks, and exact power expansion of `H^n` -/

/-- Composed permutation `σ_{i_q} ∘ ⋯ ∘ σ_{i_1}` associated with an index tuple
`seq : Fin q → Fin M`. -/
def permSeq (H : PMRHamiltonian ι M) : ∀ {q : ℕ}, (Fin q → Fin M) → Equiv.Perm ι
  | 0, _ => 1
  | _ + 1, seq => H.perm (seq (Fin.last _)) * H.permSeq (seq ∘ Fin.castSucc)

/-- Empty sequence gives the identity permutation. -/
@[simp]
theorem permSeq_zero (H : PMRHamiltonian ι M) (seq : Fin 0 → Fin M) :
    H.permSeq seq = 1 := by
  rfl

/-- Appending one index to a permutation sequence composes on the left. -/
theorem permSeq_succ (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin (q + 1) → Fin M) :
    H.permSeq seq = H.perm (seq (Fin.last q)) * H.permSeq (seq ∘ Fin.castSucc) := by
  rfl

/-- Product permutation matrix `P_{i_q} ⋯ P_{i_1}` corresponding to `seq : Fin q → Fin M`. -/
noncomputable def permSeqMatrix [DecidableEq ι] (H : PMRHamiltonian ι M) {q : ℕ}
    (seq : Fin q → Fin M) : Matrix ι ι ℂ :=
  (H.permSeq seq)⁻¹.permMatrix ℂ

/-- Matrix entries of `P_{i_q} ⋯ P_{i_1}`. -/
@[simp]
theorem permSeqMatrix_apply [DecidableEq ι] (H : PMRHamiltonian ι M) {q : ℕ}
    (seq : Fin q → Fin M) (y z : ι) :
    H.permSeqMatrix seq y z = if y = H.permSeq seq z then 1 else 0 := by
  unfold permSeqMatrix
  by_cases h : y = H.permSeq seq z
  · subst h
    simp [Equiv.Perm.permMatrix]
  · have h' : (H.permSeq seq).symm y ≠ z := fun heq ↦ h (by rw [← heq, Equiv.apply_symm_apply])
    simp [Equiv.Perm.permMatrix, h, h']

/-- Every sequence permutation matrix `P_{i_q}` is unitary. -/
theorem permSeqMatrix_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    {q : ℕ} (seq : Fin q → Fin M) :
    H.permSeqMatrix seq ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permSeqMatrix,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Intermediate basis state `z_j = P_{i_j} ⋯ P_{i_1} |z⟩` along the walk generated by `seq`
from initial basis state `z` (Section 2.2, line 111). -/
def walkState (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι)
    (j : Fin (q + 1)) : ι :=
  H.permSeq (fun k : Fin j.1 ↦ seq ⟨k.1, by omega⟩) z

/-- Initial state of the walk is `z`. -/
@[simp]
theorem walkState_zero (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι) :
    H.walkState seq z 0 = z := by
  simp [walkState]

/-- Final state of the walk equals `permSeq H seq z`. -/
@[simp]
theorem walkState_last (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι) :
    H.walkState seq z (Fin.last q) = H.permSeq seq z := by
  unfold walkState
  congr 1

/-- Congruence lemma for `permSeq` across equal-length sequence casts. -/
theorem permSeq_congr (H : PMRHamiltonian ι M) {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (seq₁ : Fin q₁ → Fin M) (seq₂ : Fin q₂ → Fin M)
    (h : ∀ k : Fin q₁, seq₁ k = seq₂ ⟨k.1, hq ▸ k.2⟩) :
    H.permSeq seq₁ = H.permSeq seq₂ := by
  subst hq
  have : seq₁ = seq₂ := funext h
  rw [this]

/-- Step recurrence for `walkState`: `z_{j+1} = σ_{i_{j+1}}(z_j)`. -/
theorem walkState_succ (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι)
    (j : Fin q) :
    H.walkState seq z j.succ = H.perm (seq j) (H.walkState seq z j.castSucc) := by
  unfold walkState
  have h1 : H.permSeq (fun k : Fin j.succ.1 ↦ seq ⟨k.1, by omega⟩) =
      H.permSeq (fun k : Fin (j.1 + 1) ↦ seq ⟨k.1, by omega⟩) :=
    H.permSeq_congr (Fin.val_succ j) _ _ fun _ ↦ rfl
  rw [h1, permSeq_succ, Equiv.Perm.mul_apply]
  congr 1

/-- Prefix compatibility of `walkState` when extending `seq` by one step. -/
theorem walkState_castSucc (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin (q + 1) → Fin M) (z : ι)
    (j : Fin (q + 1)) :
    H.walkState seq z j.castSucc = H.walkState (seq ∘ Fin.castSucc) z j := by
  rfl

/-- Sequence of diagonal energies `(E_{z_0}, E_{z_1}, …, E_{z_q})` along a walk (Section 2.2). -/
def walkEnergies (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι) :
    Fin (q + 1) → ℝ :=
  fun j ↦ H.diagEnergy (H.walkState seq z j)

/-- Sequence of diagonal energy differences `(ΔE_{z_0}, …, ΔE_{z_q})` with
`ΔE_{z_j} = E_{z_j} - E_z` (Eq. (9), line 138). -/
def walkEnergyDiffs (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι) :
    Fin (q + 1) → ℝ :=
  fun j ↦ H.diagEnergy (H.walkState seq z j) - H.diagEnergy z

/-- Entrywise formula for `walkEnergyDiffs`. -/
theorem walkEnergyDiffs_apply (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M)
    (z : ι) (j : Fin (q + 1)) :
    H.walkEnergyDiffs seq z j = H.diagEnergy (H.walkState seq z j) - H.diagEnergy z := by
  rfl

/-- Initial energy difference is `0`. -/
@[simp]
theorem walkEnergyDiffs_zero (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι) :
    H.walkEnergyDiffs seq z 0 = 0 := by
  simp [walkEnergyDiffs]

/-- Product of off-diagonal hopping strengths `d_{i_q}(z) = ∏_{j=1}^q d_{i_j}(z_j)` (Eq. (4)). -/
def hoppingProd (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin q → Fin M) (z : ι) : ℂ :=
  ∏ j : Fin q, H.offDiagCoeff (seq j) (H.walkState seq z j.succ)

/-- Empty sequence hopping product is `1`. -/
@[simp]
theorem hoppingProd_zero (H : PMRHamiltonian ι M) (seq : Fin 0 → Fin M) (z : ι) :
    H.hoppingProd seq z = 1 := by
  simp [hoppingProd]

/-- Step recurrence for `hoppingProd` on `Fin (q + 1) → Fin M`. -/
theorem hoppingProd_succ (H : PMRHamiltonian ι M) {q : ℕ} (seq : Fin (q + 1) → Fin M) (z : ι) :
    H.hoppingProd seq z =
      H.hoppingProd (seq ∘ Fin.castSucc) z *
        H.offDiagCoeff (seq (Fin.last q)) (H.permSeq seq z) := by
  unfold hoppingProd
  rw [Fin.prod_univ_castSucc, Fin.succ_last, walkState_last]
  congr 1

/-- Exact finite-order off-diagonal expansion of `H^n` (Section 2.2, step between Eqs. (2) and (3)):
`(H^n)_{y, z} = ∑_{q=0}^n ∑_{seq : Fin q → Fin M} d_{seq}(z) · (P_{seq})_{y, z} ·
h_{n - q}(E_{z_0}, …, E_{z_q})`. -/
theorem hamiltonian_pow_apply [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) :
    ∀ (n : ℕ) (y z : ι),
      (H.hamiltonian ^ n) y z =
        ∑ q ∈ Finset.range (n + 1),
          ∑ seq : Fin q → Fin M,
            H.hoppingProd seq z * H.permSeqMatrix seq y z *
              completeHomog q (n - q) (fun j ↦ (H.walkEnergies seq z j : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro y z
    rw [pow_zero, Finset.sum_range_one]
    simp only [Matrix.one_apply, Nat.sub_zero, completeHomog_zero_deg, mul_one,
      Fintype.sum_unique, hoppingProd_zero, one_mul, permSeqMatrix_apply, permSeq_zero,
      Equiv.Perm.coe_one, id_eq]
  | succ n ih =>
    intro y z
    rw [pow_succ', Matrix.mul_apply]
    -- Split `H y w = (diagMatrix y w) + ∑ i, (offDiagMatrix i * permMatrix i) y w`.
    have hsplit :
        ∑ w : ι, H.hamiltonian y w * (H.hamiltonian ^ n) w z =
          (H.diagEnergy y : ℂ) * (H.hamiltonian ^ n) y z +
            ∑ i : Fin M, H.offDiagCoeff i y * (H.hamiltonian ^ n) ((H.perm i)⁻¹ y) z := by
      simp_rw [hamiltonian_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single y]
        · simp
        · intro w _ hwy; simp [Ne.symm hwy]
        · intro hnot; exact (hnot (Finset.mem_univ y)).elim
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single ((H.perm i)⁻¹ y)]
        · simp
        · intro w _ hw
          have hne : y ≠ H.perm i w := fun h ↦
            hw (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsplit, ih y z]
    -- Term 1: multiply each `(q, seq)` term by `E_y = E_{z_q}`.
    have hterm1 :
        (H.diagEnergy y : ℂ) *
            ∑ q ∈ Finset.range (n + 1), ∑ seq : Fin q → Fin M,
              H.hoppingProd seq z * H.permSeqMatrix seq y z *
                completeHomog q (n - q) (fun j ↦ (H.walkEnergies seq z j : ℂ)) =
          ∑ q ∈ Finset.range (n + 1), ∑ seq : Fin q → Fin M,
            H.hoppingProd seq z * H.permSeqMatrix seq y z *
              ((H.walkEnergies seq z (Fin.last q) : ℂ) *
                completeHomog q (n - q) (fun j ↦ (H.walkEnergies seq z j : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun seq _ ↦ ?_
      by_cases hy : y = H.permSeq seq z
      · rw [permSeqMatrix_apply, ite_eq_left hy, mul_one]
        have hlast : H.walkEnergies seq z (Fin.last q) = H.diagEnergy y := by
          simp [walkEnergies, hy]
        rw [hlast]; ring
      · rw [permSeqMatrix_apply, ite_eq_right hy]; ring
    -- Term 2: shift `q` to `q + 1` by combining `(seq, i)` into `Fin.snoc seq i`.
    have hterm2 :
        ∑ i : Fin M, H.offDiagCoeff i y * (H.hamiltonian ^ n) ((H.perm i)⁻¹ y) z =
          ∑ q ∈ Finset.range (n + 1), ∑ seq : Fin (q + 1) → Fin M,
            H.hoppingProd seq z * H.permSeqMatrix seq y z *
              completeHomog q (n - q) (fun j ↦ (H.walkEnergies (seq ∘ Fin.castSucc) z j : ℂ)) := by
      simp_rw [ih _ z, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      -- Bijection `(Fin M × (Fin q → Fin M)) ≃ (Fin (q + 1) → Fin M)` via `Fin.snoc`.
      let eSnoc : (Fin M × (Fin q → Fin M)) ≃ (Fin (q + 1) → Fin M) :=
        { toFun := fun p ↦ Fin.snoc p.2 p.1
          invFun := fun seq ↦ (seq (Fin.last q), seq ∘ Fin.castSucc)
          left_inv := fun ⟨i, seq⟩ ↦ by
            ext
            · simp [Fin.snoc_last]
            · simp [Function.comp_apply, Fin.snoc_castSucc]
          right_inv := fun seq ↦ by
            funext j
            refine Fin.lastCases ?_ ?_ j
            · simp [Fin.snoc_last]
            · intro k; simp [Fin.snoc_castSucc] }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eSnoc _ _ fun ⟨i, seq⟩ ↦ ?_
      set seq' : Fin (q + 1) → Fin M := eSnoc (i, seq)
      have hcast : seq' ∘ Fin.castSucc = seq := by
        funext k; simp [seq', eSnoc, Fin.snoc_castSucc]
      have hlast : seq' (Fin.last q) = i := by simp [seq', eSnoc, Fin.snoc_last]
      have hperm_iff : (H.perm i)⁻¹ y = H.permSeq seq z ↔ y = H.permSeq seq' z := by
        rw [permSeq_succ, hlast, hcast, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_eq]
      rw [hoppingProd_succ, hcast, hlast, permSeqMatrix_apply, permSeqMatrix_apply]
      by_cases hy : y = H.permSeq seq' z
      · have hy' : (H.perm i)⁻¹ y = H.permSeq seq z := hperm_iff.mpr hy
        rw [ite_eq_left hy, ite_eq_left hy', ← hy]
        ring
      · have hy' : (H.perm i)⁻¹ y ≠ H.permSeq seq z := fun h ↦ hy (hperm_iff.mp h)
        rw [ite_eq_right hy, ite_eq_right hy']
        ring
    rw [hterm1, hterm2]
    -- Combine Term 1 (`q ∈ 0..n`) and Term 2 (`q' = q + 1 ∈ 1..n+1`) into `∑ q ∈ 0..n+1`.
    rw [Finset.sum_range_succ' (f := fun q ↦ ∑ seq : Fin q → Fin M,
      H.hoppingProd seq z * H.permSeqMatrix seq y z *
        ((H.walkEnergies seq z (Fin.last q) : ℂ) *
          completeHomog q (n - q) (fun j ↦ (H.walkEnergies seq z j : ℂ)))) n]
    rw [Finset.sum_range_succ (f := fun q ↦ ∑ seq : Fin (q + 1) → Fin M,
      H.hoppingProd seq z * H.permSeqMatrix seq y z *
        completeHomog q (n - q) (fun j ↦ (H.walkEnergies (seq ∘ Fin.castSucc) z j : ℂ))) n]
    rw [Finset.sum_range_succ' (f := fun q ↦ ∑ seq : Fin q → Fin M,
      H.hoppingProd seq z * H.permSeqMatrix seq y z *
        completeHomog q (n + 1 - q) (fun j ↦ (H.walkEnergies seq z j : ℂ))) (n + 1)]
    rw [Finset.sum_range_succ (f := fun q ↦ ∑ seq : Fin (q + 1) → Fin M,
      H.hoppingProd seq z * H.permSeqMatrix seq y z *
        completeHomog (q + 1) (n + 1 - (q + 1))
          (fun j ↦ (H.walkEnergies seq z j : ℂ))) n]
    -- Match the `q = 0` term, the `q = n + 1` term, and the middle `1 ≤ q ≤ n` terms.
    have h0 :
        (∑ seq : Fin 0 → Fin M,
          H.hoppingProd seq z * H.permSeqMatrix seq y z *
            ((H.walkEnergies seq z (Fin.last 0) : ℂ) *
              completeHomog 0 (n - 0) (fun j ↦ (H.walkEnergies seq z j : ℂ)))) =
        ∑ seq : Fin 0 → Fin M,
          H.hoppingProd seq z * H.permSeqMatrix seq y z *
            completeHomog 0 (n + 1 - 0) (fun j ↦ (H.walkEnergies seq z j : ℂ)) := by
      refine Finset.sum_congr rfl fun seq _ ↦ ?_
      simp [completeHomog_zero_idx, pow_succ']
    have htop :
        (∑ seq : Fin (n + 1) → Fin M,
          H.hoppingProd seq z * H.permSeqMatrix seq y z *
            completeHomog n (n - n) (fun j ↦ (H.walkEnergies (seq ∘ Fin.castSucc) z j : ℂ))) =
        ∑ seq : Fin (n + 1) → Fin M,
          H.hoppingProd seq z * H.permSeqMatrix seq y z *
            completeHomog (n + 1) (n + 1 - (n + 1))
              (fun j ↦ (H.walkEnergies seq z j : ℂ)) := by
      refine Finset.sum_congr rfl fun seq _ ↦ ?_
      simp
    have hmid :
        (∑ q ∈ Finset.range n,
          ((∑ seq : Fin (q + 1) → Fin M,
            H.hoppingProd seq z * H.permSeqMatrix seq y z *
              ((H.walkEnergies seq z (Fin.last (q + 1)) : ℂ) *
                completeHomog (q + 1) (n - (q + 1))
                  (fun j ↦ (H.walkEnergies seq z j : ℂ)))) +
          ∑ seq : Fin (q + 1) → Fin M,
            H.hoppingProd seq z * H.permSeqMatrix seq y z *
              completeHomog q (n - q)
                (fun j ↦ (H.walkEnergies (seq ∘ Fin.castSucc) z j : ℂ)))) =
        ∑ q ∈ Finset.range n, ∑ seq : Fin (q + 1) → Fin M,
          H.hoppingProd seq z * H.permSeqMatrix seq y z *
            completeHomog (q + 1) (n + 1 - (q + 1))
              (fun j ↦ (H.walkEnergies seq z j : ℂ)) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqn : q < n := Finset.mem_range.mp hq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun seq _ ↦ ?_
      rw [← mul_add]
      congr 1
      have hsub : n - q = (n - (q + 1)) + 1 := by omega
      have hsub2 : n + 1 - (q + 1) = (n - (q + 1)) + 1 := by omega
      have hcomp : (fun j : Fin (q + 1) ↦ (H.walkEnergies (seq ∘ Fin.castSucc) z j : ℂ)) =
          (fun j : Fin (q + 2) ↦ (H.walkEnergies seq z j : ℂ)) ∘ Fin.castSucc := by
        funext j; rfl
      rw [hsub, hsub2, hcomp, completeHomog_succ_deg, add_comm]
    rw [← h0, ← htop, ← hmid, Finset.sum_add_distrib]
    ring

/-! ### Off-diagonal series expansion of `e^{-i H t}` and decoupling `U = U_od e^{-i Δt D₀}` -/

/-- Order-`q` off-diagonal matrix term in the expansion of `U_od(t)`:
`(offDiagTerm H t q)_{y, z} = ∑_{seq : Fin q → Fin M} e^{-i t [ΔE_{z_0}, …, ΔE_{z_q}]} ·
d_{seq}(z) · (P_{seq})_{y, z}`. -/
noncomputable def offDiagTerm [DecidableEq ι] (H : PMRHamiltonian ι M) (t : ℝ) (q : ℕ) :
    Matrix ι ι ℂ :=
  fun y z ↦
    ∑ seq : Fin q → Fin M,
      expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ (H.walkEnergyDiffs seq z j : ℂ)) *
        H.hoppingProd seq z * H.permSeqMatrix seq y z

/-- Order-`0` off-diagonal matrix term is the identity matrix `1`. -/
@[simp]
theorem offDiagTerm_zero [DecidableEq ι] (H : PMRHamiltonian ι M) (t : ℝ) :
    H.offDiagTerm t 0 = 1 := by
  ext y z
  simp [offDiagTerm, Matrix.one_apply]

/-- Order-`q` full matrix term `∑_{seq} e^{-i t [E_{z_0}, …, E_{z_q}]} d_{seq}(z) P_{seq}`
in the expansion of `e^{-i H t}` (Eq. (7)). -/
noncomputable def fullOrderTerm [DecidableEq ι] (H : PMRHamiltonian ι M) (t : ℝ) (q : ℕ) :
    Matrix ι ι ℂ :=
  fun y z ↦
    ∑ seq : Fin q → Fin M,
      expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ (H.walkEnergies seq z j : ℂ)) *
        H.hoppingProd seq z * H.permSeqMatrix seq y z

/-- Factoring out the diagonal phase `e^{-i t E_z}` at each order `q`:
`fullOrderTerm H t q = offDiagTerm H t q * e^{-i t D₀}` (Eq. (9)–(10)). -/
theorem fullOrderTerm_eq_offDiagTerm_mul_exp_diag [Fintype ι] [DecidableEq ι]
    (H : PMRHamiltonian ι M) (t : ℝ) (q : ℕ) :
    H.fullOrderTerm t q =
      H.offDiagTerm t q * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.diagMatrix) := by
  rw [exp_diagMatrix_eq_diagonal]
  ext y z
  rw [Matrix.mul_diagonal]
  simp only [fullOrderTerm, offDiagTerm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  have hshift := expDividedDiff_sub_const t (H.diagEnergy z) (H.walkEnergies seq z)
  have hdiff : (fun j ↦ ((H.walkEnergies seq z j - H.diagEnergy z : ℝ) : ℂ)) =
      fun j ↦ (H.walkEnergyDiffs seq z j : ℂ) := rfl
  rw [hshift, hdiff]
  ring

/-- Entrywise norm bound on `offDiagTerm H t q` given max-norm bounds `Γ_i ≥ ‖D_i‖_max`:
`‖(offDiagTerm H t q)_{y, z}‖ ≤ (|t| · ∑_i Γ_i)^q / q!`. -/
theorem norm_offDiagTerm_apply_le [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    {Γ : Fin M → ℝ} (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i)
    (t : ℝ) (q : ℕ) (y z : ι) :
    ‖H.offDiagTerm t q y z‖ ≤ (|t| * ∑ i : Fin M, Γ i) ^ q / (q.factorial : ℝ) := by
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  have hcoeff : ∀ i w, ‖H.offDiagCoeff i w‖ ≤ Γ i := fun i w ↦
    (matrixMaxNorm_diagonal_le_iff (hΓ_nn i)).mp (hΓ i) w
  have hhop : ∀ seq : Fin q → Fin M, ‖H.hoppingProd seq z‖ ≤ ∏ j : Fin q, Γ (seq j) := by
    intro seq
    rw [hoppingProd, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hcoeff (seq j) _)
  have hperm_le : ∀ seq : Fin q → Fin M, ‖H.permSeqMatrix seq y z‖ ≤ 1 := by
    intro seq
    rw [permSeqMatrix_apply]
    split_ifs <;> simp
  calc
    ‖H.offDiagTerm t q y z‖
      ≤ ∑ seq : Fin q → Fin M,
          ‖expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ (H.walkEnergyDiffs seq z j : ℂ)) *
            H.hoppingProd seq z * H.permSeqMatrix seq y z‖ := norm_sum_le _ _
    _ ≤ ∑ seq : Fin q → Fin M,
          (|t| ^ q / (q.factorial : ℝ)) * (∏ j : Fin q, Γ (seq j)) := by
        refine Finset.sum_le_sum fun seq _ ↦ ?_
        rw [norm_mul, norm_mul]
        have h1 := norm_expDividedDiff_le t (H.walkEnergyDiffs seq z)
        have h2 := hhop seq
        have h3 := hperm_le seq
        calc
          ‖expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ (H.walkEnergyDiffs seq z j : ℂ))‖ *
              ‖H.hoppingProd seq z‖ * ‖H.permSeqMatrix seq y z‖
            ≤ (|t| ^ q / (q.factorial : ℝ)) * (∏ j : Fin q, Γ (seq j)) * 1 := by
              refine mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
                (norm_nonneg _) (mul_nonneg (by positivity)
                  (Finset.prod_nonneg fun _ _ ↦ hΓ_nn _))
          _ = (|t| ^ q / (q.factorial : ℝ)) * (∏ j : Fin q, Γ (seq j)) := mul_one _
    _ = (|t| ^ q / (q.factorial : ℝ)) * ∑ seq : Fin q → Fin M, ∏ j : Fin q, Γ (seq j) := by
        rw [← Finset.mul_sum]
    _ = (|t| ^ q / (q.factorial : ℝ)) * (∑ i : Fin M, Γ i) ^ q := by
        rw [← Fintype.prod_sum (fun (_ : Fin q) (i : Fin M) ↦ Γ i)]
        simp [Finset.prod_const]
    _ = (|t| * ∑ i : Fin M, Γ i) ^ q / (q.factorial : ℝ) := by rw [mul_pow]; ring

/-- Entrywise summability of the off-diagonal series `∑_q (offDiagTerm H t q)_{y, z}`. -/
theorem summable_offDiagTerm_apply [Finite ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (t : ℝ) (y z : ι) :
    Summable fun q : ℕ ↦ H.offDiagTerm t q y z := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let Γ : Fin M → ℝ := fun i ↦ matrixMaxNorm (H.offDiagMatrix i)
  refine Summable.of_norm_bounded
    (g := fun q : ℕ ↦ (|t| * ∑ i : Fin M, Γ i) ^ q / (q.factorial : ℝ))
    (Real.summable_pow_div_factorial _)
    (fun q ↦ norm_offDiagTerm_apply_le H (fun _ ↦ le_rfl) t q y z)

/-- The off-diagonal evolution operator `U_od(t) = ∑_{q=0}^∞ offDiagTerm H t q` (Eq. (10)). -/
noncomputable def offDiagEvol [DecidableEq ι] (H : PMRHamiltonian ι M) (t : ℝ) : Matrix ι ι ℂ :=
  fun y z ↦ ∑' q : ℕ, H.offDiagTerm t q y z

/-- Entrywise series formula for `offDiagEvol`. -/
theorem offDiagEvol_apply [DecidableEq ι] (H : PMRHamiltonian ι M) (t : ℝ) (y z : ι) :
    H.offDiagEvol t y z = ∑' q : ℕ, H.offDiagTerm t q y z := by
  rfl

/-- Exact off-diagonal series expansion of the time-evolution operator `e^{-i H t}`
(Section 2.2, Eqs. (3)–(8)):
`(e^{-i H t})_{y, z} = ∑'_{q : ℕ} ∑_{seq : Fin q → Fin M} e^{-i t [E_{z_0}, …, E_{z_q}]} ·
d_{seq}(z) · (P_{seq})_{y, z}`. -/
theorem exp_neg_I_mul_hamiltonian_apply [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (t : ℝ) (y z : ι) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.hamiltonian) y z =
      ∑' q : ℕ, H.fullOrderTerm t q y z := by
  -- Express `(exp ((-i t) • H)) y z` as `∑' n, ((-i t)^n / n!) * (H^n) y z`.
  have hexp_entry :
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.hamiltonian) y z =
        ∑' n : ℕ, ((-Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) * (H.hamiltonian ^ n) y z := by
    let A : Matrix ι ι ℂ := (-Complex.I * (t : ℂ)) • H.hamiltonian
    let C : ℝ := max 1 ((Fintype.card ι : ℝ) * matrixMaxNorm A)
    have hC_ge : 1 ≤ C := le_max_left _ _
    have hC_nn : 0 ≤ C := zero_le_one.trans hC_ge
    have hpow_le : ∀ (n : ℕ) (a b : ι), ‖(A ^ n) a b‖ ≤ C ^ n := by
      intro n
      induction n with
      | zero =>
        intro a b
        rw [pow_zero, pow_zero, Matrix.one_apply]
        split_ifs <;> simp
      | succ n ih =>
        intro a b
        rw [pow_succ', Matrix.mul_apply, pow_succ']
        calc
          ‖∑ w : ι, A a w * (A ^ n) w b‖
            ≤ ∑ w : ι, ‖A a w * (A ^ n) w b‖ := norm_sum_le _ _
          _ ≤ ∑ _w : ι, matrixMaxNorm A * C ^ n := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul (norm_apply_le_matrixMaxNorm A a w) (ih w b)
                (norm_nonneg _) (matrixMaxNorm_nonneg A)
          _ = ((Fintype.card ι : ℝ) * matrixMaxNorm A) * C ^ n := by
              simp [Finset.sum_const, mul_assoc]
          _ ≤ C * C ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hC_nn n)
    have hs_entry : ∀ a b : ι,
        Summable fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • (A ^ n) a b := fun a b ↦ by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial C) fun n ↦ ?_
      rw [Rat.smul_def, norm_mul, Rat.cast_inv, Rat.cast_natCast, norm_inv,
        Complex.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hpow_le n a b) (by positivity)
    have hs_row : ∀ a : ι, Summable fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • (A ^ n) a := fun a ↦
      Pi.summable.mpr fun b ↦ hs_entry a b
    have hs_mat : Summable fun n : ℕ ↦ ((n.factorial : ℚ)⁻¹ : ℚ) • A ^ n :=
      Pi.summable.mpr hs_row
    have htsum : NormedSpace.exp A y z =
        ∑' n : ℕ, ((n.factorial : ℚ)⁻¹ : ℚ) • (A ^ n) y z := by
      have h1 := congrFun (congrFun
        (congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix ι ι ℂ)) A) y) z
      have hcont : Continuous (fun B : Matrix ι ι ℂ ↦ B y z) :=
        (continuous_apply z).comp (continuous_apply y)
      have heval := hs_mat.hasSum.map
        (AddMonoidHom.mk' (fun B : Matrix ι ι ℂ ↦ B y z) (fun _ _ ↦ rfl)) hcont
      rw [h1]
      exact heval.tsum_eq.symm
    rw [show NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.hamiltonian) y z = NormedSpace.exp A y z
      from rfl, htsum]
    refine tsum_congr fun n ↦ ?_
    simp only [A, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, smul_pow, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hexp_entry]
  -- Define the 2D summand `F (q, m)` with `n = q + m` and apply Fubini (`tsum_sigma'`).
  let F : ℕ × ℕ → ℂ := fun p ↦
    ((-Complex.I * (t : ℂ)) ^ (p.1 + p.2) / ((p.1 + p.2).factorial : ℂ)) *
      ∑ seq : Fin p.1 → Fin M,
        H.hoppingProd seq z * H.permSeqMatrix seq y z *
          completeHomog p.1 p.2 (fun j ↦ (H.walkEnergies seq z j : ℂ))
  let Γ : ℝ := ∑ i : Fin M, matrixMaxNorm (H.offDiagMatrix i)
  let Emax : ℝ := ∑ w : ι, |H.diagEnergy w|
  have hΓ_nn : 0 ≤ Γ := Finset.sum_nonneg fun _ _ ↦ matrixMaxNorm_nonneg _
  have hEmax_nn : 0 ≤ Emax := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hF_bound : ∀ p : ℕ × ℕ,
      ‖F p‖ ≤ ((|t| * Γ) ^ p.1 / (p.1.factorial : ℝ)) *
        ((|t| * Emax) ^ p.2 / (p.2.factorial : ℝ)) := by
    intro ⟨q, m⟩
    dsimp only [F]
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have hsum_le :
        ‖∑ seq : Fin q → Fin M,
            H.hoppingProd seq z * H.permSeqMatrix seq y z *
              completeHomog q m (fun j ↦ (H.walkEnergies seq z j : ℂ))‖ ≤
          ((m + q).choose q : ℝ) * Emax ^ m * Γ ^ q := by
      calc
        ‖∑ seq : Fin q → Fin M, _‖
          ≤ ∑ seq : Fin q → Fin M,
              ‖H.hoppingProd seq z * H.permSeqMatrix seq y z *
                completeHomog q m (fun j ↦ (H.walkEnergies seq z j : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ seq : Fin q → Fin M,
              (∏ j : Fin q, matrixMaxNorm (H.offDiagMatrix (seq j))) *
                (((m + q).choose q : ℝ) * Emax ^ m) := by
            refine Finset.sum_le_sum fun seq _ ↦ ?_
            rw [norm_mul, norm_mul]
            have hhop : ‖H.hoppingProd seq z‖ ≤
                ∏ j : Fin q, matrixMaxNorm (H.offDiagMatrix (seq j)) := by
              rw [hoppingProd, norm_prod]
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
              exact (matrixMaxNorm_diagonal_le_iff (matrixMaxNorm_nonneg _)).mp le_rfl _
            have hperm : ‖H.permSeqMatrix seq y z‖ ≤ 1 := by
              rw [permSeqMatrix_apply]; split_ifs <;> simp
            have hch : ‖completeHomog q m (fun j ↦ (H.walkEnergies seq z j : ℂ))‖ ≤
                ((m + q).choose q : ℝ) * Emax ^ m := by
              refine norm_completeHomog_le q m _ hEmax_nn fun j ↦ ?_
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact Finset.single_le_sum (f := fun w ↦ |H.diagEnergy w|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
            have h12 : ‖H.hoppingProd seq z‖ * ‖H.permSeqMatrix seq y z‖ ≤
                ∏ j : Fin q, matrixMaxNorm (H.offDiagMatrix (seq j)) := by
              calc
                ‖H.hoppingProd seq z‖ * ‖H.permSeqMatrix seq y z‖
                  ≤ (∏ j : Fin q, matrixMaxNorm (H.offDiagMatrix (seq j))) * 1 :=
                    mul_le_mul hhop hperm (norm_nonneg _)
                      (Finset.prod_nonneg fun _ _ ↦ matrixMaxNorm_nonneg _)
                _ = ∏ j : Fin q, matrixMaxNorm (H.offDiagMatrix (seq j)) := mul_one _
            exact mul_le_mul h12 hch (norm_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ matrixMaxNorm_nonneg _)
        _ = (∑ seq : Fin q → Fin M, ∏ j : Fin q, matrixMaxNorm (H.offDiagMatrix (seq j))) *
              (((m + q).choose q : ℝ) * Emax ^ m) := (Finset.sum_mul _ _ _).symm
        _ = ((m + q).choose q : ℝ) * Emax ^ m * Γ ^ q := by
            rw [← Fintype.prod_sum (fun (_ : Fin q) (i : Fin M) ↦
              matrixMaxNorm (H.offDiagMatrix i))]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Γ]
            ring
    have hfac : ((m + q).choose q : ℝ) / ((q + m).factorial : ℝ) =
        1 / ((q.factorial : ℝ) * (m.factorial : ℝ)) := by
      have h1 : (m + q).choose q * q.factorial * m.factorial = (q + m).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q m)
        simpa [Nat.add_comm, Nat.add_sub_cancel] using this
      have hq0 : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hqm0 : ((q + m).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + m))
      have h1r : ((m + q).choose q : ℝ) * (q.factorial : ℝ) * (m.factorial : ℝ) =
          ((q + m).factorial : ℝ) := by exact_mod_cast h1
      field_simp [hq0, hm0, hqm0]
      linarith
    calc
      |t| ^ (q + m) / ((q + m).factorial : ℝ) * ‖∑ seq : Fin q → Fin M, _‖
        ≤ |t| ^ (q + m) / ((q + m).factorial : ℝ) *
            (((m + q).choose q : ℝ) * Emax ^ m * Γ ^ q) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = |t| ^ q * Γ ^ q * (|t| ^ m * Emax ^ m) *
            (((m + q).choose q : ℝ) / ((q + m).factorial : ℝ)) := by rw [pow_add]; ring
      _ = ((|t| * Γ) ^ q / (q.factorial : ℝ)) * ((|t| * Emax) ^ m / (m.factorial : ℝ)) := by
          rw [hfac, mul_pow, mul_pow]; ring
  have hF_summable : Summable F := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
      ((|t| * Γ) ^ p.1 / (p.1.factorial : ℝ)) * ((|t| * Emax) ^ p.2 / (p.2.factorial : ℝ)))
      ((Real.summable_pow_div_factorial _).mul_of_nonneg
        (Real.summable_pow_div_factorial _)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity))
      hF_bound
  -- Rewrite LHS as `∑' p : ℕ × ℕ, F p` via the antidiagonal equivalence `(q, m) ↦ (q + m, q)`.
  have hlhs :
      (∑' n : ℕ, ((-Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) * (H.hamiltonian ^ n) y z) =
        ∑' p : ℕ × ℕ, F p := by
    have hsum_anti :
        ∀ n : ℕ,
          ((-Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) * (H.hamiltonian ^ n) y z =
            ∑ p ∈ Finset.antidiagonal n, F p := by
      intro n
      rw [hamiltonian_pow_apply, Finset.mul_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun q m ↦ F (q, m)) n]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp only [F, Nat.add_sub_of_le hqn]
    simp_rw [hsum_anti]
    let eAnti : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
      { toFun := fun ⟨_, p⟩ ↦ p.1
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨n, ⟨p, hp⟩⟩ ↦ by
          have h : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
          subst h; rfl
        right_inv := fun _ ↦ rfl }
    rw [← eAnti.tsum_eq F]
    have hsig :
        (∑' c : (Σ n : ℕ, Finset.antidiagonal n), F (eAnti c)) =
          ∑' n : ℕ, ∑' p : Finset.antidiagonal n, F p.1 :=
      (hF_summable.comp_injective eAnti.injective).tsum_sigma' (fun _ ↦ Summable.of_finite)
    rw [hsig]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    exact (Finset.sum_attach (Finset.antidiagonal n) F).symm
  rw [hlhs, hF_summable.tsum_prod]
  refine tsum_congr fun q ↦ ?_
  simp only [F, fullOrderTerm, Finset.mul_sum]
  let g : (Fin q → Fin M) → ℕ → ℂ := fun seq m ↦
    (-Complex.I * (t : ℂ)) ^ (q + m) / ((q + m).factorial : ℂ) *
      (H.hoppingProd seq z * H.permSeqMatrix seq y z *
        completeHomog q m (fun j ↦ (H.walkEnergies seq z j : ℂ)))
  have hg_sum : ∀ seq ∈ (Finset.univ : Finset (Fin q → Fin M)), Summable (g seq) := fun seq _ ↦ by
    have hs := (summable_expDividedDiff_term (-Complex.I * (t : ℂ))
      (fun j ↦ (H.walkEnergies seq z j : ℂ))).mul_right
      (H.hoppingProd seq z * H.permSeqMatrix seq y z)
    refine hs.congr fun m ↦ ?_
    dsimp only [g]
    ring
  change (∑' m : ℕ, ∑ seq ∈ Finset.univ, g seq m) = _
  rw [Summable.tsum_finsetSum hg_sum]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  have hfactor :
      g seq = fun m : ℕ ↦
        ((-Complex.I * (t : ℂ)) ^ (q + m) / ((q + m).factorial : ℂ) *
          completeHomog q m (fun j ↦ (H.walkEnergies seq z j : ℂ))) *
          (H.hoppingProd seq z * H.permSeqMatrix seq y z) := by
    funext m; dsimp only [g]; ring
  rw [hfactor, tsum_mul_right, mul_assoc, expDividedDiff_eq_tsum]

/-- Exact decoupling of diagonal and off-diagonal evolution (Section 3.2, Eq. (10)):
`e^{-i Δt H} = U_od(Δt) · e^{-i Δt D₀}`. -/
theorem exp_eq_offDiagEvol_mul_exp_diag [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (Δt : ℝ) :
    NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian) =
      H.offDiagEvol Δt * NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix) := by
  ext y z
  rw [exp_neg_I_mul_hamiltonian_apply, exp_diagMatrix_eq_diagonal, Matrix.mul_diagonal,
    offDiagEvol, ← tsum_mul_right]
  refine tsum_congr fun q ↦ ?_
  have hq := congrFun (congrFun (fullOrderTerm_eq_offDiagTerm_mul_exp_diag H Δt q) y) z
  rw [exp_diagMatrix_eq_diagonal, Matrix.mul_diagonal] at hq
  exact hq

/-- Special case of a purely diagonal Hamiltonian (`offDiagCoeff = 0`): `U_od(Δt) = 1` and
`e^{-i Δt H} = e^{-i Δt D₀}` (Section 3.2, line 164). -/
theorem offDiagEvol_eq_one_of_offDiag_zero [Finite ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (hzero : ∀ i z, H.offDiagCoeff i z = 0) (Δt : ℝ) :
    H.offDiagEvol Δt = 1 := by
  ext y z
  rw [offDiagEvol, (summable_offDiagTerm_apply H Δt y z).tsum_eq_zero_add, offDiagTerm_zero]
  have htail : ∑' q : ℕ, H.offDiagTerm Δt (q + 1) y z = 0 := by
    have hq0 : ∀ q : ℕ, H.offDiagTerm Δt (q + 1) y z = 0 := fun q ↦ by
      unfold offDiagTerm
      refine Finset.sum_eq_zero fun seq _ ↦ ?_
      have hhp : H.hoppingProd seq z = 0 := by
        rw [hoppingProd_succ, hzero, mul_zero]
      simp [hhp]
    simp [hq0]
  rw [htail, add_zero]

/-- When `H` is Hermitian, the off-diagonal evolution operator `U_od(Δt)` is unitary! -/
theorem offDiagEvol_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (hH : H.hamiltonian.IsHermitian) (Δt : ℝ) :
    H.offDiagEvol Δt ∈ Matrix.unitaryGroup ι ℂ := by
  have hU : NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian) ∈ Matrix.unitaryGroup ι ℂ :=
    exp_neg_I_mul_hermitian_mem_unitaryGroup hH Δt
  have hD : NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix) ∈ Matrix.unitaryGroup ι ℂ :=
    H.exp_diagMatrix_mem_unitaryGroup Δt
  have hUod_eq : H.offDiagEvol Δt =
      NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.hamiltonian) *
        star (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H.diagMatrix)) := by
    rw [exp_eq_offDiagEvol_mul_exp_diag, Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff.mp hD, Matrix.mul_one]
  rw [hUod_eq]
  exact (Matrix.unitaryGroup ι ℂ).mul_mem hU (Unitary.star_mem hD)

/-! ### LCU decomposition of `U_od(Δt)` (Section 3.2, Eqs. (11)–(14)) -/

/-- Product of off-diagonal max-norm bounds `Γ_{i_q} = ∏_{j=1}^q Γ_{i_j}` (Section 3.1). -/
def gammaProd {M q : ℕ} (Γ : Fin M → ℝ) (seq : Fin q → Fin M) : ℝ :=
  ∏ j : Fin q, Γ (seq j)

/-- Product formula for `gammaProd`. -/
theorem gammaProd_eq_prod {M q : ℕ} (Γ : Fin M → ℝ) (seq : Fin q → Fin M) :
    gammaProd Γ seq = ∏ j : Fin q, Γ (seq j) := by
  rfl

/-- Total off-diagonal max-norm bound `Γ = ∑_{i=1}^M Γ_i` (Section 3.1). -/
def gammaSum {M : ℕ} (Γ : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, Γ i

/-- Sum formula for `gammaSum`. -/
theorem gammaSum_eq_sum {M : ℕ} (Γ : Fin M → ℝ) :
    gammaSum Γ = ∑ i : Fin M, Γ i := by
  rfl

/-- Sum of `Γ_{i_q}` over all length-`q` sequences equals `(∑_i Γ_i)^q`
(Section 3.3.1, Eq. (16)). -/
theorem sum_gammaProd {M : ℕ} (Γ : Fin M → ℝ) (q : ℕ) :
    ∑ seq : Fin q → Fin M, gammaProd Γ seq = (gammaSum Γ) ^ q := by
  unfold gammaProd gammaSum
  rw [← Fintype.prod_sum (fun (_ : Fin q) (i : Fin M) ↦ Γ i)]
  simp [Finset.prod_const]

/-- Normalized hopping ratio `r_{i_j}(z_j) = -i d_{i_j}(z_j) / Γ_{i_j}` (Appendix D, line 702). -/
noncomputable def normHoppingRatio (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ)
    (i : Fin M) (w : ι) : ℂ :=
  (-Complex.I * H.offDiagCoeff i w) / (Γ i : ℂ)

/-- Normalized complex coefficient `β_{i_q}^{(z)}` defined smoothly for all `Δt : ℝ` via
`β_{i_q}^{(z)} = e_{0q}(Δt; ΔE_z, …, ΔE_{z_q}) · ∏_{j=1}^q (-i d_{i_j}(z_j) / Γ_{i_j})`
(Section 3.2 Eq. (11) and Appendix D Eqs. (52)–(53)). -/
noncomputable def betaCoeff (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Δt : ℝ)
    {q : ℕ} (seq : Fin q → Fin M) (z : ι) : ℂ :=
  normExpDividedDiff Δt (H.walkEnergyDiffs seq z) *
    ∏ j : Fin q, H.normHoppingRatio Γ (seq j) (H.walkState seq z j.succ)

/-- Agreement of `betaCoeff` with Eq. (11) (`q! / (Γ_{i_q} Δt^q) · e^{-i Δt [ΔE]} · d_{i_q}`)
whenever `Δt ≠ 0` and `Γ_{i_q} ≠ 0`. -/
theorem betaCoeff_eq_div (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {q : ℕ} (seq : Fin q → Fin M) (hΓ : gammaProd Γ seq ≠ 0) (z : ι) :
    H.betaCoeff Γ Δt seq z =
      ((q.factorial : ℂ) / ((gammaProd Γ seq : ℂ) * (Δt : ℂ) ^ q)) *
        expDividedDiff (-Complex.I * (Δt : ℂ)) (fun j ↦ (H.walkEnergyDiffs seq z j : ℂ)) *
        H.hoppingProd seq z := by
  unfold betaCoeff normHoppingRatio
  rw [normExpDividedDiff_eq_div_expDividedDiff hΔt, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hγ : ∏ j : Fin q, (Γ (seq j) : ℂ) = (gammaProd Γ seq : ℂ) := by
    simp [gammaProd]
  have hhop : ∏ j : Fin q, H.offDiagCoeff (seq j) (H.walkState seq z j.succ) =
      H.hoppingProd seq z := rfl
  rw [hγ, hhop, mul_pow]
  have hI : (-Complex.I) ^ q ≠ 0 := pow_ne_zero q (neg_ne_zero.mpr Complex.I_ne_zero)
  have hΔtC : (Δt : ℂ) ^ q ≠ 0 := pow_ne_zero q (Complex.ofReal_ne_zero.mpr hΔt)
  have hΓC : (gammaProd Γ seq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  field_simp [hI, hΔtC, hΓC]

/-- The complex coefficient `β_{i_q}^{(z)}` lies inside the closed unit disk `‖β_{i_q}^{(z)}‖ ≤ 1`
(Section 3.2, line 169). -/
theorem norm_betaCoeff_le_one [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    {Γ : Fin M → ℝ} (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i)
    (Δt : ℝ) {q : ℕ} (seq : Fin q → Fin M) (z : ι) :
    ‖H.betaCoeff Γ Δt seq z‖ ≤ 1 := by
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  have hratio : ∀ i w, ‖H.normHoppingRatio Γ i w‖ ≤ 1 := by
    intro i w
    unfold normHoppingRatio
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hΓ_nn i)]
    by_cases h0 : Γ i = 0
    · simp [h0]
    · have hpos : 0 < Γ i := lt_of_le_of_ne (hΓ_nn i) (Ne.symm h0)
      rw [div_le_one hpos]
      exact (matrixMaxNorm_diagonal_le_iff (hΓ_nn i)).mp (hΓ i) w
  unfold betaCoeff
  rw [norm_mul, norm_prod]
  have h1 := norm_normExpDividedDiff_le Δt (H.walkEnergyDiffs seq z)
  have h2 : ∏ j : Fin q, ‖H.normHoppingRatio Γ (seq j) (H.walkState seq z j.succ)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hratio _ _)
  calc
    ‖normExpDividedDiff Δt (H.walkEnergyDiffs seq z)‖ *
        ∏ j : Fin q, ‖H.normHoppingRatio Γ (seq j) (H.walkState seq z j.succ)‖
      ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Reconstructing the exact divided-difference weight from `β_{i_q}^{(z)}` unconditionally
(valid even at `Δt = 0` or when some `Γ_i = 0`). -/
theorem gammaProd_mul_betaCoeff_eq [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    {Γ : Fin M → ℝ} (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i)
    (Δt : ℝ) {q : ℕ} (seq : Fin q → Fin M) (z : ι) :
    ((gammaProd Γ seq * Δt ^ q / (q.factorial : ℝ) : ℝ) : ℂ) * H.betaCoeff Γ Δt seq z =
      expDividedDiff (-Complex.I * (Δt : ℂ)) (fun j ↦ (H.walkEnergyDiffs seq z j : ℂ)) *
        H.hoppingProd seq z := by
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  unfold betaCoeff normHoppingRatio
  rw [expDividedDiff_eq_mul_normExpDividedDiff]
  have hprod_direct :
      (gammaProd Γ seq : ℂ) *
          ∏ j : Fin q, (-Complex.I * H.offDiagCoeff (seq j) (H.walkState seq z j.succ) /
            (Γ (seq j) : ℂ)) =
        (-Complex.I) ^ q * H.hoppingProd seq z := by
    have h1 : (gammaProd Γ seq : ℂ) = ∏ j : Fin q, (Γ (seq j) : ℂ) := by simp [gammaProd]
    rw [h1, ← Finset.prod_mul_distrib]
    have hinner :
        ∏ j : Fin q, (Γ (seq j) : ℂ) *
            (-Complex.I * H.offDiagCoeff (seq j) (H.walkState seq z j.succ) / (Γ (seq j) : ℂ)) =
          ∏ j : Fin q, (-Complex.I * H.offDiagCoeff (seq j) (H.walkState seq z j.succ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases h0 : Γ (seq j) = 0
      · have hd0 : H.offDiagCoeff (seq j) (H.walkState seq z j.succ) = 0 := by
          have hle := (matrixMaxNorm_diagonal_le_iff (hΓ_nn (seq j))).mp (hΓ (seq j))
            (H.walkState seq z j.succ)
          rw [h0] at hle
          exact norm_le_zero_iff.mp hle
        simp [h0, hd0]
      · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0)
    rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  push_cast
  rw [mul_pow (-Complex.I) (Δt : ℂ) q]
  calc
    (gammaProd Γ seq : ℂ) * (Δt : ℂ) ^ q / (q.factorial : ℂ) *
        (normExpDividedDiff Δt (H.walkEnergyDiffs seq z) *
          ∏ j : Fin q, (-Complex.I * H.offDiagCoeff (seq j) (H.walkState seq z j.succ) /
            (Γ (seq j) : ℂ)))
      = ((Δt : ℂ) ^ q / (q.factorial : ℂ)) * normExpDividedDiff Δt (H.walkEnergyDiffs seq z) *
          ((gammaProd Γ seq : ℂ) *
            ∏ j : Fin q, (-Complex.I * H.offDiagCoeff (seq j) (H.walkState seq z j.succ) /
              (Γ (seq j) : ℂ))) := by ring
    _ = ((Δt : ℂ) ^ q / (q.factorial : ℂ)) * normExpDividedDiff Δt (H.walkEnergyDiffs seq z) *
          ((-Complex.I) ^ q * H.hoppingProd seq z) := by rw [hprod_direct]
    _ = (-Complex.I) ^ q * (Δt : ℂ) ^ q / (q.factorial : ℂ) *
          normExpDividedDiff Δt (H.walkEnergyDiffs seq z) * H.hoppingProd seq z := by ring

/-- Phase angle `χ_{i_q}^{(z)} + (-1)^k φ_{i_q}^{(z)}` (`k = false` is `+`, `k = true` is `-`). -/
noncomputable def lcuPhaseAngle (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Δt : ℝ)
    {q : ℕ} (seq : Fin q → Fin M) (k : Bool) (z : ι) : ℝ :=
  if k then
    phaseChi (H.betaCoeff Γ Δt seq z) - phasePhi (H.betaCoeff Γ Δt seq z)
  else
    phaseChi (H.betaCoeff Γ Δt seq z) + phasePhi (H.betaCoeff Γ Δt seq z)

/-- Congruence lemma for `lcuPhaseAngle` across equal-length sequence casts. -/
theorem lcuPhaseAngle_congr (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ) (Δt : ℝ)
    {q₁ q₂ : ℕ} (hq : q₁ = q₂) (seq₁ : Fin q₁ → Fin M) (seq₂ : Fin q₂ → Fin M)
    (hseq : ∀ j : Fin q₁, seq₁ j = seq₂ ⟨j.1, hq ▸ j.2⟩) (k : Bool) (z : ι) :
    H.lcuPhaseAngle Γ Δt seq₁ k z = H.lcuPhaseAngle Γ Δt seq₂ k z := by
  subst hq
  rw [show seq₁ = seq₂ from funext hseq]

/-- Diagonal phase unitary `Φ_{i_q}^{(k)} = ∑_z e^{i(χ_{i_q}^{(z)} + (-1)^k φ_{i_q}^{(z)})} |z⟩⟨z|`
(Section 3.2, Eq. (14)). -/
noncomputable def lcuPhaseUnitary [DecidableEq ι] (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ)
    (Δt : ℝ) {q : ℕ} (seq : Fin q → Fin M) (k : Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun z ↦ Complex.exp (Complex.I * (H.lcuPhaseAngle Γ Δt seq k z : ℂ))

/-- Every diagonal phase matrix `Φ_{i_q}^{(k)}` is unitary. -/
theorem lcuPhaseUnitary_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (Γ : Fin M → ℝ) (Δt : ℝ) {q : ℕ} (seq : Fin q → Fin M) (k : Bool) :
    H.lcuPhaseUnitary Γ Δt seq k ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, lcuPhaseUnitary,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with z
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hzero : Complex.I * (H.lcuPhaseAngle Γ Δt seq k z : ℂ) +
      starRingEnd ℂ (Complex.I * (H.lcuPhaseAngle Γ Δt seq k z : ℂ)) = 0 := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hzero, Complex.exp_zero]

/-- LCU unitary operator `U_{i_q}^{(k)} = P_{i_q} Φ_{i_q}^{(k)}` (Section 3.2, Eq. (14)). -/
noncomputable def lcuUnitary [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ)
    (Δt : ℝ) {q : ℕ} (seq : Fin q → Fin M) (k : Bool) : Matrix ι ι ℂ :=
  H.permSeqMatrix seq * H.lcuPhaseUnitary Γ Δt seq k

/-- Entrywise formula for `lcuUnitary`. -/
theorem lcuUnitary_apply [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ)
    (Δt : ℝ) {q : ℕ} (seq : Fin q → Fin M) (k : Bool) (y z : ι) :
    H.lcuUnitary Γ Δt seq k y z =
      H.permSeqMatrix seq y z * Complex.exp (Complex.I * (H.lcuPhaseAngle Γ Δt seq k z : ℂ)) := by
  simp [lcuUnitary, lcuPhaseUnitary, Matrix.mul_diagonal]

/-- Every LCU term `U_{i_q}^{(k)} = P_{i_q} Φ_{i_q}^{(k)}` is unitary (Section 3.2, line 182). -/
theorem lcuUnitary_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (Γ : Fin M → ℝ) (Δt : ℝ) {q : ℕ} (seq : Fin q → Fin M) (k : Bool) :
    H.lcuUnitary Γ Δt seq k ∈ Matrix.unitaryGroup ι ℂ :=
  (Matrix.unitaryGroup ι ℂ).mul_mem (H.permSeqMatrix_mem_unitaryGroup seq)
    (H.lcuPhaseUnitary_mem_unitaryGroup Γ Δt seq k)

/-- Exact LCU decomposition of each order-`q` off-diagonal term (Section 3.2, Eq. (13)):
`offDiagTerm H Δt q = ∑_{k ∈ {0, 1}} ∑_{seq} (Γ_{seq} Δt^q / (2 q!)) • U_{seq}^{(k)}`. -/
theorem offDiagTerm_eq_lcu_sum [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    {Γ : Fin M → ℝ} (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i)
    (Δt : ℝ) (q : ℕ) :
    H.offDiagTerm Δt q =
      ∑ k : Bool, ∑ seq : Fin q → Fin M,
        (((gammaProd Γ seq * Δt ^ q) / (2 * (q.factorial : ℝ)) : ℝ) : ℂ) •
          H.lcuUnitary Γ Δt seq k := by
  ext y z
  simp only [offDiagTerm, lcuUnitary, lcuPhaseUnitary, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  rw [Fintype.sum_bool]
  have hbeta := eq_half_exp_add_exp_of_norm_le_one (H.norm_betaCoeff_le_one hΓ Δt seq z)
  have hrec := H.gammaProd_mul_betaCoeff_eq hΓ Δt seq z
  rw [← hrec, hbeta]
  simp only [lcuPhaseAngle, ↓reduceIte, Bool.false_eq_true]
  push_cast
  ring

/-! ### Alternative pure-phase generalized permutation representation (Appendix E) -/

/-- Pure-phase diagonal unitary `Θ_i^{(b)}` decomposing `D_i / Γ_i = (Θ_i^{(1)} + Θ_i^{(2)}) / 2`
(Appendix E, Eq. (61)). -/
noncomputable def altPhaseUnitary [DecidableEq ι] (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ)
    (i : Fin M) (b : Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun z ↦
    let ratio : ℂ := H.offDiagCoeff i z / (Γ i : ℂ)
    let angle : ℝ := if b then phaseChi ratio - phasePhi ratio else phaseChi ratio + phasePhi ratio
    Complex.exp (Complex.I * (angle : ℂ))

/-- Every `Θ_i^{(b)}` is unitary. -/
theorem altPhaseUnitary_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (Γ : Fin M → ℝ) (i : Fin M) (b : Bool) :
    H.altPhaseUnitary Γ i b ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, altPhaseUnitary,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with z
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hzero : ∀ θ : ℝ, Complex.I * (θ : ℂ) + starRingEnd ℂ (Complex.I * (θ : ℂ)) = 0 := fun θ ↦ by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hzero, Complex.exp_zero]

/-- Unitary generalized permutation `P_i^{(b)} = Θ_i^{(b)} P_i` (Appendix E, Eq. (61)). -/
noncomputable def altGenPerm [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M) (Γ : Fin M → ℝ)
    (i : Fin M) (b : Bool) : Matrix ι ι ℂ :=
  H.altPhaseUnitary Γ i b * H.permMatrix i

/-- Every generalized permutation `P_i^{(b)} = Θ_i^{(b)} P_i` is unitary (Appendix E, line 842). -/
theorem altGenPerm_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    (Γ : Fin M → ℝ) (i : Fin M) (b : Bool) :
    H.altGenPerm Γ i b ∈ Matrix.unitaryGroup ι ℂ :=
  (Matrix.unitaryGroup ι ℂ).mul_mem (H.altPhaseUnitary_mem_unitaryGroup Γ i b)
    (H.permMatrix_mem_unitaryGroup i)

/-- Alternative Hamiltonian representation (Appendix E, Eq. (61)):
`H = D₀ + ∑_{i=1}^M (Γ_i / 2) • (P_i^{(1)} + P_i^{(2)})`. -/
theorem hamiltonian_eq_alt_genPerm [Fintype ι] [DecidableEq ι] (H : PMRHamiltonian ι M)
    {Γ : Fin M → ℝ} (hΓ : ∀ i, matrixMaxNorm (H.offDiagMatrix i) ≤ Γ i) :
    H.hamiltonian =
      H.diagMatrix +
        ∑ i : Fin M, ((Γ i / 2 : ℝ) : ℂ) • (H.altGenPerm Γ i false + H.altGenPerm Γ i true) := by
  have hΓ_nn : ∀ i, 0 ≤ Γ i := fun i ↦ (matrixMaxNorm_nonneg _).trans (hΓ i)
  unfold hamiltonian
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold altGenPerm
  rw [← add_mul, ← smul_mul_assoc]
  congr 1
  ext y z
  by_cases hyz : y = z
  · subst hyz
    simp only [offDiagMatrix, altPhaseUnitary, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : Γ i = 0
    · have hd0 : H.offDiagCoeff i y = 0 := by
        have hle := (matrixMaxNorm_diagonal_le_iff (hΓ_nn i)).mp (hΓ i) y
        rw [h0] at hle
        exact norm_le_zero_iff.mp hle
      simp [h0, hd0]
    · have hpos : 0 < Γ i := lt_of_le_of_ne (hΓ_nn i) (Ne.symm h0)
      have hnorm : ‖H.offDiagCoeff i y / (Γ i : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_one hpos]
        exact (matrixMaxNorm_diagonal_le_iff (hΓ_nn i)).mp (hΓ i) y
      have hdecomp := eq_half_exp_add_exp_of_norm_le_one hnorm
      have hmul := congrArg ((Γ i : ℂ) * ·) hdecomp
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0)] at hmul
      push_cast at hmul ⊢
      linear_combination hmul
  · simp [offDiagMatrix, altPhaseUnitary, hyz]

end PMRHamiltonian

end Papers.arxiv_2006_02539
