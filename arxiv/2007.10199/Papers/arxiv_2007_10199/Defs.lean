module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "P-canonical forms and
   Drazin inverses", arXiv:2007.10199 (v5), https://arxiv.org/abs/2007.10199. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Eigenspace.Fitting
public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import PaperLib.RingTheory.GeneralizedInverse.PolynomialIndex
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.LinearDisjoint
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Definitions and Canonical Carriers for $\mathcal{P}$-Canonical Forms and Drazin Inverses

This module defines the sequence algebras, geometric and non-geometric basis sequences, binomial
and dual-binomial sequences, matrix sequence spaces, polynomial spectral projections, and
$\mathcal{P}$-canonical form components for the formalization of Mohammed Mouçouf,
*$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`).

## Main definitions

* **Section 1 (Sequence spaces and bases)**:
  `geomSeq`, `nonzeroGeomSet`, `deltaSeq`, `deltaSeqSet`, `basisSeqSet`, `geomSubspace`,
  `geomSubalgebra`, `nonGeomSubspace`, `totalBaseSubspace`.
* **Section 2 (Binomial sequences and canonical forms)**:
  `binomSeq`, `binomSeqSet`, `dualBinomSeq`, `dualBinomSeqSet`, `gammaSeq`, `binomSubspace`,
  `binomSubalgebra`, `geomBinomSubspace`, `geomBinomSubalgebra`, `recSubspace`, `recSubalgebra`,
  `IsPurelyGeometric`, `IsShiftEquivalent`.
* **Sections 3 and 4 (Matrix $\mathcal{P}$-canonical forms and Drazin inverse operators)**:
  `matrixPowerSeq`, `drazinPowerSeq`, `minpolyRoots`, `nonzeroSpectrum`, `rootMult`,
  `maxNonzeroMultPred`, `matrixSpectralProj`, `matrixNonGeomPart`, `matrixPCfCoeff`,
  `matrixGeomPart`, `dualMatrixPCfCoeff`, `thetaZeroMatrix`, `realCosGeomSeq`, `realSinGeomSeq`.
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial Matrix

/-! ### Section 1: Sequence spaces $\mathcal{C}_F$, $\mathcal{S}^*$, $\mathcal{S}^\circ$, and
$F_{\mathcal{S}}$ -/

section SequenceSpaces

variable {F : Type*}

/-- The geometric sequence $\pmb{\lambda} = (\lambda^k)_{k \ge 0}$ in
$\mathcal{C}_F = (\mathbb{N} \to F)$. -/
def geomSeq [Monoid F] (a : F) : ℕ → F :=
  fun k ↦ a ^ k

theorem geomSeq_def [Monoid F] (a : F) : geomSeq a = fun k ↦ a ^ k := by rfl

@[simp]
theorem geomSeq_apply [Monoid F] (a : F) (k : ℕ) : geomSeq a k = a ^ k := by rfl

@[simp]
theorem geomSeq_one [Monoid F] : geomSeq (1 : F) = 1 := by
  ext k
  simp [geomSeq]

@[simp]
theorem geomSeq_mul [CommMonoid F] (a b : F) : geomSeq (a * b) = geomSeq a * geomSeq b := by
  ext k
  simp [geomSeq, mul_pow]

/-- The set $\mathcal{S}^* = \{\pmb{\lambda} = (\lambda^k)_{k \ge 0} \mid
\lambda \in F, \lambda \ne 0\}$ of all nonzero geometric sequences over $F$. -/
def nonzeroGeomSet (F : Type*) [MonoidWithZero F] : Set (ℕ → F) :=
  {s | ∃ a : F, a ≠ 0 ∧ geomSeq a = s}

theorem mem_nonzeroGeomSet_iff [MonoidWithZero F] {s : ℕ → F} :
    s ∈ nonzeroGeomSet F ↔ ∃ a : F, a ≠ 0 ∧ geomSeq a = s := Iff.rfl

/-- The Kronecker delta sequence $\pmb{0}_i \in \mathcal{C}_F$ defined by
$\pmb{0}_i(k) = \delta_{ik}$. -/
def deltaSeq (F : Type*) [Zero F] [One F] (i : ℕ) : ℕ → F :=
  fun k ↦ if k = i then 1 else 0

theorem deltaSeq_def (F : Type*) [Zero F] [One F] (i : ℕ) :
    deltaSeq F i = fun (k : ℕ) ↦ if k = i then (1 : F) else 0 := by rfl

@[simp]
theorem deltaSeq_apply [Zero F] [One F] (i k : ℕ) :
    deltaSeq F i k = if k = i then 1 else 0 := by rfl

theorem deltaSeq_same [Zero F] [One F] (i : ℕ) : deltaSeq F i i = 1 := by
  simp [deltaSeq]

theorem deltaSeq_of_ne [Zero F] [One F] {i k : ℕ} (h : k ≠ i) : deltaSeq F i k = 0 := by
  simp [deltaSeq, h]

/-- The set $\mathcal{S}^\circ = \{\pmb{0}_i \in \mathcal{C}_F \mid i \in \mathbb{N}\}$ of Kronecker
delta sequences. -/
def deltaSeqSet (F : Type*) [Zero F] [One F] : Set (ℕ → F) :=
  Set.range (deltaSeq F)

theorem mem_deltaSeqSet_iff [Zero F] [One F] {s : ℕ → F} :
    s ∈ deltaSeqSet F ↔ ∃ i : ℕ, deltaSeq F i = s := Iff.rfl

/-- The combined basis set $\mathcal{S} = \mathcal{S}^* \cup \mathcal{S}^\circ$. -/
def basisSeqSet (F : Type*) [MonoidWithZero F] : Set (ℕ → F) :=
  nonzeroGeomSet F ∪ deltaSeqSet F

theorem mem_basisSeqSet_iff [MonoidWithZero F] {s : ℕ → F} :
    s ∈ basisSeqSet F ↔ s ∈ nonzeroGeomSet F ∨ s ∈ deltaSeqSet F := Iff.rfl

/-- The $F$-vector space $F_{\mathcal{S}^*}$ spanned by $\mathcal{S}^*$. -/
def geomSubspace (F : Type*) [CommSemiring F] : Submodule F (ℕ → F) :=
  Submodule.span F (nonzeroGeomSet F)

theorem geomSubspace_def (F : Type*) [CommSemiring F] :
    geomSubspace F = Submodule.span F (nonzeroGeomSet F) := by rfl

/-- The $F$-subalgebra $F_{\mathcal{S}^*}$ generated by $\mathcal{S}^*$ in $\mathcal{C}_F$. -/
def geomSubalgebra (F : Type*) [CommSemiring F] : Subalgebra F (ℕ → F) :=
  Algebra.adjoin F (nonzeroGeomSet F)

theorem geomSubalgebra_def (F : Type*) [CommSemiring F] :
    geomSubalgebra F = Algebra.adjoin F (nonzeroGeomSet F) := by rfl

/-- The $F$-vector space $F_{\mathcal{S}^\circ}$ spanned by $\mathcal{S}^\circ$. -/
def nonGeomSubspace (F : Type*) [CommSemiring F] : Submodule F (ℕ → F) :=
  Submodule.span F (deltaSeqSet F)

theorem nonGeomSubspace_def (F : Type*) [CommSemiring F] :
    nonGeomSubspace F = Submodule.span F (deltaSeqSet F) := by rfl

/-- The non-unital $F$-subalgebra $F_{\mathcal{S}^\circ}$ spanned by $\mathcal{S}^\circ$. -/
def nonGeomNonUnitalSubalgebra (F : Type*) [CommSemiring F] : NonUnitalSubalgebra F (ℕ → F) :=
  NonUnitalAlgebra.adjoin F (deltaSeqSet F)

theorem nonGeomNonUnitalSubalgebra_def (F : Type*) [CommSemiring F] :
    nonGeomNonUnitalSubalgebra F = NonUnitalAlgebra.adjoin F (deltaSeqSet F) := by rfl

/-- The $F$-vector space $F_{\mathcal{S}}$ spanned by
$\mathcal{S} = \mathcal{S}^* \cup \mathcal{S}^\circ$. -/
def totalBaseSubspace (F : Type*) [CommSemiring F] : Submodule F (ℕ → F) :=
  Submodule.span F (basisSeqSet F)

theorem totalBaseSubspace_def (F : Type*) [CommSemiring F] :
    totalBaseSubspace F = Submodule.span F (basisSeqSet F) := by rfl

/-- The $F$-subalgebra $F_{\mathcal{S}}$ generated by
$\mathcal{S} = \mathcal{S}^* \cup \mathcal{S}^\circ$. -/
def totalBaseSubalgebra (F : Type*) [CommSemiring F] : Subalgebra F (ℕ → F) :=
  Algebra.adjoin F (basisSeqSet F)

theorem totalBaseSubalgebra_def (F : Type*) [CommSemiring F] :
    totalBaseSubalgebra F = Algebra.adjoin F (basisSeqSet F) := by rfl

end SequenceSpaces

/-! ### Section 2: Binomial sequences $\mathcal{T}$, $\widetilde{\mathcal{T}}$, and
$F_{\mathcal{S}}[\mathcal{T}]$ -/

section BinomialSequences

variable {F : Type*}

/-- The binomial sequence $\Lambda_i = (\binom{k}{i})_{k \ge 0}$ over $F$. -/
def binomSeq (F : Type*) [Semiring F] (i : ℕ) : ℕ → F :=
  fun k ↦ (Nat.choose k i : F)

theorem binomSeq_def (F : Type*) [Semiring F] (i : ℕ) :
    binomSeq F i = fun (k : ℕ) ↦ (Nat.choose k i : F) := by rfl

@[simp]
theorem binomSeq_apply [Semiring F] (i k : ℕ) :
    binomSeq F i k = (Nat.choose k i : F) := by rfl

@[simp]
theorem binomSeq_zero [Semiring F] : binomSeq F 0 = 1 := by
  ext k
  simp [binomSeq]

/-- The set $\mathcal{T} = \{\Lambda_i \mid i \ge 0\}$ of binomial sequences. -/
def binomSeqSet (F : Type*) [Semiring F] : Set (ℕ → F) :=
  Set.range (binomSeq F)

theorem mem_binomSeqSet_iff [Semiring F] {s : ℕ → F} :
    s ∈ binomSeqSet F ↔ ∃ i : ℕ, binomSeq F i = s := Iff.rfl

/-- The dual binomial sequence $\widetilde{\Lambda}_i = (\binom{-k}{i})_{k \ge 0}$ over $F$,
where $\binom{-k}{i} \in \mathbb{Z}$ is defined via `Ring.choose (-(k : ℤ)) i`. -/
def dualBinomSeq (F : Type*) [Ring F] (i : ℕ) : ℕ → F :=
  fun k ↦ ((Ring.choose (-(k : ℤ)) i : ℤ) : F)

theorem dualBinomSeq_def (F : Type*) [Ring F] (i : ℕ) :
    dualBinomSeq F i = fun (k : ℕ) ↦ ((Ring.choose (-(k : ℤ)) i : ℤ) : F) := by rfl

@[simp]
theorem dualBinomSeq_apply [Ring F] (i k : ℕ) :
    dualBinomSeq F i k = ((Ring.choose (-(k : ℤ)) i : ℤ) : F) := by rfl

@[simp]
theorem dualBinomSeq_zero [Ring F] : dualBinomSeq F 0 = 1 := by
  ext k
  simp [dualBinomSeq]

/-- The set $\widetilde{\mathcal{T}} = \{\widetilde{\Lambda}_i \mid i \ge 0\}$ of dual binomial
sequences. -/
def dualBinomSeqSet (F : Type*) [Ring F] : Set (ℕ → F) :=
  Set.range (dualBinomSeq F)

theorem mem_dualBinomSeqSet_iff [Ring F] {s : ℕ → F} :
    s ∈ dualBinomSeqSet F ↔ ∃ i : ℕ, dualBinomSeq F i = s := Iff.rfl

/-- The linear progression sequence $\Gamma = (0, 1, 2, \dots)$ in $\mathcal{C}_F$. -/
def gammaSeq (F : Type*) [Semiring F] : ℕ → F :=
  fun k ↦ (k : F)

theorem gammaSeq_def (F : Type*) [Semiring F] :
    gammaSeq F = fun (k : ℕ) ↦ (k : F) := by rfl

@[simp]
theorem gammaSeq_apply [Semiring F] (k : ℕ) : gammaSeq F k = (k : F) := by rfl

/-- The $F$-vector space $F\langle \mathcal{T} \rangle$ spanned by $\mathcal{T}$. -/
def binomSubspace (F : Type*) [CommSemiring F] : Submodule F (ℕ → F) :=
  Submodule.span F (binomSeqSet F)

theorem binomSubspace_def (F : Type*) [CommSemiring F] :
    binomSubspace F = Submodule.span F (binomSeqSet F) := by rfl

/-- The $F$-subalgebra $F\langle \mathcal{T} \rangle$ generated by $\mathcal{T}$ in
$\mathcal{C}_F$. -/
def binomSubalgebra (F : Type*) [CommSemiring F] : Subalgebra F (ℕ → F) :=
  Algebra.adjoin F (binomSeqSet F)

theorem binomSubalgebra_def (F : Type*) [CommSemiring F] :
    binomSubalgebra F = Algebra.adjoin F (binomSeqSet F) := by rfl

/-- The product basis family $(\Lambda_i \pmb{\lambda})_{(i, \lambda) \in \mathbb{N} \times
F^\times}$ spanning $F_{\mathcal{S}^*}[\mathcal{T}]$. -/
def geomBinomBasisFun (F : Type*) [CommSemiring F] (p : ℕ × Fˣ) : ℕ → F :=
  binomSeq F p.1 * geomSeq (p.2 : F)

theorem geomBinomBasisFun_def [CommSemiring F] (p : ℕ × Fˣ) :
    geomBinomBasisFun F p = binomSeq F p.1 * geomSeq (p.2 : F) := by rfl

@[simp]
theorem geomBinomBasisFun_apply [CommSemiring F] (p : ℕ × Fˣ) (k : ℕ) :
    geomBinomBasisFun F p k = (Nat.choose k p.1 : F) * (p.2 : F) ^ k := by rfl

/-- The $F$-subspace $F_{\mathcal{S}^*}[\mathcal{T}]$ spanned by
$\{\Lambda_i \pmb{\lambda} \mid i \in \mathbb{N}, \lambda \in F^\times\}$. -/
def geomBinomSubspace (F : Type*) [CommSemiring F] : Submodule F (ℕ → F) :=
  Submodule.span F (Set.range (geomBinomBasisFun F))

theorem geomBinomSubspace_def (F : Type*) [CommSemiring F] :
    geomBinomSubspace F = Submodule.span F (Set.range (geomBinomBasisFun F)) := by rfl

/-- The $F$-subalgebra $F_{\mathcal{S}^*}[\mathcal{T}]$ generated by $F_{\mathcal{S}^*}$ and
$\mathcal{T}$. -/
def geomBinomSubalgebra (F : Type*) [CommSemiring F] : Subalgebra F (ℕ → F) :=
  geomSubalgebra F ⊔ binomSubalgebra F

theorem geomBinomSubalgebra_def (F : Type*) [CommSemiring F] :
    geomBinomSubalgebra F = geomSubalgebra F ⊔ binomSubalgebra F := by rfl

/-- The $F$-subspace
$F_{\mathcal{S}}[\mathcal{T}] = F_{\mathcal{S}^\circ} + F_{\mathcal{S}^*}[\mathcal{T}]$. -/
def recSubspace (F : Type*) [CommSemiring F] : Submodule F (ℕ → F) :=
  nonGeomSubspace F ⊔ geomBinomSubspace F

theorem recSubspace_def (F : Type*) [CommSemiring F] :
    recSubspace F = nonGeomSubspace F ⊔ geomBinomSubspace F := by rfl

/-- The $F$-subalgebra $F_{\mathcal{S}}[\mathcal{T}]$ obtained by adjoining $\mathcal{T}$ to
$\mathcal{S}$. -/
def recSubalgebra (F : Type*) [CommSemiring F] : Subalgebra F (ℕ → F) :=
  totalBaseSubalgebra F ⊔ binomSubalgebra F

theorem recSubalgebra_def (F : Type*) [CommSemiring F] :
    recSubalgebra F = totalBaseSubalgebra F ⊔ binomSubalgebra F := by rfl

/-- **Definition 2.3**: A sequence $u \in \mathcal{C}_F$ is *purely geometric* (in
$F_{\mathcal{S}}[\mathcal{T}]$) if it lies in $F_{\mathcal{S}^*}[\mathcal{T}]$ (equivalently,
$u \in F_{\mathcal{S}}[\mathcal{T}]$ and its non-geometric part in $F_{\mathcal{S}^\circ}$ is
zero). -/
def IsPurelyGeometric [CommSemiring F] (u : ℕ → F) : Prop :=
  u ∈ geomBinomSubspace F

@[simp]
theorem isPurelyGeometric_iff [CommSemiring F] {u : ℕ → F} :
    IsPurelyGeometric u ↔ u ∈ geomBinomSubspace F := Iff.rfl

/-- Two sequences $u, v : \mathbb{N} \to \alpha$ are *shift equivalent* if they agree from some
index $\tau \in \mathbb{N}$ onwards ($\exists \tau, \forall k \ge \tau, u_k = v_k$). -/
def IsShiftEquivalent {α : Type*} (u v : ℕ → α) : Prop :=
  ∃ τ : ℕ, ∀ k ≥ τ, u k = v k

@[simp]
theorem isShiftEquivalent_iff {α : Type*} {u v : ℕ → α} :
    IsShiftEquivalent u v ↔ ∃ τ : ℕ, ∀ k ≥ τ, u k = v k := Iff.rfl

end BinomialSequences

/-! ### Section 3: Matrix $\mathcal{P}$-canonical forms and spectral projections -/

section MatrixPCanonicalForm

variable {F : Type*} {n : Type*}

/-- A matrix sequence $U : \mathbb{N} \to \mathrm{Matrix}\;n\;n\;F$ is *purely geometric* if each
entry sequence $(U_k(i, j))_{k \ge 0}$ belongs to $F_{\mathcal{S}^*}[\mathcal{T}]$. -/
def IsPurelyGeometricMatrixSeq [CommSemiring F] (U : ℕ → Matrix n n F) : Prop :=
  ∀ i j : n, IsPurelyGeometric (fun k ↦ U k i j)

@[simp]
theorem isPurelyGeometricMatrixSeq_iff [CommSemiring F] {U : ℕ → Matrix n n F} :
    IsPurelyGeometricMatrixSeq U ↔ ∀ i j : n, IsPurelyGeometric (fun k ↦ U k i j) := Iff.rfl

variable [Fintype n] [DecidableEq n]

/-- The matrix power sequence $\pmb{A} = (A^k)_{k \ge 0}$. -/
def matrixPowerSeq [Semiring F] (A : Matrix n n F) : ℕ → Matrix n n F :=
  fun k ↦ A ^ k

theorem matrixPowerSeq_def [Semiring F] (A : Matrix n n F) :
    matrixPowerSeq A = fun k ↦ A ^ k := by rfl

@[simp]
theorem matrixPowerSeq_apply [Semiring F] (A : Matrix n n F) (k : ℕ) :
    matrixPowerSeq A k = A ^ k := by rfl

/-- The Drazin inverse power sequence $\pmb{A}_d = (A_d^k)_{k \ge 0}$, where
$A_d = \mathrm{drazinInverse}(A)$. -/
noncomputable def drazinPowerSeq [Field F] (A : Matrix n n F) : ℕ → Matrix n n F :=
  fun k ↦ (drazinInverse A) ^ k

theorem drazinPowerSeq_def [Field F] (A : Matrix n n F) :
    drazinPowerSeq A = fun k ↦ (drazinInverse A) ^ k := by rfl

@[simp]
theorem drazinPowerSeq_apply [Field F] (A : Matrix n n F) (k : ℕ) :
    drazinPowerSeq A k = (drazinInverse A) ^ k := by rfl

/-- The finite set of roots of the minimal polynomial $m_A(X) = \mathrm{minpoly}\;F\;A$ in $F$. -/
noncomputable def minpolyRoots [Field F] (A : Matrix n n F) : Finset F := by
  classical exact (minpoly F A).roots.toFinset

@[simp]
theorem mem_minpolyRoots_iff [Field F] {A : Matrix n n F} {μ : F} :
    μ ∈ minpolyRoots A ↔ μ ∈ (minpoly F A).roots := by
  classical simp [minpolyRoots]

/-- The finite set $\{\lambda_1, \dots, \lambda_p\}$ of nonzero roots of $m_A(X)$ in $F$. -/
noncomputable def nonzeroSpectrum [Field F] (A : Matrix n n F) : Finset F := by
  classical exact (minpolyRoots A).erase 0

@[simp]
theorem mem_nonzeroSpectrum_iff [Field F] {A : Matrix n n F} {μ : F} :
    μ ∈ nonzeroSpectrum A ↔ μ ≠ 0 ∧ μ ∈ minpolyRoots A := by
  classical simp [nonzeroSpectrum]

/-- The multiplicity $t_\mu$ of $\mu \in F$ as a root of the minimal polynomial $m_A(X)$. -/
noncomputable def rootMult [Field F] (A : Matrix n n F) (μ : F) : ℕ :=
  (minpoly F A).rootMultiplicity μ

theorem rootMult_def [Field F] (A : Matrix n n F) (μ : F) :
    rootMult A μ = (minpoly F A).rootMultiplicity μ := by rfl

/-- The upper degree bound $m = \max_{1 \le j \le p} (t_j - 1)$ on the binomial terms $\Lambda_i$
in the geometric part of $A$. -/
noncomputable def maxNonzeroMultPred [Field F] (A : Matrix n n F) : ℕ :=
  (nonzeroSpectrum A).sup fun μ ↦ rootMult A μ - 1

theorem maxNonzeroMultPred_def [Field F] (A : Matrix n n F) :
    maxNonzeroMultPred A = (nonzeroSpectrum A).sup fun μ ↦ rootMult A μ - 1 := by rfl

/-- Over a field $F$, any two distinct roots of $m_A(X)$ have unit difference. -/
theorem isUnit_sub_of_mem_minpolyRoots [Field F] (A : Matrix n n F) :
    ∀ μ ∈ minpolyRoots A, ∀ ν ∈ minpolyRoots A, μ ≠ ν → IsUnit (μ - ν) :=
  fun _ _ _ _ hne ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)

/-- The spectral projection $\pi_\mu \in \mathbf{M}_q(F)$ of $A$ at $\mu \in F$, defined by
evaluating the Bézout primary spectral idempotent polynomial
`Module.End.primarySpectralProjPoly` of $m_A$ at $A$. -/
noncomputable def matrixSpectralProj [Field F] (A : Matrix n n F) (μ : F) : Matrix n n F :=
  Polynomial.aeval A
    (Module.End.primarySpectralProjPoly (minpolyRoots A)
      (isUnit_sub_of_mem_minpolyRoots A) (rootMult A) μ)

theorem matrixSpectralProj_def [Field F] (A : Matrix n n F) (μ : F) :
    matrixSpectralProj A μ =
      Polynomial.aeval A
        (Module.End.primarySpectralProjPoly (minpolyRoots A)
          (isUnit_sub_of_mem_minpolyRoots A) (rootMult A) μ) := by rfl

/-- The non-geometric part $N(A) = \sum_{i=0}^{t_0 - 1} \pmb{0}_i A^i \pi_0$ of $\pmb{A}$
(Proposition 3.1(2)). -/
noncomputable def matrixNonGeomPart [Field F] (A : Matrix n n F) : ℕ → Matrix n n F :=
  fun k ↦ ∑ i ∈ Finset.range (drazinIndex A),
    deltaSeq F i k • (A ^ i * matrixSpectralProj A 0)

theorem matrixNonGeomPart_def [Field F] (A : Matrix n n F) :
    matrixNonGeomPart A =
      fun k ↦ ∑ i ∈ Finset.range (drazinIndex A),
        deltaSeq F i k • (A ^ i * matrixSpectralProj A 0) := by rfl

@[simp]
theorem matrixNonGeomPart_apply [Field F] (A : Matrix n n F) (k : ℕ) :
    matrixNonGeomPart A k =
      ∑ i ∈ Finset.range (drazinIndex A),
        deltaSeq F i k • (A ^ i * matrixSpectralProj A 0) := by rfl

/-- The $i$-th $\mathcal{P}$-canonical form coefficient matrix sequence
$\mathcal{A}_i = \sum_{j=1}^p \pmb{\lambda}_j \lambda_j^{-i} (A - \lambda_j I_q)^i \pi_j$
(with $\mathcal{A}_0 = \sum_{j=1}^p \pmb{\lambda}_j \pi_j$ at $i = 0$, Proposition 3.1(1)). -/
noncomputable def matrixPCfCoeff [Field F] (A : Matrix n n F) (i : ℕ) : ℕ → Matrix n n F :=
  fun k ↦ ∑ μ ∈ nonzeroSpectrum A,
    (geomSeq μ k * (μ ^ i)⁻¹) • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ)

theorem matrixPCfCoeff_def [Field F] (A : Matrix n n F) (i : ℕ) :
    matrixPCfCoeff A i =
      fun k ↦ ∑ μ ∈ nonzeroSpectrum A,
        (geomSeq μ k * (μ ^ i)⁻¹) • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) := by rfl

@[simp]
theorem matrixPCfCoeff_apply [Field F] (A : Matrix n n F) (i k : ℕ) :
    matrixPCfCoeff A i k =
      ∑ μ ∈ nonzeroSpectrum A,
        (geomSeq μ k * (μ ^ i)⁻¹) • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) := by rfl

theorem matrixPCfCoeff_zero_apply [Field F] (A : Matrix n n F) (k : ℕ) :
    matrixPCfCoeff A 0 k =
      ∑ μ ∈ nonzeroSpectrum A, geomSeq μ k • matrixSpectralProj A μ := by
  simp [matrixPCfCoeff]

/-- The geometric part $\sum_{i=0}^m \mathcal{A}_i \Lambda_i$ of $\pmb{A}$. -/
noncomputable def matrixGeomPart [Field F] (A : Matrix n n F) : ℕ → Matrix n n F :=
  fun k ↦ ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
    binomSeq F i k • matrixPCfCoeff A i k

theorem matrixGeomPart_def [Field F] (A : Matrix n n F) :
    matrixGeomPart A =
      fun k ↦ ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        binomSeq F i k • matrixPCfCoeff A i k := by rfl

@[simp]
theorem matrixGeomPart_apply [Field F] (A : Matrix n n F) (k : ℕ) :
    matrixGeomPart A k =
      ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        binomSeq F i k • matrixPCfCoeff A i k := by rfl

/-- The dual $\mathcal{P}$-canonical form coefficient matrix sequence
$\widetilde{\theta}(\mathcal{A}_i) = \sum_{j=1}^p \pmb{\lambda}_j^{-1} \lambda_j^{-i}
(A - \lambda_j I_q)^i \pi_j$. -/
noncomputable def dualMatrixPCfCoeff [Field F] (A : Matrix n n F) (i : ℕ) : ℕ → Matrix n n F :=
  fun k ↦ ∑ μ ∈ nonzeroSpectrum A,
    (geomSeq μ⁻¹ k * (μ ^ i)⁻¹) • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ)

theorem dualMatrixPCfCoeff_def [Field F] (A : Matrix n n F) (i : ℕ) :
    dualMatrixPCfCoeff A i =
      fun k ↦ ∑ μ ∈ nonzeroSpectrum A,
        (geomSeq μ⁻¹ k * (μ ^ i)⁻¹) •
          ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) := by rfl

@[simp]
theorem dualMatrixPCfCoeff_apply [Field F] (A : Matrix n n F) (i k : ℕ) :
    dualMatrixPCfCoeff A i k =
      ∑ μ ∈ nonzeroSpectrum A,
        (geomSeq μ⁻¹ k * (μ ^ i)⁻¹) •
          ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) := by rfl

/-- The transformed sequence matrix $\widetilde{\theta}_0(\pmb{A}) =
\sum_{i=0}^m \widetilde{\theta}(\mathcal{A}_i) \widetilde{\Lambda}_i$ obtained by plugging $-k$ for
$k$ in the geometric part of $\pmb{A}$ and dropping its non-geometric part (Theorem 3.9). -/
noncomputable def thetaZeroMatrix [Field F] (A : Matrix n n F) : ℕ → Matrix n n F :=
  fun k ↦ ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
    dualBinomSeq F i k • dualMatrixPCfCoeff A i k

theorem thetaZeroMatrix_def [Field F] (A : Matrix n n F) :
    thetaZeroMatrix A =
      fun k ↦ ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        dualBinomSeq F i k • dualMatrixPCfCoeff A i k := by rfl

@[simp]
theorem thetaZeroMatrix_apply [Field F] (A : Matrix n n F) (k : ℕ) :
    thetaZeroMatrix A k =
      ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        dualBinomSeq F i k • dualMatrixPCfCoeff A i k := by rfl

/-- The real cosine-geometric sequence $[r, \cos(\theta)] = (r^k \cos(k\theta))_{k \ge 0}$. -/
noncomputable def realCosGeomSeq (r θ : ℝ) : ℕ → ℝ :=
  fun k ↦ r ^ k * Real.cos ((k : ℝ) * θ)

@[simp]
theorem realCosGeomSeq_apply (r θ : ℝ) (k : ℕ) :
    realCosGeomSeq r θ k = r ^ k * Real.cos ((k : ℝ) * θ) := by rfl

/-- The real sine-geometric sequence $[r, \sin(\theta)] = (r^k \sin(k\theta))_{k \ge 0}$. -/
noncomputable def realSinGeomSeq (r θ : ℝ) : ℕ → ℝ :=
  fun k ↦ r ^ k * Real.sin ((k : ℝ) * θ)

@[simp]
theorem realSinGeomSeq_apply (r θ : ℝ) (k : ℕ) :
    realSinGeomSeq r θ k = r ^ k * Real.sin ((k : ℝ) * θ) := by rfl

/-- The real dual cosine-geometric sequence $(r^{-k} \cos(-k\theta))_{k \ge 0}$ obtained by
plugging $-k$ for $k$ into $[r, \cos(\theta)]$. -/
noncomputable def realCosDualGeomSeq (r θ : ℝ) : ℕ → ℝ :=
  fun k ↦ (r⁻¹) ^ k * Real.cos (-((k : ℝ) * θ))

@[simp]
theorem realCosDualGeomSeq_apply (r θ : ℝ) (k : ℕ) :
    realCosDualGeomSeq r θ k = (r⁻¹) ^ k * Real.cos (-((k : ℝ) * θ)) := by rfl

/-- The real dual sine-geometric sequence $(r^{-k} \sin(-k\theta))_{k \ge 0}$ obtained by
plugging $-k$ for $k$ into $[r, \sin(\theta)]$. -/
noncomputable def realSinDualGeomSeq (r θ : ℝ) : ℕ → ℝ :=
  fun k ↦ (r⁻¹) ^ k * Real.sin (-((k : ℝ) * θ))

@[simp]
theorem realSinDualGeomSeq_apply (r θ : ℝ) (k : ℕ) :
    realSinDualGeomSeq r θ k = (r⁻¹) ^ k * Real.sin (-((k : ℝ) * θ)) := by rfl

end MatrixPCanonicalForm

end Papers.arxiv_2007_10199

end
