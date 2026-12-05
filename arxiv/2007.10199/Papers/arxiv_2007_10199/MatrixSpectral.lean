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

public import Papers.arxiv_2007_10199.RecurrenceCanonicalForm
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Algebra.Polynomial.Splits

/-!
# Matrix Sequence Spaces and Spectral Projection API

This module provides the matrix sequence algebra isomorphism, matrix $\mathcal{P}$-canonical form
uniqueness theorems, and the polynomial spectral projection API for split matrices used in the
formalization of Section 3 of Mohammed Mouçouf, *$\mathcal{P}$-canonical forms and Drazin inverses*
(`arXiv:2007.10199v5`), under standard Lean axioms.

## Main results

* **Matrix sequence spaces and $\mathcal{P}$-canonical form uniqueness**:
  `matrixSeqToEntrySeq`, `matrixSeqAlgEquiv`, `geomSeq_zero_eq_deltaSeq_zero`, `IsMatrixRecSeq`,
  `IsMatrixNonGeomSeq`, `IsMatrixGeomSeq`, `binomSeq_mul_mem_geomBinomSubspace`,
  `linearIndependent_geomSubalgebra_binomSeq`, `isMatrixNonGeomSeq_sum_deltaSeq`,
  `matrixPCf_decomp_unique`, `matrixPCf_coeff_unique`,
  `exists_monic_splits_aeval_shiftOp_eq_zero`, `aeval_shiftOp_matrixPowerSeq_apply`.
* **Spectral projection API**:
  `endOf`, `splits_minpoly_of_splits_charpoly`, `minpoly_eq_prod_X_sub_C_pow`,
  `aeval_prod_minpolyRoots_eq_zero`, `sum_matrixSpectralProj`,
  `isIdempotentElem_matrixSpectralProj`, `matrixSpectralProj_mul_of_ne`,
  `matrixSpectralProj_of_notMem`, `commute_matrixSpectralProj`,
  `commute_matrixSpectralProj_matrixSpectralProj`,
  `pow_sub_scalar_mul_matrixSpectralProj_eq_zero`,
  `pow_sub_scalar_mul_matrixSpectralProj_ne_zero`, `matrixSpectralProj_ne_zero_of_mem`,
  `sum_nonzeroSpectrum_matrixSpectralProj`, `pow_mul_matrixSpectralProj_eq`,
  `matrixNonGeomPart_eq_pow_mul_spectralProj_zero`,
  `matrixSpectralProj_zero_eq_drazinSpectralIdempotent`,
  `isNilpotent_iff_nonzeroSpectrum_eq_empty`, `isNilpotent_finset_sum_of_commute`,
  `semisimpleMat`, `semisimpleMat_pow`, `isDiagonalizable_semisimpleMat`.
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial Matrix

/-! ### Matrix sequence spaces and $\mathcal{P}$-canonical form uniqueness -/

section MatrixSequenceSpaces

variable {F n : Type*}

/-- View a matrix sequence $U : \mathbb{N} \to \mathrm{Matrix}\;n\;n\;F$ as a matrix of scalar
sequences in $\mathrm{Matrix}\;n\;n\;(\mathbb{N} \to F)$. -/
def matrixSeqToEntrySeq (U : ℕ → Matrix n n F) : Matrix n n (ℕ → F) :=
  Matrix.of fun i j k ↦ U k i j

theorem matrixSeqToEntrySeq_def (U : ℕ → Matrix n n F) :
    matrixSeqToEntrySeq U = Matrix.of fun i j k ↦ U k i j := by rfl

@[simp]
theorem matrixSeqToEntrySeq_apply (U : ℕ → Matrix n n F) (i j : n) (k : ℕ) :
    matrixSeqToEntrySeq U i j k = U k i j := by rfl

/-- The canonical $F$-algebra isomorphism
$(\mathbb{N} \to \mathrm{Matrix}\;n\;n\;F) \simeq_F \mathrm{Matrix}\;n\;n\;(\mathbb{N} \to F)$. -/
def matrixSeqAlgEquiv (F n : Type*) [CommSemiring F] [Fintype n] [DecidableEq n] :
    (ℕ → Matrix n n F) ≃ₐ[F] Matrix n n (ℕ → F) where
  toFun := matrixSeqToEntrySeq
  invFun M k := Matrix.of fun i j ↦ M i j k
  left_inv _ := by ext k i j; rfl
  right_inv _ := by ext i j k; rfl
  map_mul' U V := by
    ext i j k; simp [matrixSeqToEntrySeq_apply, Matrix.mul_apply, Finset.sum_apply]
  map_add' _ _ := by ext i j k; rfl
  commutes' r := by
    ext i j k
    by_cases h : i = j
    · subst h; simp [matrixSeqToEntrySeq_apply, Algebra.algebraMap_eq_smul_one]
    · simp [matrixSeqToEntrySeq_apply, Algebra.algebraMap_eq_smul_one, h]

theorem matrixSeqAlgEquiv_eq_matrixSeqToEntrySeq [CommSemiring F] [Fintype n] [DecidableEq n]
    (U : ℕ → Matrix n n F) :
    matrixSeqAlgEquiv F n U = matrixSeqToEntrySeq U := by rfl

@[simp]
theorem matrixSeqAlgEquiv_apply [CommSemiring F] [Fintype n] [DecidableEq n]
    (U : ℕ → Matrix n n F) (i j : n) (k : ℕ) :
    matrixSeqAlgEquiv F n U i j k = U k i j := by rfl

@[simp]
theorem matrixSeqAlgEquiv_symm_apply [CommSemiring F] [Fintype n] [DecidableEq n]
    (M : Matrix n n (ℕ → F)) (k : ℕ) (i j : n) :
    (matrixSeqAlgEquiv F n).symm M k i j = M i j k := by rfl

/-- Evaluating the matrix of sequences `matrixSeqAlgEquiv F n U` at index $k$ recovers $U_k$. -/
theorem map_evalRingHom_matrixSeqAlgEquiv [CommSemiring F] [Fintype n] [DecidableEq n]
    (U : ℕ → Matrix n n F) (k : ℕ) :
    (matrixSeqAlgEquiv F n U).map (Pi.evalRingHom (fun _ : ℕ ↦ F) k) = U k := by
  ext i j; rfl

/-- The geometric sequence $\pmb{0} = (0^k)_{k \ge 0}$ equals the Kronecker delta sequence
$\pmb{0}_0$. -/
theorem geomSeq_zero_eq_deltaSeq_zero (F : Type*) [Semiring F] :
    geomSeq (0 : F) = deltaSeq F 0 := by
  ext k
  cases k with
  | zero => simp [geomSeq_apply]
  | succ k => simp [geomSeq_apply]

/-- A matrix sequence belongs to $\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$ if every entry
sequence belongs to $F_{\mathcal{S}}[\mathcal{T}]$. -/
def IsMatrixRecSeq [CommSemiring F] (U : ℕ → Matrix n n F) : Prop :=
  ∀ i j : n, (fun k ↦ U k i j) ∈ recSubspace F

@[simp]
theorem isMatrixRecSeq_iff [CommSemiring F] {U : ℕ → Matrix n n F} :
    IsMatrixRecSeq U ↔ ∀ i j : n, (fun k ↦ U k i j) ∈ recSubspace F := Iff.rfl

/-- A matrix sequence belongs to $\mathbf{M}_q(F_{\mathcal{S}^\circ})$ if every entry sequence
belongs to $F_{\mathcal{S}^\circ}$. -/
def IsMatrixNonGeomSeq [CommSemiring F] (U : ℕ → Matrix n n F) : Prop :=
  ∀ i j : n, (fun k ↦ U k i j) ∈ nonGeomSubspace F

@[simp]
theorem isMatrixNonGeomSeq_iff [CommSemiring F] {U : ℕ → Matrix n n F} :
    IsMatrixNonGeomSeq U ↔ ∀ i j : n, (fun k ↦ U k i j) ∈ nonGeomSubspace F := Iff.rfl

/-- A matrix sequence belongs to $\mathbf{M}_q(F_{\mathcal{S}^*})$ if every entry sequence
belongs to $F_{\mathcal{S}^*}$. -/
def IsMatrixGeomSeq [CommSemiring F] (U : ℕ → Matrix n n F) : Prop :=
  ∀ i j : n, (fun k ↦ U k i j) ∈ geomSubspace F

@[simp]
theorem isMatrixGeomSeq_iff [CommSemiring F] {U : ℕ → Matrix n n F} :
    IsMatrixGeomSeq U ↔ ∀ i j : n, (fun k ↦ U k i j) ∈ geomSubspace F := Iff.rfl

/-- The product of a binomial sequence $\Lambda_j$ with any sequence in $F_{\mathcal{S}^*}$
belongs to $F_{\mathcal{S}^*}[\mathcal{T}]$. -/
theorem binomSeq_mul_mem_geomBinomSubspace [Field F] (j : ℕ) {g : ℕ → F}
    (hg : g ∈ geomSubspace F) : binomSeq F j * g ∈ geomBinomSubspace F := by
  rw [← geomBinomSubalgebra_toSubmodule_eq]; rw [← geomSubalgebra_toSubmodule_eq] at hg
  change binomSeq F j * g ∈ geomBinomSubalgebra F
  rw [geomBinomSubalgebra_def]
  exact mul_mem ((le_sup_right : binomSubalgebra F ≤ _) (binomSeq_mem_binomSubalgebra F j))
    ((le_sup_left : geomSubalgebra F ≤ _) hg)

/-- The binomial sequences $(\Lambda_j)_{j \ge 0}$ are linearly independent over the subalgebra
$F_{\mathcal{S}^*}$. -/
theorem linearIndependent_geomSubalgebra_binomSeq [Field F] :
    LinearIndependent (geomSubalgebra F) (binomSeq F) := by
  convert
    (linearDisjoint_binomSubalgebra_geomSubalgebra F).linearIndependent_left_of_flat_of_commute
      (binomBasis F).linearIndependent (fun a b ↦ mul_comm a.1 b.1) using 1
  ext i k; simp

/-- Any finite linear combination $\sum_{i=0}^{m-1} \pmb{0}_i V_i$ of matrix-weighted Kronecker
delta sequences belongs to $\mathbf{M}_q(F_{\mathcal{S}^\circ})$. -/
theorem isMatrixNonGeomSeq_sum_deltaSeq [CommSemiring F] (m : ℕ) (V : ℕ → Matrix n n F) :
    IsMatrixNonGeomSeq (fun k ↦ ∑ i ∈ Finset.range m, deltaSeq F i k • V i) := by
  rw [isMatrixNonGeomSeq_iff]; intro r c
  have hfun : (fun k ↦ (∑ i ∈ Finset.range m, deltaSeq F i k • V i) r c) =
      ∑ i ∈ Finset.range m, (V i r c) • deltaSeq F i := by
    ext k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfun, nonGeomSubspace_def]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_deltaSeqSet_iff.mpr ⟨i, rfl⟩))

/-- Uniqueness of the decomposition of a matrix sequence into its non-geometric part in
$\mathbf{M}_q(F_{\mathcal{S}^\circ})$ and its purely geometric part in
$\mathbf{M}_q(F_{\mathcal{S}^*}[\mathcal{T}])$. -/
theorem matrixPCf_decomp_unique [Field F] {V₁ V₂ W₁ W₂ : ℕ → Matrix n n F}
    (hV₁ : IsMatrixNonGeomSeq V₁) (hV₂ : IsMatrixNonGeomSeq V₂)
    (hW₁ : IsPurelyGeometricMatrixSeq W₁) (hW₂ : IsPurelyGeometricMatrixSeq W₂)
    (heq : V₁ + W₁ = V₂ + W₂) :
    V₁ = V₂ ∧ W₁ = W₂ := by
  have hentry : ∀ i j : n,
      (fun k ↦ V₁ k i j) = (fun k ↦ V₂ k i j) ∧ (fun k ↦ W₁ k i j) = (fun k ↦ W₂ k i j) := by
    intro i j
    have hv₁ := isMatrixNonGeomSeq_iff.mp hV₁ i j
    have hv₂ := isMatrixNonGeomSeq_iff.mp hV₂ i j
    have hw₁ := isPurelyGeometric_iff.mp (isPurelyGeometricMatrixSeq_iff.mp hW₁ i j)
    have hw₂ := isPurelyGeometric_iff.mp (isPurelyGeometricMatrixSeq_iff.mp hW₂ i j)
    have hu : (fun k ↦ (V₁ + W₁) k i j) ∈ recSubspace F := by
      rw [recSubspace_def]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hv₁) (Submodule.mem_sup_right hw₁)
    have huniq := (existsUnique_recSubspace_decomp F hu).unique
      (y₁ := (fun k ↦ V₁ k i j, fun k ↦ W₁ k i j)) (y₂ := (fun k ↦ V₂ k i j, fun k ↦ W₂ k i j))
      ⟨hv₁, hw₁, by ext k; rfl⟩
      ⟨hv₂, hw₂, by ext k; exact congrFun (congrFun (congrFun heq k) i) j⟩
    exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩
  exact ⟨by ext k i j; exact congrFun (hentry i j).1 k,
    by ext k i j; exact congrFun (hentry i j).2 k⟩

/-- Uniqueness of the coefficient matrices in the $\mathcal{P}$-canonical form representation
$\sum_{i=0}^{n'} \pmb{0}_i \mathcal{V}_i + \sum_{j=0}^m \Lambda_j \mathcal{W}_j$. -/
theorem matrixPCf_coeff_unique [Field F] {n' m : ℕ}
    {V₁ V₂ : ℕ → Matrix n n F} {W₁ W₂ : ℕ → ℕ → Matrix n n F}
    (hW₁ : ∀ j ∈ Finset.range (m + 1), IsMatrixGeomSeq (W₁ j))
    (hW₂ : ∀ j ∈ Finset.range (m + 1), IsMatrixGeomSeq (W₂ j))
    (heq : (fun k ↦ ∑ i ∈ Finset.range (n' + 1), deltaSeq F i k • V₁ i +
        ∑ j ∈ Finset.range (m + 1), binomSeq F j k • W₁ j k) =
      (fun k ↦ ∑ i ∈ Finset.range (n' + 1), deltaSeq F i k • V₂ i +
        ∑ j ∈ Finset.range (m + 1), binomSeq F j k • W₂ j k)) :
    (∀ i ∈ Finset.range (n' + 1), V₁ i = V₂ i) ∧
      (∀ j ∈ Finset.range (m + 1), W₁ j = W₂ j) := by
  have hSW : ∀ W : ℕ → ℕ → Matrix n n F,
      (∀ j ∈ Finset.range (m + 1), IsMatrixGeomSeq (W j)) →
      IsPurelyGeometricMatrixSeq
        (fun k ↦ ∑ j ∈ Finset.range (m + 1), binomSeq F j k • W j k) := by
    intro W hW; rw [isPurelyGeometricMatrixSeq_iff]; intro r c; rw [isPurelyGeometric_iff]
    have hfun : (fun k ↦ (∑ j ∈ Finset.range (m + 1), binomSeq F j k • W j k) r c) =
        ∑ j ∈ Finset.range (m + 1), binomSeq F j * (fun k ↦ W j k r c) := by
      ext k; simp [Matrix.sum_apply]
    rw [hfun]
    exact Submodule.sum_mem _ fun j hj ↦
      binomSeq_mul_mem_geomBinomSubspace j (isMatrixGeomSeq_iff.mp (hW j hj) r c)
  obtain ⟨hVeq, hWeq⟩ := matrixPCf_decomp_unique (isMatrixNonGeomSeq_sum_deltaSeq _ V₁)
    (isMatrixNonGeomSeq_sum_deltaSeq _ V₂) (hSW W₁ hW₁) (hSW W₂ hW₂) heq
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hk := congrFun hVeq i
    rw [Finset.sum_eq_single i (fun l _ hli ↦ by rw [deltaSeq_of_ne hli.symm, zero_smul])
      (fun hni ↦ (hni hi).elim),
      Finset.sum_eq_single i (fun l _ hli ↦ by rw [deltaSeq_of_ne hli.symm, zero_smul])
      (fun hni ↦ (hni hi).elim)] at hk
    simpa only [deltaSeq_same, one_smul] using hk
  · ext k r c
    let g : ℕ → (ℕ → F) := fun l ↦
      if l ∈ Finset.range (m + 1) then (fun t ↦ W₁ l t r c - W₂ l t r c) else 0
    have hg_mem : ∀ l, g l ∈ geomSubalgebra F := fun l ↦ by
      by_cases hl : l ∈ Finset.range (m + 1)
      · change g l ∈ (geomSubalgebra F).toSubmodule
        rw [geomSubalgebra_toSubmodule_eq]; simp only [g, hl, ↓reduceIte]
        exact Submodule.sub_mem _ (isMatrixGeomSeq_iff.mp (hW₁ l hl) r c)
          (isMatrixGeomSeq_iff.mp (hW₂ l hl) r c)
      · simp only [g, hl, ↓reduceIte]; exact zero_mem _
    have hsum :
        ∑ l ∈ Finset.range (m + 1), (⟨g l, hg_mem l⟩ : geomSubalgebra F) • binomSeq F l = 0 := by
      ext t
      have hkt := congrFun (congrFun (congrFun hWeq t) r) c
      simp only [Finset.sum_apply, Subalgebra.smul_def, smul_eq_mul, Pi.mul_apply, Pi.zero_apply]
      have hdiff : ∑ l ∈ Finset.range (m + 1), g l t * binomSeq F l t =
          (∑ l ∈ Finset.range (m + 1), binomSeq F l t • W₁ l t) r c -
            (∑ l ∈ Finset.range (m + 1), binomSeq F l t • W₂ l t) r c := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l hl ↦ by simp only [g, hl, ↓reduceIte]; ring
      rw [hdiff, hkt, sub_self]
    have hgj := (linearIndependent_iff'.mp (linearIndependent_geomSubalgebra_binomSeq (F := F)))
      (Finset.range (m + 1)) (fun l ↦ ⟨g l, hg_mem l⟩) hsum j hj
    have hgj' : g j k = 0 := congrFun (congrArg Subtype.val hgj) k
    simp only [g, hj, ↓reduceIte] at hgj'
    exact sub_eq_zero.mp hgj'

/-- Every sequence in $F_{\mathcal{S}}[\mathcal{T}]$ is annihilated by a monic split polynomial
in the shift operator $T$. -/
theorem exists_monic_splits_aeval_shiftOp_eq_zero [Field F] {u : ℕ → F} (hu : u ∈ recSubspace F) :
    ∃ P : F[X], P.Monic ∧ P.Splits ∧ Polynomial.aeval (shiftOp F) P u = 0 := by
  have hadd : ∀ {x y : ℕ → F} {P Q : F[X]}, P.Monic → P.Splits →
      Polynomial.aeval (shiftOp F) P x = 0 → Q.Monic → Q.Splits →
      Polynomial.aeval (shiftOp F) Q y = 0 →
      ∃ R : F[X], R.Monic ∧ R.Splits ∧ Polynomial.aeval (shiftOp F) R (x + y) = 0 := by
    intro x y P Q hPm hPs hPx hQm hQs hQy
    refine ⟨P * Q, hPm.mul hQm, hPs.mul hQs, ?_⟩
    rw [map_mul, mul_apply_eq_comp, map_add, hQy, add_zero, ← mul_apply_eq_comp,
      ← map_mul, mul_comm P Q, map_mul, mul_apply_eq_comp, hPx, map_zero]
  have hnonGeom : ∀ v ∈ nonGeomSubspace F,
      ∃ P : F[X], P.Monic ∧ P.Splits ∧ Polynomial.aeval (shiftOp F) P v = 0 := fun v hv ↦ by
    rw [nonGeomSubspace_def] at hv
    refine Submodule.span_induction (p := fun w _ ↦
        ∃ P : F[X], P.Monic ∧ P.Splits ∧ Polynomial.aeval (shiftOp F) P w = 0)
      (fun w hw ↦ by
        obtain ⟨i, rfl⟩ := mem_deltaSeqSet_iff.mp hw
        exact ⟨X ^ (i + 1), Polynomial.monic_X_pow _, Polynomial.Splits.X_pow _,
          by simpa using shiftOp_pow_succ_deltaSeq (F := F) i⟩)
      ⟨1, Polynomial.monic_one, Polynomial.Splits.one, by simp⟩
      (fun _ _ _ _ ⟨_, h1, h2, h3⟩ ⟨_, h4, h5, h6⟩ ↦ hadd h1 h2 h3 h4 h5 h6)
      (fun c _ _ ⟨P, h1, h2, h3⟩ ↦ ⟨P, h1, h2, by rw [map_smul, h3, smul_zero]⟩) hv
  have hgeomBinom : ∀ w ∈ geomBinomSubspace F,
      ∃ P : F[X], P.Monic ∧ P.Splits ∧ Polynomial.aeval (shiftOp F) P w = 0 := fun w hw ↦ by
    rw [geomBinomSubspace_def] at hw
    refine Submodule.span_induction (p := fun z _ ↦
        ∃ P : F[X], P.Monic ∧ P.Splits ∧ Polynomial.aeval (shiftOp F) P z = 0)
      (by
        rintro _ ⟨⟨i, a⟩, rfl⟩
        refine ⟨(X - C (a : F)) ^ (i + 1), (Polynomial.monic_X_sub_C _).pow _,
          (Polynomial.Splits.X_sub_C _).pow _, ?_⟩
        rw [geomBinomBasisFun_def, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one]
        exact shiftOp_sub_smul_pow_of_lt_binomSeq_mul_geomSeq (a : F) (Nat.lt_succ_self i))
      ⟨1, Polynomial.monic_one, Polynomial.Splits.one, by simp⟩
      (fun _ _ _ _ ⟨_, h1, h2, h3⟩ ⟨_, h4, h5, h6⟩ ↦ hadd h1 h2 h3 h4 h5 h6)
      (fun c _ _ ⟨P, h1, h2, h3⟩ ↦ ⟨P, h1, h2, by rw [map_smul, h3, smul_zero]⟩) hw
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp (recSubspace_def F ▸ hu)
  obtain ⟨_, h1, h2, h3⟩ := hnonGeom v hv
  obtain ⟨_, h4, h5, h6⟩ := hgeomBinom w hw
  exact hadd h1 h2 h3 h4 h5 h6

/-- Applying $P(T)$ to an entry sequence $((A^m)_{ij})_{m \ge 0}$ evaluates $(A^k P(A))_{ij}$. -/
theorem aeval_shiftOp_matrixPowerSeq_apply [Field F] [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (P : F[X]) (i j : n) (k : ℕ) :
    Polynomial.aeval (shiftOp F) P (fun m ↦ (A ^ m) i j) k =
      (A ^ k * Polynomial.aeval A P) i j := by
  induction P using Polynomial.induction_on' generalizing k with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, mul_add, Matrix.add_apply]
  | monomial d c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Pi.smul_apply, shiftOp_pow_apply, smul_eq_mul, mul_smul_comm,
      Matrix.smul_apply, ← pow_add]

/-- Characterization of $F_{\mathcal{S}^\circ}$ (Section 1, `main.tex:128`): a sequence belongs to
$F_{\mathcal{S}^\circ}$ if and only if it is annihilated in the shift operator by a monic split
polynomial whose only root is $0$. -/
theorem mem_nonGeomSubspace_iff_exists_poly [Field F] (u : ℕ → F) :
    u ∈ nonGeomSubspace F ↔
      ∃ P : F[X], P.Monic ∧ P.Splits ∧ (∀ μ : F, P.IsRoot μ → μ = 0) ∧
        Polynomial.aeval (shiftOp F) P u = 0 := by
  rw [mem_nonGeomSubspace_iff_exists_shiftOp_pow]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨X ^ m, Polynomial.monic_X_pow m, Polynomial.Splits.X_pow m, fun μ hμ ↦ ?_, ?_⟩
    · simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X] at hμ
      exact eq_zero_of_pow_eq_zero hμ
    · simpa using hm
  · rintro ⟨P, hPm, hPs, hP0, hPu⟩
    refine ⟨P.natDegree, ?_⟩
    have hP_eq : P = X ^ P.natDegree := by
      have hroots : P.roots = Multiset.replicate P.natDegree (0 : F) :=
        Multiset.eq_replicate.mpr ⟨hPs.natDegree_eq_card_roots.symm, fun μ hμ ↦
          hP0 μ (Polynomial.isRoot_of_mem_roots hμ)⟩
      have h := hPs.eq_prod_roots_of_monic hPm
      rwa [hroots, Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero] at h
    rw [hP_eq, map_pow, Polynomial.aeval_X] at hPu
    exact hPu

end MatrixSequenceSpaces

/-! ### Spectral projection API for split matrices -/

section SpectralProjectionAPI

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- The linear endomorphism of $n \to F$ associated with a matrix $A \in \mathrm{Matrix}\;n\;n\;F$
via `Matrix.toLinAlgEquiv'`. -/
noncomputable def endOf (A : Matrix n n F) : Module.End F (n → F) :=
  Matrix.toLinAlgEquiv' A

theorem endOf_def (A : Matrix n n F) : endOf A = Matrix.toLinAlgEquiv' A := by rfl

/-- The minimal polynomial of a finite square matrix over a field is nonzero. -/
theorem minpoly_ne_zero (A : Matrix n n F) : minpoly F A ≠ 0 :=
  minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)

/-- Every root of $m_A$ has positive multiplicity in $m_A$. -/
theorem rootMult_pos_of_mem {A : Matrix n n F} {μ : F} (hμ : μ ∈ minpolyRoots A) :
    0 < rootMult A μ := by
  rw [rootMult_def]
  exact (Polynomial.rootMultiplicity_pos (minpoly_ne_zero A)).mpr
    (Polynomial.isRoot_of_mem_roots (mem_minpolyRoots_iff.mp hμ))

/-- Any scalar outside `minpolyRoots A` has multiplicity $0$ in $m_A$. -/
theorem rootMult_eq_zero_of_notMem {A : Matrix n n F} {μ : F} (hμ : μ ∉ minpolyRoots A) :
    rootMult A μ = 0 := by
  rw [rootMult_def, Polynomial.rootMultiplicity_eq_zero_iff]
  exact fun hr ↦
    (hμ (mem_minpolyRoots_iff.mpr ((Polynomial.mem_roots (minpoly_ne_zero A)).mpr hr))).elim

/-- Any scalar with positive multiplicity in $m_A$ belongs to `minpolyRoots A`. -/
theorem mem_minpolyRoots_of_rootMult_pos {A : Matrix n n F} {μ : F} (h : 0 < rootMult A μ) :
    μ ∈ minpolyRoots A :=
  mem_minpolyRoots_iff.mpr ((Polynomial.mem_roots (minpoly_ne_zero A)).mpr
    ((Polynomial.rootMultiplicity_pos (minpoly_ne_zero A)).mp (rootMult_def A μ ▸ h)))

/-- The multiplicity of $0$ in $m_A$ equals the Drazin index of $A$. -/
theorem rootMult_zero_eq_drazinIndex (A : Matrix n n F) : rootMult A 0 = drazinIndex A := by
  rw [rootMult_def, Matrix.drazinIndex_eq_rootMultiplicity_minpoly A]

/-- The scalar matrix `Matrix.scalar n μ` coincides with `algebraMap F (Matrix n n F) μ`. -/
theorem scalar_eq_algebraMap (μ : F) :
    Matrix.scalar n μ = algebraMap F (Matrix n n F) μ := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, Algebra.algebraMap_eq_smul_one, h]

private lemma scalar_eq_smul_one (μ : F) :
    Matrix.scalar n μ = μ • (1 : Matrix n n F) := by
  rw [scalar_eq_algebraMap, Algebra.algebraMap_eq_smul_one]

/-- The endomorphism `endOf (Matrix.scalar n μ)` equals `μ • 1`. -/
theorem endOf_scalar (μ : F) :
    endOf (Matrix.scalar n μ) = μ • (1 : Module.End F (n → F)) := by
  rw [endOf_def, scalar_eq_algebraMap, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]

/-- Any two polynomials in the same matrix $A$ commute. -/
theorem commute_of_mem_adjoin {A B C : Matrix n n F}
    (hB : B ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)))
    (hC : C ∈ Algebra.adjoin F ({A} : Set (Matrix n n F))) : Commute B C := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hB hC
  obtain ⟨p, rfl⟩ := hB; obtain ⟨q, rfl⟩ := hC
  change Polynomial.aeval A p * Polynomial.aeval A q = Polynomial.aeval A q * Polynomial.aeval A p
  rw [← map_mul, mul_comm, map_mul]

/-- Every spectral projection $\pi_\mu$ lies in the subalgebra $F[A]$ generated by $A$. -/
theorem matrixSpectralProj_mem_adjoin (A : Matrix n n F) (μ : F) :
    matrixSpectralProj A μ ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) := by
  rw [matrixSpectralProj_def]; exact Polynomial.aeval_mem_adjoin_singleton F A

/-- The shifted matrix $A - \mu I_q$ lies in the subalgebra $F[A]$ generated by $A$. -/
theorem sub_scalar_mem_adjoin (A : Matrix n n F) (μ : F) :
    A - Matrix.scalar n μ ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) := by
  rw [scalar_eq_algebraMap]
  exact sub_mem (Algebra.subset_adjoin (Set.mem_singleton A)) (algebraMap_mem _ μ)

private lemma aeval_X_sub_C_pow (A : Matrix n n F) (μ : F) (k : ℕ) :
    Polynomial.aeval A ((X - C μ) ^ k) = (A - Matrix.scalar n μ) ^ k := by
  rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← scalar_eq_algebraMap]

/-- If the characteristic polynomial of a matrix $A$ splits over $F$, then its minimal polynomial
also splits over $F$. -/
theorem splits_minpoly_of_splits_charpoly {A : Matrix n n F} (hchar : (Matrix.charpoly A).Splits) :
    (minpoly F A).Splits :=
  hchar.of_dvd (Matrix.charpoly_monic A).ne_zero (Matrix.minpoly_dvd_charpoly A)

/-- Factorization of a split minimal polynomial over its distinct roots in $F$:
$m_A(X) = \prod_{\mu \in \mathrm{roots}(m_A)} (X - \mu)^{t_\mu}$. -/
theorem minpoly_eq_prod_X_sub_C_pow {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    minpoly F A = ∏ μ ∈ minpolyRoots A, (X - C μ) ^ rootMult A μ := by
  classical
  rw [hsplit.eq_prod_roots_of_monic (minpoly.monic (Algebra.IsIntegral.isIntegral A)),
    Finset.prod_multiset_map_count]
  refine Finset.prod_congr (by ext μ; simp [mem_minpolyRoots_iff]) fun μ _ ↦ ?_
  rw [Polynomial.count_roots, rootMult_def]

/-- Evaluating $\prod_{\mu \in \mathrm{roots}(m_A)} (X - \mu)^{t_\mu}$ at $A$ yields $0$ whenever
$m_A$ splits over $F$. -/
theorem aeval_prod_minpolyRoots_eq_zero {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    Polynomial.aeval A (∏ μ ∈ minpolyRoots A, (X - C μ) ^ rootMult A μ) = 0 := by
  rw [← minpoly_eq_prod_X_sub_C_pow hsplit, minpoly.aeval]

private lemma endOf_matrixSpectralProj (A : Matrix n n F) (μ : F) :
    endOf (matrixSpectralProj A μ) =
      (endOf A).primarySpectralProj (minpolyRoots A)
        (isUnit_sub_of_mem_minpolyRoots A) (rootMult A) μ := by
  rw [endOf_def, endOf_def, matrixSpectralProj_def, Module.End.primarySpectralProj_def]
  exact (Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom A _).symm

private lemma aeval_endOf_prod_eq_zero {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    Polynomial.aeval (endOf A) (∏ μ ∈ minpolyRoots A, (X - C μ) ^ rootMult A μ) = 0 := by
  rw [endOf_def]
  exact (Polynomial.aeval_algHom_apply Matrix.toLinAlgEquiv'.toAlgHom A _).trans
    (by rw [aeval_prod_minpolyRoots_eq_zero hsplit, map_zero])

/-- Resolution of the identity: $\sum_{\mu \in \mathrm{roots}(m_A)} \pi_\mu = I_q$. -/
theorem sum_matrixSpectralProj {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    ∑ μ ∈ minpolyRoots A, matrixSpectralProj A μ = 1 := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_sum, map_one]
  simpa only [← endOf_def, endOf_matrixSpectralProj] using
    Module.End.sum_primarySpectralProj (isUnit_sub_of_mem_minpolyRoots A)
      (aeval_endOf_prod_eq_zero hsplit)

/-- Every spectral projection $\pi_\mu$ of a split matrix is idempotent. -/
theorem isIdempotentElem_matrixSpectralProj {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    (μ : F) :
    IsIdempotentElem (matrixSpectralProj A μ) := by
  change matrixSpectralProj A μ * matrixSpectralProj A μ = matrixSpectralProj A μ
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul]
  simpa only [← endOf_def, endOf_matrixSpectralProj] using
    (Module.End.isIdempotentElem_primarySpectralProj (isUnit_sub_of_mem_minpolyRoots A)
      (aeval_endOf_prod_eq_zero hsplit) μ).eq

/-- Spectral projections at distinct scalars are mutually orthogonal: $\pi_\mu \pi_\nu = 0$ for
$\mu \ne \nu$. -/
theorem matrixSpectralProj_mul_of_ne {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ ν : F} (h : μ ≠ ν) :
    matrixSpectralProj A μ * matrixSpectralProj A ν = 0 := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul, map_zero]
  simpa only [← endOf_def, endOf_matrixSpectralProj] using
    Module.End.primarySpectralProj_mul_primarySpectralProj_of_ne
      (isUnit_sub_of_mem_minpolyRoots A) (aeval_endOf_prod_eq_zero hsplit) h

/-- The spectral projection $\pi_\mu$ vanishes for every scalar $\mu$ outside the roots of
$m_A$. -/
theorem matrixSpectralProj_of_notMem {A : Matrix n n F} {μ : F} (h : μ ∉ minpolyRoots A) :
    matrixSpectralProj A μ = 0 := by
  rw [matrixSpectralProj_def, Module.End.primarySpectralProjPoly_of_notMem _ _ _ h, map_zero]

/-- $A$ commutes with every spectral projection $\pi_\mu$. -/
theorem commute_matrixSpectralProj (A : Matrix n n F) (μ : F) :
    Commute A (matrixSpectralProj A μ) :=
  commute_of_mem_adjoin (Algebra.subset_adjoin (Set.mem_singleton A))
    (matrixSpectralProj_mem_adjoin A μ)

/-- Any two spectral projections $\pi_\mu, \pi_\nu$ commute with each other. -/
theorem commute_matrixSpectralProj_matrixSpectralProj (A : Matrix n n F) (μ ν : F) :
    Commute (matrixSpectralProj A μ) (matrixSpectralProj A ν) :=
  commute_of_mem_adjoin (matrixSpectralProj_mem_adjoin A μ) (matrixSpectralProj_mem_adjoin A ν)

/-- $(A - \mu I_q)^{t_\mu} \pi_\mu = 0$ for every scalar $\mu \in F$. -/
theorem pow_sub_scalar_mul_matrixSpectralProj_eq_zero {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) (μ : F) :
    (A - Matrix.scalar n μ) ^ rootMult A μ * matrixSpectralProj A μ = 0 := by
  by_cases hμ : μ ∈ minpolyRoots A
  · apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_pow, map_sub, map_zero]
    refine LinearMap.ext fun v ↦ ?_
    have hmem : endOf (matrixSpectralProj A μ) v ∈ (endOf A).genEigenspace μ (rootMult A μ) := by
      rw [endOf_matrixSpectralProj, ← Module.End.range_primarySpectralProj
        (isUnit_sub_of_mem_minpolyRoots A) (aeval_endOf_prod_eq_zero hsplit) hμ]
      exact LinearMap.mem_range_self _ v
    rw [Module.End.mem_genEigenspace_nat] at hmem
    change ((endOf A - endOf (Matrix.scalar n μ)) ^ rootMult A μ)
      (endOf (matrixSpectralProj A μ) v) = 0
    rw [endOf_scalar μ]; exact hmem
  · rw [matrixSpectralProj_of_notMem hμ, mul_zero]

/-- $(A - \mu I_q)^i \pi_\mu = 0$ whenever $t_\mu \le i$. -/
theorem pow_sub_scalar_mul_proj_eq_zero_of_le {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) {μ : F} {i : ℕ} (hi : rootMult A μ ≤ i) :
    (A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, pow_add, mul_assoc, pow_sub_scalar_mul_matrixSpectralProj_eq_zero hsplit μ,
    mul_zero]

/-- $A^i \pi_0 = 0$ whenever $\mathrm{ind}(A) \le i$. -/
theorem pow_mul_proj_zero_eq_zero_of_le {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) {i : ℕ} (hi : drazinIndex A ≤ i) :
    A ^ i * matrixSpectralProj A 0 = 0 := by
  simpa using pow_sub_scalar_mul_proj_eq_zero_of_le hsplit (μ := 0)
    (by rw [rootMult_zero_eq_drazinIndex]; exact hi)

/-- For every root $\mu$ of $m_A$ and every $i < t_\mu$, $(A - \mu I_q)^i \pi_\mu \ne 0$. -/
theorem pow_sub_scalar_mul_matrixSpectralProj_ne_zero {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) {μ : F} (hμ : μ ∈ minpolyRoots A)
    {i : ℕ} (hi : i < rootMult A μ) :
    (A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ ≠ 0 := by
  classical
  intro hzero
  let R : F[X] := ∏ ν ∈ (minpolyRoots A).erase μ, (X - C ν) ^ rootMult A ν
  let q : F[X] := (X - C μ) ^ i * R
  have hR_mon : R.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun ν _ ↦ (Polynomial.monic_X_sub_C ν).pow _
  have hq_mon : q.Monic := ((Polynomial.monic_X_sub_C μ).pow i).mul hR_mon
  have hq_aeval : Polynomial.aeval A q = 0 := by
    rw [← mul_one (Polynomial.aeval A q), ← sum_matrixSpectralProj hsplit, Finset.mul_sum]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    by_cases hτμ : τ = μ
    · subst hτμ
      rw [show q = R * (X - C τ) ^ i from mul_comm _ _, map_mul, mul_assoc, aeval_X_sub_C_pow,
        hzero, mul_zero]
    · have hτe : τ ∈ (minpolyRoots A).erase μ := Finset.mem_erase.mpr ⟨hτμ, hτ⟩
      have hR' : R = (∏ ν ∈ ((minpolyRoots A).erase μ).erase τ, (X - C ν) ^ rootMult A ν) *
          (X - C τ) ^ rootMult A τ := by
        rw [mul_comm]; exact (Finset.mul_prod_erase _ _ hτe).symm
      simp only [q, hR', map_mul, mul_assoc, aeval_X_sub_C_pow,
        pow_sub_scalar_mul_matrixSpectralProj_eq_zero hsplit τ, mul_zero]
  have hdeg_le := Polynomial.natDegree_le_of_dvd (minpoly.dvd F A hq_aeval) hq_mon.ne_zero
  have hm_eq : minpoly F A = (X - C μ) ^ rootMult A μ * R := by
    rw [minpoly_eq_prod_X_sub_C_pow hsplit, ← Finset.mul_prod_erase _ _ hμ]
  have hm_deg : (minpoly F A).natDegree = rootMult A μ + R.natDegree := by
    rw [hm_eq, ((Polynomial.monic_X_sub_C μ).pow _).natDegree_mul hR_mon,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hq_deg : q.natDegree = i + R.natDegree := by
    rw [((Polynomial.monic_X_sub_C μ).pow i).natDegree_mul hR_mon,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  omega

/-- Every spectral projection $\pi_\mu$ at a root $\mu$ of $m_A$ is nonzero. -/
theorem matrixSpectralProj_ne_zero_of_mem {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ : F} (hμ : μ ∈ minpolyRoots A) :
    matrixSpectralProj A μ ≠ 0 := by
  simpa using pow_sub_scalar_mul_matrixSpectralProj_ne_zero hsplit hμ (rootMult_pos_of_mem hμ)

/-- Sum of spectral projections over nonzero eigenvalues:
$\sum_{\mu \in \mathrm{spec}^*(A)} \pi_\mu = I_q - \pi_0$. -/
theorem sum_nonzeroSpectrum_matrixSpectralProj {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    ∑ μ ∈ nonzeroSpectrum A, matrixSpectralProj A μ = 1 - matrixSpectralProj A 0 := by
  classical
  have hsum := sum_matrixSpectralProj hsplit
  by_cases h0 : (0 : F) ∈ minpolyRoots A
  · have herase : nonzeroSpectrum A = (minpolyRoots A).erase 0 := by
      ext μ; simp [mem_nonzeroSpectrum_iff]
    rw [herase, ← Finset.add_sum_erase _ _ h0] at *
    exact eq_sub_of_add_eq' hsum
  · have heq : nonzeroSpectrum A = minpolyRoots A := by
      ext μ; simp only [mem_nonzeroSpectrum_iff, and_iff_right_iff_imp]
      rintro hμ rfl; exact h0 hμ
    rw [heq, hsum, matrixSpectralProj_of_notMem h0, sub_zero]

/-- Powers of $A$ restricted to the $\mu$-generalized eigenspace expand binomially for every
nonzero eigenvalue $\mu$:
$A^k \pi_\mu = \sum_{i=0}^{t_\mu - 1} \binom{k}{i} \mu^{k - i} (A - \mu I_q)^i \pi_\mu$. -/
theorem pow_mul_matrixSpectralProj_eq {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ : F} (hμ : μ ∈ nonzeroSpectrum A) (k : ℕ) :
    A ^ k * matrixSpectralProj A μ =
      ∑ i ∈ Finset.range (rootMult A μ),
        ((Nat.choose k i : F) * μ ^ k * (μ ^ i)⁻¹) •
          ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) := by
  have hμ0 : μ ≠ 0 := (mem_nonzeroSpectrum_iff.mp hμ).1
  have hcomm : Commute (A - Matrix.scalar n μ) (Matrix.scalar n μ) :=
    commute_of_mem_adjoin (sub_scalar_mem_adjoin A μ)
      ((scalar_eq_algebraMap (n := n) μ).symm ▸ algebraMap_mem _ μ)
  have hAk : A ^ k = ∑ i ∈ Finset.range (k + 1),
      (A - Matrix.scalar n μ) ^ i * (Matrix.scalar n μ) ^ (k - i) *
        (Nat.choose k i : Matrix n n F) := by
    conv_lhs =>
      rw [show A = (A - Matrix.scalar n μ) + Matrix.scalar n μ from (sub_add_cancel _ _).symm]
    exact hcomm.add_pow k
  rw [hAk, Finset.sum_mul]
  let M := max (k + 1) (rootMult A μ)
  have h1 : ∑ i ∈ Finset.range (k + 1),
        (A - Matrix.scalar n μ) ^ i * (Matrix.scalar n μ) ^ (k - i) *
          (Nat.choose k i : Matrix n n F) * matrixSpectralProj A μ =
      ∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : F) * μ ^ k * (μ ^ i)⁻¹) •
          ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : μ ^ (k - i) = μ ^ k * (μ ^ i)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero i hμ0), ← pow_add, Nat.sub_add_cancel hik]
    have hsc : (Matrix.scalar n μ) ^ (k - i) = (μ ^ (k - i)) • (1 : Matrix n n F) := by
      rw [← map_pow, scalar_eq_smul_one]
    have hnat : (Nat.choose k i : Matrix n n F) = (Nat.choose k i : F) • (1 : Matrix n n F) := by
      rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul F]
    rw [hsc, hnat, hpow]; simp [mul_assoc, smul_smul, mul_comm, mul_left_comm]
  rw [h1, Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) (rootMult A μ)))
    fun i _ hni ↦ by
      rw [Finset.mem_range] at hni; simp [Nat.choose_eq_zero_of_lt (show k < i by omega)]]
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) (rootMult A μ)))
    fun i _ hni ↦ ?_
  rw [Finset.mem_range] at hni
  rw [pow_sub_scalar_mul_proj_eq_zero_of_le hsplit (by omega), smul_zero]

/-- For every $k \in \mathbb{N}$, the $k$-th term of the non-geometric part equals $A^k \pi_0$. -/
theorem matrixNonGeomPart_eq_pow_mul_spectralProj_zero {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) (k : ℕ) :
    matrixNonGeomPart A k = A ^ k * matrixSpectralProj A 0 := by
  rw [matrixNonGeomPart_apply]
  by_cases hk : k < drazinIndex A
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by rw [deltaSeq_of_ne hik.symm, zero_smul])
      (fun hnk ↦ (hnk (Finset.mem_range.mpr hk)).elim), deltaSeq_same, one_smul]
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [deltaSeq_of_ne (by omega), zero_smul]]
    exact (pow_mul_proj_zero_eq_zero_of_le hsplit (by omega)).symm

/-- The spectral projection of $A$ at $0$ coincides with the Drazin spectral idempotent
$I_q - A A^D$. -/
theorem matrixSpectralProj_zero_eq_drazinSpectralIdempotent {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    matrixSpectralProj A 0 = drazinSpectralIdempotent A := by
  have hD : IsDrazinInvertible A := Matrix.isDrazinInvertible A
  set e₀ := drazinSpectralIdempotent A
  set π₀ := matrixSpectralProj A 0
  rcases Nat.eq_zero_or_pos (drazinIndex A) with hs0 | hs_pos
  · have h0not : (0 : F) ∉ minpolyRoots A := fun hm ↦ by
      have := rootMult_pos_of_mem hm; rw [rootMult_zero_eq_drazinIndex, hs0] at this; omega
    rw [show π₀ = 0 from matrixSpectralProj_of_notMem h0not,
      show e₀ = 0 from
        (hD.drazinIndex_eq_zero_iff_isUnit.mp hs0).drazinSpectralIdempotent_eq_zero]
  · have hpi0_mul : π₀ * (1 - e₀) = 0 := by
      obtain ⟨x, hx⟩ := hD.exists_isDrazinInverseOf_drazinIndex
      have h1sub : 1 - e₀ = A * x := by
        dsimp only [e₀]; rw [hx.drazinSpectralIdempotent_eq, sub_sub_cancel]
      rw [h1sub, ← pow_mul_pow_eq_mul_of_commute_of_mul_self hx.commute hx.mul_self hs_pos,
        ← mul_assoc, ((commute_matrixSpectralProj A 0).pow_left (drazinIndex A)).symm.eq,
        pow_mul_proj_zero_eq_zero_of_le hsplit le_rfl, zero_mul]
    have hAe0 : A ^ drazinIndex A * e₀ = 0 := by
      have h1 : (A * e₀) ^ drazinIndex A = 0 :=
        (hD.mul_drazinSpectralIdempotent_pow_eq_zero_iff hs_pos).mpr le_rfl
      have h2 : (A * e₀) ^ drazinIndex A = A ^ drazinIndex A * e₀ := by
        rw [(commute_drazinSpectralIdempotent A).mul_pow,
          show drazinIndex A = (drazinIndex A - 1) + 1 by omega,
          (isIdempotentElem_drazinSpectralIdempotent A).pow_succ_eq]
      exact h2.symm.trans h1
    have hone_sub : (1 - π₀) * e₀ = 0 := by
      rw [← sum_nonzeroSpectrum_matrixSpectralProj hsplit, Finset.sum_mul]
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      have hμ0 : μ ≠ 0 := (mem_nonzeroSpectrum_iff.mp hμ).1
      obtain ⟨u, v, huv⟩ := Module.End.isCoprime_X_sub_C_pow_of_isUnit_sub
        (show IsUnit (μ - 0) by simpa using isUnit_iff_ne_zero.mpr hμ0)
        (drazinIndex A) (rootMult A μ)
      have huvA : Polynomial.aeval A u * A ^ drazinIndex A +
          Polynomial.aeval A v * (A - Matrix.scalar n μ) ^ rootMult A μ = 1 := by
        have h := congrArg (Polynomial.aeval A) huv
        rw [map_add, map_mul, map_mul, aeval_X_sub_C_pow, aeval_X_sub_C_pow, map_one] at h
        simpa using h
      calc matrixSpectralProj A μ * e₀ = 1 * (matrixSpectralProj A μ * e₀) := (one_mul _).symm
        _ = Polynomial.aeval A u * (matrixSpectralProj A μ * (A ^ drazinIndex A * e₀)) +
            Polynomial.aeval A v *
              ((A - Matrix.scalar n μ) ^ rootMult A μ * matrixSpectralProj A μ) * e₀ := by
          rw [← huvA, add_mul, mul_assoc, mul_assoc, ← mul_assoc (A ^ drazinIndex A),
            ((commute_matrixSpectralProj A μ).pow_left (drazinIndex A)).eq, mul_assoc,
            mul_assoc (Polynomial.aeval A v),
            ← mul_assoc ((A - Matrix.scalar n μ) ^ rootMult A μ)]
        _ = 0 := by rw [hAe0, pow_sub_scalar_mul_matrixSpectralProj_eq_zero hsplit μ]; simp
    exact (sub_eq_zero.mp (by simpa [mul_sub] using hpi0_mul)).trans
      (sub_eq_zero.mp (by simpa [sub_mul] using hone_sub)).symm

/-- A split matrix $A$ is nilpotent if and only if its nonzero spectrum is empty. -/
theorem isNilpotent_iff_nonzeroSpectrum_eq_empty {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    IsNilpotent A ↔ nonzeroSpectrum A = ∅ := by
  constructor
  · rintro ⟨m, hm⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ; obtain ⟨hμ0, hμr⟩ := mem_nonzeroSpectrum_iff.mp hμ
    obtain ⟨q, hq⟩ := minpoly.dvd F A (show Polynomial.aeval A (X ^ m) = 0 by simpa using hm)
    have hroot : Polynomial.eval μ (X ^ m : F[X]) = 0 := by
      rw [hq, Polynomial.eval_mul, Polynomial.isRoot_of_mem_roots (mem_minpolyRoots_iff.mp hμr),
        zero_mul]
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hroot
    exact hμ0 (eq_zero_of_pow_eq_zero hroot)
  · intro hemp
    have hm : minpoly F A = X ^ rootMult A 0 := by
      rw [minpoly_eq_prod_X_sub_C_pow hsplit]
      by_cases h0 : (0 : F) ∈ minpolyRoots A
      · have hsub : minpolyRoots A = {0} := by
          ext μ; simp only [Finset.mem_singleton]
          refine ⟨fun hμ ↦ by_contra fun hne ↦
            Finset.notMem_empty μ (hemp ▸ mem_nonzeroSpectrum_iff.mpr ⟨hne, hμ⟩),
            fun h ↦ h ▸ h0⟩
        rw [hsub, Finset.prod_singleton, map_zero, sub_zero]
      · have hsub : minpolyRoots A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦
          Finset.notMem_empty μ
            (hemp ▸ mem_nonzeroSpectrum_iff.mpr ⟨fun h ↦ h0 (h ▸ hμ), hμ⟩)
        rw [hsub, Finset.prod_empty, rootMult_eq_zero_of_notMem h0, pow_zero]
    exact ⟨rootMult A 0, by simpa [hm] using minpoly.aeval F A⟩

/-- A finite sum of pairwise commuting nilpotent ring elements is nilpotent. -/
theorem isNilpotent_finset_sum_of_commute {R ι : Type*} [Ring R] (s : Finset ι) (f : ι → R)
    (hnil : ∀ i ∈ s, IsNilpotent (f i)) (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (f i) (f j)) :
    IsNilpotent (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Commute.sum_right _ _ _ fun i hi ↦
      hcomm a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)).isNilpotent_add
      (hnil a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hnil i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj ↦
          hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)))

/-- The semisimple part $\sum_{\mu \in \mathrm{roots}(m_A)} \mu \pi_\mu$ of a split matrix $A$. -/
noncomputable def semisimpleMat (A : Matrix n n F) : Matrix n n F :=
  ∑ μ ∈ minpolyRoots A, μ • matrixSpectralProj A μ

theorem semisimpleMat_def (A : Matrix n n F) :
    semisimpleMat A = ∑ μ ∈ minpolyRoots A, μ • matrixSpectralProj A μ := by rfl

/-- The semisimple part of $A$ lies in the polynomial subalgebra $F[A]$. -/
theorem semisimpleMat_mem_adjoin (A : Matrix n n F) :
    semisimpleMat A ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) := by
  rw [semisimpleMat_def]
  exact sum_mem fun μ _ ↦ Subalgebra.smul_mem _ (matrixSpectralProj_mem_adjoin A μ) μ

/-- Powers of the semisimple part expand spectrally as $\sum_\mu \mu^k \pi_\mu$. -/
theorem semisimpleMat_pow {A : Matrix n n F} (hsplit : (minpoly F A).Splits) (k : ℕ) :
    semisimpleMat A ^ k = ∑ μ ∈ minpolyRoots A, μ ^ k • matrixSpectralProj A μ := by
  induction k with
  | zero => simp [sum_matrixSpectralProj hsplit]
  | succ k ih =>
    rw [pow_succ, ih, semisimpleMat_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single μ
      (fun ν _ hνμ ↦ by
        rw [smul_mul_smul_comm, matrixSpectralProj_mul_of_ne hsplit hνμ.symm, smul_zero])
      (fun hn ↦ (hn hμ).elim), smul_mul_smul_comm,
      (isIdempotentElem_matrixSpectralProj hsplit μ).eq, pow_succ]

/-- The semisimple part of a split matrix $A$ is diagonalizable. -/
theorem isDiagonalizable_semisimpleMat {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    (semisimpleMat A).IsDiagonalizable := by
  classical
  refine Matrix.isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero (s := minpolyRoots A) ?_
  have hmul : ∀ μ ∈ minpolyRoots A,
      (semisimpleMat A - Matrix.scalar n μ) * matrixSpectralProj A μ = 0 := fun μ hμ ↦ by
    rw [sub_mul, semisimpleMat_def, Finset.sum_mul, Finset.sum_eq_single μ
      (fun ν _ hνμ ↦ by rw [smul_mul_assoc, matrixSpectralProj_mul_of_ne hsplit hνμ, smul_zero])
      (fun hn ↦ (hn hμ).elim), smul_mul_assoc, (isIdempotentElem_matrixSpectralProj hsplit μ).eq,
      scalar_eq_smul_one, smul_mul_assoc, one_mul, sub_self]
  rw [← mul_one (Polynomial.aeval (semisimpleMat A) _), ← sum_matrixSpectralProj hsplit,
    Finset.mul_sum]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ hμ, mul_comm (X - C μ), map_mul, mul_assoc]
  have hsub : Polynomial.aeval (semisimpleMat A) (X - C μ) =
      semisimpleMat A - Matrix.scalar n μ := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← scalar_eq_algebraMap]
  rw [hsub, hmul μ hμ, mul_zero]

end SpectralProjectionAPI

end Papers.arxiv_2007_10199

end
