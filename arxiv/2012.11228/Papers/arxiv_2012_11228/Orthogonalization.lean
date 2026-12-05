module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Menzen, Manon Kok, Kim Batselier,
   "Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation",
   arXiv:2012.11228, https://arxiv.org/abs/2012.11228, DOI: https://doi.org/10.1137/20m1386414.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2012_11228.TensorPreliminaries
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# QR Orthogonalization in the Bayesian ALS Framework for Tensor Trains

Formalization of Section 4 (`4_Orthogonalization.tex`, `(4.1)`–`(4.9)`, `fig:intositek`,
`fig:qr_rl`, `fig:covorth`, Example 4.1 `fig:ex2`, `eq:mPortho`, and Algorithm 4.1 `alg:ortho`)
of Clara Menzen, Manon Kok, and Kim Batselier, *Alternating Linear Scheme in a Bayesian Framework
for Low-Rank Tensor Approximation* (`arXiv:2012.11228`).

## Main declarations
* `absorbRight`, `absorbLeft`, `absorbRight_eq_modeProd`, `absorbLeft_eq_modeProd`,
  `coreLeftMat_absorbRight`, `coreRightMat_absorbLeft`.
* `ttOrthogonalizeStepRL`, `ttOrthogonalizeStepLR`, `isCoreRightOrthogonal_ttOrthogonalizeStepRL`,
  `eval_ttOrthogonalizeStepRL`, `isSiteMixedCanonical_ttOrthogonalizeStepRL`,
  `exists_siteOneMixedCanonical_sweep`, `isCoreLeftOrthogonal_ttOrthogonalizeStepLR`,
  `eval_ttOrthogonalizeStepLR`, `isSiteMixedCanonical_ttOrthogonalizeStepLR`.
* `kronRightOrthOp`, `kronLeftAbsorbRightOp`, `kronLeftOrthOp`, `kronRightAbsorbLeftOp`,
  `kronRightOrthOp_mulVec_coreVec`, `kronLeftAbsorbRightOp_mulVec_coreVec`,
  `kronLeftOrthOp_mulVec_coreVec`, `kronRightAbsorbLeftOp_mulVec_coreVec`,
  `map_linear_multivariateGaussian`, `posDef_mul_mul_transpose`, `iIndepFun_coreLinearTransform`,
  `map_blockDiagonal_multivariateGaussian`.
* `bayesianALSPostCov_siteMixedCanonical`, `bayesianALSPostMean_siteMixedCanonical`,
  `normalEq_siteMixedCanonical`, `orthoBayesianALSForwardStep`, `orthoBayesianALSBackwardStep`,
  `orthoBayesianALSSweep`, `exampleThreeCoreHalfSweep`,
  `exists_threeCore_qr_sweep_and_mPortho_witness`.

## Source correspondence
* `4_Orthogonalization.tex` (`arXiv:2012.11228`):
  –, , ,
  , , , .

## Formalization Notes
None.
-/
public section
open Matrix MeasureTheory ProbabilityTheory TensorTrain
open scoped Kronecker Matrix
namespace Papers.arxiv_2012_11228

section CoreAbsorption
variable {r₁ m r₂ r₂' : ℕ}
section Semiring
variable {R : Type*} [Semiring R]
/-- Mode-3 right absorption `G ×_3 M` in right-to-left TT orthogonalization (`eq:absorb`). -/
def absorbRight (G : Fin r₁ → Fin m → Fin r₂ → R) (M : Matrix (Fin r₂') (Fin r₂) R) :
    Fin r₁ → Fin m → Fin r₂' → R := fun α s β' ↦ ∑ β : Fin r₂, G α s β * M β' β
theorem absorbRight_def (G : Fin r₁ → Fin m → Fin r₂ → R) (M : Matrix (Fin r₂') (Fin r₂) R) :
    absorbRight G M = fun α s β' ↦ ∑ β : Fin r₂, G α s β * M β' β := by rfl
@[simp, grind =] theorem absorbRight_apply (G : Fin r₁ → Fin m → Fin r₂ → R)
    (M : Matrix (Fin r₂') (Fin r₂) R) (α : Fin r₁) (s : Fin m) (β' : Fin r₂') :
    absorbRight G M α s β' = ∑ β : Fin r₂, G α s β * M β' β := by rfl
/-- Mode-1 left absorption `G ×_1 M` in left-to-right TT orthogonalization (`eq:ortho_absorb`). -/
def absorbLeft (G : Fin r₂ → Fin m → Fin r₁ → R) (M : Matrix (Fin r₂') (Fin r₂) R) :
    Fin r₂' → Fin m → Fin r₁ → R := fun α' s γ ↦ ∑ α : Fin r₂, M α' α * G α s γ
theorem absorbLeft_def (G : Fin r₂ → Fin m → Fin r₁ → R) (M : Matrix (Fin r₂') (Fin r₂) R) :
    absorbLeft G M = fun α' s γ ↦ ∑ α : Fin r₂, M α' α * G α s γ := by rfl
@[simp, grind =] theorem absorbLeft_apply (G : Fin r₂ → Fin m → Fin r₁ → R)
    (M : Matrix (Fin r₂') (Fin r₂) R) (α' : Fin r₂') (s : Fin m) (γ : Fin r₁) :
    absorbLeft G M α' s γ = ∑ α : Fin r₂, M α' α * G α s γ := by rfl
/-- Left-matricization of `absorbRight G M` equals `coreLeftMat G * Mᵀ`. -/
theorem coreLeftMat_absorbRight (G : Fin r₁ → Fin m → Fin r₂ → R)
    (M : Matrix (Fin r₂') (Fin r₂) R) : coreLeftMat (absorbRight G M) = coreLeftMat G * Mᵀ :=
  (coreLeftMat_mul_transpose_right G M).symm
/-- Right-matricization of `absorbLeft G M` equals `M * coreRightMat G`. -/
theorem coreRightMat_absorbLeft (G : Fin r₂ → Fin m → Fin r₁ → R)
    (M : Matrix (Fin r₂') (Fin r₂) R) : coreRightMat (absorbLeft G M) = M * coreRightMat G := by
  ext α' ⟨s, γ⟩; simp [coreRightMat_apply, Matrix.mul_apply]
end Semiring
section ModeProdBridge
variable {R : Type*} [CommSemiring R]
/-- `absorbRight G M` coincides with `Matrix.modeProd` along mode `2` (1-based mode `3`). -/
theorem absorbRight_eq_modeProd (G : Fin r₁ → Fin m → Fin r₂ → R) (M : Matrix (Fin r₂') (Fin r₂) R)
    (α : Fin r₁) (s : Fin m) (β' : Fin r₂') : absorbRight G M α s β' =
      Matrix.modeProd (2 : Fin 3) M (fun idx : (k : Fin 3) → Fin (![r₁, m, r₂] k) ↦
        G (idx 0) (idx 1) (idx 2))
      (fun k : Fin 3 ↦ match k with | ⟨0, _⟩ => α | ⟨1, _⟩ => s | ⟨2, _⟩ => β') := by
  let idx' : (k : Fin 3) → Fin (Function.update ![r₁, m, r₂] 2 r₂' k) :=
    fun k ↦ match k with | ⟨0, _⟩ => α | ⟨1, _⟩ => s | ⟨2, _⟩ => β'
  rw [absorbRight_apply, Matrix.modeProd_apply (2 : Fin 3) M _ idx']
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [(Matrix.updateModeIndex_ne (by decide) idx' β).trans (Fin.ext rfl),
    (Matrix.updateModeIndex_ne (by decide) idx' β).trans (Fin.ext rfl),
    Matrix.updateModeIndex_same 2 idx' β, mul_comm]
  exact congrArg (fun x ↦ M x β * G α s β) (Fin.ext rfl)
/-- `absorbLeft G M` coincides with `Matrix.modeProd` along mode `0` (1-based mode `1`). -/
theorem absorbLeft_eq_modeProd (G : Fin r₂ → Fin m → Fin r₁ → R) (M : Matrix (Fin r₂') (Fin r₂) R)
    (α' : Fin r₂') (s : Fin m) (γ : Fin r₁) : absorbLeft G M α' s γ =
      Matrix.modeProd (0 : Fin 3) M (fun idx : (k : Fin 3) → Fin (![r₂, m, r₁] k) ↦
        G (idx 0) (idx 1) (idx 2))
      (fun k : Fin 3 ↦ match k with | ⟨0, _⟩ => α' | ⟨1, _⟩ => s | ⟨2, _⟩ => γ) := by
  let idx' : (k : Fin 3) → Fin (Function.update ![r₂, m, r₁] 0 r₂' k) :=
    fun k ↦ match k with | ⟨0, _⟩ => α' | ⟨1, _⟩ => s | ⟨2, _⟩ => γ
  rw [absorbLeft_apply, Matrix.modeProd_apply (0 : Fin 3) M _ idx']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.updateModeIndex_same 0 idx' α,
    (Matrix.updateModeIndex_ne (by decide) idx' α).trans (Fin.ext rfl),
    (Matrix.updateModeIndex_ne (by decide) idx' α).trans (Fin.ext rfl)]
  exact congrArg (fun x ↦ M x α * G α s γ) (Fin.ext rfl)
end ModeProdBridge
end CoreAbsorption

section TTOrthogonalizationSteps
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
/-- Right-to-left orthogonal factor matrix type at site `n` (`eq:qrstep`). -/
abbrev RLQMat (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (n : Fin d) (R : Type*) :=
  Matrix (Fin (I n) × Fin (r n.succ)) (Fin (r n.castSucc)) R
/-- Right-to-left square absorption matrix type at site `n` (`eq:absorb`). -/
abbrev RLRMat (r : Fin (d + 1) → ℕ) (n : Fin d) (R : Type*) :=
  Matrix (Fin (r n.castSucc)) (Fin (r n.castSucc)) R
/-- Left-to-right orthogonal factor matrix type at site `n` (`eq:qrstep_L`). -/
abbrev LRQMat (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (n : Fin d) (R : Type*) :=
  Matrix (Fin (r n.castSucc) × Fin (I n)) (Fin (r n.succ)) R
/-- Left-to-right square absorption matrix type at site `n` (`eq:ortho_absorb`). -/
abbrev LRRMat (r : Fin (d + 1) → ℕ) (n : Fin d) (R : Type*) :=
  Matrix (Fin (r n.succ)) (Fin (r n.succ)) R
section SemiringSteps
variable {R : Type*} [Semiring R]
/-- Right-to-left orthogonalization step (`eq:qrstep`–`eq:absorb`). -/
def ttOrthogonalizeStepRL (T : TTDecomposition d I r R) (n : Fin d) (_hn : 0 < n.1)
    (Q_R : RLQMat I r n R) (R_R : RLRMat r n R) : TTDecomposition d I r R where
  cores p := if hp : p = n then hp ▸ fun α s β ↦ Q_R (s, β) α
    else if h : p.1 + 1 = n.1 then absorbRight (T.cores p)
      (R_R.submatrix (Fin.cast (congrArg r (Fin.ext h))) (Fin.cast (congrArg r (Fin.ext h))))
    else T.cores p
@[simp] theorem ttOrthogonalizeStepRL_cores_self (T : TTDecomposition d I r R) (n : Fin d)
    (hn : 0 < n.1) (Q_R : RLQMat I r n R) (R_R : RLRMat r n R) :
    (ttOrthogonalizeStepRL T n hn Q_R R_R).cores n = fun α s β ↦ Q_R (s, β) α := by
  simp [ttOrthogonalizeStepRL]
theorem ttOrthogonalizeStepRL_cores_prev (T : TTDecomposition d I r R) (n : Fin d) (hn : 0 < n.1)
    (Q_R : RLQMat I r n R) (R_R : RLRMat r n R) {p : Fin d} (h : p.1 + 1 = n.1) :
    (ttOrthogonalizeStepRL T n hn Q_R R_R).cores p = absorbRight (T.cores p)
      (R_R.submatrix (Fin.cast (congrArg r (Fin.ext h))) (Fin.cast (congrArg r (Fin.ext h)))) := by
  have hne : p ≠ n := fun hp ↦ by subst hp; omega
  simp [ttOrthogonalizeStepRL, hne, h]
@[simp] theorem ttOrthogonalizeStepRL_cores_other (T : TTDecomposition d I r R) (n : Fin d)
    (hn : 0 < n.1) (Q_R : RLQMat I r n R) (R_R : RLRMat r n R) {p : Fin d} (hp : p ≠ n)
    (hprev : p.1 + 1 ≠ n.1) : (ttOrthogonalizeStepRL T n hn Q_R R_R).cores p = T.cores p := by
  simp [ttOrthogonalizeStepRL, *]
/-- Core `n` becomes right-orthogonal after `ttOrthogonalizeStepRL` when `Q_R.IsOrthonormalCols`. -/
theorem isCoreRightOrthogonal_ttOrthogonalizeStepRL (T : TTDecomposition d I r R) (n : Fin d)
    (hn : 0 < n.1) {Q_R : RLQMat I r n R} (hQ : Q_R.IsOrthonormalCols) (R_R : RLRMat r n R) :
    IsCoreRightOrthogonal ((ttOrthogonalizeStepRL T n hn Q_R R_R).cores n) := by
  rw [isCoreRightOrthogonal_def, show (coreRightMat ((ttOrthogonalizeStepRL T n hn Q_R R_R).cores
    n))ᵀ = Q_R by ext ⟨s, β⟩ α; simp]; exact hQ
/-- Left-to-right orthogonalization step (`eq:qrstep_L`–`eq:ortho_absorb`). -/
def ttOrthogonalizeStepLR (T : TTDecomposition d I r R) (n : Fin d) (_hn : n.1 + 1 < d)
    (Q_L : LRQMat I r n R) (R_L : LRRMat r n R) : TTDecomposition d I r R where
  cores p := if hp : p = n then hp ▸ fun α s β ↦ Q_L (α, s) β
    else if h : n.1 + 1 = p.1 then absorbLeft (T.cores p) (R_L.submatrix
      (Fin.cast (congrArg r (Fin.ext h.symm))) (Fin.cast (congrArg r (Fin.ext h.symm))))
    else T.cores p
@[simp] theorem ttOrthogonalizeStepLR_cores_self (T : TTDecomposition d I r R) (n : Fin d)
    (hn : n.1 + 1 < d) (Q_L : LRQMat I r n R) (R_L : LRRMat r n R) :
    (ttOrthogonalizeStepLR T n hn Q_L R_L).cores n = fun α s β ↦ Q_L (α, s) β := by
  simp [ttOrthogonalizeStepLR]
theorem ttOrthogonalizeStepLR_cores_next (T : TTDecomposition d I r R) (n : Fin d)
    (hn : n.1 + 1 < d) (Q_L : LRQMat I r n R) (R_L : LRRMat r n R) {p : Fin d} (h : n.1 + 1 = p.1) :
    (ttOrthogonalizeStepLR T n hn Q_L R_L).cores p = absorbLeft (T.cores p) (R_L.submatrix
      (Fin.cast (congrArg r (Fin.ext h.symm))) (Fin.cast (congrArg r (Fin.ext h.symm)))) := by
  have hne : p ≠ n := fun hp ↦ by subst hp; omega
  simp [ttOrthogonalizeStepLR, hne, h]
@[simp] theorem ttOrthogonalizeStepLR_cores_other (T : TTDecomposition d I r R) (n : Fin d)
    (hn : n.1 + 1 < d) (Q_L : LRQMat I r n R) (R_L : LRRMat r n R) {p : Fin d} (hp : p ≠ n)
    (hnext : n.1 + 1 ≠ p.1) : (ttOrthogonalizeStepLR T n hn Q_L R_L).cores p = T.cores p := by
  simp [ttOrthogonalizeStepLR, *]
/-- Core `n` becomes left-orthogonal after `ttOrthogonalizeStepLR` when `Q_L.IsOrthonormalCols`. -/
theorem isCoreLeftOrthogonal_ttOrthogonalizeStepLR (T : TTDecomposition d I r R) (n : Fin d)
    (hn : n.1 + 1 < d) {Q_L : LRQMat I r n R} (hQ : Q_L.IsOrthonormalCols) (R_L : LRRMat r n R) :
    IsCoreLeftOrthogonal ((ttOrthogonalizeStepLR T n hn Q_L R_L).cores n) := by
  rw [isCoreLeftOrthogonal_def, show coreLeftMat ((ttOrthogonalizeStepLR T n hn Q_L R_L).cores n) =
    Q_L by ext ⟨α, s⟩ β; simp]; exact hQ
/-- `ttOrthogonalizeStepRL` shifts site-mixed-canonical form from `n` to `n - 1`. -/
theorem isSiteMixedCanonical_ttOrthogonalizeStepRL {T : TTDecomposition d I r R} {n : Fin d}
    (hn : 0 < n.1) (hcan : IsSiteMixedCanonical T n)
    {Q_R : RLQMat I r n R} (hQ : Q_R.IsOrthonormalCols) (R_R : RLRMat r n R) :
    IsSiteMixedCanonical (ttOrthogonalizeStepRL T n hn Q_R R_R) ⟨n.1 - 1, by omega⟩ := by
  obtain ⟨hL, hR⟩ := isSiteMixedCanonical_iff.mp hcan
  refine isSiteMixedCanonical_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hlt : i.1 < n.1 - 1 := hi
    rw [ttOrthogonalizeStepRL_cores_other T n hn Q_R R_R (fun h ↦ by subst h; omega) (by omega)]
    exact hL i (Nat.lt_of_lt_of_le hlt (Nat.sub_le n.1 1))
  · have hgt : n.1 - 1 < i.1 := hi
    by_cases hEq : i = n
    · subst hEq; exact isCoreRightOrthogonal_ttOrthogonalizeStepRL T i hn hQ R_R
    · have hne := Fin.val_ne_of_ne hEq
      rw [ttOrthogonalizeStepRL_cores_other T n hn Q_R R_R hEq (by omega)]
      exact hR i (Fin.lt_def.mpr (by omega))
/-- `ttOrthogonalizeStepLR` shifts site-mixed-canonical form from `n` to `n + 1`. -/
theorem isSiteMixedCanonical_ttOrthogonalizeStepLR {T : TTDecomposition d I r R} {n : Fin d}
    (hn : n.1 + 1 < d) (hcan : IsSiteMixedCanonical T n)
    {Q_L : LRQMat I r n R} (hQ : Q_L.IsOrthonormalCols) (R_L : LRRMat r n R) :
    IsSiteMixedCanonical (ttOrthogonalizeStepLR T n hn Q_L R_L) ⟨n.1 + 1, hn⟩ := by
  obtain ⟨hL, hR⟩ := isSiteMixedCanonical_iff.mp hcan
  refine isSiteMixedCanonical_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hlt : i.1 < n.1 + 1 := hi
    by_cases hEq : i = n
    · subst hEq; exact isCoreLeftOrthogonal_ttOrthogonalizeStepLR T i hn hQ R_L
    · have hne := Fin.val_ne_of_ne hEq
      rw [ttOrthogonalizeStepLR_cores_other T n hn Q_L R_L hEq (by omega)]
      exact hL i (Fin.lt_def.mpr (by omega))
  · have hgt : n.1 + 1 < i.1 := hi
    rw [ttOrthogonalizeStepLR_cores_other T n hn Q_L R_L (fun h ↦ by subst h; omega) (by omega)]
    exact hR i (Fin.lt_def.mpr (by omega))
end SemiringSteps
section CommSemiringEval
variable {R : Type*} [CommSemiring R]
private lemma prefixMat_congr_of_lt (T₁ T₂ : TTDecomposition d I r R) (k : ℕ) (hk : k ≤ d)
    (h : ∀ p : Fin d, p.1 < k → T₁.cores p = T₂.cores p) (i : (q : Fin d) → Fin (I q)) :
    T₁.prefixMat k hk i = T₂.prefixMat k hk i := by
  induction k with
  | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
  | succ k ih =>
    have hc : T₁.slice ⟨k, hk⟩ (i ⟨k, hk⟩) = T₂.slice ⟨k, hk⟩ (i ⟨k, hk⟩) := by
      ext α β; simp [TTDecomposition.slice_apply, h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk) fun p hp ↦ h p (Nat.lt_succ_of_lt hp), hc]
private lemma suffixMat_congr_of_ge (T₁ T₂ : TTDecomposition d I r R) (k : ℕ) (hk : k ≤ d)
    (h : ∀ p : Fin d, k ≤ p.1 → T₁.cores p = T₂.cores p) (i : (q : Fin d) → Fin (I q)) :
    T₁.suffixMat k hk i = T₂.suffixMat k hk i := by
  generalize hm : d - k = m; induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd; rw [TTDecomposition.suffixMat_last, TTDecomposition.suffixMat_last]
  | succ m ih =>
    have hlt : k < d := by omega
    have hc : T₁.slice ⟨k, hlt⟩ (i ⟨k, hlt⟩) = T₂.slice ⟨k, hlt⟩ (i ⟨k, hlt⟩) := by
      ext α β; simp [TTDecomposition.slice_apply, h ⟨k, hlt⟩ le_rfl]
    rw [T₁.suffixMat_eq_slice_mul k hlt i, T₂.suffixMat_eq_slice_mul k hlt i,
      ih (k + 1) hlt (fun p hp ↦ h p (Nat.le_of_succ_le hp)) (by omega), hc]
private lemma eval_eq_of_adj_slice_mul [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {T₁ T₂ : TTDecomposition d I r R} {m : ℕ} (hm : m + 1 < d)
    (hpre : ∀ p : Fin d, p.1 < m → T₁.cores p = T₂.cores p)
    (hsuf : ∀ p : Fin d, m + 2 ≤ p.1 → T₁.cores p = T₂.cores p)
    (hmid : ∀ i : (q : Fin d) → Fin (I q),
      T₁.slice ⟨m, by omega⟩ (i ⟨m, by omega⟩) * T₁.slice ⟨m + 1, hm⟩ (i ⟨m + 1, hm⟩) =
        T₂.slice ⟨m, by omega⟩ (i ⟨m, by omega⟩) * T₂.slice ⟨m + 1, hm⟩ (i ⟨m + 1, hm⟩)) :
    T₁.eval = T₂.eval := by
  ext i; have hm0 : m < d := by omega
  have hprod : T₁.prefixMat m hm0.le i * T₁.suffixMat m hm0.le i =
      T₂.prefixMat m hm0.le i * T₂.suffixMat m hm0.le i := by
    rw [prefixMat_congr_of_lt T₁ T₂ m hm0.le hpre i, T₁.suffixMat_eq_slice_mul m hm0 i,
      T₂.suffixMat_eq_slice_mul m hm0 i, T₁.suffixMat_eq_slice_mul (m + 1) hm i,
      T₂.suffixMat_eq_slice_mul (m + 1) hm i, ← Matrix.mul_assoc (T₁.slice ⟨m, hm0⟩ _),
      ← Matrix.mul_assoc (T₂.slice ⟨m, hm0⟩ _)]
    change T₂.prefixMat m hm0.le i * ((T₁.slice ⟨m, hm0⟩ (i ⟨m, hm0⟩) *
        T₁.slice ⟨m + 1, hm⟩ (i ⟨m + 1, hm⟩)) * T₁.suffixMat (m + 2) hm i) =
      T₂.prefixMat m hm0.le i * ((T₂.slice ⟨m, hm0⟩ (i ⟨m, hm0⟩) *
        T₂.slice ⟨m + 1, hm⟩ (i ⟨m + 1, hm⟩)) * T₂.suffixMat (m + 2) hm i)
    rw [hmid i, suffixMat_congr_of_ge T₁ T₂ (m + 2) hm hsuf i]
  rw [TTDecomposition.eval_eq_prefixMat_mul_suffixMat T₁ m hm0.le i,
    TTDecomposition.eval_eq_prefixMat_mul_suffixMat T₂ m hm0.le i, hprod]
/-- Exact tensor evaluation invariance under a right-to-left QR + absorption step. -/
theorem eval_ttOrthogonalizeStepRL [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r R) (n : Fin d) (hn : 0 < n.1)
    {Q_R : RLQMat I r n R} {R_R : RLRMat r n R} (hqr : (coreRightMat (T.cores n))ᵀ = Q_R * R_R) :
    (ttOrthogonalizeStepRL T n hn Q_R R_R).eval = T.eval := by
  rcases n with ⟨k, hk⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by dsimp at hn; omega)
  refine eval_eq_of_adj_slice_mul hk
    (fun p hp ↦ ttOrthogonalizeStepRL_cores_other T ⟨m + 1, hk⟩ hn Q_R R_R
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) (by dsimp; omega))
    (fun p hp ↦ ttOrthogonalizeStepRL_cores_other T ⟨m + 1, hk⟩ hn Q_R R_R
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) (by dsimp; omega)) fun i ↦ ?_
  ext δ β; simp only [Matrix.mul_apply, TTDecomposition.slice_apply,
    ttOrthogonalizeStepRL_cores_prev T ⟨m + 1, hk⟩ hn Q_R R_R (p := ⟨m, by omega⟩) rfl,
    ttOrthogonalizeStepRL_cores_self, absorbRight_apply, Matrix.submatrix_apply, Fin.cast_refl,
    id_eq, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hqr_e : T.cores ⟨m + 1, hk⟩ α (i ⟨m + 1, hk⟩) β =
      ∑ γ : Fin (r ⟨m + 1, Nat.lt_succ_of_le hk.le⟩), Q_R (i ⟨m + 1, hk⟩, β) γ * R_R γ α := by
    simpa [Matrix.transpose_apply, coreRightMat_apply, Matrix.mul_apply] using
      congr_fun (congr_fun hqr (i ⟨m + 1, hk⟩, β)) α
  rw [hqr_e, Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
/-- Exact tensor evaluation invariance under a left-to-right QR + absorption step. -/
theorem eval_ttOrthogonalizeStepLR [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r R) (n : Fin d) (hn : n.1 + 1 < d)
    {Q_L : LRQMat I r n R} {R_L : LRRMat r n R} (hqr : coreLeftMat (T.cores n) = Q_L * R_L) :
    (ttOrthogonalizeStepLR T n hn Q_L R_L).eval = T.eval := by
  rcases n with ⟨m, hm⟩
  refine eval_eq_of_adj_slice_mul hn
    (fun p hp ↦ ttOrthogonalizeStepLR_cores_other T ⟨m, hm⟩ hn Q_L R_L
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) (by dsimp at *; omega))
    (fun p hp ↦ ttOrthogonalizeStepLR_cores_other T ⟨m, hm⟩ hn Q_L R_L
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) (by dsimp at *; omega))
    fun i ↦ ?_
  ext α ε; simp only [Matrix.mul_apply, TTDecomposition.slice_apply,
    ttOrthogonalizeStepLR_cores_next T ⟨m, hm⟩ hn Q_L R_L (p := ⟨m + 1, hn⟩) rfl,
    ttOrthogonalizeStepLR_cores_self, absorbLeft_apply, Matrix.submatrix_apply, Fin.cast_refl,
    id_eq, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hqr_e : T.cores ⟨m, hm⟩ α (i ⟨m, hm⟩) β =
      ∑ γ : Fin (r ⟨m + 1, Nat.succ_lt_succ hm⟩), Q_L (α, i ⟨m, hm⟩) γ * R_L γ β := by
    simpa [coreLeftMat_apply, Matrix.mul_apply] using congr_fun (congr_fun hqr (α, i ⟨m, hm⟩)) β
  rw [hqr_e, Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
/-- Frobenius norm transfer to core `n - 1` under `ttOrthogonalizeStepRL`. -/
theorem coreFrobeniusNorm_ttOrthogonalizeStepRL_prev [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {T : TTDecomposition d I r ℝ} {n : Fin d} (hn : 0 < n.1)
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {Q_R : RLQMat I r n ℝ} (hQ : Q_R.IsOrthonormalCols) {R_R : RLRMat r n ℝ}
    (hqr : (coreRightMat (T.cores n))ᵀ = Q_R * R_R) :
    coreFrobeniusNorm ((ttOrthogonalizeStepRL T n hn Q_R R_R).cores ⟨n.1 - 1, by omega⟩) =
      coreFrobeniusNorm (T.cores n) := by
  rw [← frobeniusNorm_eval_eq_coreFrobeniusNorm
      (isSiteMixedCanonical_ttOrthogonalizeStepRL hn hcan hQ R_R) hr0 hrd,
    eval_ttOrthogonalizeStepRL T n hn hqr, frobeniusNorm_eval_eq_coreFrobeniusNorm hcan hr0 hrd]
/-- Frobenius norm transfer to core `n + 1` under `ttOrthogonalizeStepLR`. -/
theorem coreFrobeniusNorm_ttOrthogonalizeStepLR_next [NeZero (r 0)] [NeZero (r (Fin.last d))]
    {T : TTDecomposition d I r ℝ} {n : Fin d} (hn : n.1 + 1 < d)
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    {Q_L : LRQMat I r n ℝ} (hQ : Q_L.IsOrthonormalCols) {R_L : LRRMat r n ℝ}
    (hqr : coreLeftMat (T.cores n) = Q_L * R_L) :
    coreFrobeniusNorm ((ttOrthogonalizeStepLR T n hn Q_L R_L).cores ⟨n.1 + 1, hn⟩) =
      coreFrobeniusNorm (T.cores n) := by
  rw [← frobeniusNorm_eval_eq_coreFrobeniusNorm
      (isSiteMixedCanonical_ttOrthogonalizeStepLR hn hcan hQ R_L) hr0 hrd,
    eval_ttOrthogonalizeStepLR T n hn hqr, frobeniusNorm_eval_eq_coreFrobeniusNorm hcan hr0 hrd]
end CommSemiringEval
section RealSweep
private lemma exists_thin_qr_prod {p q n : ℕ} (hn : n ≤ p * q)
    (A : Matrix (Fin p × Fin q) (Fin n) ℝ) :
    ∃ (Q : Matrix (Fin p × Fin q) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      Q.IsOrthonormalCols ∧ A = Q * R := by
  let e : (Fin p × Fin q) ≃ Fin (Fintype.card (Fin p × Fin q)) := Fintype.equivFin _
  have hcard : n ≤ Fintype.card (Fin p × Fin q) := by
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨Q₀, R, hQ₀, _, _, hA₀, _⟩ :=
    Matrix.exists_thin_qr_factorization hcard (A.submatrix e.symm id)
  refine ⟨Q₀.submatrix e id, R, Matrix.isOrthonormalCols_iff.mpr ?_, ?_⟩
  · ext i j; have hij := congr_fun (congr_fun (Matrix.isUnitaryCols_iff.mp hQ₀) i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply] using (Equiv.sum_comp e fun k ↦ Q₀ k i * Q₀ k j).trans hij
  · ext a j; simpa [Matrix.mul_apply, Matrix.submatrix_apply] using
      congr_fun (congr_fun hA₀ (e a)) j
/-- **Full right-to-left initialization sweep (`N → 2`, `fig:intositek`)**. -/
theorem exists_siteOneMixedCanonical_sweep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r ℝ) (hd : 0 < d)
    (hr : ∀ n : Fin d, 0 < n.1 → r n.castSucc ≤ I n * r n.succ) :
    ∃ T_can : TTDecomposition d I r ℝ,
      T_can.eval = T.eval ∧ IsSiteMixedCanonical T_can ⟨0, hd⟩ := by
  suffices h : ∀ (m : ℕ) (hm : m < d), ∃ T_k : TTDecomposition d I r ℝ,
      T_k.eval = T.eval ∧ ∀ i : Fin d, d - 1 - m < i.1 → IsCoreRightOrthogonal (T_k.cores i) by
    obtain ⟨T₀, hev, hR⟩ := h (d - 1) (by omega)
    exact ⟨T₀, hev, isSiteMixedCanonical_iff.mpr ⟨fun i hi ↦ by have : i.1 < 0 := hi; omega,
      fun i hi ↦ by have : 0 < i.1 := hi; exact hR i (by omega)⟩⟩
  intro m; induction m with
  | zero => intro _; exact ⟨T, rfl, fun i hi ↦ by have := i.2; omega⟩
  | succ m ih =>
    intro hm; obtain ⟨T_prev, hev_prev, hR_prev⟩ := ih (by omega)
    let k := d - 1 - m; let n : Fin d := ⟨k, by dsimp [k]; omega⟩
    have hn : 0 < n.1 := by dsimp [n, k]; omega
    obtain ⟨Q_R, R_R, hQ, hqr⟩ := exists_thin_qr_prod (hr n hn) (coreRightMat (T_prev.cores n))ᵀ
    refine ⟨ttOrthogonalizeStepRL T_prev n hn Q_R R_R,
      (eval_ttOrthogonalizeStepRL T_prev n hn hqr).trans hev_prev, fun i hi ↦ ?_⟩
    by_cases hEq : i = n
    · rw [hEq]; exact isCoreRightOrthogonal_ttOrthogonalizeStepRL T_prev n hn hQ R_R
    · have hne : i.1 ≠ k := fun h ↦ hEq (Fin.ext h)
      rw [ttOrthogonalizeStepRL_cores_other T_prev n hn Q_R R_R hEq (by dsimp [n, k] at *; omega)]
      exact hR_prev i (by omega)
end RealSweep
end TTOrthogonalizationSteps

section KroneckerVectorTransforms
variable {rL m rR r₁ r₂ : ℕ} {R : Type*} [CommRing R]
/-- Kronecker operator `I ⊗ (R_n^R)⁻ᵀ` (`eq:trafo1`, `fig:qr_rl`) in `coreVec` coordinates. -/
noncomputable def kronRightOrthOp (rL m rR : ℕ) (R_R : Matrix (Fin rL) (Fin rL) R) :
    Matrix (Fin rR × Fin m × Fin rL) (Fin rR × Fin m × Fin rL) R :=
  ((1 : Matrix (Fin m × Fin rR) (Fin m × Fin rR) R) ⊗ₖ (R_R⁻¹)ᵀ).submatrix
    (coreRightVecEquiv rL m rR).symm (coreRightVecEquiv rL m rR).symm
/-- Kronecker operator `R_n^R ⊗ I` (`eq:trafo2`) in `coreVec` coordinates. -/
def kronLeftAbsorbRightOp (r₁ m rR : ℕ) (R_R : Matrix (Fin rR) (Fin rR) R) :
    Matrix (Fin rR × Fin m × Fin r₁) (Fin rR × Fin m × Fin r₁) R :=
  (R_R ⊗ₖ (1 : Matrix (Fin r₁ × Fin m) (Fin r₁ × Fin m) R)).submatrix
    (coreLeftVecEquiv r₁ m rR).symm (coreLeftVecEquiv r₁ m rR).symm
/-- Kronecker operator `(R_n^L)⁻ᵀ ⊗ I` (`eq:trafo3`, first part) in `coreVec` coordinates. -/
noncomputable def kronLeftOrthOp (rL m rR : ℕ) (R_L : Matrix (Fin rR) (Fin rR) R) :
    Matrix (Fin rR × Fin m × Fin rL) (Fin rR × Fin m × Fin rL) R :=
  ((R_L⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin rL × Fin m) (Fin rL × Fin m) R)).submatrix
    (coreLeftVecEquiv rL m rR).symm (coreLeftVecEquiv rL m rR).symm
/-- Kronecker operator `I ⊗ R_n^L` (`eq:trafo3`, second part) in `coreVec` coordinates. -/
def kronRightAbsorbLeftOp (rL m r₂ : ℕ) (R_L : Matrix (Fin rL) (Fin rL) R) :
    Matrix (Fin r₂ × Fin m × Fin rL) (Fin r₂ × Fin m × Fin rL) R :=
  ((1 : Matrix (Fin m × Fin r₂) (Fin m × Fin r₂) R) ⊗ₖ R_L).submatrix
    (coreRightVecEquiv rL m r₂).symm (coreRightVecEquiv rL m r₂).symm
/-- Transpose identity `(I ⊗ (R_n^R)⁻ᵀ)ᵀ = I ⊗ (R_n^R)⁻¹` (`4_Orthogonalization.tex:58–60`). -/
theorem kronRightOrthOp_transpose (rL m rR : ℕ) (R_R : Matrix (Fin rL) (Fin rL) R) :
    (kronRightOrthOp rL m rR R_R)ᵀ =
      ((1 : Matrix (Fin m × Fin rR) (Fin m × Fin rR) R) ⊗ₖ R_R⁻¹).submatrix
        (coreRightVecEquiv rL m rR).symm (coreRightVecEquiv rL m rR).symm := by
  ext i j; simp [kronRightOrthOp, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
/-- Transpose identity `((R_n^L)⁻ᵀ ⊗ I)ᵀ = (R_n^L)⁻¹ ⊗ I` (`alg:ortho`, line 10). -/
theorem kronLeftOrthOp_transpose (rL m rR : ℕ) (R_L : Matrix (Fin rR) (Fin rR) R) :
    (kronLeftOrthOp rL m rR R_L)ᵀ =
      (R_L⁻¹ ⊗ₖ (1 : Matrix (Fin rL × Fin m) (Fin rL × Fin m) R)).submatrix
        (coreLeftVecEquiv rL m rR).symm (coreLeftVecEquiv rL m rR).symm := by
  ext i j; simp [kronLeftOrthOp, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
/-- **Vectorized right-orthogonalization transform (`eq:trafo1`, `fig:qr_rl`)**. -/
theorem kronRightOrthOp_mulVec_coreVec (G : Fin rL → Fin m → Fin rR → R)
    {Q_R : Matrix (Fin m × Fin rR) (Fin rL) R} {R_R : Matrix (Fin rL) (Fin rL) R}
    (hR : IsUnit R_R) (hqr : (coreRightMat G)ᵀ = Q_R * R_R) :
    kronRightOrthOp rL m rR R_R *ᵥ coreVec G = coreVec (fun α s β ↦ Q_R (s, β) α) := by
  have hinv := Matrix.mul_nonsing_inv R_R ((Matrix.isUnit_iff_isUnit_det R_R).mp hR)
  have hQt : coreRightMat (fun α s β ↦ Q_R (s, β) α) = (R_R⁻¹)ᵀ * coreRightMat G := by
    rw [show coreRightMat (fun α s β ↦ Q_R (s, β) α) = Q_Rᵀ by
        ext α ⟨s, β⟩; rw [coreRightMat_apply, Matrix.transpose_apply],
      show Q_R = (coreRightMat G)ᵀ * R_R⁻¹ by rw [hqr, Matrix.mul_assoc, hinv, Matrix.mul_one],
      Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [kronRightOrthOp, Matrix.submatrix_mulVec_equiv _ _ _ (coreRightVecEquiv rL m rR).symm,
    Equiv.symm_symm, ← coreRightMat_vec_eq_comp_coreVec, ← vec_mul_eq_one_kronecker_mulVec, ← hQt,
    coreRightMat_vec_eq_comp_coreVec]; ext q; simp
/-- **Vectorized mode-3 absorption transform (`eq:trafo2`)**. -/
theorem kronLeftAbsorbRightOp_mulVec_coreVec (G : Fin r₁ → Fin m → Fin rR → R)
    (R_R : Matrix (Fin rR) (Fin rR) R) :
    kronLeftAbsorbRightOp r₁ m rR R_R *ᵥ coreVec G = coreVec (absorbRight G R_R) := by
  rw [kronLeftAbsorbRightOp, Matrix.submatrix_mulVec_equiv _ _ _ (coreLeftVecEquiv r₁ m rR).symm,
    Equiv.symm_symm, ← coreLeftMat_vec_eq_comp_coreVec, ← vec_mul_transpose_eq_kronecker_one_mulVec,
    ← coreLeftMat_absorbRight, coreLeftMat_vec_eq_comp_coreVec]; ext q; simp
/-- **Vectorized left-orthogonalization transform (`eq:trafo3`, first part)**. -/
theorem kronLeftOrthOp_mulVec_coreVec (G : Fin rL → Fin m → Fin rR → R)
    {Q_L : Matrix (Fin rL × Fin m) (Fin rR) R} {R_L : Matrix (Fin rR) (Fin rR) R}
    (hR : IsUnit R_L) (hqr : coreLeftMat G = Q_L * R_L) :
    kronLeftOrthOp rL m rR R_L *ᵥ coreVec G = coreVec (fun α s β ↦ Q_L (α, s) β) := by
  have hinv := Matrix.mul_nonsing_inv R_L ((Matrix.isUnit_iff_isUnit_det R_L).mp hR)
  have hQl : coreLeftMat (fun α s β ↦ Q_L (α, s) β) = coreLeftMat G * ((R_L⁻¹)ᵀ)ᵀ := by
    rw [show coreLeftMat (fun α s β ↦ Q_L (α, s) β) = Q_L by ext ⟨α, s⟩ β; simp,
      Matrix.transpose_transpose, hqr, Matrix.mul_assoc, hinv, Matrix.mul_one]
  rw [kronLeftOrthOp, Matrix.submatrix_mulVec_equiv _ _ _ (coreLeftVecEquiv rL m rR).symm,
    Equiv.symm_symm, ← coreLeftMat_vec_eq_comp_coreVec, ← vec_mul_transpose_eq_kronecker_one_mulVec,
    ← hQl, coreLeftMat_vec_eq_comp_coreVec]; ext q; simp
/-- **Vectorized mode-1 absorption transform (`eq:trafo3`, second part)**. -/
theorem kronRightAbsorbLeftOp_mulVec_coreVec (G : Fin rL → Fin m → Fin r₂ → R)
    (R_L : Matrix (Fin rL) (Fin rL) R) :
    kronRightAbsorbLeftOp rL m r₂ R_L *ᵥ coreVec G = coreVec (absorbLeft G R_L) := by
  rw [kronRightAbsorbLeftOp, Matrix.submatrix_mulVec_equiv _ _ _ (coreRightVecEquiv rL m r₂).symm,
    Equiv.symm_symm, ← coreRightMat_vec_eq_comp_coreVec, ← vec_mul_eq_one_kronecker_mulVec,
    ← coreRightMat_absorbLeft, coreRightMat_vec_eq_comp_coreVec]; ext q; simp
private lemma isUnit_submatrix_kronecker {α β γ R' : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [CommRing R']
    {A : Matrix α α R'} {B : Matrix β β R'} (hA : IsUnit A) (hB : IsUnit B) (e : (α × β) ≃ γ) :
    IsUnit ((A ⊗ₖ B).submatrix e.symm e.symm) := by
  have hdetA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetB := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨⟨(A ⊗ₖ B).submatrix e.symm e.symm, (A⁻¹ ⊗ₖ B⁻¹).submatrix e.symm e.symm, ?_, ?_⟩, rfl⟩ <;>
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm _, ← Matrix.mul_kronecker_mul]
  · rw [Matrix.mul_nonsing_inv A hdetA, Matrix.mul_nonsing_inv B hdetB, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.nonsing_inv_mul A hdetA, Matrix.nonsing_inv_mul B hdetB, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
private lemma isUnit_inv_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} (hM : IsUnit M) : IsUnit (M⁻¹)ᵀ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hdet, Matrix.mul_nonsing_inv M hdet⟩, rfl⟩
theorem isUnit_kronRightOrthOp (rL m rR : ℕ) {R_R : Matrix (Fin rL) (Fin rL) R} (hR : IsUnit R_R) :
    IsUnit (kronRightOrthOp rL m rR R_R) :=
  isUnit_submatrix_kronecker isUnit_one (isUnit_inv_transpose hR) (coreRightVecEquiv rL m rR)
theorem isUnit_kronLeftAbsorbRightOp (r₁ m rR : ℕ) {R_R : Matrix (Fin rR) (Fin rR) R}
    (hR : IsUnit R_R) : IsUnit (kronLeftAbsorbRightOp r₁ m rR R_R) :=
  isUnit_submatrix_kronecker hR isUnit_one (coreLeftVecEquiv r₁ m rR)
theorem isUnit_kronLeftOrthOp (rL m rR : ℕ) {R_L : Matrix (Fin rR) (Fin rR) R} (hR : IsUnit R_L) :
    IsUnit (kronLeftOrthOp rL m rR R_L) :=
  isUnit_submatrix_kronecker (isUnit_inv_transpose hR) isUnit_one (coreLeftVecEquiv rL m rR)
theorem isUnit_kronRightAbsorbLeftOp (rL m r₂ : ℕ) {R_L : Matrix (Fin rL) (Fin rL) R}
    (hR : IsUnit R_L) : IsUnit (kronRightAbsorbLeftOp rL m r₂ R_L) :=
  isUnit_submatrix_kronecker isUnit_one hR (coreRightVecEquiv rL m r₂)
end KroneckerVectorTransforms

section GaussianAndIndependence
/-- **Gaussian covariance congruence under orthogonalization (`4_Orthogonalization.tex:57–60`)**. -/
theorem map_linear_multivariateGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (A : Matrix κ ι ℝ) :
    (multivariateGaussian m P).map (fun x ↦ A.toEuclideanLin x) =
      multivariateGaussian (A.toEuclideanLin m) (A * P * Aᵀ) := by
  simpa using TauCeti.Probability.map_affine_multivariateGaussian m hP A 0
/-- Positive-definiteness preservation `P.PosDef → (A * P * Aᵀ).PosDef` under invertible `A`. -/
theorem posDef_mul_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    (A * P * Aᵀ).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.mul_mul_conjTranspose_same (B := A) fun v w hvw ↦ by
      dsimp only at hvw; obtain ⟨B, hAB⟩ := hA.exists_right_inv
      rw [← Matrix.vecMul_one v, ← hAB, ← Matrix.vecMul_vecMul, hvw, Matrix.vecMul_vecMul, hAB,
        Matrix.vecMul_one]
/-- **Statistical independence preservation under corewise orthogonalization**. -/
theorem iIndepFun_coreLinearTransform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {g : (i : Fin d) → Ω → EuclideanSpace ℝ (κ i)} (hg : iIndepFun g μ)
    (A : (i : Fin d) → Matrix (κ i) (κ i) ℝ) :
    iIndepFun (fun i ω ↦ (A i).toEuclideanLin (g i ω)) μ :=
  hg.comp (fun i x ↦ (A i).toEuclideanLin.toContinuousLinearMap x)
    fun i ↦ (A i).toEuclideanLin.toContinuousLinearMap.measurable
/-- Pushing forward a block-diagonal joint Gaussian `multivariateGaussian m (blockDiagonal' P)`
by `blockDiagonal' A` yields the transformed block-diagonal Gaussian. -/
theorem map_blockDiagonal_multivariateGaussian {d : ℕ} {κ : Fin d → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (m : EuclideanSpace ℝ (Σ i : Fin d, κ i))
    {P : (i : Fin d) → Matrix (κ i) (κ i) ℝ} (hP : ∀ i, (P i).PosSemidef)
    (A : (i : Fin d) → Matrix (κ i) (κ i) ℝ) :
    (multivariateGaussian m (Matrix.blockDiagonal' P)).map
        (fun x ↦ (Matrix.blockDiagonal' A).toEuclideanLin x) =
      multivariateGaussian ((Matrix.blockDiagonal' A).toEuclideanLin m)
        (Matrix.blockDiagonal' fun i ↦ A i * P i * (A i)ᵀ) := by
  have hPSD : (Matrix.blockDiagonal' P).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.blockDiagonal'_conjTranspose P).trans
      (congrArg Matrix.blockDiagonal' (funext fun i ↦ (hP i).isHermitian)), fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal'_apply, Fintype.sum_sigma,
      star_trivial]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hP i)).2 fun k ↦ x ⟨i, k⟩
  rw [map_linear_multivariateGaussian m hPSD (Matrix.blockDiagonal' A),
    Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
end GaussianAndIndependence

section MixedCanonicalBayesianALS
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
/-- Core vector index type `Fin (r p.succ) × Fin (I p) × Fin (r p.castSucc)` at site `p : Fin d`. -/
abbrev TTCoreVecIdx {d : ℕ} (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (p : Fin d) : Type :=
  Fin (r p.succ) × Fin (I p) × Fin (r p.castSucc)
/-- General Bayesian ALS posterior covariance `[(P₀)⁻¹ + σ⁻² Uᵀ U]⁻¹` (`(3.4)`). -/
noncomputable def bayesianALSPostCov (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ) (σ : ℝ) :
    Matrix K K ℝ := (P₀⁻¹ + (1 / σ ^ 2) • (Uᵀ * U))⁻¹
theorem bayesianALSPostCov_def (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ) (σ : ℝ) :
    bayesianALSPostCov P₀ U σ = (P₀⁻¹ + (1 / σ ^ 2) • (Uᵀ * U))⁻¹ := by rfl
/-- General Bayesian ALS posterior mean `P⁺ [σ⁻² Uᵀ y + (P₀)⁻¹ m₀]` (`(3.3)`). -/
noncomputable def bayesianALSPostMean (m₀ : K → ℝ) (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ)
    (σ : ℝ) (y : J → ℝ) : K → ℝ :=
  bayesianALSPostCov P₀ U σ *ᵥ ((1 / σ ^ 2) • (Uᵀ *ᵥ y) + P₀⁻¹ *ᵥ m₀)
theorem bayesianALSPostMean_def (m₀ : K → ℝ) (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ)
    (σ : ℝ) (y : J → ℝ) : bayesianALSPostMean m₀ P₀ U σ y =
      bayesianALSPostCov P₀ U σ *ᵥ ((1 / σ ^ 2) • (Uᵀ *ᵥ y) + P₀⁻¹ *ᵥ m₀) := by rfl
/-- Mixed-canonical Bayesian ALS posterior covariance `[(P₀)⁻¹ + σ⁻² I]⁻¹` (`eq:mPortho`). -/
noncomputable def orthoBayesianALSPostCov (P₀ : Matrix K K ℝ) (σ : ℝ) : Matrix K K ℝ :=
  (P₀⁻¹ + (1 / σ ^ 2) • (1 : Matrix K K ℝ))⁻¹
theorem orthoBayesianALSPostCov_def (P₀ : Matrix K K ℝ) (σ : ℝ) :
    orthoBayesianALSPostCov P₀ σ = (P₀⁻¹ + (1 / σ ^ 2) • (1 : Matrix K K ℝ))⁻¹ := by rfl
/-- Site-`n`-mixed-canonical Bayesian ALS posterior mean (`eq:mPortho`). -/
noncomputable def orthoBayesianALSPostMean (m₀ : K → ℝ) (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ)
    (σ : ℝ) (y : J → ℝ) : K → ℝ :=
  orthoBayesianALSPostCov P₀ σ *ᵥ ((1 / σ ^ 2) • (Uᵀ *ᵥ y) + P₀⁻¹ *ᵥ m₀)
theorem orthoBayesianALSPostMean_def (m₀ : K → ℝ) (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ)
    (σ : ℝ) (y : J → ℝ) : orthoBayesianALSPostMean m₀ P₀ U σ y =
      orthoBayesianALSPostCov P₀ σ *ᵥ ((1 / σ ^ 2) • (Uᵀ *ᵥ y) + P₀⁻¹ *ᵥ m₀) := by rfl
/-- **Site-`n`-mixed-canonical posterior covariance simplification (`eq:mPortho`)**. -/
theorem bayesianALSPostCov_siteMixedCanonical {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {T : TTDecomposition d I r ℝ} {n : Fin d}
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (P₀ : Matrix (TTCoreVecIdx I r n) (TTCoreVecIdx I r n) ℝ) (σ : ℝ) :
    bayesianALSPostCov P₀ (ttEnvMatrixFull T n) σ = orthoBayesianALSPostCov P₀ σ := by
  rw [bayesianALSPostCov_def, orthoBayesianALSPostCov_def,
    Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_ttEnvMatrixFull hcan hr0 hrd)]
/-- **Site-`n`-mixed-canonical posterior mean simplification (`eq:mPortho`)**. -/
theorem bayesianALSPostMean_siteMixedCanonical {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {T : TTDecomposition d I r ℝ} {n : Fin d}
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (m₀ : TTCoreVecIdx I r n → ℝ) (P₀ : Matrix (TTCoreVecIdx I r n) (TTCoreVecIdx I r n) ℝ)
    (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ) :
    bayesianALSPostMean m₀ P₀ (ttEnvMatrixFull T n) σ y =
      orthoBayesianALSPostMean m₀ P₀ (ttEnvMatrixFull T n) σ y := by
  rw [bayesianALSPostMean_def, orthoBayesianALSPostMean_def,
    bayesianALSPostCov_siteMixedCanonical hcan hr0 hrd P₀ σ]
/-- **Conventional ALS normal-equations reduction (`4_Orthogonalization.tex:123`)**. -/
theorem normalEq_siteMixedCanonical {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] {T : TTDecomposition d I r ℝ} {n : Fin d}
    (hcan : IsSiteMixedCanonical T n) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (y : ((q : Fin d) → Fin (I q)) → ℝ) :
    ((ttEnvMatrixFull T n)ᵀ * ttEnvMatrixFull T n)⁻¹ *ᵥ ((ttEnvMatrixFull T n)ᵀ *ᵥ y) =
      (ttEnvMatrixFull T n)ᵀ *ᵥ y := by
  rw [Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_ttEnvMatrixFull hcan hr0 hrd),
    inv_one, Matrix.one_mulVec]
/-- Vanishing prior-precision (`P₀⁻¹ = 0`) specialization of `orthoBayesianALSPostMean`. -/
theorem orthoBayesianALSPostMean_zero_priorPrecision {d : ℕ} {I : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d I r ℝ) (n : Fin d) (m₀ : TTCoreVecIdx I r n → ℝ)
    {P₀ : Matrix (TTCoreVecIdx I r n) (TTCoreVecIdx I r n) ℝ}
    (hP₀ : P₀⁻¹ = 0) {σ : ℝ} (hσ : σ ≠ 0) (y : ((q : Fin d) → Fin (I q)) → ℝ) :
    orthoBayesianALSPostMean m₀ P₀ (ttEnvMatrixFull T n) σ y = (ttEnvMatrixFull T n)ᵀ *ᵥ y := by
  let _ : Invertible (1 / σ ^ 2) :=
    invertibleOfNonzero (div_ne_zero one_ne_zero (pow_ne_zero 2 hσ))
  have h1 : IsUnit (1 : Matrix (TTCoreVecIdx I r n) (TTCoreVecIdx I r n) ℝ).det := by simp
  rw [orthoBayesianALSPostMean_def, orthoBayesianALSPostCov_def, hP₀, zero_add, Matrix.zero_mulVec,
    add_zero, Matrix.inv_smul _ (1 / σ ^ 2) h1, inv_one, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, invOf_mul_self, one_smul, Matrix.one_mulVec]
end MixedCanonicalBayesianALS

section Algorithm4_1
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
/-- Bundled state of Algorithm 4.1 (`alg:ortho`): `(meanTT, cov, priorMean, priorCov)`. -/
abbrev OrthoBayesianALSState (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) : Type :=
  TTDecomposition d I r ℝ × ((p : Fin d) → Matrix (TTCoreVecIdx I r p) (TTCoreVecIdx I r p) ℝ) ×
    ((p : Fin d) → TTCoreVecIdx I r p → ℝ) ×
    ((p : Fin d) → Matrix (TTCoreVecIdx I r p) (TTCoreVecIdx I r p) ℝ)
private def applyCoreOps {κ : Fin d → Type*} [∀ p, Fintype (κ p)] (n : Fin d)
    (adj : Fin d → Prop) [DecidablePred adj] (A : Matrix (κ n) (κ n) ℝ)
    (B : (p : Fin d) → adj p → Matrix (κ p) (κ p) ℝ)
    (P_n : Matrix (κ n) (κ n) ℝ) (cov : (p : Fin d) → Matrix (κ p) (κ p) ℝ)
    (m₀ : (p : Fin d) → κ p → ℝ) (P₀ : (p : Fin d) → Matrix (κ p) (κ p) ℝ) :
    ((p : Fin d) → Matrix (κ p) (κ p) ℝ) × ((p : Fin d) → κ p → ℝ) ×
      ((p : Fin d) → Matrix (κ p) (κ p) ℝ) :=
  (fun p ↦ if hp : p = n then hp ▸ (A * P_n * Aᵀ)
      else if h : adj p then B p h * cov p * (B p h)ᵀ else cov p,
   fun p ↦ if hp : p = n then hp ▸ (A *ᵥ m₀ n) else if h : adj p then B p h *ᵥ m₀ p else m₀ p,
   fun p ↦ if hp : p = n then hp ▸ (A * P₀ n * Aᵀ)
      else if h : adj p then B p h * P₀ p * (B p h)ᵀ else P₀ p)
private noncomputable def updatedCoreAt [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (n : Fin d) (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ) :
    Fin (r n.castSucc) → Fin (I n) → Fin (r n.succ) → ℝ :=
  (coreVecEquiv (r n.castSucc) (I n) (r n.succ) ℝ).symm
    (orthoBayesianALSPostMean (st.2.2.1 n) (st.2.2.2 n) (ttEnvMatrixFull st.1 n) σ y)
/-- **Algorithm 4.1 forward step (`alg:ortho`, lines 6–13 & 21–22)**. -/
noncomputable def orthoBayesianALSForwardStep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (n : Fin d) (hn : n.1 + 1 < d) (σ : ℝ)
    (y : ((q : Fin d) → Fin (I q)) → ℝ) (Q_L : LRQMat I r n ℝ) (R_L : LRRMat r n ℝ) :
    OrthoBayesianALSState d I r :=
  (ttOrthogonalizeStepLR ⟨fun p ↦ if hp : p = n then hp ▸ updatedCoreAt st n σ y else st.1.cores p⟩
      n hn Q_L R_L,
    applyCoreOps n (fun p ↦ n.1 + 1 = p.1) (kronLeftOrthOp (r n.castSucc) (I n) (r n.succ) R_L)
      (fun p h ↦ kronRightAbsorbLeftOp (r p.castSucc) (I p) (r p.succ) (R_L.submatrix
        (Fin.cast (congrArg r (Fin.ext h.symm))) (Fin.cast (congrArg r (Fin.ext h.symm)))))
      (orthoBayesianALSPostCov (st.2.2.2 n) σ) st.2.1 st.2.2.1 st.2.2.2)
/-- Posterior covariance component after one `orthoBayesianALSForwardStep`. -/
theorem orthoBayesianALSForwardStep_cov [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (n : Fin d) (hn : n.1 + 1 < d) (σ : ℝ)
    (y : ((q : Fin d) → Fin (I q)) → ℝ) (Q_L : LRQMat I r n ℝ) (R_L : LRRMat r n ℝ) (p : Fin d) :
    (orthoBayesianALSForwardStep st n hn σ y Q_L R_L).2.1 p =
      if hp : p = n then hp ▸ (kronLeftOrthOp (r n.castSucc) (I n) (r n.succ) R_L *
        orthoBayesianALSPostCov (st.2.2.2 n) σ *
        (kronLeftOrthOp (r n.castSucc) (I n) (r n.succ) R_L)ᵀ)
      else if h : n.1 + 1 = p.1 then
        let B := kronRightAbsorbLeftOp (r p.castSucc) (I p) (r p.succ) (R_L.submatrix
          (Fin.cast (congrArg r (Fin.ext h.symm))) (Fin.cast (congrArg r (Fin.ext h.symm))))
        B * st.2.1 p * Bᵀ
      else st.2.1 p := by rfl
/-- Prior covariance component after one `orthoBayesianALSForwardStep`. -/
theorem orthoBayesianALSForwardStep_priorCov [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (n : Fin d) (hn : n.1 + 1 < d) (σ : ℝ)
    (y : ((q : Fin d) → Fin (I q)) → ℝ) (Q_L : LRQMat I r n ℝ) (R_L : LRRMat r n ℝ) (p : Fin d) :
    (orthoBayesianALSForwardStep st n hn σ y Q_L R_L).2.2.2 p =
      if hp : p = n then hp ▸ (kronLeftOrthOp (r n.castSucc) (I n) (r n.succ) R_L * st.2.2.2 n *
        (kronLeftOrthOp (r n.castSucc) (I n) (r n.succ) R_L)ᵀ)
      else if h : n.1 + 1 = p.1 then
        let B := kronRightAbsorbLeftOp (r p.castSucc) (I p) (r p.succ) (R_L.submatrix
          (Fin.cast (congrArg r (Fin.ext h.symm))) (Fin.cast (congrArg r (Fin.ext h.symm))))
        B * st.2.2.2 p * Bᵀ
      else st.2.2.2 p := by rfl
/-- **Algorithm 4.1 backward step (`alg:ortho`, lines 6–7 & 15–22)**. -/
noncomputable def orthoBayesianALSBackwardStep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (n : Fin d) (hn : 0 < n.1) (σ : ℝ)
    (y : ((q : Fin d) → Fin (I q)) → ℝ) (Q_R : RLQMat I r n ℝ) (R_R : RLRMat r n ℝ) :
    OrthoBayesianALSState d I r :=
  (ttOrthogonalizeStepRL ⟨fun p ↦ if hp : p = n then hp ▸ updatedCoreAt st n σ y else st.1.cores p⟩
      n hn Q_R R_R,
    applyCoreOps n (fun p ↦ p.1 + 1 = n.1) (kronRightOrthOp (r n.castSucc) (I n) (r n.succ) R_R)
      (fun p h ↦ kronLeftAbsorbRightOp (r p.castSucc) (I p) (r p.succ) (R_R.submatrix
        (Fin.cast (congrArg r (Fin.ext h))) (Fin.cast (congrArg r (Fin.ext h)))))
      (orthoBayesianALSPostCov (st.2.2.2 n) σ) st.2.1 st.2.2.1 st.2.2.2)
/-- `orthoBayesianALSForwardStep` advances site-mixed-canonical form from `n` to `n + 1`. -/
theorem isSiteMixedCanonical_orthoBayesianALSForwardStep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (n : Fin d) (hn : n.1 + 1 < d)
    (hcan : IsSiteMixedCanonical st.1 n) (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ)
    {Q_L : LRQMat I r n ℝ} (hQ : Q_L.IsOrthonormalCols) (R_L : LRRMat r n ℝ) :
    IsSiteMixedCanonical (orthoBayesianALSForwardStep st n hn σ y Q_L R_L).1 ⟨n.1 + 1, hn⟩ := by
  obtain ⟨hL, hR⟩ := isSiteMixedCanonical_iff.mp hcan
  exact isSiteMixedCanonical_ttOrthogonalizeStepLR hn
    (isSiteMixedCanonical_iff.mpr ⟨fun i hi ↦ by simpa [ne_of_lt hi] using hL i hi,
      fun i hi ↦ by simpa [ne_of_gt hi] using hR i hi⟩) hQ R_L
/-- `orthoBayesianALSBackwardStep` shifts site-mixed-canonical form from `n` to `n - 1`. -/
theorem isSiteMixedCanonical_orthoBayesianALSBackwardStep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (n : Fin d) (hn : 0 < n.1)
    (hcan : IsSiteMixedCanonical st.1 n) (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ)
    {Q_R : RLQMat I r n ℝ} (hQ : Q_R.IsOrthonormalCols) (R_R : RLRMat r n ℝ) :
    IsSiteMixedCanonical (orthoBayesianALSBackwardStep st n hn σ y Q_R R_R).1
      ⟨n.1 - 1, by omega⟩ := by
  obtain ⟨hL, hR⟩ := isSiteMixedCanonical_iff.mp hcan
  exact isSiteMixedCanonical_ttOrthogonalizeStepRL hn
    (isSiteMixedCanonical_iff.mpr ⟨fun i hi ↦ by simpa [ne_of_lt hi] using hL i hi,
      fun i hi ↦ by simpa [ne_of_gt hi] using hR i hi⟩) hQ R_R
private noncomputable def forwardHalfSweep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hd : 0 < d) (hrL : ∀ n : Fin d, n.1 + 1 < d → r n.succ ≤ r n.castSucc * I n) (σ : ℝ)
    (y : ((q : Fin d) → Fin (I q)) → ℝ)
    (s₀ : {st : OrthoBayesianALSState d I r // IsSiteMixedCanonical st.1 ⟨0, hd⟩}) :
    (k : ℕ) → (hk : k < d) →
      {st : OrthoBayesianALSState d I r // IsSiteMixedCanonical st.1 ⟨k, hk⟩}
  | 0, _ => s₀
  | k + 1, hk =>
      let n : Fin d := ⟨k, by omega⟩; let sp := forwardHalfSweep hd hrL σ y s₀ k n.2
      let hex := exists_thin_qr_prod (hrL n hk) (coreLeftMat (updatedCoreAt sp.1 n σ y))
      ⟨orthoBayesianALSForwardStep sp.1 n hk σ y (Classical.choose hex)
          (Classical.choose (Classical.choose_spec hex)),
        isSiteMixedCanonical_orthoBayesianALSForwardStep sp.1 n hk sp.2 σ y
          (Classical.choose_spec (Classical.choose_spec hex)).1
          (Classical.choose (Classical.choose_spec hex))⟩
private noncomputable def backwardHalfSweep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hd : 0 < d) (hrR : ∀ n : Fin d, 0 < n.1 → r n.castSucc ≤ I n * r n.succ) (σ : ℝ)
    (y : ((q : Fin d) → Fin (I q)) → ℝ)
    (s_last : {st : OrthoBayesianALSState d I r // IsSiteMixedCanonical st.1 ⟨d - 1, by omega⟩}) :
    (m : ℕ) → (hm : m < d) →
      {st : OrthoBayesianALSState d I r // IsSiteMixedCanonical st.1 ⟨d - 1 - m, by omega⟩}
  | 0, _ => s_last
  | m + 1, hm =>
      let n : Fin d := ⟨d - 1 - m, by omega⟩; have hn : 0 < n.1 := by dsimp [n]; omega
      let sp := backwardHalfSweep hd hrR σ y s_last m (by omega)
      let hex := exists_thin_qr_prod (hrR n hn) (coreRightMat (updatedCoreAt sp.1 n σ y))ᵀ
      Subtype.mk (orthoBayesianALSBackwardStep sp.1 n hn σ y (Classical.choose hex)
          (Classical.choose (Classical.choose_spec hex))) (by
        have hs := isSiteMixedCanonical_orthoBayesianALSBackwardStep sp.1 n hn sp.2 σ y
          (Classical.choose_spec (Classical.choose_spec hex)).1
          (Classical.choose (Classical.choose_spec hex))
        have hidx : (⟨n.1 - 1, by omega⟩ : Fin d) = ⟨d - 1 - (m + 1), by omega⟩ :=
          Fin.ext (by dsimp [n]; omega)
        exact hidx ▸ hs)
/-- **Algorithm 4.1 full back-and-forth sweep (`alg:ortho`, line 5: `1, …, N, N - 1, …, 2`)**. -/
noncomputable def orthoBayesianALSSweep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (hd : 0 < d) (hcan : IsSiteMixedCanonical st.1 ⟨0, hd⟩)
    (hrL : ∀ n : Fin d, n.1 + 1 < d → r n.succ ≤ r n.castSucc * I n)
    (hrR : ∀ n : Fin d, 0 < n.1 → r n.castSucc ≤ I n * r n.succ)
    (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ) : OrthoBayesianALSState d I r :=
  (backwardHalfSweep hd hrR σ y (forwardHalfSweep hd hrL σ y ⟨st, hcan⟩ (d - 1) (by omega))
    (d - 1) (by omega)).1
/-- `orthoBayesianALSSweep` returns a state in site-`0`-mixed-canonical form (`alg:ortho`). -/
theorem isSiteMixedCanonical_orthoBayesianALSSweep [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (st : OrthoBayesianALSState d I r) (hd : 0 < d) (hcan : IsSiteMixedCanonical st.1 ⟨0, hd⟩)
    (hrL : ∀ n : Fin d, n.1 + 1 < d → r n.succ ≤ r n.castSucc * I n)
    (hrR : ∀ n : Fin d, 0 < n.1 → r n.castSucc ≤ I n * r n.succ)
    (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ) :
    IsSiteMixedCanonical (orthoBayesianALSSweep st hd hcan hrL hrR σ y).1 ⟨0, hd⟩ := by
  have hb := (backwardHalfSweep hd hrR σ y
    (forwardHalfSweep hd hrL σ y ⟨st, hcan⟩ (d - 1) (by omega)) (d - 1) (by omega)).2
  have h0 : (⟨d - 1 - (d - 1), by omega⟩ : Fin d) = ⟨0, hd⟩ := Fin.ext (Nat.sub_self (d - 1))
  exact h0 ▸ hb
/-- **Example 4.1 (`fig:ex2`, `4_Orthogonalization.tex:87–117`)**: forward half-sweep `0 → 1 → 2`
on a `3`-core TT decomposition starting in site-`0`-mixed-canonical form. -/
noncomputable def exampleThreeCoreHalfSweep {I : Fin 3 → ℕ} {r : Fin 4 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 3))]
    (st : OrthoBayesianALSState 3 I r) (σ : ℝ) (y : ((q : Fin 3) → Fin (I q)) → ℝ)
    (Q₀ : LRQMat I r 0 ℝ) (R₀ : LRRMat r 0 ℝ)
    (Q₁ : LRQMat I r 1 ℝ) (R₁ : LRRMat r 1 ℝ) : OrthoBayesianALSState 3 I r :=
  orthoBayesianALSForwardStep (orthoBayesianALSForwardStep st 0 (by decide) σ y Q₀ R₀)
    1 (by decide) σ y Q₁ R₁
theorem isSiteMixedCanonical_exampleThreeCoreHalfSweep {I : Fin 3 → ℕ} {r : Fin 4 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 3))]
    (st : OrthoBayesianALSState 3 I r) (hcan : IsSiteMixedCanonical st.1 0)
    (σ : ℝ) (y : ((q : Fin 3) → Fin (I q)) → ℝ)
    {Q₀ : LRQMat I r 0 ℝ} (hQ₀ : Q₀.IsOrthonormalCols) (R₀ : LRRMat r 0 ℝ)
    {Q₁ : LRQMat I r 1 ℝ} (hQ₁ : Q₁.IsOrthonormalCols) (R₁ : LRRMat r 1 ℝ) :
    IsSiteMixedCanonical (exampleThreeCoreHalfSweep st σ y Q₀ R₀ Q₁ R₁).1 2 :=
  isSiteMixedCanonical_orthoBayesianALSForwardStep _ 1 (by decide)
    (isSiteMixedCanonical_orthoBayesianALSForwardStep st 0 (by decide) hcan σ y hQ₀ R₀) σ y hQ₁ R₁
end Algorithm4_1

section ThreeCoreWitness
private def witnessTT3 : TTDecomposition 3 (fun _ ↦ 2) ![1, 2, 2, 1] ℝ where
  cores p := match p with
    | ⟨0, _⟩ => fun _ s β ↦ if s.1 = 0 ∧ β.1 = 0 then 2 else if s.1 = 1 ∧ β.1 = 1 then 1 else 0
    | ⟨1, _⟩ => fun α s β ↦ if α.1 = β.1 then (if s.1 = 0 then 3 else 4) else 0
    | ⟨2, _⟩ => fun α s _ ↦ if α.1 = s.1 then 5 else 0
/-- **Non-degenerate `d = 3` witness**: a `2 × 2 × 2` TT decomposition with ranks `![1, 2, 2, 1]`
that is not initially in site-`0`-mixed-canonical form, transforms via the right-to-left sweep into
site-`0`-mixed-canonical form with identical tensor evaluation and strictly positive Frobenius norm,
preserves `PosDef` covariances under Kronecker orthogonalization, and satisfies `eq:mPortho`. -/
theorem exists_threeCore_qr_sweep_and_mPortho_witness :
    ∃ (T T_can : TTDecomposition 3 (fun _ ↦ 2) ![1, 2, 2, 1] ℝ), ¬ IsSiteMixedCanonical T 0 ∧
      ∃ (_ : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) 0))
        (_ : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3))),
        T_can.eval = T.eval ∧ IsSiteMixedCanonical T_can 0 ∧
        Matrix.frobeniusNorm T.eval = coreFrobeniusNorm (T_can.cores 0) ∧
        0 < Matrix.frobeniusNorm T.eval ∧
        (kronRightOrthOp 2 2 1 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (1 : Matrix (Fin 1 × Fin 2 × Fin 2) (Fin 1 × Fin 2 × Fin 2) ℝ) *
          (kronRightOrthOp 2 2 1 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)))ᵀ).PosDef ∧
        ∀ (P₀ : Matrix (TTCoreVecIdx (fun _ ↦ 2) ![1, 2, 2, 1] 0)
            (TTCoreVecIdx (fun _ ↦ 2) ![1, 2, 2, 1] 0) ℝ) (σ : ℝ),
          bayesianALSPostCov P₀ (ttEnvMatrixFull T_can 0) σ = orthoBayesianALSPostCov P₀ σ := by
  have hr0 : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) 0) := ⟨by decide⟩
  have hr3 : NeZero ((![1, 2, 2, 1] : Fin 4 → ℕ) (Fin.last 3)) := ⟨by decide⟩
  have hnot : ¬ IsSiteMixedCanonical witnessTT3 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun
      (isCoreRightOrthogonal_iff.mp ((isSiteMixedCanonical_iff.mp h).2 2 (by decide)))
      ⟨0, by decide⟩) ⟨0, by decide⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply_eq] at h00
    have _ : Unique (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) (2 : Fin 3).succ)) :=
      ⟨⟨⟨0, by decide⟩⟩, fun x ↦ Fin.ext (Nat.lt_one_iff.mp x.2)⟩
    simp only [Fin.sum_univ_two, Fintype.sum_unique, Matrix.transpose_apply, coreRightMat_apply,
      witnessTT3] at h00; norm_num at h00
  obtain ⟨T_can, hev, hcan⟩ :=
    exists_siteOneMixedCanonical_sweep witnessTT3 (by decide) fun n _ ↦ by fin_cases n <;> decide
  have hpos : 0 < Matrix.frobeniusNorm witnessTT3.eval := by
    rw [Matrix.frobeniusNorm_def]; refine Real.sqrt_pos.mpr ?_
    rw [Matrix.frobeniusInner_eq_dotProduct]
    have hle := Finset.single_le_sum (f := fun idx ↦ (witnessTT3.eval idx) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (fun _ : Fin 3 ↦ (⟨0, by decide⟩ : Fin 2)))
    have hev0 : witnessTT3.eval (fun _ ↦ ⟨0, by decide⟩) = 30 := by
      rw [witnessTT3.eval_eq_sum_prefix_slice_suffix ⟨1, by decide⟩, TTDecomposition.prefixMat_succ,
        TTDecomposition.prefixMat_zero, Matrix.one_mul,
        witnessTT3.suffixMat_eq_slice_mul 2 (by decide), TTDecomposition.suffixMat_last,
        Matrix.mul_one]; simp only [TTDecomposition.slice_apply]
      change (∑ α : Fin 2, ∑ β : Fin 2, (if α.1 = 0 then (2 : ℝ) else 0) *
        (if α.1 = β.1 then (3 : ℝ) else 0) * (if β.1 = 0 then (5 : ℝ) else 0)) = 30
      simp; norm_num
    simp only [hev0, dotProduct, sq] at hle ⊢; linarith
  have hunit2 : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨⟨(2 : ℝ) • 1, (1 / 2 : ℝ) • 1, by ext i j; simp, by ext i j; simp⟩, rfl⟩
  exact ⟨witnessTT3, T_can, hnot, hr0, hr3, hev, hcan,
    hev ▸ frobeniusNorm_eval_eq_coreFrobeniusNorm hcan rfl rfl, hpos,
    posDef_mul_mul_transpose Matrix.PosDef.one (isUnit_kronRightOrthOp 2 2 1 hunit2), fun P₀ σ ↦
      bayesianALSPostCov_siteMixedCanonical hcan rfl rfl P₀ σ⟩
end ThreeCoreWitness
end Papers.arxiv_2012_11228
