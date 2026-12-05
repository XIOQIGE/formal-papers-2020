module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hibbard, Kirsten Tuggle, Takashi
   Tanaka, "Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for
   Linear-Gaussian Processes", arXiv:2012.12842 (v1), https://arxiv.org/abs/2012.12842. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12842.Defs

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Covariance Mesh Grid, Matrix Quantizers, and Eigenvalue Error Bounds

Finite mesh discretization of the trace-bounded positive semidefinite cone $\mathbb{S}_+^n(\gamma)$
and Loewner order bounds for covariance quantizers in approximate point-based value iteration
(`arXiv:2012.12842v1`, Section IV.A–B and Section V):

- Nearest-integer scalar rounding $\mathrm{round}(x) = \lfloor x + 1/2 \rfloor$ (`roundNearest`),
  entrywise matrix rounding (`roundMatrix`), and normalized rounding error
  $R = \mathrm{round}(\epsilon^{-1} P) - \epsilon^{-1} P$ (`roundingError`), with entrywise bound
  $|R_{ij}| \le 1/2$, Frobenius bound $\mathrm{Tr}(R^\top R) \le n^2/4$, and eigenvalue bound
  $\max_i |\lambda_i(R)| \le \sqrt{\mathrm{Tr}(R^\top R)} \le n/2 < n$.
- Scaled integer PSD mesh $\mathbb{M}$ (`covMesh`) and finite trace-bounded mesh
  $\mathbb{M}(\gamma) \subseteq \mathbb{S}_+^n(\gamma)$ (`traceBoundedMesh`,
  `finite_traceBoundedMesh`).
- Mesh quantizer $\Theta(P) = \epsilon\,\mathrm{round}(\epsilon^{-1} P) + \epsilon n I$
  (`quantizerTheta`), affine shift $\Omega(P) = P + 2\epsilon n I$ (`operatorOmega`), and strict
  Loewner sandwich $P \prec \Theta(P) \prec \Omega(P)$ (`posDef_quantizerTheta_sub`,
  `posDef_operatorOmega_sub_quantizerTheta`).
- Alternative mesh quantizers: trace-minimal mesh upper bound $\Theta'(P)$ (`quantizerThetaPrime`)
  and optimal diagonal-shift quantizer $\Theta''(P) = \epsilon\,\mathrm{round}(\epsilon^{-1} P +
  t^* I)$ (`validShiftSet`, `isLeast_sInf_validShiftSet`, `quantizerThetaDoublePrime`).

## Main declarations

- `Papers.«arxiv-2012.12842».roundNearest`, `Papers.«arxiv-2012.12842».roundMatrix`,
  `Papers.«arxiv-2012.12842».roundingError`.
- `Papers.«arxiv-2012.12842».covMesh`, `Papers.«arxiv-2012.12842».traceBoundedMesh`,
  `Papers.«arxiv-2012.12842».finite_traceBoundedMesh`.
- `Papers.«arxiv-2012.12842».quantizerTheta`, `Papers.«arxiv-2012.12842».operatorOmega`,
  `Papers.«arxiv-2012.12842».posDef_quantizerTheta_sub`,
  `Papers.«arxiv-2012.12842».posDef_operatorOmega_sub_quantizerTheta`,
  `Papers.«arxiv-2012.12842».quantizerTheta_mem_covMesh`,
  `Papers.«arxiv-2012.12842».quantizerTheta_mem_traceBoundedMesh`.
- `Papers.«arxiv-2012.12842».quantizerThetaPrime`, `Papers.«arxiv-2012.12842».validShiftSet`,
  `Papers.«arxiv-2012.12842».isLeast_sInf_validShiftSet`,
  `Papers.«arxiv-2012.12842».quantizerThetaDoublePrime`.

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`):
  - Section IV.A (L297–316): `covMesh`, `traceBoundedMesh`,
    `traceBoundedMesh_subset_traceBoundedPSD`, `zero_mem_traceBoundedMesh`,
    `finite_traceBoundedMesh`.
  - Section IV.B, `\label{eq:theta1}` (L337–345): `roundNearest`, `roundMatrix`, `quantizerTheta`,
    `quantizerTheta_mem_covMesh`, `quantizerTheta_mem_traceBoundedMesh`.
  - Section IV.B, Remark 1, `\label{eq:theta2}` and `\label{eq:theta3}` (L346–363):
    `exists_trace_minimal_covMesh_upper_bound`, `quantizerThetaPrime`, `validShiftSet`,
    `isLeast_sInf_validShiftSet`, `quantizerThetaDoublePrime`,
    `posSemidef_quantizerThetaDoublePrime_sub`,
    `posSemidef_quantizerTheta_sub_quantizerThetaDoublePrime`,
    `quantizerThetaDoublePrime_mem_covMesh`.
  - Section V, L425–429 and Lemma 1 `\label{lem:theta_omega}` (L433–455): `operatorOmega`,
    `roundingError`, `trace_transpose_mul_roundingError_le`,
    `abs_eigenvalues_roundingError_le_sqrt`, `abs_eigenvalues_roundingError_lt_card`,
    `sup_abs_eigenvalues_roundingError_lt_card`, `posDef_quantizerTheta_sub`,
    `posDef_operatorOmega_sub_quantizerTheta`.
-/

public section

open Matrix

namespace Papers.arxiv_2012_12842

/-! ### Nearest-integer scalar and entrywise matrix rounding -/

section RoundingScalar

/-- Nearest-integer rounding $\mathrm{round}(x) = \lfloor x + 1/2 \rfloor$ with half-integers
rounded upward. -/
noncomputable def roundNearest (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

lemma roundNearest_def (x : ℝ) : roundNearest x = ⌊x + 1 / 2⌋ := by rfl

@[simp, grind =]
theorem roundNearest_zero : roundNearest 0 = 0 := by
  rw [roundNearest_def, Int.floor_eq_iff]; constructor <;> norm_num

@[simp, grind =]
theorem roundNearest_intCast (k : ℤ) : roundNearest (k : ℝ) = k := by
  rw [roundNearest_def, Int.floor_eq_iff]; constructor <;> linarith

/-- Integer translation equivariance $\mathrm{round}(x + k) = \mathrm{round}(x) + k$. -/
theorem roundNearest_add_intCast (x : ℝ) (k : ℤ) :
    roundNearest (x + k) = roundNearest x + k := by
  rw [roundNearest_def, roundNearest_def]
  have heq : x + (k : ℝ) + 1 / 2 = (x + 1 / 2) + (k : ℝ) := by ring
  rw [heq, Int.floor_add_intCast]

/-- Uniform rounding error bound $|\mathrm{round}(x) - x| \le 1/2$ for every $x \in \mathbb{R}$. -/
theorem abs_cast_roundNearest_sub_le_half (x : ℝ) :
    |((roundNearest x : ℤ) : ℝ) - x| ≤ 1 / 2 := by
  have hlt := Int.lt_floor_add_one (x + 1 / 2)
  have hle := Int.floor_le (x + 1 / 2)
  rw [← roundNearest_def] at hlt hle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Monotonicity of nearest-integer rounding on $\mathbb{R}$. -/
theorem roundNearest_mono : Monotone roundNearest := fun _ _ hxy ↦
  Int.floor_mono (by linarith)

/-- Right-side local constancy of nearest-integer rounding: for every $x \in \mathbb{R}$, there is
$\delta > 0$ such that $\mathrm{round}(x + \eta) = \mathrm{round}(x)$ on $[0, \delta]$. -/
theorem exists_pos_forall_roundNearest_add_eq (x : ℝ) :
    ∃ δ > 0, ∀ η : ℝ, 0 ≤ η → η ≤ δ → roundNearest (x + η) = roundNearest x := by
  let y : ℝ := x + 1 / 2
  have hy_lt : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  have hy_le : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  refine ⟨((⌊y⌋ : ℝ) + 1 - y) / 2, by linarith, fun η hη₀ hη₁ ↦ ?_⟩
  rw [roundNearest_def, roundNearest_def, Int.floor_eq_iff]
  exact ⟨by dsimp [y] at hy_le ⊢; linarith, by dsimp [y] at hy_lt hη₁ ⊢; linarith⟩

end RoundingScalar

section RoundingMatrix

variable {ι : Type*}

/-- Entrywise nearest-integer rounding $\mathrm{round}(M) \in \mathbb{Z}^{\iota \times \iota}$. -/
noncomputable def roundMatrix (M : Matrix ι ι ℝ) : Matrix ι ι ℤ := M.map roundNearest

lemma roundMatrix_def (M : Matrix ι ι ℝ) : roundMatrix M = M.map roundNearest := by rfl

@[simp, grind =]
lemma roundMatrix_apply (M : Matrix ι ι ℝ) (i j : ι) :
    roundMatrix M i j = roundNearest (M i j) := by rfl

@[simp, grind =]
theorem roundMatrix_zero : roundMatrix (0 : Matrix ι ι ℝ) = 0 := by ext; simp

/-- Entrywise rounding preserves matrix symmetry. -/
theorem isSymm_roundMatrix {M : Matrix ι ι ℝ} (hM : M.IsSymm) : (roundMatrix M).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, hM.apply i j]

/-- Casting an entrywise-rounded symmetric matrix to $\mathbb{R}$ preserves symmetry. -/
theorem isSymm_map_intCast_roundMatrix {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ((roundMatrix M).map (Int.cast : ℤ → ℝ)).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, hM.apply i j]

/-- Normalized entrywise rounding error matrix
$R = \mathrm{round}(\epsilon^{-1} P) - \epsilon^{-1} P$. -/
noncomputable def roundingError (ε : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (roundMatrix (ε⁻¹ • P)).map (Int.cast : ℤ → ℝ) - ε⁻¹ • P

lemma roundingError_def (ε : ℝ) (P : Matrix ι ι ℝ) :
    roundingError ε P = (roundMatrix (ε⁻¹ • P)).map (Int.cast : ℤ → ℝ) - ε⁻¹ • P := by rfl

@[simp, grind =]
lemma roundingError_apply (ε : ℝ) (P : Matrix ι ι ℝ) (i j : ι) :
    roundingError ε P i j = (roundNearest (ε⁻¹ * P i j) : ℝ) - ε⁻¹ * P i j := by rfl

/-- Symmetry of the rounding error matrix $R$ whenever $P$ is symmetric. -/
theorem isSymm_roundingError (ε : ℝ) {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    (roundingError ε P).IsSymm :=
  (isSymm_map_intCast_roundMatrix (hP.smul ε⁻¹)).sub (hP.smul ε⁻¹)

/-- Hermitianness of the real rounding error matrix $R$ whenever $P$ is symmetric. -/
theorem isHermitian_roundingError (ε : ℝ) {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    (roundingError ε P).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_roundingError ε hP)

/-- Every entry of $R = \mathrm{round}(\epsilon^{-1} P) - \epsilon^{-1} P$ satisfies
$|R_{ij}| \le 1/2$. -/
theorem abs_roundingError_apply_le_half (ε : ℝ) (P : Matrix ι ι ℝ) (i j : ι) :
    |roundingError ε P i j| ≤ 1 / 2 :=
  abs_cast_roundNearest_sub_le_half (ε⁻¹ * P i j)

end RoundingMatrix

/-! ### Scaled integer PSD mesh $\mathbb{M}$ and finite trace-bounded mesh $\mathbb{M}(\gamma)$ -/

section CovarianceMesh

/-- Scaled integer positive semidefinite lattice cone
$\mathbb{M} = \{ \epsilon M : M \in \mathbb{Z}^{\iota \times \iota},\ M \succeq 0 \}$. -/
def covMesh (ι : Type*) (ε : ℝ) : Set (Matrix ι ι ℝ) :=
  {Q | ∃ M : Matrix ι ι ℤ, (M.map (Int.cast : ℤ → ℝ)).PosSemidef ∧
    Q = ε • M.map (Int.cast : ℤ → ℝ)}

lemma covMesh_def (ι : Type*) (ε : ℝ) :
    covMesh ι ε = {Q | ∃ M : Matrix ι ι ℤ, (M.map (Int.cast : ℤ → ℝ)).PosSemidef ∧
      Q = ε • M.map (Int.cast : ℤ → ℝ)} := by rfl

@[simp, grind =]
lemma mem_covMesh_iff {ι : Type*} {ε : ℝ} {Q : Matrix ι ι ℝ} :
    Q ∈ covMesh ι ε ↔ ∃ M : Matrix ι ι ℤ, (M.map (Int.cast : ℤ → ℝ)).PosSemidef ∧
      Q = ε • M.map (Int.cast : ℤ → ℝ) := by rfl

/-- Zero belongs to $\mathbb{M}$ for every resolution parameter $\epsilon$. -/
theorem zero_mem_covMesh {ι : Type*} (ε : ℝ) : (0 : Matrix ι ι ℝ) ∈ covMesh ι ε := by
  refine ⟨0, ?_, by ext; simp⟩
  have h0 : (0 : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ) = 0 := by ext; simp
  exact h0 ▸ Matrix.PosSemidef.zero

/-- For $\epsilon \ge 0$, every element of $\mathbb{M}$ is positive semidefinite. -/
theorem posSemidef_of_mem_covMesh {ι : Type*} {ε : ℝ} (hε : 0 ≤ ε) {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ covMesh ι ε) : Q.PosSemidef := by
  rcases hQ with ⟨M, hM, rfl⟩; exact hM.smul hε

variable (ι : Type*) [Fintype ι]

/-- Trace-bounded covariance mesh
$\mathbb{M}(\gamma) = \{ \hat{P} \in \mathbb{M} : \mathrm{Tr}(\hat{P}) \le \gamma \}$. -/
def traceBoundedMesh (ε γ : ℝ) : Set (Matrix ι ι ℝ) :=
  {Q | Q ∈ covMesh ι ε ∧ Q.trace ≤ γ}

variable {ι}

lemma traceBoundedMesh_def (ε γ : ℝ) :
    traceBoundedMesh ι ε γ = {Q | Q ∈ covMesh ι ε ∧ Q.trace ≤ γ} := by rfl

@[simp, grind =]
lemma mem_traceBoundedMesh_iff {ε γ : ℝ} {Q : Matrix ι ι ℝ} :
    Q ∈ traceBoundedMesh ι ε γ ↔ Q ∈ covMesh ι ε ∧ Q.trace ≤ γ := by rfl

/-- Inclusion $\mathbb{M}(\gamma) \subseteq \mathbb{S}_+^n(\gamma)$ for $\epsilon > 0$. -/
theorem traceBoundedMesh_subset_traceBoundedPSD {ε γ : ℝ} (hε : 0 < ε) :
    traceBoundedMesh ι ε γ ⊆ traceBoundedPSD ι γ := fun _ hQ ↦
  mem_traceBoundedPSD_iff.mpr ⟨posSemidef_of_mem_covMesh hε.le hQ.1, hQ.2⟩

/-- Zero belongs to $\mathbb{M}(\gamma)$ whenever $\gamma \ge 0$. -/
theorem zero_mem_traceBoundedMesh {ε γ : ℝ} (hγ : 0 ≤ γ) :
    (0 : Matrix ι ι ℝ) ∈ traceBoundedMesh ι ε γ :=
  ⟨zero_mem_covMesh ε, by simpa using hγ⟩

private lemma abs_entry_le_trace_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (i j : ι) :
    |M i j| ≤ M.trace := by
  classical
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hdiag_le : ∀ k : ι, M k k ≤ M.trace := fun k ↦
    Finset.single_le_sum (f := fun l ↦ M l l) (fun _ _ ↦ hM.diag_nonneg) (Finset.mem_univ k)
  have hplus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hminus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, mulVec_single_one, single_dotProduct, one_mul, col_apply] at hplus hminus
  rw [hsymm.apply i j] at hplus hminus
  exact abs_le.mpr ⟨by linarith [hdiag_le i, hdiag_le j], by linarith [hdiag_le i, hdiag_le j]⟩

/-- Finiteness of the trace-bounded covariance mesh $\mathbb{M}(\gamma)$ for $\epsilon > 0$. -/
theorem finite_traceBoundedMesh {ε γ : ℝ} (hε : 0 < ε) :
    (traceBoundedMesh ι ε γ).Finite := by
  let B : ℤ := ⌊max 0 (γ / ε)⌋
  have hbox_fin : (Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-B) B).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  refine (hbox_fin.image fun M : Matrix ι ι ℤ ↦ ε • M.map (Int.cast : ℤ → ℝ)).subset ?_
  rintro Q ⟨⟨M, hM, rfl⟩, htr⟩
  refine ⟨M, fun i _ j _ ↦ ?_, rfl⟩
  have htr_div : (M.map (Int.cast : ℤ → ℝ)).trace ≤ γ / ε := by
    rw [le_div_iff₀ hε]; rw [Matrix.trace_smul, smul_eq_mul] at htr; linarith
  have hentry : |(M i j : ℝ)| ≤ max 0 (γ / ε) :=
    (abs_entry_le_trace_of_posSemidef hM i j).trans (htr_div.trans (le_max_right 0 (γ / ε)))
  rw [abs_le] at hentry
  have hneg : ((-M i j : ℤ) : ℝ) ≤ max 0 (γ / ε) := by push_cast; linarith [hentry.1]
  exact ⟨by linarith [Int.le_floor.mpr hneg], Int.le_floor.mpr hentry.2⟩

end CovarianceMesh

/-! ### Frobenius norm and eigenvalue bounds on the rounding error matrix -/

section RoundingErrorSpectrum

variable {ι : Type*} [Fintype ι]

/-- Frobenius trace identity $\mathrm{Tr}(R^\top R) = \sum_{i,j} R_{ij}^2$. -/
theorem trace_transpose_mul_roundingError (ε : ℝ) (P : Matrix ι ι ℝ) :
    ((roundingError ε P)ᵀ * roundingError ε P).trace =
      ∑ i : ι, ∑ j : ι, (roundingError ε P i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Frobenius trace bound $\mathrm{Tr}(R^\top R) \le n^2 / 4$ on the rounding error matrix. -/
theorem trace_transpose_mul_roundingError_le (ε : ℝ) (P : Matrix ι ι ℝ) :
    ((roundingError ε P)ᵀ * roundingError ε P).trace ≤ (Fintype.card ι : ℝ) ^ 2 / 4 := by
  rw [trace_transpose_mul_roundingError]
  have hsq : ∀ i j : ι, (roundingError ε P i j) ^ 2 ≤ (1 / 4 : ℝ) := fun i j ↦ by
    have habs := abs_le.mp (abs_roundingError_apply_le_half ε P i j); nlinarith
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq i j).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

variable [DecidableEq ι]

/-- Eigenvalue bound $|\lambda_i(R)| \le \sqrt{\mathrm{Tr}(R^\top R)}$ for symmetric $R$. -/
theorem abs_eigenvalues_roundingError_le_sqrt (ε : ℝ) {P : Matrix ι ι ℝ}
    (hHerm : (roundingError ε P).IsHermitian) (i : ι) :
    |hHerm.eigenvalues i| ≤ Real.sqrt (((roundingError ε P)ᵀ * roundingError ε P).trace) := by
  have hSymm : (roundingError ε P).IsSymm := Matrix.isHermitian_iff_isSymm.mp hHerm
  have hle : (hHerm.eigenvalues i) ^ 2 ≤ ((roundingError ε P)ᵀ * roundingError ε P).trace := by
    rw [hSymm.eq, ← sq, hHerm.trace_pow_eq_sum_eigenvalues_pow 2]
    exact Finset.single_le_sum (f := fun j ↦ (hHerm.eigenvalues j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hle

/-- Eigenvalue bound $|\lambda_i(R)| \le n / 2$ for symmetric $R$. -/
theorem abs_eigenvalues_roundingError_le_half_card (ε : ℝ) {P : Matrix ι ι ℝ}
    (hHerm : (roundingError ε P).IsHermitian) (i : ι) :
    |hHerm.eigenvalues i| ≤ (Fintype.card ι : ℝ) / 2 := by
  refine (abs_eigenvalues_roundingError_le_sqrt ε hHerm i).trans ?_
  have htr := trace_transpose_mul_roundingError_le ε P
  have hrew : (Fintype.card ι : ℝ) ^ 2 / 4 = ((Fintype.card ι : ℝ) / 2) ^ 2 := by ring
  rw [hrew] at htr
  exact (Real.sqrt_le_sqrt htr).trans_eq (Real.sqrt_sq (by positivity))

/-- Strict spectral bound $|\lambda_i(R)| < n$ for every index $i \in \iota$. -/
theorem abs_eigenvalues_roundingError_lt_card (ε : ℝ) {P : Matrix ι ι ℝ}
    (hHerm : (roundingError ε P).IsHermitian) (i : ι) :
    |hHerm.eigenvalues i| < (Fintype.card ι : ℝ) := by
  have : Nonempty ι := ⟨i⟩
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  linarith [abs_eigenvalues_roundingError_le_half_card ε hHerm i]

/-- Spectral norm bound $\max_i |\lambda_i(R)| \le \sqrt{\mathrm{Tr}(R^\top R)}$ on nonempty
$\iota$. -/
theorem sup_abs_eigenvalues_roundingError_le_sqrt [Nonempty ι] (ε : ℝ) {P : Matrix ι ι ℝ}
    (hHerm : (roundingError ε P).IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hHerm.eigenvalues i|) ≤
      Real.sqrt (((roundingError ε P)ᵀ * roundingError ε P).trace) :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ abs_eigenvalues_roundingError_le_sqrt ε hHerm i

/-- Strict spectral norm bound $\max_i |\lambda_i(R)| < n$ on nonempty $\iota$. -/
theorem sup_abs_eigenvalues_roundingError_lt_card [Nonempty ι] (ε : ℝ) {P : Matrix ι ι ℝ}
    (hHerm : (roundingError ε P).IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hHerm.eigenvalues i|) <
      (Fintype.card ι : ℝ) :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦
    abs_eigenvalues_roundingError_lt_card ε hHerm i

end RoundingErrorSpectrum

/-! ### Analytical mesh quantizer $\Theta$, shift operator $\Omega$, and Loewner sandwich -/

section QuantizerThetaAndOmega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Analytical covariance mesh quantizer
$\Theta(P) = \epsilon\,\mathrm{round}(\epsilon^{-1} P) + \epsilon n I$. -/
noncomputable def quantizerTheta (ε : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ε • (roundMatrix (ε⁻¹ • P)).map (Int.cast : ℤ → ℝ) +
    (ε * (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)

lemma quantizerTheta_def (ε : ℝ) (P : Matrix ι ι ℝ) :
    quantizerTheta ε P =
      ε • (roundMatrix (ε⁻¹ • P)).map (Int.cast : ℤ → ℝ) +
        (ε * (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by rfl

@[simp, grind =]
lemma quantizerTheta_apply (ε : ℝ) (P : Matrix ι ι ℝ) (i j : ι) :
    quantizerTheta ε P i j =
      ε * (roundNearest (ε⁻¹ * P i j) : ℝ) +
        if i = j then ε * (Fintype.card ι : ℝ) else 0 := by
  simp [quantizerTheta_def, Matrix.one_apply]

/-- Symmetry of $\Theta(P)$ whenever $P$ is symmetric. -/
theorem isSymm_quantizerTheta (ε : ℝ) {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    (quantizerTheta ε P).IsSymm :=
  ((isSymm_map_intCast_roundMatrix (hP.smul ε⁻¹)).smul ε).add
    (Matrix.isSymm_one.smul (ε * (Fintype.card ι : ℝ)))

/-- Affine diagonal covariance shift operator $\Omega(P) = P + 2\epsilon n I$. -/
def operatorOmega (ε : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  P + (2 * ε * (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)

lemma operatorOmega_def (ε : ℝ) (P : Matrix ι ι ℝ) :
    operatorOmega ε P = P + (2 * ε * (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ) := by rfl

@[simp, grind =]
lemma operatorOmega_apply (ε : ℝ) (P : Matrix ι ι ℝ) (i j : ι) :
    operatorOmega ε P i j = P i j + if i = j then 2 * ε * (Fintype.card ι : ℝ) else 0 := by
  simp [operatorOmega_def, Matrix.one_apply]

/-- Symmetry of $\Omega(P)$ whenever $P$ is symmetric. -/
theorem isSymm_operatorOmega (ε : ℝ) {P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    (operatorOmega ε P).IsSymm :=
  hP.add (Matrix.isSymm_one.smul (2 * ε * (Fintype.card ι : ℝ)))

/-- Exact trace identity $\mathrm{Tr}(\Omega(P)) = \mathrm{Tr}(P) + 2 \epsilon n^2$. -/
@[simp, grind =]
theorem trace_operatorOmega (ε : ℝ) (P : Matrix ι ι ℝ) :
    (operatorOmega ε P).trace = P.trace + 2 * ε * (Fintype.card ι : ℝ) ^ 2 := by
  rw [operatorOmega_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; ring

/-- Translation invariance of differences $\Omega(Q) - \Omega(P) = Q - P$. -/
@[simp, grind =]
theorem operatorOmega_sub_operatorOmega (ε : ℝ) (Q P : Matrix ι ι ℝ) :
    operatorOmega ε Q - operatorOmega ε P = Q - P := by
  rw [operatorOmega_def, operatorOmega_def]; abel

/-- Loewner monotonicity of $\Omega$: $(Q - P) \succeq 0 \implies (\Omega(Q) - \Omega(P)) \succeq
0$. -/
theorem posSemidef_operatorOmega_mono (ε : ℝ) {P Q : Matrix ι ι ℝ} (hPQ : (Q - P).PosSemidef) :
    (operatorOmega ε Q - operatorOmega ε P).PosSemidef := by
  rwa [operatorOmega_sub_operatorOmega]

/-- Shift-equivariance $\Omega(P + \Delta P) = \Omega(P) + \Delta P$. -/
theorem operatorOmega_add (ε : ℝ) (P ΔP : Matrix ι ι ℝ) :
    operatorOmega ε (P + ΔP) = operatorOmega ε P + ΔP := by
  rw [operatorOmega_def, operatorOmega_def]; abel

/-- Positive semidefiniteness of $\Omega(P)$ when $\epsilon \ge 0$ and $P \succeq 0$. -/
theorem posSemidef_operatorOmega {ε : ℝ} (hε : 0 ≤ ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (operatorOmega ε P).PosSemidef :=
  hP.add (Matrix.PosSemidef.one.smul (by positivity))

/-- Decomposition $\Theta(P) - P = \epsilon (R + n I)$ for $\epsilon \ne 0$. -/
theorem quantizerTheta_sub_self {ε : ℝ} (hε : ε ≠ 0) (P : Matrix ι ι ℝ) :
    quantizerTheta ε P - P =
      ε • (roundingError ε P + (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) := by
  ext i j
  simp only [Matrix.sub_apply, quantizerTheta_apply, Matrix.smul_apply, Matrix.add_apply,
    roundingError_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> field_simp [hε] <;> ring

/-- Decomposition $\Omega(P) - \Theta(P) = \epsilon (-R + n I)$ for $\epsilon \ne 0$. -/
theorem operatorOmega_sub_quantizerTheta {ε : ℝ} (hε : ε ≠ 0) (P : Matrix ι ι ℝ) :
    operatorOmega ε P - quantizerTheta ε P =
      ε • (-roundingError ε P + (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)) := by
  ext i j
  simp only [Matrix.sub_apply, operatorOmega_apply, quantizerTheta_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.neg_apply, roundingError_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  split_ifs <;> field_simp [hε] <;> ring

/-- **Strict Loewner lower sandwich** ($P \prec \Theta(P)$): for $\epsilon > 0$ and $P \succeq 0$,
the quantization increment $\Theta(P) - P$ is strictly positive definite. -/
theorem posDef_quantizerTheta_sub {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerTheta ε P - P).PosDef := by
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hR_herm : (roundingError ε P).IsHermitian := isHermitian_roundingError ε hP_symm
  rw [quantizerTheta_sub_self hε.ne']
  refine Matrix.PosDef.smul ?_ hε
  by_cases hne : Nonempty ι
  · let n : ℝ := Fintype.card ι
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hpencil : (1 - (-n⁻¹) • roundingError ε P).PosDef := by
      rw [hR_herm.posDef_one_sub_smul_iff]; intro j
      have hlt := abs_lt.mp (abs_eigenvalues_roundingError_lt_card ε hR_herm j)
      rw [neg_mul, neg_lt_iff_pos_add]
      have hinv : 0 < n⁻¹ * (n + hR_herm.eigenvalues j) :=
        mul_pos (inv_pos.mpr hn) (by linarith [hlt.1])
      have hrew : 1 + n⁻¹ * hR_herm.eigenvalues j = n⁻¹ * (n + hR_herm.eigenvalues j) := by
        field_simp [hn.ne']
      linarith
    have heq : roundingError ε P + n • (1 : Matrix ι ι ℝ) =
        n • (1 - (-n⁻¹) • roundingError ε P) := by
      rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hn.ne', neg_one_smul, sub_neg_eq_add,
        add_comm]
    exact heq ▸ hpencil.smul hn
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_roundingError ε hP_symm).add (Matrix.isSymm_one.smul _)),
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩

/-- **Strict Loewner upper sandwich** ($\Theta(P) \prec \Omega(P)$): for $\epsilon > 0$ and
$P \succeq 0$, the matrix $\Omega(P) - \Theta(P)$ is strictly positive definite. -/
theorem posDef_operatorOmega_sub_quantizerTheta {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (operatorOmega ε P - quantizerTheta ε P).PosDef := by
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hR_herm : (roundingError ε P).IsHermitian := isHermitian_roundingError ε hP_symm
  rw [operatorOmega_sub_quantizerTheta hε.ne']
  refine Matrix.PosDef.smul ?_ hε
  by_cases hne : Nonempty ι
  · let n : ℝ := Fintype.card ι
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hpencil : (1 - n⁻¹ • roundingError ε P).PosDef := by
      rw [hR_herm.posDef_one_sub_smul_iff]; intro j
      exact (inv_mul_lt_iff₀ hn).mpr
        (by linarith [(abs_lt.mp (abs_eigenvalues_roundingError_lt_card ε hR_herm j)).2])
    have heq : -roundingError ε P + n • (1 : Matrix ι ι ℝ) =
        n • (1 - n⁻¹ • roundingError ε P) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, sub_eq_neg_add]
    exact heq ▸ hpencil.smul hn
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_roundingError ε hP_symm).neg.add (Matrix.isSymm_one.smul _)),
      fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩

/-- Non-strict Loewner lower bound $P \preceq \Theta(P)$ for $\epsilon > 0$ and $P \succeq 0$. -/
theorem posSemidef_quantizerTheta_sub {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (quantizerTheta ε P - P).PosSemidef :=
  (posDef_quantizerTheta_sub hε hP).posSemidef

/-- Non-strict Loewner upper bound $\Theta(P) \preceq \Omega(P)$ for $\epsilon > 0$ and
$P \succeq 0$. -/
theorem posSemidef_operatorOmega_sub_quantizerTheta {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (operatorOmega ε P - quantizerTheta ε P).PosSemidef :=
  (posDef_operatorOmega_sub_quantizerTheta hε hP).posSemidef

/-- Strict positive definiteness $\Theta(P) \succ 0$ when $\epsilon > 0$ and $P \succeq 0$. -/
theorem posDef_quantizerTheta {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerTheta ε P).PosDef := by
  simpa using (posDef_quantizerTheta_sub hε hP).posSemidef_add hP

/-- Positive semidefiniteness $\Theta(P) \succeq 0$ when $\epsilon > 0$ and $P \succeq 0$. -/
theorem posSemidef_quantizerTheta {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerTheta ε P).PosSemidef :=
  (posDef_quantizerTheta hε hP).posSemidef

/-- Strict trace inequality $\mathrm{Tr}(P) < \mathrm{Tr}(\Theta(P))$ on nonempty $\iota$. -/
theorem trace_lt_quantizerTheta [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : P.trace < (quantizerTheta ε P).trace :=
  trace_lt_of_posDef_sub (posDef_quantizerTheta_sub hε hP)

/-- Strict trace inequality $\mathrm{Tr}(\Theta(P)) < \mathrm{Tr}(\Omega(P))$ on nonempty
$\iota$. -/
theorem trace_quantizerTheta_lt_operatorOmega [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerTheta ε P).trace < (operatorOmega ε P).trace :=
  trace_lt_of_posDef_sub (posDef_operatorOmega_sub_quantizerTheta hε hP)

/-- Trace upper bound $\mathrm{Tr}(\Theta(P)) \le \mathrm{Tr}(P) + 2 \epsilon n^2$. -/
theorem trace_quantizerTheta_le {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerTheta ε P).trace ≤ P.trace + 2 * ε * (Fintype.card ι : ℝ) ^ 2 :=
  (trace_le_of_posSemidef_sub (posSemidef_operatorOmega_sub_quantizerTheta hε hP)).trans_eq
    (trace_operatorOmega ε P)

/-- Mesh membership $\Theta(P) \in \mathbb{M}$ for $\epsilon > 0$ and $P \succeq 0$. -/
theorem quantizerTheta_mem_covMesh {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    quantizerTheta ε P ∈ covMesh ι ε := by
  let M : Matrix ι ι ℤ := roundMatrix (ε⁻¹ • P) + (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ)
  have hcast : quantizerTheta ε P = ε • M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [M, quantizerTheta_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply,
      roundMatrix_apply, Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    split_ifs <;> simp [mul_add]
  have hpsd := (posSemidef_quantizerTheta hε hP).smul (inv_nonneg.mpr hε.le)
  rw [hcast, inv_smul_smul₀ hε.ne'] at hpsd
  exact ⟨M, hpsd, hcast⟩

/-- If $\Omega(P) \in \mathbb{S}_+^n(\gamma)$ with $\epsilon > 0$ and $P \succeq 0$, then
$\Theta(P) \in \mathbb{M}(\gamma)$. -/
theorem quantizerTheta_mem_traceBoundedMesh {ε γ : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hΩ : operatorOmega ε P ∈ traceBoundedPSD ι γ) :
    quantizerTheta ε P ∈ traceBoundedMesh ι ε γ :=
  ⟨quantizerTheta_mem_covMesh hε hP,
    (trace_le_of_posSemidef_sub (posSemidef_operatorOmega_sub_quantizerTheta hε hP)).trans
      (mem_traceBoundedPSD_iff.mp hΩ).2⟩

/-- If $\Omega(P) \in \mathbb{S}_+^n(\gamma)$ with $\epsilon > 0$ and $P \succeq 0$, then
$\Theta(P) \in \mathbb{S}_+^n(\gamma)$. -/
theorem quantizerTheta_mem_traceBoundedPSD {ε γ : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hΩ : operatorOmega ε P ∈ traceBoundedPSD ι γ) :
    quantizerTheta ε P ∈ traceBoundedPSD ι γ :=
  traceBoundedMesh_subset_traceBoundedPSD hε (quantizerTheta_mem_traceBoundedMesh hε hP hΩ)

end QuantizerThetaAndOmega

/-! ### Alternative mesh quantizers $\Theta'(P)$ and $\Theta''(P)$ -/

section TraceMinimalQuantizer

variable {ι : Type*} [Fintype ι]

/-- Existence of a trace-minimal mesh upper bound $Q' \in \mathbb{M}$ satisfying $Q' \succeq P$
for any $\epsilon > 0$ and $P \succeq 0$. -/
theorem exists_trace_minimal_covMesh_upper_bound {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) :
    ∃ Q' ∈ covMesh ι ε, (Q' - P).PosSemidef ∧
      ∀ Q ∈ covMesh ι ε, (Q - P).PosSemidef → Q'.trace ≤ Q.trace := by
  classical
  let Q₀ : Matrix ι ι ℝ := quantizerTheta ε P
  let S : Set (Matrix ι ι ℝ) :=
    {Q | Q ∈ covMesh ι ε ∧ (Q - P).PosSemidef} ∩ traceBoundedMesh ι ε Q₀.trace
  have hS_fin : S.Finite := (finite_traceBoundedMesh hε).subset Set.inter_subset_right
  have hQ₀_mem : Q₀ ∈ S :=
    ⟨⟨quantizerTheta_mem_covMesh hε hP, posSemidef_quantizerTheta_sub hε hP⟩,
      quantizerTheta_mem_covMesh hε hP, le_rfl⟩
  obtain ⟨Q', hQ'_mem, hQ'_min⟩ :=
    Finset.exists_min_image hS_fin.toFinset Matrix.trace ⟨Q₀, hS_fin.mem_toFinset.mpr hQ₀_mem⟩
  rcases hS_fin.mem_toFinset.mp hQ'_mem with ⟨⟨hQ'_mesh, hQ'_le⟩, _, hQ'_tr⟩
  refine ⟨Q', hQ'_mesh, hQ'_le, fun Q hQ_mesh hQ_le ↦ ?_⟩
  by_cases htr : Q.trace ≤ Q₀.trace
  · exact hQ'_min Q (hS_fin.mem_toFinset.mpr ⟨⟨hQ_mesh, hQ_le⟩, hQ_mesh, htr⟩)
  · linarith

/-- Trace-minimal covariance mesh quantizer
$\Theta'(P) \in \arg\min_{Q \in \mathbb{M}} \{ \mathrm{Tr}(Q) : Q \succeq P \}$. -/
noncomputable def quantizerThetaPrime (ε : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Classical.epsilon fun Q' : Matrix ι ι ℝ ↦
    Q' ∈ covMesh ι ε ∧ (Q' - P).PosSemidef ∧
      ∀ Q ∈ covMesh ι ε, (Q - P).PosSemidef → Q'.trace ≤ Q.trace

lemma quantizerThetaPrime_def (ε : ℝ) (P : Matrix ι ι ℝ) :
    quantizerThetaPrime ε P =
      Classical.epsilon fun Q' : Matrix ι ι ℝ ↦
        Q' ∈ covMesh ι ε ∧ (Q' - P).PosSemidef ∧
          ∀ Q ∈ covMesh ι ε, (Q - P).PosSemidef → Q'.trace ≤ Q.trace := by rfl

/-- Mesh membership $\Theta'(P) \in \mathbb{M}$ for $\epsilon > 0$ and $P \succeq 0$. -/
theorem quantizerThetaPrime_mem_covMesh {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : quantizerThetaPrime ε P ∈ covMesh ι ε :=
  (Classical.epsilon_spec (exists_trace_minimal_covMesh_upper_bound hε hP)).1

/-- Loewner upper-bound property $P \preceq \Theta'(P)$ for $\epsilon > 0$ and $P \succeq 0$. -/
theorem posSemidef_quantizerThetaPrime_sub {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (quantizerThetaPrime ε P - P).PosSemidef :=
  (Classical.epsilon_spec (exists_trace_minimal_covMesh_upper_bound hε hP)).2.1

/-- Positive semidefiniteness $\Theta'(P) \succeq 0$ for $\epsilon > 0$ and $P \succeq 0$. -/
theorem posSemidef_quantizerThetaPrime {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (quantizerThetaPrime ε P).PosSemidef :=
  posSemidef_of_mem_covMesh hε.le (quantizerThetaPrime_mem_covMesh hε hP)

/-- Trace optimality of $\Theta'(P)$ among mesh upper bounds $Q \in \mathbb{M}$, $Q \succeq P$. -/
theorem trace_quantizerThetaPrime_le {ε : ℝ} (hε : 0 < ε) {P Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hQ : Q ∈ covMesh ι ε) (hQP : (Q - P).PosSemidef) :
    (quantizerThetaPrime ε P).trace ≤ Q.trace :=
  (Classical.epsilon_spec (exists_trace_minimal_covMesh_upper_bound hε hP)).2.2 Q hQ hQP

variable [DecidableEq ι]

/-- Trace comparison $\mathrm{Tr}(\Theta'(P)) \le \mathrm{Tr}(\Theta(P))$. -/
theorem trace_quantizerThetaPrime_le_quantizerTheta {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (quantizerThetaPrime ε P).trace ≤ (quantizerTheta ε P).trace :=
  trace_quantizerThetaPrime_le hε hP (quantizerTheta_mem_covMesh hε hP)
    (posSemidef_quantizerTheta_sub hε hP)

/-- If $\Omega(P) \in \mathbb{S}_+^n(\gamma)$ with $\epsilon > 0$ and $P \succeq 0$, then
$\Theta'(P) \in \mathbb{M}(\gamma)$. -/
theorem quantizerThetaPrime_mem_traceBoundedMesh {ε γ : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hΩ : operatorOmega ε P ∈ traceBoundedPSD ι γ) :
    quantizerThetaPrime ε P ∈ traceBoundedMesh ι ε γ :=
  ⟨quantizerThetaPrime_mem_covMesh hε hP,
    (trace_quantizerThetaPrime_le_quantizerTheta hε hP).trans
      (mem_traceBoundedMesh_iff.mp (quantizerTheta_mem_traceBoundedMesh hε hP hΩ)).2⟩

end TraceMinimalQuantizer

section DiagonalShiftQuantizer

variable {ι : Type*} [DecidableEq ι]

/-- Admissible diagonal shifts
$\{ t \in \mathbb{R} : \epsilon\,\mathrm{round}(\epsilon^{-1} P + t I) \succeq P \}$. -/
def validShiftSet (ε : ℝ) (P : Matrix ι ι ℝ) : Set ℝ :=
  {t : ℝ | (ε • (roundMatrix (ε⁻¹ • P + t • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ) -
    P).PosSemidef}

lemma validShiftSet_def (ε : ℝ) (P : Matrix ι ι ℝ) :
    validShiftSet ε P =
      {t : ℝ | (ε • (roundMatrix (ε⁻¹ • P + t • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ) -
        P).PosSemidef} := by rfl

@[simp, grind =]
lemma mem_validShiftSet_iff {ε : ℝ} {P : Matrix ι ι ℝ} {t : ℝ} :
    t ∈ validShiftSet ε P ↔
      (ε • (roundMatrix (ε⁻¹ • P + t • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ) -
        P).PosSemidef := by rfl

/-- Optimal diagonal-shift covariance mesh quantizer
$\Theta''(P) = \epsilon\,\mathrm{round}(\epsilon^{-1} P + t^* I)$ with
$t^* = \inf \mathrm{validShiftSet}(\epsilon, P)$. -/
noncomputable def quantizerThetaDoublePrime (ε : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ε • (roundMatrix (ε⁻¹ • P + sInf (validShiftSet ε P) • (1 : Matrix ι ι ℝ))).map
    (Int.cast : ℤ → ℝ)

lemma quantizerThetaDoublePrime_def (ε : ℝ) (P : Matrix ι ι ℝ) :
    quantizerThetaDoublePrime ε P =
      ε • (roundMatrix (ε⁻¹ • P + sInf (validShiftSet ε P) • (1 : Matrix ι ι ℝ))).map
        (Int.cast : ℤ → ℝ) := by rfl

private lemma map_intCast_roundMatrix_add_intCast_smul_one (M : Matrix ι ι ℝ) (k : ℤ) :
    (roundMatrix (M + (k : ℝ) • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ) =
      (roundMatrix M).map (Int.cast : ℤ → ℝ) + (k : ℝ) • (1 : Matrix ι ι ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [roundNearest_add_intCast]
  · simp [Matrix.one_apply_ne hij]

private lemma posSemidef_map_intCast_roundMatrix_shift_sub (M : Matrix ι ι ℝ) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    ((roundMatrix (M + t₂ • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ) -
      (roundMatrix (M + t₁ • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ)).PosSemidef := by
  let d : ι → ℝ := fun i ↦
    (roundNearest (M i i + t₂) : ℝ) - (roundNearest (M i i + t₁) : ℝ)
  have hd : 0 ≤ d := fun i ↦
    sub_nonneg.mpr (Int.cast_le.mpr (roundNearest_mono (by linarith)))
  have heq : (roundMatrix (M + t₂ • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ) -
      (roundMatrix (M + t₁ • (1 : Matrix ι ι ℝ))).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [d]
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  exact heq ▸ Matrix.PosSemidef.diagonal hd

private lemma neg_half_le_of_mem_validShiftSet [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {P : Matrix ι ι ℝ} {t : ℝ} (ht : t ∈ validShiftSet ε P) : -(1 / 2 : ℝ) ≤ t := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hdiag := (mem_validShiftSet_iff.mp ht).diag_nonneg (i := i₀)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, roundMatrix_apply,
    Matrix.add_apply, Matrix.one_apply_eq, mul_one, smul_eq_mul] at hdiag
  have hceil : ((roundNearest (ε⁻¹ * P i₀ i₀ + t) : ℤ) : ℝ) ≤ ε⁻¹ * P i₀ i₀ + t + 1 / 2 :=
    Int.floor_le _
  have h1 := mul_le_mul_of_nonneg_left hceil hε.le
  have h2 : ε * (ε⁻¹ * P i₀ i₀ + t + 1 / 2) = P i₀ i₀ + ε * (t + 1 / 2) := by
    field_simp [hε.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ε * (t + 1 / 2)) hε]

/-- Boundedness below of `validShiftSet ε P` when $\iota$ is nonempty and $\epsilon > 0$. -/
theorem bddBelow_validShiftSet [Nonempty ι] {ε : ℝ} (hε : 0 < ε) (P : Matrix ι ι ℝ) :
    BddBelow (validShiftSet ε P) :=
  ⟨-(1 / 2), fun _ ht ↦ neg_half_le_of_mem_validShiftSet hε ht⟩

section FiniteShiftQuantizer

variable [Finite ι]

/-- Nonemptiness of `validShiftSet ε P` for $\epsilon > 0$ and $P \succeq 0$. -/
theorem nonempty_validShiftSet {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (validShiftSet ε P).Nonempty := by
  let _ := Fintype.ofFinite ι
  refine ⟨Fintype.card ι, ?_⟩
  have hcast : (Fintype.card ι : ℝ) = ((Fintype.card ι : ℤ) : ℝ) := by simp
  rw [mem_validShiftSet_iff, hcast, map_intCast_roundMatrix_add_intCast_smul_one, smul_add,
    smul_smul, ← hcast, ← quantizerTheta_def]
  exact posSemidef_quantizerTheta_sub hε hP

/-- **Attainment of the minimum diagonal shift**: for nonempty finite $\iota$, $\epsilon > 0$, and
$P \succeq 0$, $t^* = \inf \mathrm{validShiftSet}(\epsilon, P)$ is the least valid shift. -/
theorem isLeast_sInf_validShiftSet [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : IsLeast (validShiftSet ε P) (sInf (validShiftSet ε P)) := by
  let _ := Fintype.ofFinite ι
  let t₀ : ℝ := sInf (validShiftSet ε P)
  have hne := nonempty_validShiftSet hε hP
  have hbdd := bddBelow_validShiftSet hε P
  refine ⟨?_, fun _ ht ↦ csInf_le hbdd ht⟩
  choose δ hδ_pos hδ_eq using fun i : ι ↦ exists_pos_forall_roundNearest_add_eq (ε⁻¹ * P i i + t₀)
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
  obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right t₀ hδ_min_pos)
  have ht₀_le : t₀ ≤ t := csInf_le hbdd ht_mem
  have hmat_eq : roundMatrix (ε⁻¹ • P + t₀ • (1 : Matrix ι ι ℝ)) =
      roundMatrix (ε⁻¹ • P + t • (1 : Matrix ι ι ℝ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [roundMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      have hη₁ : t - t₀ ≤ δ i :=
        (by linarith : t - t₀ ≤ δ_min).trans (Finset.inf'_le δ (Finset.mem_univ i))
      have hrew : ε⁻¹ * P i i + t = ε⁻¹ * P i i + t₀ + (t - t₀) := by ring
      rw [hrew, hδ_eq i (t - t₀) (sub_nonneg.mpr ht₀_le) hη₁]
    · simp [Matrix.one_apply_ne hij]
  rw [mem_validShiftSet_iff] at ht_mem ⊢
  rwa [hmat_eq]

/-- Loewner upper-bound property $P \preceq \Theta''(P)$ for nonempty finite $\iota$,
$\epsilon > 0$, and $P \succeq 0$. -/
theorem posSemidef_quantizerThetaDoublePrime_sub [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerThetaDoublePrime ε P - P).PosSemidef :=
  mem_validShiftSet_iff.mp (isLeast_sInf_validShiftSet hε hP).1

/-- Positive semidefiniteness $\Theta''(P) \succeq 0$ for nonempty finite $\iota$, $\epsilon > 0$,
and $P \succeq 0$. -/
theorem posSemidef_quantizerThetaDoublePrime [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerThetaDoublePrime ε P).PosSemidef := by
  simpa using hP.add (posSemidef_quantizerThetaDoublePrime_sub hε hP)

/-- Mesh membership $\Theta''(P) \in \mathbb{M}$ for nonempty finite $\iota$, $\epsilon > 0$, and
$P \succeq 0$. -/
theorem quantizerThetaDoublePrime_mem_covMesh [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    quantizerThetaDoublePrime ε P ∈ covMesh ι ε := by
  refine ⟨roundMatrix (ε⁻¹ • P + sInf (validShiftSet ε P) • (1 : Matrix ι ι ℝ)), ?_, rfl⟩
  have hpsd := (posSemidef_quantizerThetaDoublePrime hε hP).smul (inv_nonneg.mpr hε.le)
  rwa [quantizerThetaDoublePrime_def, inv_smul_smul₀ hε.ne'] at hpsd

end FiniteShiftQuantizer

section FintypeShiftQuantizer

variable [Fintype ι]

private lemma smul_roundMatrix_card_shift_eq_quantizerTheta (ε : ℝ) (P : Matrix ι ι ℝ) :
    ε • (roundMatrix (ε⁻¹ • P + (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ))).map
      (Int.cast : ℤ → ℝ) = quantizerTheta ε P := by
  have hcast : (Fintype.card ι : ℝ) = ((Fintype.card ι : ℤ) : ℝ) := by simp
  rw [hcast, map_intCast_roundMatrix_add_intCast_smul_one, smul_add, smul_smul, ← hcast,
    quantizerTheta_def]

/-- The dimension shift $t = n$ belongs to `validShiftSet ε P` for $\epsilon > 0$ and
$P \succeq 0$. -/
theorem card_mem_validShiftSet {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (Fintype.card ι : ℝ) ∈ validShiftSet ε P := by
  rw [mem_validShiftSet_iff, smul_roundMatrix_card_shift_eq_quantizerTheta]
  exact posSemidef_quantizerTheta_sub hε hP

/-- Upper bound $t^* \le n$ on the optimal shift $t^* = \inf \mathrm{validShiftSet}(\epsilon,
P)$. -/
theorem sInf_validShiftSet_le_card [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : sInf (validShiftSet ε P) ≤ (Fintype.card ι : ℝ) :=
  (isLeast_sInf_validShiftSet hε hP).2 (card_mem_validShiftSet hε hP)

/-- Tightness comparison $\Theta''(P) \preceq \Theta(P)$ for nonempty $\iota$, $\epsilon > 0$, and
$P \succeq 0$. -/
theorem posSemidef_quantizerTheta_sub_quantizerThetaDoublePrime [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (quantizerTheta ε P - quantizerThetaDoublePrime ε P).PosSemidef := by
  rw [← smul_roundMatrix_card_shift_eq_quantizerTheta, quantizerThetaDoublePrime_def, ← smul_sub]
  exact (posSemidef_map_intCast_roundMatrix_shift_sub (ε⁻¹ • P)
    (sInf_validShiftSet_le_card hε hP)).smul hε.le

/-- If $\Omega(P) \in \mathbb{S}_+^n(\gamma)$ on nonempty $\iota$ with $\epsilon > 0$ and
$P \succeq 0$, then $\Theta''(P) \in \mathbb{M}(\gamma)$. -/
theorem quantizerThetaDoublePrime_mem_traceBoundedMesh [Nonempty ι] {ε γ : ℝ} (hε : 0 < ε)
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (hΩ : operatorOmega ε P ∈ traceBoundedPSD ι γ) :
    quantizerThetaDoublePrime ε P ∈ traceBoundedMesh ι ε γ :=
  ⟨quantizerThetaDoublePrime_mem_covMesh hε hP,
    (trace_le_of_posSemidef_sub
      (posSemidef_quantizerTheta_sub_quantizerThetaDoublePrime hε hP)).trans
      (mem_traceBoundedMesh_iff.mp (quantizerTheta_mem_traceBoundedMesh hε hP hΩ)).2⟩

end FintypeShiftQuantizer

end DiagonalShiftQuantizer

end Papers.arxiv_2012_12842
