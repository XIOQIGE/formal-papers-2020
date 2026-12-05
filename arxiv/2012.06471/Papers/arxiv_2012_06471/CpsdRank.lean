module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paria Abbasi, Andreas Klingler, Tim Netzer,
   "Approximate completely positive semidefinite factorizations and their ranks",
   arXiv:2012.06471, https://arxiv.org/abs/2012.06471, DOI:
   https://doi.org/10.1016/j.laa.2023.08.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06471.Defs

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Completely Positive Semidefinite Rank, Gram-cpsd-Rank, and Filtration Definitions

This module formalizes Section 2 (*Notations and preliminaries*, lines 240–282) of Paria Abbasi,
Andreas Klingler, and Tim Netzer, *Approximate Completely Positive Semidefinite Rank*
(`arXiv:2012.06471`, `main.tex`):

1. **Completely positive semidefinite rank (`cpsdRank`)**: minimal PSD factor size $d \ge 1$ and
   comparison `cpsdRank A ≤ completelyPosRank A`.
2. **Complex Hermitian realification (`hermRealify`)**: trace-isometric, PSD-preserving embedding
   $\mathcal{H}^d \to \mathcal{S}^{2d}$ showing complex Hermitian PSD Gram representations yield the
   same cone with rank reduced by at most a factor of $2$.
3. **Gram-cpsd-rank (`gramCpsdRank`) and rank comparison bounds**: Lemma `\label{lmm:1}`, proving
   $\mathrm{cpsd\text{-}rank}_{\mathfrak{G}}(A) \le \mathrm{cpsd\text{-}rank}(A) \le n \cdot
   \mathrm{cpsd\text{-}rank}_{\mathfrak{G}}(A)$.
4. **Bounded-size filtration (`cpsdLeSet`, `symmFrobeniusCpsdLeSet`) and identity sharpness**:
   monotonicity, union exhaustion of $\mathcal{CPSD}^n$, and exact values
   `completelyPosRank 1 = n`, `cpsdRank 1 = n`, `gramCpsdRank 1 = 1`.

## Main declarations

- `Papers.arxiv_2012_06471.cpsdRank`, `Papers.arxiv_2012_06471.hermRealify`,
  `Papers.arxiv_2012_06471.isCompletelyPosSemidef_iff_exists_complex`,
  `Papers.arxiv_2012_06471.cpsdRank_le_two_mul_of_complex_repr`.
- `Papers.arxiv_2012_06471.gramCpsdRank`,
  `Papers.arxiv_2012_06471.cpsdRank_le_card_mul_of_forall_rank_le`,
  `Papers.arxiv_2012_06471.gramCpsdRank_le_cpsdRank_and_cpsdRank_le_mul`.
- `Papers.arxiv_2012_06471.cpsdLeSet`, `Papers.arxiv_2012_06471.symmFrobeniusCpsdLeSet`,
  `Papers.arxiv_2012_06471.biUnion_one_le_symmFrobeniusCpsdLeSet`.
- `Papers.arxiv_2012_06471.isCompletelyPos_one`, `Papers.arxiv_2012_06471.cpsdRank_one`,
  `Papers.arxiv_2012_06471.completelyPosRank_one`, `Papers.arxiv_2012_06471.gramCpsdRank_one`.

## Source correspondence

`main.tex`, Section 2 (`\label{Sec:Not}`, lines 240–282):
- Lines 240–251 (cpsd-rank & Remark): `cpsdRank`, `hermRealify`,
  `isCompletelyPosSemidef_iff_exists_complex`, `cpsdRank_le_two_mul_of_complex_repr`.
- Lines 255–281 (Gram-cpsd-rank, Lemma `\label{lmm:1}`, filtration): `gramCpsdRank`,
  `gramCpsdRank_le_cpsdRank_and_cpsdRank_le_mul`, `cpsdLeSet`, `symmFrobeniusCpsdLeSet`,
  `biUnion_one_le_symmFrobeniusCpsdLeSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06471

open Matrix
open scoped ComplexOrder

section BlockHelpers

private lemma sumElim_dotProduct_sumElim' {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂]
    [CommSemiring R] (u₁ u₂ : m₁ → R) (v₁ v₂ : m₂ → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma reindex_mul_self' {m k R : Type*} [Fintype m] [Fintype k] [Semiring R]
    (e : m ≃ k) (M₁ M₂ : Matrix m m R) : M₁.reindex e e * M₂.reindex e e = (M₁ * M₂).reindex e e :=
  by simp [reindex_apply, submatrix_mul_equiv]

private lemma trace_reindex' {m k R : Type*} [Fintype m] [Fintype k] [AddCommMonoid R]
    (e : m ≃ k) (M : Matrix m m R) : (M.reindex e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply, ← e.sum_comp,
    Equiv.symm_apply_apply]

private lemma trace_fromBlocks_eq' {m₁ m₂ R : Type*} [Fintype m₁] [Fintype m₂] [AddCommMonoid R]
    (A : Matrix m₁ m₁ R) (B : Matrix m₁ m₂ R) (C : Matrix m₂ m₁ R) (D : Matrix m₂ m₂ R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma posSemidef_fromBlocks_zero' {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    {P : Matrix m₁ m₁ ℝ} {Q : Matrix m₂ m₂ ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P 0 0 Q).PosSemidef := by
  cases nonempty_fintype m₁; cases nonempty_fintype m₂
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext (i | i) (j | j)
    · simpa using hP.isHermitian.apply i j
    · simp
    · simp
    · simpa using hQ.isHermitian.apply i j
  · rw [star_trivial, show Matrix.fromBlocks P 0 0 Q *ᵥ x =
        Sum.elim (P *ᵥ (x ∘ Sum.inl)) (Q *ᵥ (x ∘ Sum.inr)) by
      rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]; simp]
    nth_rw 1 [← Sum.elim_comp_inl_inr x]; rw [sumElim_dotProduct_sumElim']
    exact add_nonneg (by simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

end BlockHelpers

/-! ### 1. `cpsdRank` -/

section CpsdRank
variable {n : Type*}

/-- The *completely positive semidefinite rank* (`cpsd-rank`) of `A : Matrix n n ℝ`. -/
noncomputable def cpsdRank (A : Matrix n n ℝ) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace}

/-- Definitional equality for `cpsdRank`. -/
lemma cpsdRank_def (A : Matrix n n ℝ) :
    cpsdRank A = sInf {d : ℕ | 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace} := by rfl

/-- For every completely positive semidefinite matrix `A`, `1 ≤ cpsdRank A`. -/
theorem IsCompletelyPosSemidef.one_le_cpsdRank {A : Matrix n n ℝ}
    (hA : IsCompletelyPosSemidef A) : 1 ≤ cpsdRank A := by
  rw [cpsdRank_def]
  exact (Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace})
    (isCompletelyPosSemidef_iff.mp hA)).1

/-- Every completely positive semidefinite matrix `A` admits a positive semidefinite Gram
representation of size `cpsdRank A`. -/
theorem IsCompletelyPosSemidef.exists_cpsdRank_repr {A : Matrix n n ℝ}
    (hA : IsCompletelyPosSemidef A) :
    ∃ B : n → Matrix (Fin (cpsdRank A)) (Fin (cpsdRank A)) ℝ,
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace :=
  (Nat.sInf_mem (s := {d : ℕ | 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace})
    (isCompletelyPosSemidef_iff.mp hA)).2

/-- Any positive semidefinite Gram representation of `A` of size `d ≥ 1` gives `cpsdRank A ≤ d`. -/
theorem cpsdRank_le_of_repr {A : Matrix n n ℝ} {d : ℕ} (hd : 1 ≤ d)
    {B : n → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).PosSemidef)
    (hA : ∀ i j, A i j = (B i * B j).trace) : cpsdRank A ≤ d := by exact Nat.sInf_le ⟨hd, B, hB, hA⟩

/-- For `A ≠ 0`, `cpsdRank A` agrees with the unguarded infimum over all `d : ℕ`. -/
theorem cpsdRank_eq_sInf_of_ne_zero {A : Matrix n n ℝ} (hA0 : A ≠ 0) :
    cpsdRank A = sInf {d : ℕ | ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace} := by
  rw [cpsdRank_def]; congr 1; ext d
  refine ⟨fun h ↦ h.2, fun ⟨B, hB, hA⟩ ↦ ⟨?_, B, hB, hA⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (hA0 (Matrix.ext fun i j ↦ by simp [hA i j]))
  · exact hd

/-- The completely positive semidefinite rank of the zero matrix is `1`. -/
@[simp] theorem cpsdRank_zero : cpsdRank (0 : Matrix n n ℝ) = 1 :=
  le_antisymm (cpsdRank_le_of_repr le_rfl (B := 0) (fun _ ↦ PosSemidef.zero) fun _ _ ↦ by simp)
    IsCompletelyPosSemidef.zero.one_le_cpsdRank

/-- For every completely positive matrix `A`, `cpsdRank A ≤ completelyPosRank A`. -/
theorem IsCompletelyPos.cpsdRank_le_completelyPosRank {A : Matrix n n ℝ}
    (hA : IsCompletelyPos A) : cpsdRank A ≤ completelyPosRank A := by
  obtain ⟨v, hv, hAv⟩ := hA.exists_completelyPosRank_repr
  exact cpsdRank_le_of_repr hA.one_le_completelyPosRank (B := fun i ↦ Matrix.diagonal (v i))
    (fun i ↦ PosSemidef.diagonal (hv i)) fun i j ↦ by
      simp [hAv i j, diagonal_mul_diagonal, trace_diagonal]

end CpsdRank

/-! ### 2. Complex Hermitian realification -/

section ComplexHermitianRemark

/-- Normalized realification $\frac{1}{\sqrt{2}} \begin{pmatrix} \mathrm{Re}(M) & -\mathrm{Im}(M) \\
\mathrm{Im}(M) & \mathrm{Re}(M) \end{pmatrix}$ of `M : Matrix m m ℂ`. -/
noncomputable def hermRealify {m : Type*} (M : Matrix m m ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  (1 / √2 : ℝ) • Matrix.fromBlocks (M.map Complex.re) (-M.map Complex.im)
    (M.map Complex.im) (M.map Complex.re)

/-- Definitional formula for `hermRealify`. -/
lemma hermRealify_def {m : Type*} (M : Matrix m m ℂ) :
    hermRealify M = (1 / √2 : ℝ) • Matrix.fromBlocks (M.map Complex.re) (-M.map Complex.im)
      (M.map Complex.im) (M.map Complex.re) := by rfl

/-- If `M : Matrix m m ℂ` is Hermitian, its realification `hermRealify M` is symmetric. -/
theorem isSymm_hermRealify {m : Type*} {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    (hermRealify M).IsSymm := by
  have hre : (M.map Complex.re).IsSymm := by
    ext p q
    simpa [conjTranspose_apply] using (congrArg Complex.re (congrFun (congrFun hM q) p)).symm
  have him : (M.map Complex.im)ᵀ = -M.map Complex.im := by
    ext p q; have him_eq := congrArg Complex.im (congrFun (congrFun hM q) p)
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at him_eq
    simp only [transpose_apply, Matrix.neg_apply, map_apply]; linarith
  rw [hermRealify_def]; refine IsSymm.smul ?_ (1 / √2)
  rw [IsSymm, fromBlocks_transpose, hre.eq, transpose_neg, him, neg_neg]

/-- Trace isometry of `hermRealify`:
`(hermRealify M₁ * hermRealify M₂).trace = ((M₁ * M₂).trace).re`. -/
theorem trace_hermRealify_mul {m : Type*} [Fintype m] (M₁ M₂ : Matrix m m ℂ) :
    (hermRealify M₁ * hermRealify M₂).trace = ((M₁ * M₂).trace).re := by
  rw [hermRealify_def, hermRealify_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    fromBlocks_multiply, trace_smul, trace_fromBlocks_eq', smul_eq_mul]
  have hhalf : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [hhalf]; simp only [Matrix.neg_mul, Matrix.mul_neg, trace_add, trace_neg]
  have hsum : (M₁.map Complex.re * M₂.map Complex.re).trace +
      -(M₁.map Complex.im * M₂.map Complex.im).trace = ((M₁ * M₂).trace).re := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, map_apply, Complex.re_sum,
      Complex.mul_re, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  linarith

/-- For Hermitian `M : Matrix m m ℂ` on finite `m`, `(hermRealify M).PosSemidef ↔ M.PosSemidef`. -/
theorem posSemidef_hermRealify_iff {m : Type*} [Finite m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) : (hermRealify M).PosSemidef ↔ M.PosSemidef := by
  cases nonempty_fintype m
  have hquad : ∀ (u v : m → ℝ),
      let w : m ⊕ m → ℝ := Sum.elim u v
      let z : m → ℂ := fun p ↦ (u p : ℂ) + (v p : ℂ) * Complex.I
      w ⬝ᵥ (hermRealify M *ᵥ w) = (1 / √2 : ℝ) * (star z ⬝ᵥ (M *ᵥ z)).re := fun u v ↦ by
    intro w z; rw [hermRealify_def, smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    have hw : Matrix.fromBlocks (M.map Complex.re) (-M.map Complex.im)
        (M.map Complex.im) (M.map Complex.re) *ᵥ w =
      Sum.elim (M.map Complex.re *ᵥ u + (-M.map Complex.im) *ᵥ v)
        (M.map Complex.im *ᵥ u + M.map Complex.re *ᵥ v) := by simp [w, fromBlocks_mulVec]
    rw [hw, sumElim_dotProduct_sumElim']
    simp only [dotProduct, mulVec, Pi.add_apply, Matrix.neg_apply, map_apply, z, Pi.star_apply,
      Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]; ring
  have hc_pos : (0 : ℝ) < 1 / √2 := by positivity
  refine ⟨fun hreal ↦ ?_, fun hpsd ↦ ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun z ↦ ?_
    have him0 : (star z ⬝ᵥ (M *ᵥ z)).im = 0 := by
      have hconj : star (star z ⬝ᵥ (M *ᵥ z)) = star z ⬝ᵥ (M *ᵥ z) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have hpq : star (M q p) = M p q := hM.apply p q
        simp only [Complex.star_def] at hpq; rw [hpq]; ring
      exact Complex.conj_eq_iff_im.mp hconj
    rw [Complex.nonneg_iff]; refine ⟨?_, him0.symm⟩
    have hz_eq : z = fun p ↦ (((z p).re : ℝ) : ℂ) + (((z p).im : ℝ) : ℂ) * Complex.I :=
      funext fun p ↦ (Complex.re_add_im (z p)).symm
    have hnn := hreal.dotProduct_mulVec_nonneg (Sum.elim (fun p ↦ (z p).re) (fun p ↦ (z p).im))
    rw [star_trivial, hquad, ← hz_eq] at hnn; exact nonneg_of_mul_nonneg_right hnn hc_pos
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_hermRealify hM)) fun w ↦ ?_
    rw [star_trivial, ← Sum.elim_comp_inl_inr w, hquad]
    exact mul_nonneg hc_pos.le (hpsd.re_dotProduct_nonneg _)

/-- Any complex Hermitian positive semidefinite Gram representation of `A` of size `d ≥ 1` yields
`IsCompletelyPosSemidef A` and `cpsdRank A ≤ 2 * d`. -/
theorem cpsdRank_le_two_mul_of_complex_repr {n : Type*} {A : Matrix n n ℝ} {d : ℕ} (hd : 1 ≤ d)
    {H : n → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ i, (H i).PosSemidef)
    (hA : ∀ i j, (A i j : ℂ) = (H i * H j).trace) :
    IsCompletelyPosSemidef A ∧ cpsdRank A ≤ 2 * d := by
  let e : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (two_mul d).symm)
  let B : n → Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ := fun i ↦ (hermRealify (H i)).reindex e e
  have h2d : 1 ≤ 2 * d := by omega
  have hB : ∀ i, (B i).PosSemidef := fun i ↦
    ((posSemidef_hermRealify_iff (hH i).isHermitian).mpr (hH i)).submatrix e.symm
  have htr : ∀ i j, A i j = (B i * B j).trace := fun i j ↦ by
    dsimp only [B]; rw [reindex_mul_self', trace_reindex', trace_hermRealify_mul, ← hA i j,
      Complex.ofReal_re]
  exact ⟨isCompletelyPosSemidef_iff.mpr ⟨2 * d, h2d, B, hB, htr⟩,
    cpsdRank_le_of_repr h2d hB htr⟩

/-- Complex Hermitian positive semidefinite Gram characterization of `IsCompletelyPosSemidef`. -/
theorem isCompletelyPosSemidef_iff_exists_complex {n : Type*} {A : Matrix n n ℝ} :
    IsCompletelyPosSemidef A ↔ ∃ d : ℕ, 1 ≤ d ∧ ∃ H : n → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, (H i).PosSemidef) ∧ ∀ i j, (A i j : ℂ) = (H i * H j).trace := by
  refine ⟨fun hA ↦ ?_, fun ⟨_, hd, _, hH, hA⟩ ↦ (cpsdRank_le_two_mul_of_complex_repr hd hH hA).1⟩
  obtain ⟨d, hd, B, hB, hAB⟩ := isCompletelyPosSemidef_iff.mp hA
  refine ⟨d, hd, fun i ↦ (B i).map Complex.ofReal, fun i ↦ ?_,
    fun i j ↦ by dsimp only; rw [hAB i j]; simp [Matrix.trace, Matrix.mul_apply]⟩
  dsimp only; obtain ⟨X, hX⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp (hB i)
  have hmap : (B i).map Complex.ofReal = (X.map Complex.ofReal)ᴴ * X.map Complex.ofReal := by
    rw [hX]; ext p q; simp [Matrix.mul_apply]
  rw [hmap]; exact posSemidef_conjTranspose_mul_self _

end ComplexHermitianRemark

/-! ### 3. `gramCpsdRank` and rank comparison bounds (Lemma `\label{lmm:1}`) -/

section GramCpsdRank
variable {n : Type*}

/-- The *Gram-cpsd-rank* ($\mathrm{cpsd\text{-}rank}_{\mathfrak{G}}(A)$) of `A : Matrix n n ℝ`. -/
noncomputable def gramCpsdRank (A : Matrix n n ℝ) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ d : ℕ, 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
    (∀ i, (B i).PosSemidef) ∧ (∀ i, (B i).rank ≤ r) ∧ ∀ i j, A i j = (B i * B j).trace}

/-- Definitional equality for `gramCpsdRank`. -/
lemma gramCpsdRank_def (A : Matrix n n ℝ) :
    gramCpsdRank A = sInf {r : ℕ | 1 ≤ r ∧ ∃ d : ℕ, 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (B i).PosSemidef) ∧ (∀ i, (B i).rank ≤ r) ∧ ∀ i j, A i j = (B i * B j).trace} := by rfl

private lemma nonempty_gramCpsdRank_set {A : Matrix n n ℝ} (hA : IsCompletelyPosSemidef A) :
    {r : ℕ | 1 ≤ r ∧ ∃ d : ℕ, 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (B i).PosSemidef) ∧ (∀ i, (B i).rank ≤ r) ∧
        ∀ i j, A i j = (B i * B j).trace}.Nonempty := by
  obtain ⟨d, hd, B, hB, htr⟩ := isCompletelyPosSemidef_iff.mp hA
  exact ⟨d, hd, d, hd, B, hB, fun i ↦ (B i).rank_le_card_height.trans_eq (Fintype.card_fin d), htr⟩

/-- For every completely positive semidefinite matrix `A`, `1 ≤ gramCpsdRank A`. -/
theorem IsCompletelyPosSemidef.one_le_gramCpsdRank {A : Matrix n n ℝ}
    (hA : IsCompletelyPosSemidef A) : 1 ≤ gramCpsdRank A :=
  (Nat.sInf_mem (nonempty_gramCpsdRank_set hA)).1

/-- Every completely positive semidefinite matrix `A` admits a positive semidefinite Gram
representation whose factors all have rank at most `gramCpsdRank A`. -/
theorem IsCompletelyPosSemidef.exists_gramCpsdRank_repr {A : Matrix n n ℝ}
    (hA : IsCompletelyPosSemidef A) : ∃ d : ℕ, 1 ≤ d ∧ ∃ B : n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (B i).PosSemidef) ∧ (∀ i, (B i).rank ≤ gramCpsdRank A) ∧
        ∀ i j, A i j = (B i * B j).trace :=
  (Nat.sInf_mem (nonempty_gramCpsdRank_set hA)).2

/-- Any positive semidefinite Gram representation of `A` of size `d ≥ 1` with factor ranks at most
`r ≥ 1` gives `gramCpsdRank A ≤ r`. -/
theorem gramCpsdRank_le_of_repr {A : Matrix n n ℝ} {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    {B : n → Matrix (Fin d) (Fin d) ℝ} (hB : ∀ i, (B i).PosSemidef)
    (hrank : ∀ i, (B i).rank ≤ r) (hA : ∀ i j, A i j = (B i * B j).trace) :
    gramCpsdRank A ≤ r := Nat.sInf_le ⟨hr, d, hd, B, hB, hrank, hA⟩

/-- The Gram-cpsd-rank of the zero matrix is `1`. -/
@[simp] theorem gramCpsdRank_zero : gramCpsdRank (0 : Matrix n n ℝ) = 1 :=
  le_antisymm (gramCpsdRank_le_of_repr le_rfl le_rfl (B := 0) (fun _ ↦ PosSemidef.zero)
      (fun _ ↦ by simp) fun _ _ ↦ by simp) IsCompletelyPosSemidef.zero.one_le_gramCpsdRank

/-- For every completely positive semidefinite matrix `A`, `gramCpsdRank A ≤ cpsdRank A`. -/
theorem IsCompletelyPosSemidef.gramCpsdRank_le_cpsdRank {A : Matrix n n ℝ}
    (hA : IsCompletelyPosSemidef A) : gramCpsdRank A ≤ cpsdRank A := by
  obtain ⟨B, hB, htr⟩ := hA.exists_cpsdRank_repr
  exact gramCpsdRank_le_of_repr hA.one_le_cpsdRank hA.one_le_cpsdRank hB
    (fun i ↦ (B i).rank_le_card_height.trans_eq (Fintype.card_fin (cpsdRank A))) htr

end GramCpsdRank

section LemmaOne

/-- Compression of a bounded-rank positive semidefinite Gram representation to ambient dimension at
most `Fintype.card n * r`. -/
theorem cpsdRank_le_card_mul_of_forall_rank_le {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} {r d : ℕ} (hr : 1 ≤ r) {B : n → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i, (B i).PosSemidef) (hrank : ∀ i, (B i).rank ≤ r)
    (hA : ∀ i j, A i j = (B i * B j).trace) : cpsdRank A ≤ Fintype.card n * r := by
  classical
  choose X hX using fun i : n ↦
    (hB i).exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin r) (by simpa using hrank i)
  let v : n × Fin r → EuclideanSpace ℝ (Fin d) := fun p ↦ WithLp.toLp 2 (fun q ↦ X p.1 p.2 q)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range v)
  let k : ℕ := Module.finrank ℝ W
  have hk_le : k ≤ Fintype.card n * r :=
    (finrank_span_le_card (Set.range v)).trans <| by
      rw [show (Set.range v).toFinset = Finset.univ.image v by ext; simp]
      exact Finset.card_image_le.trans_eq (by simp [Fintype.card_prod])
  let u : OrthonormalBasis (Fin k) ℝ W := stdOrthonormalBasis ℝ W
  let w : n × Fin r → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ u.repr ⟨v p, Submodule.subset_span ⟨p, rfl⟩⟩
  have hinner : ∀ p p' : n × Fin r, inner ℝ (w p) (w p') = inner ℝ (v p) (v p') := fun p p' ↦
    u.repr.inner_map_map ⟨v p, Submodule.subset_span ⟨p, rfl⟩⟩
      ⟨v p', Submodule.subset_span ⟨p', rfl⟩⟩
  let Y : n → Matrix (Fin r) (Fin k) ℝ := fun i ↦ Matrix.of fun s q ↦ (w (i, s)).ofLp q
  let C : n → Matrix (Fin k) (Fin k) ℝ := fun i ↦ (Y i)ᴴ * Y i
  have hXY : ∀ i j : n, X i * (X j)ᴴ = Y i * (Y j)ᴴ := fun i j ↦ by
    ext s t; have hst := hinner (i, s) (j, t)
    have hv_ip : inner ℝ (v (i, s)) (v (j, t)) = (X i * (X j)ᴴ) s t := by
      rw [PiLp.inner_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [v, RCLike.inner_apply, conj_trivial, conjTranspose_apply, star_trivial]
      exact mul_comm _ _
    have hw_ip : inner ℝ (w (i, s)) (w (j, t)) = (Y i * (Y j)ᴴ) s t := by
      rw [PiLp.inner_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Y, of_apply, RCLike.inner_apply, conj_trivial, conjTranspose_apply, star_trivial]
      exact mul_comm _ _
    exact hv_ip.symm.trans (hst.symm.trans hw_ip)
  have htrC : ∀ i j : n, A i j = (C i * C j).trace := fun i j ↦ by
    rw [hA i j, hX i, hX j]
    calc ((X i)ᴴ * X i * ((X j)ᴴ * X j)).trace
      _ = (X i * ((X j)ᴴ * X j) * (X i)ᴴ).trace := by
          rw [Matrix.mul_assoc ((X i)ᴴ) (X i), trace_mul_comm ((X i)ᴴ)]
      _ = ((X i * (X j)ᴴ) * (X j * (X i)ᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Y i * (Y j)ᴴ) * (Y j * (Y i)ᴴ)).trace := by rw [hXY i j, hXY j i]
      _ = ((Y i)ᴴ * Y i * ((Y j)ᴴ * Y j)).trace := by
          rw [Matrix.mul_assoc ((Y i)ᴴ) (Y i), trace_mul_comm ((Y i)ᴴ),
            ← Matrix.mul_assoc (Y i), ← Matrix.mul_assoc]
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hA0 : A = 0 := Matrix.ext fun i j ↦ by rw [htrC i j]; simp [C, hk0]
    simpa [hA0] using Nat.mul_le_mul Fintype.card_pos hr
  · exact (cpsdRank_le_of_repr hk_pos (fun i ↦ posSemidef_conjTranspose_mul_self (Y i)) htrC).trans
      hk_le

/-- For every completely positive semidefinite matrix `A` on a finite nonempty index type `n`,
`cpsdRank A ≤ Fintype.card n * gramCpsdRank A`. -/
theorem IsCompletelyPosSemidef.cpsdRank_le_card_mul_gramCpsdRank
    {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ} (hA : IsCompletelyPosSemidef A) :
    cpsdRank A ≤ Fintype.card n * gramCpsdRank A := by
  obtain ⟨_, _, B, hB, hrank, htr⟩ := hA.exists_gramCpsdRank_repr
  exact cpsdRank_le_card_mul_of_forall_rank_le hA.one_le_gramCpsdRank hB hrank htr

/-- Combined comparison between `gramCpsdRank` and `cpsdRank` on any finite nonempty index type
`n`. -/
theorem IsCompletelyPosSemidef.gramCpsdRank_le_cpsdRank_and_le_card_mul
    {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ} (hA : IsCompletelyPosSemidef A) :
    gramCpsdRank A ≤ cpsdRank A ∧ cpsdRank A ≤ Fintype.card n * gramCpsdRank A :=
  ⟨hA.gramCpsdRank_le_cpsdRank, hA.cpsdRank_le_card_mul_gramCpsdRank⟩

/-- Two-sided comparison between `gramCpsdRank` and `cpsdRank` on `Matrix (Fin n) (Fin n) ℝ`
(`1 ≤ n`). -/
theorem gramCpsdRank_le_cpsdRank_and_cpsdRank_le_mul {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsCompletelyPosSemidef A) :
    gramCpsdRank A ≤ cpsdRank A ∧ cpsdRank A ≤ n * gramCpsdRank A := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin] using hA.gramCpsdRank_le_cpsdRank_and_le_card_mul

end LemmaOne

/-! ### 4. Bounded-size cpsd filtration and identity-matrix rank sharpness -/

section Filtration
variable {n : Type*}

/-- The bounded-size completely positive semidefinite subset $\mathcal{CPSD}^n_{\leqslant r}$ of
matrices `A : Matrix n n ℝ` admitting an `r × r` real positive semidefinite Gram representation. -/
def cpsdLeSet (n : Type*) (r : ℕ) : Set (Matrix n n ℝ) :=
  {A | ∃ B : n → Matrix (Fin r) (Fin r) ℝ,
    (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace}

/-- Definitional equality for `cpsdLeSet`. -/
lemma cpsdLeSet_def (n : Type*) (r : ℕ) :
    cpsdLeSet n r = {A | ∃ B : n → Matrix (Fin r) (Fin r) ℝ,
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace} := by rfl

@[simp, grind =] lemma mem_cpsdLeSet_iff {r : ℕ} {A : Matrix n n ℝ} :
    A ∈ cpsdLeSet n r ↔ ∃ B : n → Matrix (Fin r) (Fin r) ℝ,
      (∀ i, (B i).PosSemidef) ∧ ∀ i j, A i j = (B i * B j).trace := .rfl

/-- At `r = 0`, `cpsdLeSet n 0` consists solely of the zero matrix. -/
theorem mem_cpsdLeSet_zero_iff {A : Matrix n n ℝ} : A ∈ cpsdLeSet n 0 ↔ A = 0 :=
  ⟨fun ⟨_, _, hA⟩ ↦ Matrix.ext fun i j ↦ by simp [hA i j],
    fun h ↦ h ▸ ⟨0, fun _ ↦ PosSemidef.zero, fun _ _ ↦ by simp⟩⟩

/-- Every matrix in `cpsdLeSet n r` is symmetric. -/
theorem isSymm_of_mem_cpsdLeSet {r : ℕ} {A : Matrix n n ℝ} (hA : A ∈ cpsdLeSet n r) : A.IsSymm := by
  obtain ⟨B, _, htr⟩ := hA; ext i j; rw [transpose_apply, htr j i, htr i j, trace_mul_comm]

/-- Monotonicity of `cpsdLeSet n r` in `r`. -/
theorem cpsdLeSet_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : cpsdLeSet n r₁ ⊆ cpsdLeSet n r₂ := by
  rintro A ⟨B, hB, htr⟩
  let e : Fin r₁ ⊕ Fin (r₂ - r₁) ≃ Fin r₂ := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  refine ⟨fun i ↦ (Matrix.fromBlocks (B i) 0 0 0).reindex e e,
    fun i ↦ (posSemidef_fromBlocks_zero' (hB i) PosSemidef.zero).submatrix e.symm, fun i j ↦ ?_⟩
  dsimp only
  rw [htr i j, reindex_mul_self', trace_reindex', fromBlocks_multiply, trace_fromBlocks_eq']; simp

/-- Step inclusion $\mathcal{CPSD}^n_{\leqslant r} \subseteq \mathcal{CPSD}^n_{\leqslant r + 1}$. -/
theorem cpsdLeSet_subset_succ (n : Type*) (r : ℕ) : cpsdLeSet n r ⊆ cpsdLeSet n (r + 1) :=
  cpsdLeSet_mono (Nat.le_succ r)

/-- For `1 ≤ r`, `A ∈ cpsdLeSet n r` iff `IsCompletelyPosSemidef A` and `cpsdRank A ≤ r`. -/
theorem mem_cpsdLeSet_iff_cpsdRank_le {r : ℕ} (hr : 1 ≤ r) {A : Matrix n n ℝ} :
    A ∈ cpsdLeSet n r ↔ IsCompletelyPosSemidef A ∧ cpsdRank A ≤ r :=
  ⟨fun ⟨B, hB, htr⟩ ↦ ⟨isCompletelyPosSemidef_iff.mpr ⟨r, hr, B, hB, htr⟩,
      cpsdRank_le_of_repr hr hB htr⟩,
    fun ⟨hA, hle⟩ ↦ cpsdLeSet_mono hle hA.exists_cpsdRank_repr⟩

/-- Exhaustion $\bigcup_{r \ge 1} \mathcal{CPSD}^n_{\leqslant r} = \mathcal{CPSD}^n$ on
`Matrix n n ℝ`. -/
theorem biUnion_one_le_cpsdLeSet (n : Type*) :
    (⋃ r ≥ 1, cpsdLeSet n r) = {A : Matrix n n ℝ | IsCompletelyPosSemidef A} := by
  ext A; simp [isCompletelyPosSemidef_iff]

/-- Exhaustion $\bigcup_{r \in \mathbb{N}} \mathcal{CPSD}^n_{\leqslant r} = \mathcal{CPSD}^n$ on
`Matrix n n ℝ`. -/
theorem iUnion_cpsdLeSet (n : Type*) :
    (⋃ r : ℕ, cpsdLeSet n r) = {A : Matrix n n ℝ | IsCompletelyPosSemidef A} := by
  ext A; simp only [Set.mem_iUnion, mem_cpsdLeSet_iff, Set.mem_ofPred_eq,
    isCompletelyPosSemidef_iff_exists_nat]

/-- The bounded-size completely positive semidefinite subset $\mathcal{CPSD}^n_{\leqslant r}$ in
`Matrix.SymmFrobenius n`. -/
def symmFrobeniusCpsdLeSet (n : Type*) (r : ℕ) : Set (Matrix.SymmFrobenius n) :=
  Matrix.SymmFrobenius.toMatrix ⁻¹' cpsdLeSet n r

/-- Definitional equality for `symmFrobeniusCpsdLeSet`. -/
lemma symmFrobeniusCpsdLeSet_def (n : Type*) (r : ℕ) :
    symmFrobeniusCpsdLeSet n r = Matrix.SymmFrobenius.toMatrix ⁻¹' cpsdLeSet n r := by rfl

@[simp, grind =] lemma mem_symmFrobeniusCpsdLeSet_iff {r : ℕ} {X : Matrix.SymmFrobenius n} :
    X ∈ symmFrobeniusCpsdLeSet n r ↔ X.toMatrix ∈ cpsdLeSet n r := .rfl

/-- Hilbert-space Gram characterization of `symmFrobeniusCpsdLeSet n r` via tuples in
`ProperCone.psdCone (Fin r)`. -/
theorem mem_symmFrobeniusCpsdLeSet_iff_exists {r : ℕ} {X : Matrix.SymmFrobenius n} :
    X ∈ symmFrobeniusCpsdLeSet n r ↔ ∃ B : n → Matrix.SymmFrobenius (Fin r),
      (∀ i, B i ∈ ProperCone.psdCone (Fin r)) ∧ ∀ i j, X.toMatrix i j = inner ℝ (B i) (B j) := by
  rw [mem_symmFrobeniusCpsdLeSet_iff, mem_cpsdLeSet_iff]
  refine ⟨fun ⟨B, hB, htr⟩ ↦ ?_, fun ⟨B, hB, htr⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ Matrix.SymmFrobenius.ofIsSymm (B i)
        (Matrix.isHermitian_iff_isSymm.mp (hB i).isHermitian),
      fun i ↦ by simpa using hB i, fun i j ↦ ?_⟩
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, htr i j]
  · refine ⟨fun i ↦ (B i).toMatrix, fun i ↦ ProperCone.mem_psdCone_iff.mp (hB i), fun i j ↦ ?_⟩
    rw [htr i j, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- Mapping `symmFrobeniusCpsdLeSet n r` via `toMatrix` recovers `cpsdLeSet n r`. -/
theorem image_toMatrix_symmFrobeniusCpsdLeSet (n : Type*) (r : ℕ) :
    Matrix.SymmFrobenius.toMatrix '' symmFrobeniusCpsdLeSet n r = cpsdLeSet n r :=
  Set.Subset.antisymm (Set.image_preimage_subset _ _) fun A hA ↦
    ⟨Matrix.SymmFrobenius.ofIsSymm A (isSymm_of_mem_cpsdLeSet hA), hA, rfl⟩

/-- Monotonicity of `symmFrobeniusCpsdLeSet n r` in `r`. -/
theorem symmFrobeniusCpsdLeSet_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    symmFrobeniusCpsdLeSet n r₁ ⊆ symmFrobeniusCpsdLeSet n r₂ :=
  Set.preimage_mono (cpsdLeSet_mono h)

/-- Step inclusion `symmFrobeniusCpsdLeSet n r ⊆ symmFrobeniusCpsdLeSet n (r + 1)`. -/
theorem symmFrobeniusCpsdLeSet_subset_succ (n : Type*) (r : ℕ) :
    symmFrobeniusCpsdLeSet n r ⊆ symmFrobeniusCpsdLeSet n (r + 1) :=
  symmFrobeniusCpsdLeSet_mono (Nat.le_succ r)

/-- Exhaustion $\bigcup_{r \ge 1} \mathcal{CPSD}^n_{\leqslant r} = \mathcal{CPSD}^n$ in
`Matrix.SymmFrobenius n`. -/
theorem biUnion_one_le_symmFrobeniusCpsdLeSet (n : Type*) :
    (⋃ r ≥ 1, symmFrobeniusCpsdLeSet n r) = (cpsdCone n : Set (Matrix.SymmFrobenius n)) := by
  ext X; simp [isCompletelyPosSemidef_iff]

/-- Exhaustion $\bigcup_{r \in \mathbb{N}} \mathcal{CPSD}^n_{\leqslant r} = \mathcal{CPSD}^n$ in
`Matrix.SymmFrobenius n`. -/
theorem iUnion_symmFrobeniusCpsdLeSet (n : Type*) :
    (⋃ r : ℕ, symmFrobeniusCpsdLeSet n r) = (cpsdCone n : Set (Matrix.SymmFrobenius n)) := by
  ext X; simp only [Set.mem_iUnion, mem_symmFrobeniusCpsdLeSet_iff, SetLike.mem_coe,
    mem_cpsdCone_iff, mem_cpsdLeSet_iff, isCompletelyPosSemidef_iff_exists_nat]

end Filtration

section IdentitySharpness

private lemma one_apply_eq_sum_indicator {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ Fin (Fintype.card n)) (i j : n) :
    (1 : Matrix n n ℝ) i j = ∑ k : Fin (Fintype.card n),
      (if e i = k then (1 : ℝ) else 0) * (if e j = k then 1 else 0) := by
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single (e i)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · simp only [hij, ↓reduceIte]; refine eq_comm.mp (Finset.sum_eq_zero fun k _ ↦ ?_)
    by_cases hik : e i = k
    · subst hik; simp [show e j ≠ e i from fun h ↦ hij (e.injective h.symm)]
    · simp [hik]

/-- The `n × n` identity matrix `1` is completely positive for any finite index type `n`. -/
theorem isCompletelyPos_one {n : Type*} [Finite n] [DecidableEq n] :
    IsCompletelyPos (1 : Matrix n n ℝ) := by
  cases nonempty_fintype n; rw [isCompletelyPos_iff_exists_nat]
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  exact ⟨Fintype.card n, fun i k ↦ if e i = k then 1 else 0,
    fun i k ↦ by dsimp only; split_ifs <;> norm_num, one_apply_eq_sum_indicator e⟩

/-- For any finite nonempty index type `n`, `cpsdRank (1 : Matrix n n ℝ) = Fintype.card n`. -/
theorem cpsdRank_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    cpsdRank (1 : Matrix n n ℝ) = Fintype.card n := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine le_antisymm ?_ ?_
  · refine cpsdRank_le_of_repr Fintype.card_pos (B := fun i ↦ Matrix.single (e i) (e i) 1)
      (fun i ↦ ?_) fun i j ↦ ?_
    · have hdiag : Matrix.single (e i) (e i) (1 : ℝ) =
          Matrix.diagonal (Pi.single (e i) (1 : ℝ)) := by
        ext p q; rw [single_apply, diagonal_apply]
        by_cases hp : p = e i <;> by_cases hq : q = e i <;> simp [hp, hq, eq_comm]
      rw [hdiag]
      exact PosSemidef.diagonal fun k ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num
    · rw [Matrix.one_apply, trace_single_mul, one_smul, single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h), eq_comm]
  · obtain ⟨B, hB, htr⟩ :=
      (isCompletelyPos_one (n := n)).isCompletelyPosSemidef.exists_cpsdRank_repr
    let d : ℕ := cpsdRank (1 : Matrix n n ℝ)
    have hB_ne : ∀ i : n, B i ≠ 0 := fun i h0 ↦ by
      have h1 := htr i i; rw [Matrix.one_apply_eq] at h1; simp [h0] at h1
    have hcol : ∀ i : n, ∃ c : Fin d, (fun r ↦ B i r c) ≠ 0 := fun i ↦ by
      by_contra! hall; exact hB_ne i (Matrix.ext fun r c ↦ congrFun (hall c) r)
    choose c hc using hcol
    let w : n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun r ↦ B i r (c i))
    have hw_ne : ∀ i : n, w i ≠ 0 := fun i h0 ↦ hc i (congrArg WithLp.ofLp h0)
    have hw_orth : Pairwise fun i j ↦ inner ℝ (w i) (w j) = 0 := fun i j hij ↦ by
      change inner ℝ (w i) (w j) = 0
      have htr0 : (B i * B j).trace = 0 := by
        have h0 := htr i j; rwa [Matrix.one_apply_ne hij, eq_comm] at h0
      have hmul0 : B i * B j = 0 := ((hB i).trace_mul_eq_zero_iff (hB j)).mp htr0
      have hsymm : (B i)ᵀ = B i := isHermitian_iff_isSymm.mp (hB i).isHermitian
      have hentry : ((B i)ᵀ * B j) (c i) (c j) = 0 := by rw [hsymm, hmul0]; rfl
      rw [Matrix.mul_apply] at hentry; rw [PiLp.inner_apply]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hentry
      simp only [w, RCLike.inner_apply, conj_trivial, transpose_apply]; exact mul_comm _ _
    have hli : LinearIndependent ℝ w := linearIndependent_of_ne_zero_of_inner_eq_zero hw_ne hw_orth
    simpa [d] using hli.fintype_card_le_finrank

/-- For finite nonempty `n`, `completelyPosRank (1 : Matrix n n ℝ) = Fintype.card n`. -/
theorem completelyPosRank_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    completelyPosRank (1 : Matrix n n ℝ) = Fintype.card n := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine le_antisymm ?_
    (cpsdRank_one.symm.trans_le (isCompletelyPos_one (n := n)).cpsdRank_le_completelyPosRank)
  exact completelyPosRank_le_of_repr Fintype.card_pos (v := fun i k ↦ if e i = k then 1 else 0)
    (fun i k ↦ by split_ifs <;> norm_num) (one_apply_eq_sum_indicator e)

/-- For finite nonempty `n`, `gramCpsdRank (1 : Matrix n n ℝ) = 1`, witnessing tightness of
`cpsdRank ≤ Fintype.card n * gramCpsdRank` (`gramCpsdRank < cpsdRank` when `2 ≤ Fintype.card n`). -/
theorem gramCpsdRank_one {n : Type*} [Finite n] [DecidableEq n] [Nonempty n] :
    gramCpsdRank (1 : Matrix n n ℝ) = 1 := by
  cases nonempty_fintype n
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  refine le_antisymm ?_ (isCompletelyPos_one (n := n)).isCompletelyPosSemidef.one_le_gramCpsdRank
  refine gramCpsdRank_le_of_repr le_rfl Fintype.card_pos
    (B := fun i ↦ Matrix.vecMulVec (Pi.single (e i) (1 : ℝ)) (Pi.single (e i) (1 : ℝ)))
    (fun i ↦ ?_) (fun i ↦ rank_vecMulVec_le _ _) fun i j ↦ ?_
  · have hpsd := posSemidef_vecMulVec_self_star (Pi.single (e i) (1 : ℝ))
    rwa [star_trivial] at hpsd
  · have hsingle : ∀ k : n, Matrix.vecMulVec (Pi.single (e k) (1 : ℝ)) (Pi.single (e k) (1 : ℝ)) =
        Matrix.single (e k) (e k) (1 : ℝ) := fun k ↦ by
      ext p q; rw [vecMulVec_apply, single_apply]
      by_cases hp : p = e k <;> by_cases hq : q = e k <;> simp [hp, hq, eq_comm]
    rw [Matrix.one_apply, hsingle i, hsingle j, trace_single_mul, one_smul, single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show e i ≠ e j from fun h ↦ hij (e.injective h), eq_comm]

end IdentitySharpness

end Papers.arxiv_2012_06471
