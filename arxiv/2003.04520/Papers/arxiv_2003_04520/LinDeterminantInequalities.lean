module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04520.PartialTransposeMaps

import PaperLib.Analysis.Matrix.Fischer
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Adjugate Monotonicity, Lin's Four-Matrix Determinant Lemma, and Partial-Trace Determinant Bounds

Formalization of the determinant inequalities in the first half of Section 4 of Yongtao Li,
*Extensions of some matrix inequalities related to trace and partial traces* (`arXiv:2003.04520v2`,
`main.tex`, lines 920–993), covering rank-one determinant updates,
Loewner monotonicity of the adjugate on the positive semidefinite cone, supermodularity of the
determinant, Lin's four-matrix determinant inequality, Lin's partial-trace determinant inequality,
and the two companion partial-trace determinant inequalities, together with concrete non-diagonal
complex positive-definite witnesses.

## Main declarations

* `Papers.arxiv_2003_04520.det_add_vecMulVec`,
  `Papers.arxiv_2003_04520.det_add_vecMulVec_self_star`,
  `Papers.arxiv_2003_04520.adjugate_le_adjugate_add`,
  `Papers.arxiv_2003_04520.det_add_add_le_det_add_add_add`,
  `Papers.arxiv_2003_04520.re_det_add_le_re_det_add_of_le`,
  `Papers.arxiv_2003_04520.det_add_le_det_add_of_le`.
* `Papers.arxiv_2003_04520.le_trace_smul_one`,
  `Papers.arxiv_2003_04520.det_partialTrace_pow_add_le_trace_pow_add_det`,
  `Papers.arxiv_2003_04520.det_add_partialTraceRight_pow_le`,
  `Papers.arxiv_2003_04520.det_add_partialTraceLeft_pow_le`.
* `Papers.arxiv_2003_04520.section4Witness`,
  `Papers.arxiv_2003_04520.posDef_section4Witness`,
  `Papers.arxiv_2003_04520.section4Witness_nonDiag`,
  `Papers.arxiv_2003_04520.section4Witness_strict_bounds`,
  `Papers.arxiv_2003_04520.exists_lemma31_witness_fin_two`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (,
lines 920–993):
*  (lines 924–929): `det_partialTrace_pow_add_le_trace_pow_add_det`.
*  and supermodularity remark (lines 943–955): `det_add_vecMulVec`,
  `det_add_vecMulVec_self_star`, `adjugate_le_adjugate_add`, `det_add_add_le_det_add_add_add`,
  `re_det_add_le_re_det_add_of_le`, `det_add_le_det_add_of_le`, `exists_lemma31_witness_fin_two`.
* , ,  (lines 961–992): `le_trace_smul_one`,
  `det_add_partialTraceRight_pow_le`, `det_add_partialTraceLeft_pow_le`, `section4Witness`,
  `posDef_section4Witness`, `section4Witness_nonDiag`, `section4Witness_strict_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2003_04520

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

section Helpers

private lemma complex_le_of_re_im {x y : ℂ} (hre : x.re ≤ y.re) (him : x.im = y.im) : x ≤ y :=
  RCLike.le_iff_re_im.mpr ⟨hre, him⟩

private lemma complex_mul_le_mul_of_nonneg_left {a b c : ℂ} (hbc : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c := by
  rw [RCLike.le_iff_re_im] at hbc ha
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.zero_im] at hbc ha
  rw [RCLike.le_iff_re_im]
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.mul_re, Complex.mul_im,
    ← ha.2, zero_mul, sub_zero, add_zero, hbc.2]
  exact ⟨mul_le_mul_of_nonneg_left hbc.1 ha.1, trivial⟩

private lemma conjugate_le_conjugate {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (C : Matrix n n ℂ) (hab : A ≤ B) : C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  exact (by rw [Matrix.mul_sub, Matrix.sub_mul] : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ) ▸
    hab.mul_mul_conjTranspose_same C

private lemma posSemidef_kronecker_mono {m n : Type*} [Finite m] [Finite n]
    {A B : Matrix m m ℂ} {C : Matrix n n ℂ} (hAB : A ≤ B) (hC : C.PosSemidef) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  rw [Matrix.le_iff] at hAB ⊢
  exact (by ext ⟨_, _⟩ ⟨_, _⟩; simp [sub_mul] : B ⊗ₖ C - A ⊗ₖ C = (B - A) ⊗ₖ C) ▸
    hAB.kronecker hC

private lemma posSemidef_kronecker_mono_right {m n : Type*} [Finite m] [Finite n] [DecidableEq m]
    {A B : Matrix n n ℂ} (hAB : A ≤ B) : (1 : Matrix m m ℂ) ⊗ₖ A ≤ (1 : Matrix m m ℂ) ⊗ₖ B := by
  rw [Matrix.le_iff] at hAB ⊢
  exact (by ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_sub] :
    (1 : Matrix m m ℂ) ⊗ₖ B - (1 : Matrix m m ℂ) ⊗ₖ A = (1 : Matrix m m ℂ) ⊗ₖ (B - A)) ▸
    PosSemidef.one.kronecker hAB

end Helpers

/-! ### 1. Rank-one determinant update, adjugate monotonicity, and Lin's four-matrix lemma -/

section DetLemmas

private lemma det_add_vecMulVec_aux {R k : Type*} [CommRing R] [Fintype k] [DecidableEq k]
    (A : Matrix k k R) (u v : k → R) :
    (A + vecMulVec u v).det = A.det + ∑ i : k, u i * (A.updateRow i v).det := by
  let D : (k → R) [⋀^k]→ₗ[R] R := detRowAlternating
  let e : Finset k → R := fun s ↦ D (s.piecewise (fun _ ↦ v) (fun i ↦ A i))
  have hexp : (A + vecMulVec u v).det = ∑ s : Finset k, (∏ i ∈ s, u i) * e s := by
    have hm : (fun i ↦ (A + vecMulVec u v) i) = (fun i ↦ u i • v) + fun i ↦ A i := by
      ext i j; simp [vecMulVec_apply, add_comm]
    refine (congrArg D hm).trans <| (D.map_add_univ _ _).trans <| Finset.sum_congr rfl fun s _ ↦ ?_
    convert D.map_piecewise_smul u (s.piecewise (fun _ ↦ v) fun i ↦ A i) s using 2
    exact congrArg D <| s.piecewise_congr (fun i hi ↦ by simp [hi]) fun i hi ↦ by simp [hi]
  have hzero : ∀ s : Finset k, s ≠ ∅ → (∀ a : k, s ≠ {a}) → (∏ i ∈ s, u i) * e s = 0 := by
    intro s hs_ne hs_sing
    obtain ⟨i, hi, j, hj, hij⟩ :=
      (Finset.nonempty_iff_ne_empty.mpr hs_ne).exists_eq_singleton_or_nontrivial.resolve_left
        (by rintro ⟨a, ha⟩; exact hs_sing a ha)
    have hez : e s = 0 :=
      D.map_eq_zero_of_eq _ (by simp [Finset.mem_coe.mp hi, Finset.mem_coe.mp hj]) hij
    rw [hez, mul_zero]
  rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset k)),
    Finset.prod_empty, one_mul, show e ∅ = A.det from by simp only [e, Finset.piecewise_empty]; rfl]
  congr 1
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun i : k ↦ ({i} : Finset k)))
    (fun s hs ↦ by rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩; simp)
    (fun s hs hnot ↦ hzero s (Finset.mem_erase.mp hs).1 fun a ha ↦
      hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha.symm⟩)),
    Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_singleton]; congr 1; simp only [e, Finset.piecewise_singleton]; rfl

/-- Rank-one determinant update formula:
`(A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u)`. -/
theorem det_add_vecMulVec {R k : Type*} [CommRing R] [Fintype k] [DecidableEq k]
    (A : Matrix k k R) (u v : k → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  rw [det_add_vecMulVec_aux]; congr 1
  have hrow : ∀ i : k, (A.updateRow i v).det = ∑ j : k, v j * A.adjugate j i := fun i ↦ by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    simp only [mulVec, transpose_apply, dotProduct, mul_comm]
  simp_rw [hrow, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dotProduct, mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Hermitian rank-one determinant update formula:
`(A + vecMulVec v (star v)).det = A.det + star v ⬝ᵥ (A.adjugate *ᵥ v)`. -/
theorem det_add_vecMulVec_self_star {R k : Type*} [CommRing R] [StarRing R]
    [Fintype k] [DecidableEq k] (A : Matrix k k R) (v : k → R) :
    (A + vecMulVec v (star v)).det = A.det + star v ⬝ᵥ (A.adjugate *ᵥ v) :=
  det_add_vecMulVec A v (star v)

/-- Loewner monotonicity of the adjugate on the positive semidefinite cone:
for positive semidefinite `A, B : Matrix k k ℂ`, `A.adjugate ≤ (A + B).adjugate`. -/
theorem adjugate_le_adjugate_add {k : Type*} [Fintype k] [DecidableEq k]
    {A B : Matrix k k ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.adjugate ≤ (A + B).adjugate := by
  have h1 : (A + B).adjugate.IsHermitian := by
    rw [IsHermitian, adjugate_conjTranspose, (hA.add hB).isHermitian.eq]
  have h2 : A.adjugate.IsHermitian := by rw [IsHermitian, adjugate_conjTranspose, hA.isHermitian.eq]
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]; refine ⟨h1.sub h2, fun v ↦ ?_⟩
  rw [sub_mulVec, dotProduct_sub, sub_nonneg]
  by_cases hv : v = 0
  · subst hv; simp
  have hne : Nonempty k := not_isEmpty_iff.mp fun _ ↦ hv (Subsingleton.elim _ _)
  let d : ℕ := Fintype.card k - 1
  let e : Fin (d + 1) ≃ k :=
    (Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm).symm
  let u_raw : EuclideanSpace ℂ (Fin (d + 1)) := WithLp.toLp 2 (v ∘ e)
  have hc_pos : 0 < ‖u_raw‖ := norm_pos_iff.mpr fun h ↦
    hv (funext fun x ↦ by simpa [u_raw] using congrFun (congrArg WithLp.ofLp h) (e.symm x))
  let u : EuclideanSpace ℂ (Fin (d + 1)) := (‖u_raw‖⁻¹ : ℂ) • u_raw
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      inv_mul_cancel₀ hc_pos.ne']
  have hv'_eq : v ∘ e = (‖u_raw‖ : ℂ) • u.ofLp := (congrArg WithLp.ofLp (by
    change (‖u_raw‖ : ℂ) • ((‖u_raw‖⁻¹ : ℂ) • u_raw) = u_raw
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), one_smul])).symm
  have horth : Orthonormal ℂ (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩; subst hi hj
    simp [inner_self_eq_norm_sq_to_K, hu_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis.toMatrix b.toBasis
  have hQ : Q ∈ unitaryGroup (Fin (d + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hQ_col0 : ∀ j, Q j 0 = u.ofLp j := fun j ↦ by
    simp [Q, Module.Basis.toMatrix_apply, hb 0 (Set.mem_singleton 0)]
  have hadj_Q : ∀ N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      (Qᴴ * N * Q).adjugate = Qᴴ * N.adjugate * Q := fun N ↦ by
    have hQQ : Q * Qᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
    have hQQ' : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
    have hdet : Q.det * (Qᴴ).det = 1 := by rw [← det_mul, hQQ, det_one]
    rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_eq_det_smul_of_mul_eq_one hQQ,
      adjugate_eq_det_smul_of_mul_eq_one hQQ', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, hdet, one_smul, Matrix.mul_assoc]
  have hquad_eq : ∀ M : Matrix k k ℂ, star v ⬝ᵥ M.adjugate *ᵥ v =
      ((‖u_raw‖ ^ 2 : ℝ) : ℂ) * ((Qᴴ * M.submatrix e e * Q).submatrix Fin.succ Fin.succ).det := by
    intro M
    have hre : star v ⬝ᵥ M.adjugate *ᵥ v =
        star (v ∘ e) ⬝ᵥ (M.submatrix e e).adjugate *ᵥ (v ∘ e) := by
      simp only [dotProduct, mulVec, adjugate_submatrix_equiv_self, submatrix_apply,
        Function.comp_apply]
      rw [← e.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      congr 1; exact (e.sum_comp _).symm
    have hscale : star (v ∘ e) ⬝ᵥ (M.submatrix e e).adjugate *ᵥ (v ∘ e) =
        ((‖u_raw‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ (M.submatrix e e).adjugate *ᵥ u.ofLp) := by
      rw [hv'_eq, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    have hconj0 : star u.ofLp ⬝ᵥ (M.submatrix e e).adjugate *ᵥ u.ofLp =
        (Qᴴ * (M.submatrix e e).adjugate * Q) 0 0 := by
      calc star u.ofLp ⬝ᵥ (M.submatrix e e).adjugate *ᵥ u.ofLp
          = ∑ i, ∑ j, star (u.ofLp i) * (M.submatrix e e).adjugate i j * u.ofLp j := by
            simp only [dotProduct, mulVec, Pi.star_apply]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j, ∑ i, star (u.ofLp i) * (M.submatrix e e).adjugate i j * u.ofLp j := Finset.sum_comm
        _ = (Qᴴ * (M.submatrix e e).adjugate * Q) 0 0 := by
            simp only [Matrix.mul_apply, conjTranspose_apply, hQ_col0, Finset.sum_mul]
    have h00 := adjugate_fin_succ_eq_det_submatrix (Qᴴ * M.submatrix e e * Q) 0 0
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero] at h00
    rw [hre, hscale, hconj0, ← hadj_Q, h00]
  rw [hquad_eq A, hquad_eq (A + B)]
  refine complex_mul_le_mul_of_nonneg_left ?_
    ((RCLike.ofReal_nonneg (K := ℂ)).mpr (sq_nonneg ‖u_raw‖))
  have hle : (Qᴴ * A.submatrix e e * Q).submatrix Fin.succ Fin.succ ≤
      (Qᴴ * (A + B).submatrix e e * Q).submatrix Fin.succ Fin.succ := by
    have hsub1 : (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := rfl
    have hsub2 :
        (Qᴴ * A.submatrix e e * Q + Qᴴ * B.submatrix e e * Q).submatrix Fin.succ Fin.succ =
          (Qᴴ * A.submatrix e e * Q).submatrix Fin.succ Fin.succ +
            (Qᴴ * B.submatrix e e * Q).submatrix Fin.succ Fin.succ := rfl
    rw [hsub1, Matrix.mul_add, Matrix.add_mul, hsub2, Matrix.le_iff, add_sub_cancel_left]
    exact ((hB.submatrix e).conjTranspose_mul_mul_same Q).submatrix Fin.succ
  exact (((hA.submatrix e).conjTranspose_mul_mul_same Q).submatrix Fin.succ).det_le_det hle

/-- Supermodularity of the determinant on the positive semidefinite cone:
for positive semidefinite `A, B, C : Matrix k k ℂ`,
`(A + C).det + (B + C).det ≤ (A + B + C).det + C.det`. -/
theorem det_add_add_le_det_add_add_add {k : Type*} [Fintype k] [DecidableEq k]
    {A B C : Matrix k k ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (A + C).det + (B + C).det ≤ (A + B + C).det + C.det := by
  let R : Matrix k k ℂ := CFC.sqrt B
  have hR_sq : R * Rᴴ = B := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  let v : k → k → ℂ := fun r i ↦ R i r
  have hB_sum : B = ∑ r : k, vecMulVec (v r) (star (v r)) := by
    ext i j; simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, vecMulVec_apply, v]
      using (congrFun (congrFun hR_sq i) j).symm
  have hstep : ∀ s : Finset k,
      let Bs := ∑ r ∈ s, vecMulVec (v r) (star (v r))
      (A + C).det + (Bs + C).det ≤ (A + Bs + C).det + C.det := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [add_comm]
    | @insert r s hr ih =>
      dsimp only at ih ⊢
      let Bs := ∑ x ∈ s, vecMulVec (v x) (star (v x))
      let V := vecMulVec (v r) (star (v r))
      have hBs : Bs.PosSemidef := posSemidef_sum s fun _ _ ↦ posSemidef_vecMulVec_self_star _
      have hadj : (Bs + C).adjugate ≤ (A + Bs + C).adjugate := by
        rw [show A + Bs + C = (Bs + C) + A by abel]
        exact adjugate_le_adjugate_add (hBs.add hC) hA
      have hquad : star (v r) ⬝ᵥ (Bs + C).adjugate *ᵥ (v r) ≤
          star (v r) ⬝ᵥ (A + Bs + C).adjugate *ᵥ (v r) := by
        have hq := (Matrix.le_iff.mp hadj).dotProduct_mulVec_nonneg (v r)
        rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at hq
      rw [Finset.sum_insert hr, add_comm V Bs, show Bs + V + C = (Bs + C) + V by abel,
        show A + (Bs + V) + C = (A + Bs + C) + V by abel,
        det_add_vecMulVec_self_star (Bs + C), det_add_vecMulVec_self_star (A + Bs + C)]
      have hre := add_le_add (Complex.re_le_re ih) (Complex.re_le_re hquad)
      have him_eq : ∀ {M : Matrix k k ℂ}, M.PosSemidef → M.det.im = 0 := fun hM ↦
        hM.isHermitian.ofReal_re_det ▸ Complex.ofReal_im _
      have h2 := him_eq ((hBs.add hC).add (posSemidef_vecMulVec_self_star (v r)))
      have h1 := him_eq (((hA.add hBs).add hC).add (posSemidef_vecMulVec_self_star (v r)))
      rw [det_add_vecMulVec_self_star (Bs + C)] at h2
      rw [det_add_vecMulVec_self_star (A + Bs + C)] at h1
      exact complex_le_of_re_im (by simp only [Complex.add_re] at hre ⊢; linarith)
        (by simp only [Complex.add_im, him_eq (hA.add hC), h2, h1, him_eq hC, add_zero])
  simpa [← hB_sum] using hstep Finset.univ

private lemma re_det_add_le_one_add_of_le {k : Type*} [Fintype k] [DecidableEq k]
    {A B C : Matrix k k ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hA_le : A ≤ 1) (hB_le : B ≤ 1) (hAB_le : A + B ≤ 1 + C) :
    A.det.re + B.det.re ≤ 1 + C.det.re := by
  let H : Matrix k k ℂ := A + B - 1
  have hH : H.IsHermitian := (hA.add hB).isHermitian.sub isHermitian_one
  let U : Matrix k k ℂ := (hH.eigenvectorUnitary : Matrix k k ℂ)
  let d : k → ℝ := hH.eigenvalues
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUdet : Uᴴ.det * U.det = 1 := by rw [← det_mul, hUU', det_one]
  let A' := Uᴴ * A * U; let B' := Uᴴ * B * U; let C' := Uᴴ * C * U
  have hA' : A'.PosSemidef := hA.conjTranspose_mul_mul_same U
  have hB' : B'.PosSemidef := hB.conjTranspose_mul_mul_same U
  have hC' : C'.PosSemidef := hC.conjTranspose_mul_mul_same U
  have hdet_eq : ∀ M : Matrix k k ℂ, (Uᴴ * M * U).det = M.det := fun M ↦ by
    rw [det_mul, det_mul, mul_right_comm, hUdet, one_mul]
  rw [← hdet_eq A, ← hdet_eq B, ← hdet_eq C]
  have hconjU : ∀ M N : Matrix k k ℂ, M ≤ N → Uᴴ * M * U ≤ Uᴴ * N * U := fun M N hMN ↦ by
    simpa only [conjTranspose_conjTranspose] using conjugate_le_conjugate Uᴴ hMN
  have hA'_le : A' ≤ 1 := by simpa only [A', Matrix.mul_one, hUU'] using hconjU A 1 hA_le
  have hB'_le : B' ≤ 1 := by simpa only [B', Matrix.mul_one, hUU'] using hconjU B 1 hB_le
  have hAB'_le : A' + B' ≤ 1 + C' := by
    simpa only [A', B', C', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU'] using
      hconjU (A + B) (1 + C) hAB_le
  have hdiag_eq : A' + B' - 1 = diagonal (fun i ↦ (d i : ℂ)) := by
    have hspec : H = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    have hH' : Uᴴ * H * U = A' + B' - 1 := by
      simp only [H, A', B', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hUU']
    rw [← hH', hspec]
    calc Uᴴ * (U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun i ↦ (d i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i ↦ (d i : ℂ)) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  by_cases hall : ∀ i : k, 0 ≤ d i
  · let P := 1 - A'; let Q := 1 - B'; let D := A' + B' - 1
    have hD : D.PosSemidef := by
      rw [show D = diagonal (fun i ↦ (d i : ℂ)) from hdiag_eq]
      exact PosSemidef.diagonal fun i ↦ (RCLike.ofReal_nonneg (K := ℂ)).mpr (hall i)
    have hsup := Complex.re_le_re (det_add_add_le_det_add_add_add
      (Matrix.le_iff.mp hA'_le) (Matrix.le_iff.mp hB'_le) hD)
    simp only [Complex.add_re] at hsup
    rw [show P + D = B' by dsimp [P, D]; abel, show Q + D = A' by dsimp [Q, D]; abel,
      show P + Q + D = (1 : Matrix k k ℂ) by dsimp [P, Q, D]; abel, det_one, Complex.one_re] at hsup
    have hDC_le : D ≤ C' := by
      rw [Matrix.le_iff] at hAB'_le ⊢
      rwa [show C' - D = 1 + C' - (A' + B') by dsimp only [D]; abel]
    have hDC' := Complex.re_le_re (hD.det_le_det hDC_le)
    change A'.det.re + B'.det.re ≤ 1 + C'.det.re; linarith
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    let f : k → Bool := fun i ↦ decide (d i ≤ 0)
    let J := {i : k // f i = true}; let Jc := {i : k // f i = false}
    let iJ : J → k := Subtype.val; let iJc : Jc → k := Subtype.val
    have hJ_ne : Nonempty J := ⟨⟨i₀, decide_eq_true hi₀.le⟩⟩
    have hfisch : ∀ {M : Matrix k k ℂ} (hM : M.PosSemidef), M ≤ 1 →
        M.det.re ≤ (M.submatrix iJ iJ).det.re := fun {M} hM hM_le ↦ by
      have hprod := Complex.re_le_re (hM.det_le_prod_submatrix f)
      rw [Fintype.prod_bool] at hprod
      have hMJ := hM.submatrix iJ; have hMJc := hM.submatrix iJc
      have h1 : (M.submatrix iJ iJ).det = ((M.submatrix iJ iJ).det.re : ℂ) := by
        simpa [RCLike.re_eq_complex_re] using hMJ.isHermitian.ofReal_re_det.symm
      have h2 : (M.submatrix iJc iJc).det = ((M.submatrix iJc iJc).det.re : ℂ) := by
        simpa [RCLike.re_eq_complex_re] using hMJc.isHermitian.ofReal_re_det.symm
      have him_mul : (((M.submatrix iJ iJ).det * (M.submatrix iJc iJc).det).re) =
          (M.submatrix iJ iJ).det.re * (M.submatrix iJc iJc).det.re := by
        conv_lhs => rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [him_mul] at hprod
      have hJc_le_one : M.submatrix iJc iJc ≤ 1 := by
        rw [Matrix.le_iff]
        have hsub : (1 : Matrix Jc Jc ℂ) - M.submatrix iJc iJc = (1 - M).submatrix iJc iJc := by
          ext x y; by_cases hxy : x = y <;> simp [iJc, hxy, Subtype.coe_inj]
        exact hsub ▸ (Matrix.le_iff.mp hM_le).submatrix _
      exact hprod.trans (mul_le_of_le_one_right hMJ.re_det_nonneg
        (by simpa [det_one] using Complex.re_le_re (hMJc.det_le_det hJc_le_one)))
    have hA_J := hfisch hA' hA'_le; have hB_J := hfisch hB' hB'_le
    have hA'_J_psd := hA'.submatrix iJ; have hB'_J_psd := hB'.submatrix iJ
    have hsup_J := Complex.re_le_re (det_add_add_le_det_add_add_add hA'_J_psd hB'_J_psd
      (PosSemidef.zero : (0 : Matrix J J ℂ).PosSemidef))
    let : Nonempty J := hJ_ne
    simp only [Complex.add_re, add_zero, det_zero] at hsup_J
    have hAB_J_le : A'.submatrix iJ iJ + B'.submatrix iJ iJ ≤ 1 := by
      rw [Matrix.le_iff]
      have hdiff : (1 : Matrix J J ℂ) - (A'.submatrix iJ iJ + B'.submatrix iJ iJ) =
          diagonal (fun x : J ↦ ((-d x.1 : ℝ) : ℂ)) := by
        have h1AB : 1 - (A' + B') = -diagonal (fun i ↦ (d i : ℂ)) := by rw [← hdiag_eq]; abel
        refine Matrix.ext fun x y ↦ ?_
        have hent := congrFun (congrFun h1AB x.1) y.1
        rw [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at hent
        by_cases hxy : x = y
        · subst hxy
          rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, submatrix_apply,
            submatrix_apply, diagonal_apply_eq, Complex.ofReal_neg]
          rw [Matrix.one_apply_eq, diagonal_apply_eq] at hent; exact hent
        · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
          rw [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_ne hxy, submatrix_apply,
            submatrix_apply, Matrix.diagonal_apply_ne _ hxy, zero_sub]
          rw [Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne, zero_sub, neg_zero] at hent
          exact hent
      rw [hdiff]
      exact PosSemidef.diagonal fun x ↦ (RCLike.ofReal_nonneg (K := ℂ)).mpr
        (neg_nonneg.mpr (decide_eq_true_eq.mp x.2))
    have hAB_J_det : (A'.submatrix iJ iJ + B'.submatrix iJ iJ).det.re ≤ 1 := by
      simpa [det_one] using Complex.re_le_re ((hA'_J_psd.add hB'_J_psd).det_le_det hAB_J_le)
    have hC'_nonneg : 0 ≤ C'.det.re := hC'.re_det_nonneg
    change A'.det.re + B'.det.re ≤ 1 + C'.det.re; linarith

/-- Lin's four-matrix determinant inequality (real-part form): for positive semidefinite
`X, Y, W, Z : Matrix k k ℂ` satisfying `W ≤ X`, `Z ≤ X`, and `W + Z ≤ X + Y`,
`W.det.re + Z.det.re ≤ X.det.re + Y.det.re`. -/
theorem re_det_add_le_re_det_add_of_le {k : Type*} [Fintype k] [DecidableEq k]
    {X Y W Z : Matrix k k ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hW : W.PosSemidef) (hZ : Z.PosSemidef)
    (hWX : W ≤ X) (hZX : Z ≤ X) (hsum : W + Z ≤ X + Y) :
    W.det.re + Z.det.re ≤ X.det.re + Y.det.re := by
  rcases isEmpty_or_nonempty k with _ | _
  · simp [det_isEmpty]
  by_cases hdetX : X.det = 0
  · have hW_le := Complex.re_le_re (hW.det_le_det hWX)
    have hZ_le := Complex.re_le_re (hZ.det_le_det hZX)
    rw [hdetX, Complex.zero_re] at hW_le hZ_le
    have hX_re : X.det.re = 0 := by rw [hdetX, Complex.zero_re]
    have hWn : 0 ≤ W.det.re := by simpa [RCLike.re_eq_complex_re] using hW.re_det_nonneg
    have hZn : 0 ≤ Z.det.re := by simpa [RCLike.re_eq_complex_re] using hZ.re_det_nonneg
    have hYn : 0 ≤ Y.det.re := by simpa [RCLike.re_eq_complex_re] using hY.re_det_nonneg
    linarith
  have hX_pd : X.PosDef := hX.posDef_iff_det_ne_zero.mpr hdetX
  let S : Matrix k k ℂ := (CFC.sqrt X)⁻¹
  have hS_unit : IsUnit (CFC.sqrt X) := hX_pd.isStrictlyPositive.isUnit_cfcSqrt X
  have hS_herm : Sᴴ = S := by
    rw [conjTranspose_nonsing_inv, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq]
  have hS_mul : S * CFC.sqrt X = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS_unit)
  have hSXS : S * X * S = 1 := by
    calc S * X * S = S * (CFC.sqrt X * CFC.sqrt X) * S := by rw [CFC.sqrt_mul_sqrt_self X hX.nonneg]
      _ = (S * CFC.sqrt X) * (CFC.sqrt X * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hS_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS_unit), Matrix.one_mul]
  have hS_eq : S.det = (S.det.re : ℂ) := by
    simpa [RCLike.re_eq_complex_re] using (show S.IsHermitian from hS_herm).ofReal_re_det.symm
  have hS_det_pos : 0 < S.det.re ^ 2 := by
    have hSne : S.det ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← det_mul, hS_mul, det_one])
    exact sq_pos_of_ne_zero fun h ↦ hSne (by rw [hS_eq, h, Complex.ofReal_zero])
  have hscale : ∀ M : Matrix k k ℂ, M.IsHermitian → (S * M * S).det.re = S.det.re ^ 2 * M.det.re :=
    fun M hM ↦ by
      have hM_eq : M.det = (M.det.re : ℂ) := by
        simpa [RCLike.re_eq_complex_re] using hM.ofReal_re_det.symm
      conv_lhs => rw [det_mul, det_mul, hS_eq, hM_eq, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
  have hmain := re_det_add_le_one_add_of_le
    (by simpa only [hS_herm] using hW.mul_mul_conjTranspose_same S)
    (by simpa only [hS_herm] using hZ.mul_mul_conjTranspose_same S)
    (by simpa only [hS_herm] using hY.mul_mul_conjTranspose_same S)
    (by simpa only [hS_herm, hSXS] using conjugate_le_conjugate S hWX)
    (by simpa only [hS_herm, hSXS] using conjugate_le_conjugate S hZX)
    (by simpa only [hS_herm, hSXS, Matrix.mul_add, Matrix.add_mul] using
      conjugate_le_conjugate S hsum)
  rw [hscale W hW.isHermitian, hscale Z hZ.isHermitian, hscale Y hY.isHermitian,
    ← Complex.one_re, ← (det_one : (1 : Matrix k k ℂ).det = 1), ← hSXS,
    hscale X hX.isHermitian] at hmain
  have hdiv := mul_le_mul_of_nonneg_left hmain (inv_pos.mpr hS_det_pos).le
  rwa [← mul_add, ← mul_add, inv_mul_cancel_left₀ hS_det_pos.ne',
    inv_mul_cancel_left₀ hS_det_pos.ne'] at hdiv

/-- Lin's four-matrix determinant inequality (complex-order form): for positive semidefinite
`X, Y, W, Z : Matrix k k ℂ` satisfying `W ≤ X`, `Z ≤ X`, and `W + Z ≤ X + Y`,
`W.det + Z.det ≤ X.det + Y.det`. -/
theorem det_add_le_det_add_of_le {k : Type*} [Fintype k] [DecidableEq k]
    {X Y W Z : Matrix k k ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hW : W.PosSemidef) (hZ : Z.PosSemidef)
    (hWX : W ≤ X) (hZX : Z ≤ X) (hsum : W + Z ≤ X + Y) :
    W.det + Z.det ≤ X.det + Y.det := by
  have hIm : ∀ {M : Matrix k k ℂ}, M.PosSemidef → M.det.im = 0 := fun hM ↦
    hM.isHermitian.ofReal_re_det ▸ Complex.ofReal_im _
  exact complex_le_of_re_im
    (by simpa only [Complex.add_re] using re_det_add_le_re_det_add_of_le hX hY hW hZ hWX hZX hsum)
    (by simp only [Complex.add_im, hIm hW, hIm hZ, hIm hX, hIm hY])

end DetLemmas

/-! ### 2. Lin's partial-trace determinant inequality and companion determinant bounds -/

section PartialTraceDet

/-- Every positive semidefinite matrix satisfies `M ≤ M.trace • 1`. -/
theorem le_trace_smul_one {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℂ} (hM : M.PosSemidef) : M ≤ M.trace • (1 : Matrix k k ℂ) := by
  let U : Matrix k k ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix k k ℂ)
  let d : k → ℝ := hM.isHermitian.eigenvalues
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hspec : M = U * diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  have hdiff : M.trace • (1 : Matrix k k ℂ) - M =
      U * diagonal (fun i ↦ ((∑ j : k, d j - d i : ℝ) : ℂ)) * Uᴴ := by
    have hdiag_const : diagonal (fun _ : k ↦ M.trace) = M.trace • (1 : Matrix k k ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdiag : M.trace • (1 : Matrix k k ℂ) = U * diagonal (fun _ : k ↦ M.trace) * Uᴴ := by
      rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hsub : diagonal (fun _ : k ↦ M.trace) - diagonal (fun i ↦ (d i : ℂ)) =
        diagonal (fun i ↦ ((∑ j : k, d j - d i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, d, hM.isHermitian.trace_eq_sum_eigenvalues]
    rw [hdiag]; nth_rw 2 [hspec]; rw [← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
  rw [Matrix.le_iff, hdiff]
  refine (PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr
    (sub_nonneg.mpr (Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)))

private lemma one_kronecker_partialTraceLeft_le_trace_smul_one {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ}
    (hA : A.PosSemidef) :
    (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft ≤ A.trace • (1 : Matrix (m × n) (m × n) ℂ) := by
  have hle :=
    posSemidef_kronecker_mono_right (m := m) (le_trace_smul_one hA.partialTraceLeft)
  rwa [trace_partialTraceLeft, kronecker_smul, one_kronecker_one] at hle

private lemma partialTraceRight_kronecker_one_le_trace_smul_one {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {A : Matrix (m × n) (m × n) ℂ}
    (hA : A.PosSemidef) :
    A.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) ≤ A.trace • (1 : Matrix (m × n) (m × n) ℂ) := by
  have hle := posSemidef_kronecker_mono (le_trace_smul_one hA.partialTraceRight)
    (PosSemidef.one (n := n))
  rwa [trace_partialTraceRight, smul_kronecker, one_kronecker_one] at hle

/-- Lin's partial-trace determinant inequality: for positive semidefinite `A`,
`(A.partialTraceLeft).det ^ Fintype.card m + (A.partialTraceRight).det ^ Fintype.card n ≤
A.trace ^ (Fintype.card m * Fintype.card n) + A.det`. -/
theorem det_partialTrace_pow_add_le_trace_pow_add_det {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    (A.partialTraceLeft).det ^ Fintype.card m + (A.partialTraceRight).det ^ Fintype.card n ≤
      A.trace ^ (Fintype.card m * Fintype.card n) + A.det := by
  have hlem := det_add_le_det_add_of_le (PosSemidef.one.smul hA.trace_nonneg) hA
    (PosSemidef.one.kronecker hA.partialTraceLeft) (hA.partialTraceRight.kronecker PosSemidef.one)
    (one_kronecker_partialTraceLeft_le_trace_smul_one hA)
    (partialTraceRight_kronecker_one_le_trace_smul_one hA) (ando_partialTrace_le hA)
  simpa [det_kronecker, det_smul, Fintype.card_prod] using hlem

/-- First companion partial-trace determinant inequality: for positive semidefinite `A`,
`A.det + (A.partialTraceRight).det ^ Fintype.card n ≤
A.trace ^ (Fintype.card m * Fintype.card n) + (A.partialTraceLeft).det ^ Fintype.card m`. -/
theorem det_add_partialTraceRight_pow_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    A.det + (A.partialTraceRight).det ^ Fintype.card n ≤
      A.trace ^ (Fintype.card m * Fintype.card n) + (A.partialTraceLeft).det ^ Fintype.card m := by
  have hsum : A + A.partialTraceRight ⊗ₖ (1 : Matrix n n ℂ) ≤
      A.trace • (1 : Matrix (m × n) (m × n) ℂ) + (1 : Matrix m m ℂ) ⊗ₖ A.partialTraceLeft := by
    have h := li_liu_huang_sub hA; rw [Matrix.le_iff] at h ⊢; convert h using 1; abel
  have hlem := det_add_le_det_add_of_le (PosSemidef.one.smul hA.trace_nonneg)
    (PosSemidef.one.kronecker hA.partialTraceLeft) hA
    (hA.partialTraceRight.kronecker PosSemidef.one)
    (le_trace_smul_one hA) (partialTraceRight_kronecker_one_le_trace_smul_one hA) hsum
  simpa [det_kronecker, det_smul, Fintype.card_prod] using hlem

/-- Second companion partial-trace determinant inequality: for positive semidefinite `A`,
`A.det + (A.partialTraceLeft).det ^ Fintype.card m ≤
A.trace ^ (Fintype.card m * Fintype.card n) + (A.partialTraceRight).det ^ Fintype.card n`. -/
theorem det_add_partialTraceLeft_pow_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix (m × n) (m × n) ℂ} (hA : A.PosSemidef) :
    A.det + (A.partialTraceLeft).det ^ Fintype.card m ≤
      A.trace ^ (Fintype.card m * Fintype.card n) + (A.partialTraceRight).det ^ Fintype.card n := by
  have hlem := det_add_le_det_add_of_le (PosSemidef.one.smul hA.trace_nonneg)
    (hA.partialTraceRight.kronecker PosSemidef.one) hA
    (PosSemidef.one.kronecker hA.partialTraceLeft)
    (le_trace_smul_one hA) (one_kronecker_partialTraceLeft_le_trace_smul_one hA)
    (li_liu_huang_add hA)
  simpa [det_kronecker, det_smul, Fintype.card_prod] using hlem

end PartialTraceDet

/-! ### 3. Concrete non-diagonal positive-definite witnesses -/

section Witnesses

/-- Concrete non-diagonal, genuinely complex `Fin 2 × Fin 2` positive-definite witness
`diag(1, 1, 2, 1) + v v*` with `v = (1, i, 0, 2)`, whose left and right partial traces have
distinct determinants (`27 ≠ 24`). -/
def section4Witness : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦
    if p = (0, 0) then 1 else if p = (0, 1) then Complex.I else if p = (1, 0) then 0 else 2
  diagonal (fun p ↦ if p = (1, 0) then 2 else 1) + vecMulVec v (star v)

/-- Definitional expansion of `section4Witness`. -/
theorem section4Witness_def :
    section4Witness =
      diagonal (fun p : Fin 2 × Fin 2 ↦ if p = (1, 0) then (2 : ℂ) else 1) +
        vecMulVec (fun p : Fin 2 × Fin 2 ↦
          if p = (0, 0) then 1 else if p = (0, 1) then Complex.I else if p = (1, 0) then 0 else 2)
          (star fun p : Fin 2 × Fin 2 ↦
            if p = (0, 0) then 1 else if p = (0, 1) then Complex.I
            else if p = (1, 0) then 0 else 2) := by rfl

@[simp, grind =]
theorem section4Witness_apply (p q : Fin 2 × Fin 2) :
    section4Witness p q =
      diagonal (fun r : Fin 2 × Fin 2 ↦ if r = (1, 0) then (2 : ℂ) else 1) p q +
        (if p = (0, 0) then (1 : ℂ) else if p = (0, 1) then Complex.I
          else if p = (1, 0) then 0 else 2) *
          star (if q = (0, 0) then (1 : ℂ) else if q = (0, 1) then Complex.I
            else if q = (1, 0) then 0 else 2) := by rfl

/-- `section4Witness` is strictly positive definite (and hence positive semidefinite). -/
theorem posDef_section4Witness : section4Witness.PosDef := by
  rw [section4Witness_def]
  have hd : (diagonal fun p : Fin 2 × Fin 2 ↦ if p = (1, 0) then (2 : ℂ) else 1).PosDef :=
    PosDef.diagonal fun ⟨i, l⟩ ↦ by fin_cases i <;> fin_cases l <;> norm_num
  exact hd.add_posSemidef (posSemidef_vecMulVec_self_star _)

/-- `section4Witness` is non-diagonal and non-symmetric (genuinely complex). -/
theorem section4Witness_nonDiag :
    section4Witness (0, 0) (0, 1) ≠ 0 ∧ section4Witness ≠ section4Witnessᵀ := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have h01 := congrArg Complex.im (congrFun (congrFun h (0, 0)) (0, 1))
  simp at h01; norm_num at h01

/-- Strict verification of Choi's, Ando's, Li–Liu–Huang's, and Lin's partial-trace Loewner and
determinant inequalities on `section4Witness`. -/
theorem section4Witness_strict_bounds :
    let A := section4Witness
    A.PosSemidef ∧
      A.partialTraceLeft.det = 27 ∧ A.partialTraceRight.det = 24 ∧
      A.trace = 11 ∧ A.det = 14 ∧
      (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) < phiLeftSub A ∧
      (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) < phiRightSub A ∧
      (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) < phiLeftAdd A ∧
      (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) < phiRightAdd A ∧
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A.partialTraceLeft +
        A.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) <
        A.trace • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + A ∧
      A - (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A.partialTraceLeft <
        A.trace • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
          A.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      A + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A.partialTraceLeft <
        A.trace • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
          A.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ((A.partialTraceLeft).det ^ 2 + (A.partialTraceRight).det ^ 2).re <
        (A.trace ^ 4 + A.det).re ∧
      (A.det + (A.partialTraceRight).det ^ 2).re <
        (A.trace ^ 4 + (A.partialTraceLeft).det ^ 2).re ∧
      (A.det + (A.partialTraceLeft).det ^ 2).re <
        (A.trace ^ 4 + (A.partialTraceRight).det ^ 2).re := by
  dsimp only; let A := section4Witness
  have hA : A.PosSemidef := posDef_section4Witness.posSemidef
  have htrL : A.partialTraceLeft.det = 27 := by
    let L := A.partialTraceLeft
    have h00 : L 0 0 = 4 := by norm_num [L, A, partialTraceLeft_apply, Fin.sum_univ_two, map_ofNat]
    have h01 : L 0 1 = -Complex.I := by simp [L, A, partialTraceLeft_apply, Fin.sum_univ_two]
    have h10 : L 1 0 = Complex.I := by simp [L, A, partialTraceLeft_apply, Fin.sum_univ_two]
    have h11 : L 1 1 = 7 := by norm_num [L, A, partialTraceLeft_apply, Fin.sum_univ_two, map_ofNat]
    rw [det_fin_two]; change L 0 0 * L 1 1 - L 0 1 * L 1 0 = 27
    rw [h00, h01, h10, h11, show (-Complex.I) * Complex.I = -Complex.I ^ 2 by ring, Complex.I_sq]
    norm_num
  have htrR : A.partialTraceRight.det = 24 := by
    let R := A.partialTraceRight
    have h00 : R 0 0 = 4 := by
      norm_num [R, A, partialTraceRight_apply, Fin.sum_univ_two, map_ofNat]
    have h01 : R 0 1 = 2 * Complex.I := by
      norm_num [R, A, partialTraceRight_apply, Fin.sum_univ_two, map_ofNat]; ring
    have h10 : R 1 0 = -2 * Complex.I := by
      norm_num [R, A, partialTraceRight_apply, Fin.sum_univ_two, map_ofNat]
    have h11 : R 1 1 = 7 := by
      norm_num [R, A, partialTraceRight_apply, Fin.sum_univ_two, map_ofNat]
    rw [det_fin_two]; change R 0 0 * R 1 1 - R 0 1 * R 1 0 = 24
    rw [h00, h01, h10, h11, show 2 * Complex.I * (-2 * Complex.I) = -4 * Complex.I ^ 2 by ring,
      Complex.I_sq]; norm_num
  have htr : A.trace = 11 := by
    norm_num [A, trace, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]
  have hdetA : A.det = 14 := by
    let v : Fin 2 × Fin 2 → ℂ := fun p ↦
      if p = (0, 0) then 1 else if p = (0, 1) then Complex.I else if p = (1, 0) then 0 else 2
    let d : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (1, 0) then 2 else 1
    let Dinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      diagonal fun p ↦ if p = (1, 0) then (1 / 2 : ℂ) else 1
    have hD_mul : diagonal d * Dinv = 1 := by
      ext ⟨i₁, l₁⟩ ⟨i₂, l₂⟩; fin_cases i₁ <;> fin_cases l₁ <;> fin_cases i₂ <;> fin_cases l₂ <;>
        simp [d, Dinv]
    have hdetD : (diagonal d).det = 2 := by
      rw [det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two]; simp [d]
    have hfac : A = diagonal d * (1 + vecMulVec (Dinv *ᵥ v) (star v)) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_vecMulVec, ← Matrix.mul_assoc, hD_mul,
        Matrix.one_mul]; rfl
    rw [hfac, det_mul, hdetD, det_add_vecMulVec, det_one, adjugate_one, one_mulVec]
    norm_num [Dinv, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, v, map_ofNat]
  have hlt_zero : ∀ {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      M.PosSemidef → M (0, 0) (0, 0) ≠ 0 → 0 < M := fun hM h00 ↦
    lt_of_le_of_ne (Matrix.nonneg_iff_posSemidef.mpr hM) fun h ↦
      h00 (congrFun (congrFun h.symm (0, 0)) (0, 0))
  have hlt_le : ∀ {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ},
      X ≤ Y → X (0, 0) (0, 0) ≠ Y (0, 0) (0, 0) → X < Y := fun hXY h00 ↦
    lt_of_le_of_ne hXY fun h ↦ h00 (congrFun (congrFun h (0, 0)) (0, 0))
  refine ⟨hA, htrL, htrR, htr, hdetA,
    hlt_zero (isPosMatrixMap_phiLeftSub hA) (by norm_num [A, Fin.sum_univ_two, map_ofNat]),
    hlt_zero (isPosMatrixMap_phiRightSub hA) (by norm_num [A, Fin.sum_univ_two, map_ofNat]),
    hlt_zero (isPosMatrixMap_phiLeftAdd hA) (by norm_num [A, Fin.sum_univ_two, map_ofNat]),
    hlt_zero (isPosMatrixMap_phiRightAdd hA) (by norm_num [A, Fin.sum_univ_two, map_ofNat]),
    hlt_le (ando_partialTrace_le hA) (by
      norm_num [A, trace, Fintype.sum_prod_type, Fin.sum_univ_two, partialTraceLeft_apply,
        partialTraceRight_apply, map_ofNat]),
    hlt_le (li_liu_huang_sub hA) (by
      norm_num [A, trace, Fintype.sum_prod_type, Fin.sum_univ_two, partialTraceLeft_apply,
        partialTraceRight_apply, map_ofNat]),
    hlt_le (li_liu_huang_add hA) (by
      norm_num [A, trace, Fintype.sum_prod_type, Fin.sum_univ_two, partialTraceLeft_apply,
        partialTraceRight_apply, map_ofNat]),
    ?_, ?_, ?_⟩ <;> · rw [htrL, htrR, htr, hdetA]; norm_num

/-- Concrete non-diagonal, non-commuting `Fin 2` positive-semidefinite witness quadruple
`X, Y, W, Z` strictly satisfying the hypotheses and conclusion of Lin's four-matrix determinant
inequality with `¬ (W + Z ≤ X)`. -/
theorem exists_lemma31_witness_fin_two :
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 4 else 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let Z : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else -1
    X.PosSemidef ∧ Y.PosSemidef ∧ W.PosSemidef ∧ Z.PosSemidef ∧
      W ≤ X ∧ Z ≤ X ∧ W + Z ≤ X + Y ∧ ¬ (W + Z ≤ X) ∧ W * Z ≠ Z * W ∧
      W.det.re + Z.det.re < X.det.re + Y.det.re := by
  dsimp only
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 4 else 1
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let Z : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else -1
  have h2_eq : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ} (d₀ d₁ c v₀ v₁ : ℝ),
      M 0 0 = d₀ + c * (v₀ * v₀) → M 0 1 = c * (v₀ * v₁) →
      M 1 0 = c * (v₁ * v₀) → M 1 1 = d₁ + c * (v₁ * v₁) →
      0 ≤ d₀ → 0 ≤ d₁ → 0 ≤ c → M.PosSemidef :=
    fun {M} d₀ d₁ c v₀ v₁ h00 h01 h10 h11 h0 h1 hc ↦ by
      let d : Fin 2 → ℝ := fun i ↦ if i = 0 then d₀ else d₁
      let v : Fin 2 → ℂ := fun i ↦ if i = 0 then v₀ else v₁
      have hM : M = diagonal (fun i ↦ (d i : ℂ)) + (c : ℂ) • vecMulVec v (star v) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [d, v, h00, h01, h10, h11, vecMulVec_apply]
      exact hM ▸ (PosSemidef.diagonal fun i ↦ (RCLike.ofReal_nonneg (K := ℂ)).mpr
        (by fin_cases i <;> assumption)).add
        ((posSemidef_vecMulVec_self_star v).smul ((RCLike.ofReal_nonneg (K := ℂ)).mpr hc))
  have hX : X.PosSemidef := h2_eq 3 3 1 1 1 (by dsimp [X]; norm_num) (by dsimp [X]; norm_num)
    (by dsimp [X]; norm_num) (by dsimp [X]; norm_num) (by norm_num) (by norm_num) zero_le_one
  have hY : Y.PosSemidef := h2_eq 1 1 1 1 1 (by dsimp [Y]; norm_num) (by dsimp [Y]; norm_num)
    (by dsimp [Y]; norm_num) (by dsimp [Y]; norm_num) (by norm_num) (by norm_num) zero_le_one
  have hZ : Z.PosSemidef := h2_eq 1 0 1 1 (-1) (by dsimp [Z]; norm_num) (by dsimp [Z]; norm_num)
    (by dsimp [Z]; norm_num) (by dsimp [Z]; norm_num) zero_le_one le_rfl zero_le_one
  have hWX : W ≤ X := Matrix.le_iff.mpr <| h2_eq 2 2 0 0 0 (by dsimp [X, W]; norm_num)
    (by dsimp [X, W]; norm_num) (by dsimp [X, W]; norm_num) (by dsimp [X, W]; norm_num)
    (by norm_num) (by norm_num) le_rfl
  have hZX : Z ≤ X := Matrix.le_iff.mpr <| h2_eq 0 1 2 1 1 (by dsimp [X, Z]; norm_num)
    (by dsimp [X, Z]; norm_num) (by dsimp [X, Z]; norm_num) (by dsimp [X, Z]; norm_num)
    le_rfl zero_le_one (by norm_num)
  have hsum : W + Z ≤ X + Y := Matrix.le_iff.mpr <| (show (X + Y) - (W + Z) = X - Z by
    ext i j; change (X i j + Y i j) - (W i j + Z i j) = X i j - Z i j
    dsimp [X, Y, W, Z]; split_ifs <;> ring) ▸ Matrix.le_iff.mp hZX
  have hnot : ¬ (W + Z ≤ X) := fun h ↦ by
    have hq := (Matrix.le_iff.mp h).re_dotProduct_nonneg ![1, -1]
    have hval : star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ (X - (W + Z)) *ᵥ ![1, -1] = (-1 : ℂ) := by
      simp [X, W, Z, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    rw [hval] at hq; norm_num at hq
  have hnc : W * Z ≠ Z * W := fun h ↦ by
    have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
    simp [W, Z, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  exact ⟨hX, hY, hY, hZ, hWX, hZX, hsum, hnot, hnc, by simp [det_fin_two]; norm_num⟩

end Witnesses

end Papers.arxiv_2003_04520
