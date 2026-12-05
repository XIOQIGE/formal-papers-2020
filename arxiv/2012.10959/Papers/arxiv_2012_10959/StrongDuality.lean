module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Kun Wang, Xin Wang,
   "Physical Implementability of Linear Maps and Its Application in Error Mitigation",
   arXiv:2012.10959 (v1), https://arxiv.org/abs/2012.10959v1, DOI:
   https://doi.org/10.22331/q-2021-12-07-600. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10959.TwoChannel

import PaperLib.Optimization.Conic.HermitianSemidefinite

/-!
# Strong SDP Duality and Optimal Attainment for Physical Implementability

Strong duality and primal/dual optimal attainment for the semidefinite program characterizing the
physical implementability `ν(Φ) = log₂ γ(Φ)` of any Hermitian-preserving trace-preserving linear map
`Φ`, establishing the equivalence between the primal SDP (`eq:r-SDP-Prime`) and dual SDP
(`eq:r-SDP-Dual`) and justifying the attainment of the minima in `eq:implementability` and `eq:N2`.

## Main declarations

- `gamma_eq_sSup_dualSDPSet`, `gamma_eq_sSup_dualSDPIneqSet`, `nu_eq_logb_sSup_dualSDPSet`:
  strong SDP duality (`eq:r-SDP-Prime` = `eq:r-SDP-Dual` = `eq:r-SDP-Dual-inequality`).
- `exists_primal_sdp_optimal`, `exists_dual_sdp_optimal`: attainment of primal and dual optima.
- `exists_optimal_two_cptp_decomp`, `exists_optimal_quasiprob_decomp`: attainment of the minimum
  in Theorem 3 (`eq:N2`) and Definition (`eq:implementability`).
- `dualSDPSet_nonempty_of_isHPTP`, `dualSDPSet_bddAbove_of_isHPTP`, `nu_nonneg_of_isHPTP`.

## Source correspondence

- Section 3.1 (`eq:implementability`), Section 3.2 (`eq:N2`, `eq:r-SDP-Prime`, `eq:r-SDP-Dual`),
  and Appendix B (`eq:r-SDP-Dual-inequality`) of `arXiv:2012.10959v1`: Slater's condition, strong
  SDP duality, and attainment of optimal primal/dual solutions.

## Formalization Notes

None for the declarations in this module.
-/

public section

open scoped Matrix Kronecker ComplexOrder

namespace Papers.arxiv_2012_10959

section Helpers

private lemma isHermitian_real_smul_one {n : Type*} [DecidableEq n] (r : ℝ) :
    ((r : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]

private lemma trace_im_eq_zero_of_isHermitian {n : Type*} [Fintype n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : X.trace.im = 0 := by
  rw [Matrix.trace, Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    have hdiag := congrFun (congrFun hX i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
    have him := congrArg Complex.im hdiag
    simp only [Complex.conj_im] at him
    simp only [Matrix.diag_apply]
    linarith

private lemma trace_eq_ofReal_re_of_isHermitian {n : Type*} [Fintype n] {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : X.trace = (X.trace.re : ℂ) :=
  Complex.ext rfl (by simp [trace_im_eq_zero_of_isHermitian hX])

private lemma isHermitian_partialTraceRight {A B : Type*} [Fintype B]
    {X : Matrix (A × B) (A × B) ℂ} (hX : X.IsHermitian) :
    (Matrix.partialTraceRight X).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.partialTraceRight_apply, star_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX (i, b)) (j, b)

private lemma isHermitian_kronecker_one {A B : Type*} [DecidableEq B]
    {H : Matrix A A ℂ} (hH : H.IsHermitian) :
    (H ⊗ₖ (1 : Matrix B B ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hH.eq, Matrix.conjTranspose_one]

end Helpers

section ConicSetup

private abbrev PrimalSpace (A B : Type*) :=
  WithLp 2 (Matrix.HermFrobenius (A × B) × Matrix.HermFrobenius (A × B))

private abbrev DualSpace (A B : Type*) :=
  WithLp 2 (Matrix.HermFrobenius (A × B) ×
    WithLp 2 (Matrix.HermFrobenius A × Matrix.HermFrobenius A))

private noncomputable def primalCone (A B : Type*) [Fintype A] [Fintype B] :
    ProperCone ℝ (PrimalSpace A B) :=
  (ProperCone.hermPsdCone (A × B)).prodLp (ProperCone.hermPsdCone (A × B))

variable {A B : Type*} [Fintype A] [Fintype B]

private noncomputable def tracelessMat [DecidableEq A] (X : Matrix A A ℂ) : Matrix A A ℂ :=
  X - ((X.trace.re / (Fintype.card A : ℝ) : ℝ) : ℂ) • (1 : Matrix A A ℂ)

private lemma isHermitian_tracelessMat [DecidableEq A] {X : Matrix A A ℂ} (hX : X.IsHermitian) :
    (tracelessMat X).IsHermitian :=
  hX.sub (isHermitian_real_smul_one _)

private lemma trace_tracelessMat [Nonempty A] [DecidableEq A] {X : Matrix A A ℂ}
    (hX : X.IsHermitian) : (tracelessMat X).trace = 0 := by
  apply Complex.ext
  · simp [tracelessMat, Matrix.trace_sub, Matrix.trace_smul]
  · simp [tracelessMat, Matrix.trace_sub, Matrix.trace_smul, trace_im_eq_zero_of_isHermitian hX]

private lemma tracelessMat_eq_zero_iff [DecidableEq A] {X : Matrix A A ℂ} :
    tracelessMat X = 0 ↔
      X = ((X.trace.re / (Fintype.card A : ℝ) : ℝ) : ℂ) • (1 : Matrix A A ℂ) :=
  sub_eq_zero

private lemma tracelessMat_smul_one [Nonempty A] [DecidableEq A] (p : ℝ) :
    tracelessMat ((p : ℂ) • (1 : Matrix A A ℂ)) = 0 := by
  have hd : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [tracelessMat, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_div_cancel_right₀ _ hd]

private lemma re_trace_tracelessMat_mul [DecidableEq A] {X H : Matrix A A ℂ}
    (hX : X.IsHermitian) (hH : H.IsHermitian) :
    (tracelessMat X * H).trace.re = (X * tracelessMat H).trace.re := by
  have hXt := trace_eq_ofReal_re_of_isHermitian hX
  have hHt := trace_eq_ofReal_re_of_isHermitian hH
  simp only [tracelessMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Complex.sub_re]
  rw [hXt, hHt]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma re_trace_partialTraceRight_mul [DecidableEq B] (J : Matrix (A × B) (A × B) ℂ)
    (H : Matrix A A ℂ) :
    (Matrix.partialTraceRight J * H).trace.re =
      (J * (H ⊗ₖ (1 : Matrix B B ℂ))).trace.re := by
  rw [Matrix.trace_mul_comm (Matrix.partialTraceRight J) H,
    ← Matrix.partialTraceRight_kronecker_one_mul H J,
    Matrix.trace_partialTraceRight, Matrix.trace_mul_comm]

private noncomputable def partialTraceTracelessCLM [DecidableEq A] :
    Matrix.HermFrobenius (A × B) →L[ℝ] Matrix.HermFrobenius A :=
  LinearMap.toContinuousLinearMap
    { toFun X := Matrix.HermFrobenius.ofIsHermitian
        (tracelessMat (Matrix.partialTraceRight X.toMatrix))
        (isHermitian_tracelessMat (isHermitian_partialTraceRight X.isHermitian_toMatrix))
      map_add' X Y := by
        apply Matrix.HermFrobenius.toMatrix_injective
        simp only [Matrix.HermFrobenius.toMatrix_ofIsHermitian, map_add,
          Matrix.partialTraceRight_add, tracelessMat, Matrix.trace_add, Complex.add_re,
          add_div, Complex.ofReal_add, add_smul]
        abel
      map_smul' r X := by
        apply Matrix.HermFrobenius.toMatrix_injective
        have hs : (r : ℝ) • X.toMatrix = (r : ℂ) • X.toMatrix := by
          ext i j; simp [Complex.real_smul]
        simp only [RingHom.id_apply, Matrix.HermFrobenius.toMatrix_ofIsHermitian, map_smul,
          hs, Matrix.partialTraceRight_smul, tracelessMat, Matrix.trace_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          mul_div_assoc, Complex.ofReal_mul]
        ext i j
        simp [Complex.real_smul]
        ring }

private noncomputable def constraintCLM [DecidableEq A] :
    PrimalSpace A B →L[ℝ] DualSpace A B :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2
        (x.fst - x.snd,
          WithLp.toLp 2 (partialTraceTracelessCLM x.fst, partialTraceTracelessCLM x.snd))
      map_add' x y := by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext ?_ ?_
        · change (x.fst + y.fst) - (x.snd + y.snd) = (x.fst - x.snd) + (y.fst - y.snd)
          abel
        · apply (WithLp.equiv 2 _).injective
          refine Prod.ext ?_ ?_ <;>
            simp [WithLp.equiv_apply, map_add]
      map_smul' r x := by
        apply (WithLp.equiv 2 _).injective
        refine Prod.ext ?_ ?_
        · simp [WithLp.equiv_apply, smul_sub]
        · apply (WithLp.equiv 2 _).injective
          refine Prod.ext ?_ ?_ <;>
            simp [WithLp.equiv_apply, map_smul] }

private lemma constraintCLM_apply [DecidableEq A] (x : PrimalSpace A B) :
    constraintCLM x = WithLp.toLp 2
      (x.fst - x.snd,
        WithLp.toLp 2 (partialTraceTracelessCLM x.fst, partialTraceTracelessCLM x.snd)) := rfl

private lemma adjoint_constraintCLM_apply [DecidableEq A] [DecidableEq B] (y : DualSpace A B) :
    ((constraintCLM (A := A) (B := B)).adjoint y).fst.toMatrix =
      y.fst.toMatrix + tracelessMat y.snd.fst.toMatrix ⊗ₖ (1 : Matrix B B ℂ) ∧
    ((constraintCLM (A := A) (B := B)).adjoint y).snd.toMatrix =
      -y.fst.toMatrix + tracelessMat y.snd.snd.toMatrix ⊗ₖ (1 : Matrix B B ℂ) := by
  let z₁ : Matrix.HermFrobenius (A × B) := Matrix.HermFrobenius.ofIsHermitian
    (y.fst.toMatrix + tracelessMat y.snd.fst.toMatrix ⊗ₖ (1 : Matrix B B ℂ))
    (y.fst.isHermitian_toMatrix.add
      (isHermitian_kronecker_one (isHermitian_tracelessMat y.snd.fst.isHermitian_toMatrix)))
  let z₂ : Matrix.HermFrobenius (A × B) := Matrix.HermFrobenius.ofIsHermitian
    (-y.fst.toMatrix + tracelessMat y.snd.snd.toMatrix ⊗ₖ (1 : Matrix B B ℂ))
    (y.fst.isHermitian_toMatrix.neg.add
      (isHermitian_kronecker_one (isHermitian_tracelessMat y.snd.snd.isHermitian_toMatrix)))
  let z : PrimalSpace A B := WithLp.toLp 2 (z₁, z₂)
  have hadj : (constraintCLM (A := A) (B := B)).adjoint y = z := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, constraintCLM_apply]
    simp only [WithLp.prod_inner_apply]
    simp only [Matrix.HermFrobenius.inner_eq_re_trace_mul, map_sub]
    have h1 : ((partialTraceTracelessCLM x.fst).toMatrix * y.snd.fst.toMatrix).trace.re =
        (x.fst.toMatrix * (tracelessMat y.snd.fst.toMatrix ⊗ₖ (1 : Matrix B B ℂ))).trace.re := by
      change (tracelessMat (Matrix.partialTraceRight x.fst.toMatrix) *
          y.snd.fst.toMatrix).trace.re = _
      rw [re_trace_tracelessMat_mul (isHermitian_partialTraceRight x.fst.isHermitian_toMatrix)
        y.snd.fst.isHermitian_toMatrix, re_trace_partialTraceRight_mul]
    have h2 : ((partialTraceTracelessCLM x.snd).toMatrix * y.snd.snd.toMatrix).trace.re =
        (x.snd.toMatrix * (tracelessMat y.snd.snd.toMatrix ⊗ₖ (1 : Matrix B B ℂ))).trace.re := by
      change (tracelessMat (Matrix.partialTraceRight x.snd.toMatrix) *
          y.snd.snd.toMatrix).trace.re = _
      rw [re_trace_tracelessMat_mul (isHermitian_partialTraceRight x.snd.isHermitian_toMatrix)
        y.snd.snd.isHermitian_toMatrix, re_trace_partialTraceRight_mul]
    change ((x.fst.toMatrix - x.snd.toMatrix) * y.fst.toMatrix).trace.re +
        (((partialTraceTracelessCLM x.fst).toMatrix * y.snd.fst.toMatrix).trace.re +
          ((partialTraceTracelessCLM x.snd).toMatrix * y.snd.snd.toMatrix).trace.re) =
      (x.fst.toMatrix * z₁.toMatrix).trace.re + (x.snd.toMatrix * z₂.toMatrix).trace.re
    rw [h1, h2]
    simp only [z₁, z₂, Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg,
      Complex.sub_re, Complex.add_re, Complex.neg_re]
    ring
  rw [hadj]
  exact ⟨rfl, rfl⟩

private noncomputable def costVec [DecidableEq A] [DecidableEq B] : PrimalSpace A B :=
  let c₀ := Matrix.HermFrobenius.ofIsHermitian
    ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ))
    (isHermitian_real_smul_one _)
  WithLp.toLp 2 (c₀, c₀)

private lemma inner_costVec [DecidableEq A] [DecidableEq B] (x : PrimalSpace A B) :
    inner ℝ (costVec (A := A) (B := B)) x =
      (Fintype.card A : ℝ)⁻¹ * x.fst.toMatrix.trace.re +
        (Fintype.card A : ℝ)⁻¹ * x.snd.toMatrix.trace.re := by
  rw [WithLp.prod_inner_apply, Matrix.HermFrobenius.inner_eq_re_trace_mul,
    Matrix.HermFrobenius.inner_eq_re_trace_mul]
  change ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) *
      x.fst.toMatrix).trace.re +
    ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) *
      x.snd.toMatrix).trace.re = _
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private noncomputable def rhsVec [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsHPTP Φ) : DualSpace A B :=
  WithLp.toLp 2
    (Matrix.HermFrobenius.ofIsHermitian (choiOp Φ) ((isHP_iff_choiOp_isHermitian Φ).mp hΦ.isHP),
      WithLp.toLp 2 (0, 0))

private lemma inner_rhsVec [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsHPTP Φ) (y : DualSpace A B) :
    inner ℝ (rhsVec hΦ) y = (y.fst.toMatrix * choiOp Φ).trace.re := by
  rw [WithLp.prod_inner_apply, Matrix.HermFrobenius.inner_eq_re_trace_mul]
  change (choiOp Φ * y.fst.toMatrix).trace.re + inner ℝ (WithLp.toLp 2 (0, 0)) y.snd = _
  have h0 : (WithLp.toLp 2 ((0 : Matrix.HermFrobenius A), (0 : Matrix.HermFrobenius A))) = 0 := rfl
  rw [h0, inner_zero_left, add_zero, Matrix.trace_mul_comm]

private lemma mem_primalFeasible_to_primalSDP [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) {x : PrimalSpace A B}
    (hx : x ∈ (primalCone A B).primalFeasible constraintCLM (rhsVec hΦ)) :
    let p₁ := (Fintype.card A : ℝ)⁻¹ * x.fst.toMatrix.trace.re
    let p₂ := (Fintype.card A : ℝ)⁻¹ * x.snd.toMatrix.trace.re
    IsPrimalSDPFeasible Φ p₁ p₂ x.fst.toMatrix x.snd.toMatrix ∧
      p₁ + p₂ = inner ℝ (costVec (A := A) (B := B)) x := by
  rw [ProperCone.mem_primalFeasible_iff] at hx
  obtain ⟨hxK, hAx⟩ := hx
  rw [primalCone, ProperCone.mem_prodLp_iff, ProperCone.mem_hermPsdCone_iff,
    ProperCone.mem_hermPsdCone_iff] at hxK
  have hfst : x.fst - x.snd = Matrix.HermFrobenius.ofIsHermitian (choiOp Φ)
      ((isHP_iff_choiOp_isHermitian Φ).mp hΦ.isHP) := by
    have := congrArg (fun w : DualSpace A B ↦ w.fst) hAx
    simpa [constraintCLM_apply, rhsVec] using this
  have hsnd1 : partialTraceTracelessCLM x.fst = 0 := by
    have := congrArg (fun w : DualSpace A B ↦ w.snd.fst) hAx
    simpa [constraintCLM_apply, rhsVec] using this
  have hsnd2 : partialTraceTracelessCLM x.snd = 0 := by
    have := congrArg (fun w : DualSpace A B ↦ w.snd.snd) hAx
    simpa [constraintCLM_apply, rhsVec] using this
  have hdiff : choiOp Φ = x.fst.toMatrix - x.snd.toMatrix :=
    (by simpa [map_sub] using congrArg Matrix.HermFrobenius.toMatrix hfst :
      x.fst.toMatrix - x.snd.toMatrix = choiOp Φ).symm
  have hpt1 : Matrix.partialTraceRight x.fst.toMatrix =
      (((Fintype.card A : ℝ)⁻¹ * x.fst.toMatrix.trace.re : ℝ) : ℂ) • (1 : Matrix A A ℂ) := by
    have h0 : tracelessMat (Matrix.partialTraceRight x.fst.toMatrix) = 0 := by
      simpa [partialTraceTracelessCLM] using congrArg Matrix.HermFrobenius.toMatrix hsnd1
    have heq := tracelessMat_eq_zero_iff.mp h0
    rw [Matrix.trace_partialTraceRight, div_eq_inv_mul] at heq
    exact heq
  have hpt2 : Matrix.partialTraceRight x.snd.toMatrix =
      (((Fintype.card A : ℝ)⁻¹ * x.snd.toMatrix.trace.re : ℝ) : ℂ) • (1 : Matrix A A ℂ) := by
    have h0 : tracelessMat (Matrix.partialTraceRight x.snd.toMatrix) = 0 := by
      simpa [partialTraceTracelessCLM] using congrArg Matrix.HermFrobenius.toMatrix hsnd2
    have heq := tracelessMat_eq_zero_iff.mp h0
    rw [Matrix.trace_partialTraceRight, div_eq_inv_mul] at heq
    exact heq
  refine ⟨isPrimalSDPFeasible_iff.mpr ⟨hdiff, hpt1, hpt2, hxK.1, hxK.2⟩, ?_⟩
  rw [inner_costVec]

private lemma primalSDP_to_mem_primalFeasible [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ)
    {p₁ p₂ : ℝ} {J₁ J₂ : Matrix (A × B) (A × B) ℂ}
    (hP : IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂) :
    ∃ x : PrimalSpace A B,
      x ∈ (primalCone A B).primalFeasible constraintCLM (rhsVec hΦ) ∧
      x.fst.toMatrix = J₁ ∧ x.snd.toMatrix = J₂ ∧
      inner ℝ (costVec (A := A) (B := B)) x = p₁ + p₂ := by
  obtain ⟨hdiff, hpt₁, hpt₂, hJ₁, hJ₂⟩ := isPrimalSDPFeasible_iff.mp hP
  let x : PrimalSpace A B := WithLp.toLp 2
    (Matrix.HermFrobenius.ofIsHermitian J₁ hJ₁.isHermitian,
     Matrix.HermFrobenius.ofIsHermitian J₂ hJ₂.isHermitian)
  have hd : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨x, ?_, rfl, rfl, ?_⟩
  · rw [ProperCone.mem_primalFeasible_iff]
    refine ⟨?_, ?_⟩
    · rw [primalCone, ProperCone.mem_prodLp_iff, ProperCone.mem_hermPsdCone_iff,
        ProperCone.mem_hermPsdCone_iff]
      exact ⟨hJ₁, hJ₂⟩
    · apply (WithLp.equiv 2 _).injective
      refine Prod.ext ?_ ?_
      · apply Matrix.HermFrobenius.toMatrix_injective
        simpa [constraintCLM_apply, rhsVec, x, map_sub] using hdiff.symm
      · apply (WithLp.equiv 2 _).injective
        refine Prod.ext ?_ ?_
        · apply Matrix.HermFrobenius.toMatrix_injective
          change tracelessMat (Matrix.partialTraceRight J₁) = 0
          rw [hpt₁, tracelessMat_smul_one]
        · apply Matrix.HermFrobenius.toMatrix_injective
          change tracelessMat (Matrix.partialTraceRight J₂) = 0
          rw [hpt₂, tracelessMat_smul_one]
  · rw [inner_costVec]
    have htr1 : J₁.trace.re = p₁ * (Fintype.card A : ℝ) := by
      rw [← Matrix.trace_partialTraceRight, hpt₁, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have htr2 : J₂.trace.re = p₂ * (Fintype.card A : ℝ) := by
      rw [← Matrix.trace_partialTraceRight, hpt₂, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    change (Fintype.card A : ℝ)⁻¹ * J₁.trace.re + (Fintype.card A : ℝ)⁻¹ * J₂.trace.re = p₁ + p₂
    rw [htr1, htr2]
    field_simp [hd]

private lemma mem_dualFeasible_to_dualSDP [Nonempty A] [DecidableEq A] [DecidableEq B]
    {y : DualSpace A B}
    (hy : y ∈ (primalCone A B).dualFeasible constraintCLM (costVec (A := A) (B := B))) :
    let M := y.fst.toMatrix
    let K := (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix A A ℂ) -
      tracelessMat y.snd.fst.toMatrix
    let N := (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix A A ℂ) -
      tracelessMat y.snd.snd.toMatrix
    IsDualSDPFeasible M N K := by
  rw [ProperCone.mem_dualFeasible_iff] at hy
  have hself :
      ProperCone.innerDual ((primalCone A B : Set (PrimalSpace A B))) = primalCone A B := by
    simp [primalCone]
  rw [hself, primalCone, ProperCone.mem_prodLp_iff, ProperCone.mem_hermPsdCone_iff,
    ProperCone.mem_hermPsdCone_iff] at hy
  obtain ⟨h1, h2⟩ := hy
  obtain ⟨hadj1, hadj2⟩ := adjoint_constraintCLM_apply y
  let M := y.fst.toMatrix
  let K := (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix A A ℂ) -
    tracelessMat y.snd.fst.toMatrix
  let N := (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix A A ℂ) -
    tracelessMat y.snd.snd.toMatrix
  have hMK : (-M + K ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by
    have heq : -M + K ⊗ₖ (1 : Matrix B B ℂ) =
        (costVec (A := A) (B := B) - constraintCLM.adjoint y).fst.toMatrix := by
      rw [WithLp.sub_fst, map_sub, hadj1]
      change -M + K ⊗ₖ (1 : Matrix B B ℂ) =
        ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) -
          (M + tracelessMat y.snd.fst.toMatrix ⊗ₖ (1 : Matrix B B ℂ))
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [K, Matrix.kroneckerMap_apply, hi, hj] <;> ring
    rw [heq]; exact h1
  have hMN : (M + N ⊗ₖ (1 : Matrix B B ℂ)).PosSemidef := by
    have heq : M + N ⊗ₖ (1 : Matrix B B ℂ) =
        (costVec (A := A) (B := B) - constraintCLM.adjoint y).snd.toMatrix := by
      rw [WithLp.sub_snd, map_sub, hadj2]
      change M + N ⊗ₖ (1 : Matrix B B ℂ) =
        ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) -
          (-M + tracelessMat y.snd.snd.toMatrix ⊗ₖ (1 : Matrix B B ℂ))
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [N, Matrix.kroneckerMap_apply, hi, hj] <;> ring
    rw [heq]; exact h2
  have hKtr : K.trace = 1 := by
    simp [K, Matrix.trace_sub, Matrix.trace_smul,
      trace_tracelessMat y.snd.fst.isHermitian_toMatrix]
  have hNtr : N.trace = 1 := by
    simp [N, Matrix.trace_sub, Matrix.trace_smul,
      trace_tracelessMat y.snd.snd.isHermitian_toMatrix]
  exact isDualSDPFeasible_iff.mpr
    ⟨y.fst.isHermitian_toMatrix,
     (isHermitian_real_smul_one _).sub (isHermitian_tracelessMat y.snd.snd.isHermitian_toMatrix),
     (isHermitian_real_smul_one _).sub (isHermitian_tracelessMat y.snd.fst.isHermitian_toMatrix),
     hNtr, hKtr, hMN, hMK⟩

private lemma hasPrimalSlater_of_isHPTP [Nonempty A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (primalCone A B).HasPrimalSlater constraintCLM (rhsVec hΦ) := by
  classical
  obtain ⟨p₁, p₂, J₁, J₂, _, _, hJ₁, hJ₂, hdiff, hpt₁, hpt₂⟩ :=
    exists_strict_primal_sdp_of_isHPTP hΦ
  have hP : IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ :=
    isPrimalSDPFeasible_iff.mpr ⟨hdiff, hpt₁, hpt₂, hJ₁.posSemidef, hJ₂.posSemidef⟩
  obtain ⟨x, hxF, hx1, hx2, _⟩ := primalSDP_to_mem_primalFeasible hΦ hP
  rw [ProperCone.hasPrimalSlater_iff]
  refine ⟨x, ?_, (ProperCone.mem_primalFeasible_iff.mp hxF).2⟩
  rw [primalCone, ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_hermPsdCone_iff,
    ProperCone.mem_interior_hermPsdCone_iff, hx1, hx2]
  exact ⟨hJ₁, hJ₂⟩

private lemma hasDualSlater_conic [Nonempty A] [DecidableEq A] [DecidableEq B] :
    (primalCone A B).HasDualSlater constraintCLM (costVec (A := A) (B := B)) := by
  rw [ProperCone.hasDualSlater_iff]
  refine ⟨0, ?_⟩
  have hself :
      ProperCone.innerDual ((primalCone A B : Set (PrimalSpace A B))) = primalCone A B := by
    simp [primalCone]
  rw [map_zero, sub_zero, hself, primalCone, ProperCone.mem_interior_prodLp_iff,
    ProperCone.mem_interior_hermPsdCone_iff, ProperCone.mem_interior_hermPsdCone_iff]
  have hd_pos : 0 < (Fintype.card A : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hpd : ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)).PosDef := by
    have hs : (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) =
        (Fintype.card A : ℝ)⁻¹ • (1 : Matrix (A × B) (A × B) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [hs]
    exact Matrix.PosDef.one.smul hd_pos
  exact ⟨hpd, hpd⟩

end ConicSetup

/-! ### Strong SDP duality, optimal attainment, and basic bounds -/

section StrongDualityResults

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Existence of an optimal primal SDP solution `(p₁, p₂, J₁, J₂)` attaining `p₁ + p₂ = γ(Φ)`
for every HPTP map `Φ` (`eq:r-SDP-Prime`). -/
theorem exists_primal_sdp_optimal [Nonempty A] [DecidableEq A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (p₁ p₂ : ℝ) (J₁ J₂ : Matrix (A × B) (A × B) ℂ),
      IsPrimalSDPFeasible Φ p₁ p₂ J₁ J₂ ∧ p₁ + p₂ = gamma Φ := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  obtain ⟨_, _, _, x, _, hxOpt, _, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (hasPrimalSlater_of_isHPTP hΦ) (hasDualSlater_conic (A := A) (B := B))
  obtain ⟨hxF, hxMin⟩ := ProperCone.isPrimalOptimal_iff.mp hxOpt
  obtain ⟨hP, hval⟩ := mem_primalFeasible_to_primalSDP hΦ hxF
  refine ⟨_, _, x.fst.toMatrix, x.snd.toMatrix, hP, ?_⟩
  apply le_antisymm
  · rw [gamma_eq_sInf_primalSDPSet]
    refine le_csInf ⟨_, mem_primalSDPSet_iff.mpr ⟨_, _, _, _, hP, rfl⟩⟩ ?_
    intro r hr
    obtain ⟨q₁, q₂, K₁, K₂, hQ, rfl⟩ := mem_primalSDPSet_iff.mp hr
    obtain ⟨x', hx'F, _, _, hval'⟩ := primalSDP_to_mem_primalFeasible hΦ hQ
    rw [hval, ← hval']
    exact hxMin x' hx'F
  · exact gamma_le_of_isPrimalSDPFeasible hP

/-- Existence of an optimal dual SDP solution `(M, N, K)` attaining `Re Tr[M J_Φ] = γ(Φ)`
for every HPTP map `Φ` (`eq:r-SDP-Dual`). -/
theorem exists_dual_sdp_optimal [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (M : Matrix (A × B) (A × B) ℂ) (N K : Matrix A A ℂ),
      IsDualSDPFeasible M N K ∧ (M * choiOp Φ).trace.re = gamma Φ := by
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  obtain ⟨_, hdualeq, _, x, y, hxOpt, hyOpt, _⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater
      (hasPrimalSlater_of_isHPTP hΦ) (hasDualSlater_conic (A := A) (B := B))
  obtain ⟨hxF, hxEq⟩ := ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt
  obtain ⟨hyF, hyEq⟩ := ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt
  obtain ⟨hP, hvalP⟩ := mem_primalFeasible_to_primalSDP hΦ hxF
  have hD := mem_dualFeasible_to_dualSDP hyF
  have hxy : inner ℝ (rhsVec hΦ) y = inner ℝ (costVec (A := A) (B := B)) x :=
    EReal.coe_injective (by rw [← hyEq, hdualeq, hxEq])
  have hobj : (y.fst.toMatrix * choiOp Φ).trace.re =
      (Fintype.card A : ℝ)⁻¹ * x.fst.toMatrix.trace.re +
        (Fintype.card A : ℝ)⁻¹ * x.snd.toMatrix.trace.re := by
    rw [← inner_rhsVec hΦ y, hxy, ← hvalP]
  refine ⟨y.fst.toMatrix, _, _, hD, ?_⟩
  apply le_antisymm
  · exact dual_le_gamma hΦ hD
  · rw [hobj]; exact gamma_le_of_isPrimalSDPFeasible hP

/-- Nonemptiness of `dualSDPSet Φ` for every HPTP map `Φ`. -/
theorem dualSDPSet_nonempty_of_isHPTP [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    (dualSDPSet Φ).Nonempty := by
  obtain ⟨M, N, K, hD, _⟩ := exists_dual_sdp_optimal hΦ
  exact ⟨(M * choiOp Φ).trace.re, mem_dualSDPSet_iff.mpr ⟨M, N, K, hD, rfl⟩⟩

/-- Boundedness above of `dualSDPSet Φ` for every HPTP map `Φ`. -/
theorem dualSDPSet_bddAbove_of_isHPTP [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    BddAbove (dualSDPSet Φ) := by
  refine ⟨gamma Φ, ?_⟩
  intro r hr
  obtain ⟨M, N, K, hD, rfl⟩ := mem_dualSDPSet_iff.mp hr
  exact dual_le_gamma hΦ hD

/-- **Strong SDP duality** (`eq:r-SDP-Prime` = `eq:r-SDP-Dual`): `γ(Φ) = sup (dualSDPSet Φ)` for
every HPTP map `Φ`. -/
theorem gamma_eq_sSup_dualSDPSet [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    gamma Φ = sSup (dualSDPSet Φ) := by
  obtain ⟨M, N, K, hD, hval⟩ := exists_dual_sdp_optimal hΦ
  apply le_antisymm
  · rw [← hval]
    exact le_csSup (dualSDPSet_bddAbove_of_isHPTP hΦ)
      (mem_dualSDPSet_iff.mpr ⟨M, N, K, hD, rfl⟩)
  · refine csSup_le (dualSDPSet_nonempty_of_isHPTP hΦ) ?_
    intro r hr
    obtain ⟨M', N', K', hD', rfl⟩ := mem_dualSDPSet_iff.mp hr
    exact dual_le_gamma hΦ hD'

/-- **Strong SDP duality** for the inequality-constrained dual SDP (`eq:r-SDP-Dual-inequality`). -/
theorem gamma_eq_sSup_dualSDPIneqSet [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    gamma Φ = sSup (dualSDPIneqSet Φ) := by
  rw [dualSDPIneqSet_eq_dualSDPSet, gamma_eq_sSup_dualSDPSet hΦ]

/-- Strong dual SDP characterization of physical implementability (`eq:r-SDP-Dual`):
`ν(Φ) = log₂ sup (dualSDPSet Φ)`. -/
theorem nu_eq_logb_sSup_dualSDPSet [Nonempty A] [DecidableEq A] [DecidableEq B]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    nu Φ = Real.logb 2 (sSup (dualSDPSet Φ)) := by
  rw [nu_def, gamma_eq_sSup_dualSDPSet hΦ]

/-- Optimal two-CPTP decomposition attaining `η₁ + η₂ = γ(Φ)` (attaining the minimum in Theorem 3,
`eq:N2`). -/
theorem exists_optimal_two_cptp_decomp [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (η₁ η₂ : ℝ) (O₁ O₂ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
      0 ≤ η₁ ∧ 0 ≤ η₂ ∧ IsCPTP O₁ ∧ IsCPTP O₂ ∧
      Φ = (η₁ : ℂ) • O₁ - (η₂ : ℂ) • O₂ ∧ η₁ + η₂ = gamma Φ := by
  classical
  have : Nonempty B := nonempty_codomain_of_isTP hΦ.isTP
  obtain ⟨p₁, p₂, J₁, J₂, hP, hsum⟩ := exists_primal_sdp_optimal hΦ
  have hmem : p₁ + p₂ ∈ twoChannelCostSet Φ := by
    rw [← primalSDPSet_eq_twoChannelCostSet]
    exact mem_primalSDPSet_iff.mpr ⟨p₁, p₂, J₁, J₂, hP, rfl⟩
  obtain ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, hηsum⟩ := mem_twoChannelCostSet_iff.mp hmem
  exact ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, hηsum.symm.trans hsum⟩

/-- Optimal finite quasiprobability decomposition attaining `∑ |ηᵢ| = γ(Φ)` (attaining the minimum
in `eq:implementability`). -/
theorem exists_optimal_quasiprob_decomp [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    ∃ (k : ℕ) (η : Fin k → ℝ) (O : Fin k → Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
      (∀ i, IsCPTP (O i)) ∧ Φ = ∑ i, (η i : ℂ) • O i ∧ ∑ i, |η i| = gamma Φ := by
  obtain ⟨η₁, η₂, O₁, O₂, hη₁, hη₂, hO₁, hO₂, hdecomp, hsum⟩ :=
    exists_optimal_two_cptp_decomp hΦ
  refine ⟨2, ![η₁, -η₂], ![O₁, O₂], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
    exact hdecomp
  · simp [Fin.sum_univ_two, abs_of_nonneg hη₁, abs_of_nonneg hη₂, hsum]

/-- For every HPTP map `Φ` on a nonempty input system, `0 ≤ ν(Φ)`. -/
theorem nu_nonneg_of_isHPTP [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsHPTP Φ) :
    0 ≤ nu Φ := by
  rw [nu_def]
  exact Real.logb_nonneg one_lt_two (one_le_gamma_of_isHPTP hΦ)

end StrongDualityResults

end Papers.arxiv_2012_10959
