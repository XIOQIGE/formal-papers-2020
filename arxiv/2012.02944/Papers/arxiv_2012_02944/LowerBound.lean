module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Lvzhou Li, "Query complexity
   of unitary operation discrimination", arXiv:2012.02944, https://arxiv.org/abs/2012.02944,
   DOI: https://doi.org/10.1016/j.physa.2022.127863. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02944.UnitaryFidelity
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Lower Bounds on Query Complexity of Unitary Operation Discrimination

Formalizes Section 3 (*Lower bound on query complexity*, Lemmas 1–3, Theorem 1, Eqs. (19)–(23),
and Remark 1) of Xiaowei Huang and Lvzhou Li, *Query complexity of unitary operation
discrimination* (`arXiv:2012.02944`), together with concrete non-degenerate witnesses and the
sharpness counterexample for bounded-error discrimination at `ε > 1/2`:

- `norm_inner_finalState_le_of_boundedError` and `norm_inner_finalState_le_of_oneSidedError`:
  Lemma 1.
- `traceDistStep_zero`, `traceDistStep_succ_le`, and `traceDistStep_final_le`:
  Lemma 2 and its telescoped `T`-step bound.
- `two_mul_sqrt_le_traceDistStep_final_of_boundedError` and
  `two_mul_sqrt_le_traceDistStep_final_of_oneSidedError`: Lemma 3.
- `sqrt_div_le_queries_of_boundedError` and `sqrt_div_le_queries_of_oneSidedError`:
  fidelity-form lower bounds (Eq. (19)).
- `query_lower_bound_boundedError`, `query_lower_bound_boundedError_of_lt_half`,
  `discriminatedBoundedError_query_lower_bound`, `query_lower_bound_oneSidedError`,
  `query_lower_bound_oneSidedError_of_lt_one`, and
  `discriminatedOneSidedError_query_lower_bound`: Theorem 1.
- `query_lower_bound_perfect_boundedError` and `query_lower_bound_perfect_oneSidedError`:
  Remark 1 (`ε = 0`).
- `counterexample_boundedError_gt_half`: proves that for every `ε ∈ (1/2, 1]`, Lemma 1(i),
  Lemma 3(i), and Theorem 1(i) fail without the hypothesis `ε ≤ 1/2`.
- `nonvacuity_witness_phaseGate`: concrete 2-qubit-dimension witness (`I₂` vs phase gate
  `diag(1, i)`, `Θ = π/2`, `T = 2`, `ε = 0`) inhabiting all hypotheses of Theorem 1(i)–(ii)
  and attaining the integer bound `⌈2 / (π/2)⌉ = 2` with equality.
-/

public section

namespace Papers.arxiv_2012_02944

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section Lemma1

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Any bounded-error discrimination error parameter `ε` is nonnegative. -/
theorem boundedError_nonneg {T : ℕ} {P : QueryProcedure ι κ T} {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hdisc : P.DiscriminatesBoundedError U₁ U₂ ε) :
    0 ≤ ε := by
  obtain ⟨M, h₁, _⟩ := (P.discriminatesBoundedError_iff U₁ U₂ ε).mp hdisc
  have hsum := M.sum_prob (P.finalState U₁)
  rw [Fintype.sum_bool, P.norm_finalState hU₁, one_pow] at hsum
  have hnn := M.prob_nonneg (P.finalState U₁) true
  linarith

/-- Any one-sided error discrimination parameter `ε` is nonnegative. -/
theorem oneSidedError_nonneg {T : ℕ} {P : QueryProcedure ι κ T} {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ ε) :
    0 ≤ ε := by
  obtain ⟨M, _, _, h₁₀, _⟩ := (P.discriminatesOneSidedError_iff U₁ U₂ ε).mp hdisc
  exact (M.prob_nonneg (P.finalState U₁) 0).trans h₁₀

/-- **Lemma 1(i)** (`\label{Lm1}`, `main.tex:241-263`): if a `T`-query procedure discriminates
`U₁` and `U₂` with bounded error `ε ≤ 1/2`, then `|⟨Φ₁ | Φ₂⟩| ≤ 2 √(ε(1 - ε))`. -/
theorem norm_inner_finalState_le_of_boundedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesBoundedError U₁ U₂ ε) (hε : ε ≤ 1 / 2) :
    ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
  have hε0 : 0 ≤ ε := boundedError_nonneg hU₁ hdisc
  obtain ⟨M, h₁, h₂⟩ := (P.discriminatesBoundedError_iff U₁ U₂ ε).mp hdisc
  have hΦ₁ : ‖P.finalState U₁‖ = 1 := P.norm_finalState hU₁
  have hΦ₂ : ‖P.finalState U₂‖ = 1 := P.norm_finalState hU₂
  have hhel := helstrom_success_le M (isDensityMatrix_pureState hΦ₁) (isDensityMatrix_pureState hΦ₂)
  rw [POVM.densityProb_pureState, POVM.densityProb_pureState] at hhel
  have htd : traceDistance (pureState (P.finalState U₁)) (pureState (P.finalState U₂)) =
      Real.sqrt (1 - ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2) := by
    have h2 := pureStateTraceDist_eq_two_mul_traceDistance (P.finalState U₁) (P.finalState U₂)
    rw [pureStateTraceDist_eq_two_mul_sqrt_one_sub_norm_inner_sq hΦ₁ hΦ₂] at h2
    linarith
  rw [htd] at hhel
  have hlin : 1 - 2 * ε ≤ Real.sqrt (1 - ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2) := by
    linarith
  have hcs : ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ≤ 1 := by
    calc ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖
        ≤ ‖P.finalState U₁‖ * ‖P.finalState U₂‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hΦ₁, hΦ₂, mul_one]
  have hrad : 0 ≤ 1 - ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2 := by
    nlinarith [norm_nonneg (inner ℂ (P.finalState U₁) (P.finalState U₂))]
  have hsq : (1 - 2 * ε) ^ 2 ≤ 1 - ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2 := by
    rw [← Real.sq_sqrt hrad]
    exact pow_le_pow_left₀ (by linarith) hlin 2
  have hprod : 0 ≤ ε * (1 - ε) := by nlinarith
  have hsq2 : ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2 ≤
      (2 * Real.sqrt (ε * (1 - ε))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod]
    linarith
  nlinarith [norm_nonneg (inner ℂ (P.finalState U₁) (P.finalState U₂)),
    Real.sqrt_nonneg (ε * (1 - ε))]

private lemma norm_star_dotProduct_mulVec_le_of_posSemidef {α : Type*} [Fintype α]
    {E : Matrix α α ℂ} (hE : E.PosSemidef) (φ ψ : EuclideanSpace ℂ α) :
    ‖star φ.ofLp ⬝ᵥ (E *ᵥ ψ.ofLp)‖ ≤
      Real.sqrt (star φ.ofLp ⬝ᵥ (E *ᵥ φ.ofLp)).re *
        Real.sqrt (star ψ.ofLp ⬝ᵥ (E *ᵥ ψ.ofLp)).re := by
  classical
  let R : Matrix α α ℂ := CFC.sqrt E
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)
  have hRR : Rᴴ * R = E := by
    rw [hR_psd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self E hE.nonneg
  let u : EuclideanSpace ℂ α := R.toEuclideanLin φ
  let v : EuclideanSpace ℂ α := R.toEuclideanLin ψ
  have huv : inner ℂ u v = star φ.ofLp ⬝ᵥ (E *ᵥ ψ.ofLp) := by
    dsimp only [u, v]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : Rᴴ.toEuclideanLin (R.toEuclideanLin ψ) = E.toEuclideanLin ψ := by
      change Matrix.toLpLin 2 2 Rᴴ (Matrix.toLpLin 2 2 R ψ) = Matrix.toLpLin 2 2 E ψ
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hRR]
    rw [hcomp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hu_sq : ‖u‖ ^ 2 = (star φ.ofLp ⬝ᵥ (E *ᵥ φ.ofLp)).re := by
    have h1 := Matrix.norm_toLp_mulVec_sq_eq R φ
    rw [hRR] at h1
    exact h1
  have hv_sq : ‖v‖ ^ 2 = (star ψ.ofLp ⬝ᵥ (E *ᵥ ψ.ofLp)).re := by
    have h1 := Matrix.norm_toLp_mulVec_sq_eq R ψ
    rw [hRR] at h1
    exact h1
  have hu : ‖u‖ = Real.sqrt (star φ.ofLp ⬝ᵥ (E *ᵥ φ.ofLp)).re := by
    rw [← hu_sq, Real.sqrt_sq (norm_nonneg u)]
  have hv : ‖v‖ = Real.sqrt (star ψ.ofLp ⬝ᵥ (E *ᵥ ψ.ofLp)).re := by
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]
  rw [← huv, ← hu, ← hv]
  exact norm_inner_le_norm u v

/-- **Lemma 1(ii)** (`\label{Lm1}`, `main.tex:242-243,264-272`): if a `T`-query procedure
discriminates `U₁` and `U₂` with one-sided error `ε`, then `|⟨Φ₁ | Φ₂⟩| ≤ ε`. -/
theorem norm_inner_finalState_le_of_oneSidedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ ε) :
    ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ≤ ε := by
  have hε0 : 0 ≤ ε := oneSidedError_nonneg hdisc
  obtain ⟨M, h₂₁, h₁₂, h₁₀, h₂₀⟩ := (P.discriminatesOneSidedError_iff U₁ U₂ ε).mp hdisc
  let Φ₁ := P.finalState U₁
  let Φ₂ := P.finalState U₂
  have hdecomp : inner ℂ Φ₁ Φ₂ = ∑ a : Fin 3, star Φ₁.ofLp ⬝ᵥ (M.effect a *ᵥ Φ₂.ofLp) := by
    calc inner ℂ Φ₁ Φ₂
        = star Φ₁.ofLp ⬝ᵥ ((1 : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ Φ₂.ofLp) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.one_mulVec]
      _ = star Φ₁.ofLp ⬝ᵥ ((∑ a : Fin 3, M.effect a) *ᵥ Φ₂.ofLp) := by rw [M.sum_effect]
      _ = ∑ a : Fin 3, star Φ₁.ofLp ⬝ᵥ (M.effect a *ᵥ Φ₂.ofLp) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
  have hbound : ∀ a : Fin 3,
      ‖star Φ₁.ofLp ⬝ᵥ (M.effect a *ᵥ Φ₂.ofLp)‖ ≤
        Real.sqrt (M.prob Φ₁ a) * Real.sqrt (M.prob Φ₂ a) := fun a =>
    norm_star_dotProduct_mulVec_le_of_posSemidef (M.posSemidef a) Φ₁ Φ₂
  have h1 : ‖star Φ₁.ofLp ⬝ᵥ (M.effect 1 *ᵥ Φ₂.ofLp)‖ = 0 := by
    have hb := hbound 1
    rw [h₂₁, Real.sqrt_zero, mul_zero] at hb
    exact le_antisymm hb (norm_nonneg _)
  have h2 : ‖star Φ₁.ofLp ⬝ᵥ (M.effect 2 *ᵥ Φ₂.ofLp)‖ = 0 := by
    have hb := hbound 2
    rw [h₁₂, Real.sqrt_zero, zero_mul] at hb
    exact le_antisymm hb (norm_nonneg _)
  have h0 : ‖star Φ₁.ofLp ⬝ᵥ (M.effect 0 *ᵥ Φ₂.ofLp)‖ ≤ ε := by
    calc ‖star Φ₁.ofLp ⬝ᵥ (M.effect 0 *ᵥ Φ₂.ofLp)‖
        ≤ Real.sqrt (M.prob Φ₁ 0) * Real.sqrt (M.prob Φ₂ 0) := hbound 0
      _ ≤ Real.sqrt ε * Real.sqrt ε :=
          mul_le_mul (Real.sqrt_le_sqrt h₁₀) (Real.sqrt_le_sqrt h₂₀)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ε := Real.mul_self_sqrt hε0
  calc ‖inner ℂ Φ₁ Φ₂‖
      = ‖∑ a : Fin 3, star Φ₁.ofLp ⬝ᵥ (M.effect a *ᵥ Φ₂.ofLp)‖ := by rw [hdecomp]
    _ ≤ ∑ a : Fin 3, ‖star Φ₁.ofLp ⬝ᵥ (M.effect a *ᵥ Φ₂.ofLp)‖ := norm_sum_le _ _
    _ = ‖star Φ₁.ofLp ⬝ᵥ (M.effect 0 *ᵥ Φ₂.ofLp)‖ +
        ‖star Φ₁.ofLp ⬝ᵥ (M.effect 1 *ᵥ Φ₂.ofLp)‖ +
        ‖star Φ₁.ofLp ⬝ᵥ (M.effect 2 *ᵥ Φ₂.ofLp)‖ := Fin.sum_univ_three _
    _ ≤ ε := by linarith

end Lemma1

section Lemma2And3

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Lemma 2**, base case (`\label{Lm2}`, `main.tex:285`): `D₀ = 0`. -/
@[simp]
theorem traceDistStep_zero {T : ℕ} (P : QueryProcedure ι κ T) (U₁ U₂ : Matrix ι ι ℂ) :
    P.traceDistStep U₁ U₂ 0 = 0 := by
  simp only [QueryProcedure.traceDistStep_eq_pureStateTraceDist, QueryProcedure.stateAt_zero,
    pureStateTraceDist_self]

/-- **Lemma 2**, inductive step (`\label{Lm2}`, `main.tex:285-299`):
`D_{k+1} ≤ D_k + 2 √(1 - F²(U₁, U₂))` for every `k ∈ {0, ..., T - 1}`. -/
theorem traceDistStep_succ_le {T : ℕ} (P : QueryProcedure ι κ T)
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (k : Fin T) :
    P.traceDistStep U₁ U₂ k.succ ≤
      P.traceDistStep U₁ U₂ k.castSucc + 2 * Real.sqrt (1 - unitaryFidelity U₁ U₂ ^ 2) := by
  have hne_prod : Nonempty (ι × κ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : P.initState = 0 := Subsingleton.elim _ _
    have hn := P.norm_initState
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have : Nonempty ι := ⟨(Classical.arbitrary (ι × κ)).1⟩
  let φ₁ := P.stateAt U₁ k.castSucc
  let φ₂ := P.stateAt U₂ k.castSucc
  let A₁ : Matrix (ι × κ) (ι × κ) ℂ := U₁ ⊗ₖ (1 : Matrix κ κ ℂ)
  let A₂ : Matrix (ι × κ) (ι × κ) ℂ := U₂ ⊗ₖ (1 : Matrix κ κ ℂ)
  have hA₁ : A₁ ∈ unitaryGroup (ι × κ) ℂ := kronecker_one_mem_unitaryGroup hU₁
  have hA₂ : A₂ ∈ unitaryGroup (ι × κ) ℂ := kronecker_one_mem_unitaryGroup hU₂
  have hφ₂_norm : ‖φ₂‖ = 1 := P.norm_stateAt hU₂ k.castSucc
  have hstep : P.traceDistStep U₁ U₂ k.succ ≤
      P.traceDistStep U₁ U₂ k.castSucc +
        pureStateTraceDist (A₁.toEuclideanLin φ₂) (A₂.toEuclideanLin φ₂) := by
    calc P.traceDistStep U₁ U₂ k.succ
        = pureStateTraceDist ((P.auxUnitary k.succ).toEuclideanLin (A₁.toEuclideanLin φ₁))
            ((P.auxUnitary k.succ).toEuclideanLin (A₂.toEuclideanLin φ₂)) := by
          rw [QueryProcedure.traceDistStep_eq_pureStateTraceDist, QueryProcedure.stateAt_succ,
            QueryProcedure.stateAt_succ]
      _ = pureStateTraceDist (A₁.toEuclideanLin φ₁) (A₂.toEuclideanLin φ₂) :=
          pureStateTraceDist_unitary_mul (P.unitary_auxUnitary k.succ) _ _
      _ ≤ pureStateTraceDist (A₁.toEuclideanLin φ₁) (A₁.toEuclideanLin φ₂) +
            pureStateTraceDist (A₁.toEuclideanLin φ₂) (A₂.toEuclideanLin φ₂) :=
          pureStateTraceDist_triangle _ _ _
      _ = P.traceDistStep U₁ U₂ k.castSucc +
            pureStateTraceDist (A₁.toEuclideanLin φ₂) (A₂.toEuclideanLin φ₂) := by
          rw [pureStateTraceDist_unitary_mul hA₁,
            QueryProcedure.traceDistStep_eq_pureStateTraceDist]
  have hinner_eq : inner ℂ (A₁.toEuclideanLin φ₂) (A₂.toEuclideanLin φ₂) =
      inner ℂ φ₂ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin φ₂) := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : A₁ᴴ.toEuclideanLin (A₂.toEuclideanLin φ₂) =
        ((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin φ₂ := by
      change Matrix.toLpLin 2 2 A₁ᴴ (Matrix.toLpLin 2 2 A₂ φ₂) = _
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
      have hmul : A₁ᴴ * A₂ = (U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ) := by
        dsimp only [A₁, A₂]
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
      rw [hmul]
    rw [hcomp]
  have hdist_eq : pureStateTraceDist (A₁.toEuclideanLin φ₂) (A₂.toEuclideanLin φ₂) =
      2 * Real.sqrt
        (1 - ‖inner ℂ φ₂ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin φ₂)‖ ^ 2) := by
    rw [pureStateTraceDist_eq_two_mul_sqrt_one_sub_norm_inner_sq
      (by rw [norm_toEuclideanLin_of_mem_unitaryGroup hA₁, hφ₂_norm])
      (by rw [norm_toEuclideanLin_of_mem_unitaryGroup hA₂, hφ₂_norm]), hinner_eq]
  have hfid_le : unitaryFidelity U₁ U₂ ≤
      ‖inner ℂ φ₂ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin φ₂)‖ :=
    unitaryFidelity_le_norm_inner_kronecker_one hU₁ hU₂ hφ₂_norm
  have hfid_sq : unitaryFidelity U₁ U₂ ^ 2 ≤
      ‖inner ℂ φ₂ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin φ₂)‖ ^ 2 :=
    pow_le_pow_left₀ (unitaryFidelity_nonneg hU₁ hU₂) hfid_le 2
  have hsqrt_le :
      Real.sqrt (1 - ‖inner ℂ φ₂ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin φ₂)‖ ^ 2) ≤
        Real.sqrt (1 - unitaryFidelity U₁ U₂ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Telescoped **Lemma 2** (`main.tex:322-325`): `D_k ≤ 2 k √(1 - F²(U₁, U₂))` for all `k ≤ T`. -/
theorem traceDistStep_le_mul {T : ℕ} (P : QueryProcedure ι κ T)
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (k : Fin (T + 1)) :
    P.traceDistStep U₁ U₂ k ≤ 2 * (k.val : ℝ) * Real.sqrt (1 - unitaryFidelity U₁ U₂ ^ 2) := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro j ih
    have hstep := traceDistStep_succ_le P hU₁ hU₂ j
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

/-- Final-step telescoped **Lemma 2**: `D_T ≤ 2 T √(1 - F²(U₁, U₂))`. -/
theorem traceDistStep_final_le {T : ℕ} (P : QueryProcedure ι κ T)
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    P.traceDistStep U₁ U₂ (Fin.last T) ≤
      2 * (T : ℝ) * Real.sqrt (1 - unitaryFidelity U₁ U₂ ^ 2) := by
  simpa only [Fin.val_last] using traceDistStep_le_mul P hU₁ hU₂ (Fin.last T)

/-- **Lemma 3(i)** (`\label{Lm3}`, `main.tex:300-310`): if `U₁, U₂` are discriminated with
bounded error `ε ≤ 1/2` using `T` queries, then `D_T ≥ 2 √(1 - 4ε(1 - ε))`. -/
theorem two_mul_sqrt_le_traceDistStep_final_of_boundedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesBoundedError U₁ U₂ ε) (hε : ε ≤ 1 / 2) :
    2 * Real.sqrt (1 - 4 * ε * (1 - ε)) ≤ P.traceDistStep U₁ U₂ (Fin.last T) := by
  have hε0 : 0 ≤ ε := boundedError_nonneg hU₁ hdisc
  have hlm1 := norm_inner_finalState_le_of_boundedError hU₁ hU₂ hdisc hε
  have hprod : 0 ≤ ε * (1 - ε) := by nlinarith
  have hsq : ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2 ≤ 4 * ε * (1 - ε) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hlm1 2
    rw [mul_pow, Real.sq_sqrt hprod] at h1
    linarith
  rw [QueryProcedure.traceDistStep_last,
    pureStateTraceDist_eq_two_mul_sqrt_one_sub_norm_inner_sq
      (P.norm_finalState hU₁) (P.norm_finalState hU₂)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

/-- **Lemma 3(ii)** (`\label{Lm3}`, `main.tex:300-310`): if `U₁, U₂` are discriminated with
one-sided error `ε ≤ 1` using `T` queries, then `D_T ≥ 2 √(1 - ε²)`. -/
theorem two_mul_sqrt_le_traceDistStep_final_of_oneSidedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ ε) (hε : ε ≤ 1) :
    2 * Real.sqrt (1 - ε ^ 2) ≤ P.traceDistStep U₁ U₂ (Fin.last T) := by
  have hε0 : 0 ≤ ε := oneSidedError_nonneg hdisc
  have hlm1 := norm_inner_finalState_le_of_oneSidedError hdisc
  have hrad_eps : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have hsq : ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlm1 2
  rw [QueryProcedure.traceDistStep_last,
    pureStateTraceDist_eq_two_mul_sqrt_one_sub_norm_inner_sq
      (P.norm_finalState hU₁) (P.norm_finalState hU₂)]
  have hrad_in : 0 ≤ 1 - ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2 := by linarith
  have hsq_goal : (Real.sqrt (1 - ε ^ 2)) ^ 2 ≤
      (Real.sqrt (1 - ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hrad_eps, Real.sq_sqrt hrad_in]
    linarith
  nlinarith [Real.sqrt_nonneg (1 - ε ^ 2),
    Real.sqrt_nonneg (1 - ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ^ 2)]

end Lemma2And3

section Theorem1

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma nonempty_of_queryProcedure {T : ℕ} (P : QueryProcedure ι κ T) : Nonempty ι := by
  have hne_prod : Nonempty (ι × κ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : P.initState = 0 := Subsingleton.elim _ _
    have hn := P.norm_initState
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact ⟨(Classical.arbitrary (ι × κ)).1⟩

/-- Intermediate fidelity bound Eq. (19) (`\label{T1}`, `main.tex:332`), bounded-error case:
`√((1 - 4ε(1 - ε)) / (1 - F²(U₁, U₂))) ≤ T`. -/
theorem sqrt_div_le_queries_of_boundedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesBoundedError U₁ U₂ ε) (hε : ε ≤ 1 / 2)
    (hF : unitaryFidelity U₁ U₂ < 1) :
    Real.sqrt ((1 - 4 * ε * (1 - ε)) / (1 - unitaryFidelity U₁ U₂ ^ 2)) ≤ (T : ℝ) := by
  have : Nonempty ι := nonempty_of_queryProcedure P
  have hF0 : 0 ≤ unitaryFidelity U₁ U₂ := unitaryFidelity_nonneg hU₁ hU₂
  have hden : 0 < 1 - unitaryFidelity U₁ U₂ ^ 2 := by nlinarith
  have hnum : 0 ≤ 1 - 4 * ε * (1 - ε) := by nlinarith
  have h1 := two_mul_sqrt_le_traceDistStep_final_of_boundedError hU₁ hU₂ hdisc hε
  have h2 := traceDistStep_final_le P hU₁ hU₂
  rw [Real.sqrt_div hnum, div_le_iff₀ (Real.sqrt_pos.mpr hden)]
  linarith

/-- Intermediate fidelity bound Eq. (19), one-sided error case:
`√((1 - ε²) / (1 - F²(U₁, U₂))) ≤ T`. -/
theorem sqrt_div_le_queries_of_oneSidedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ ε) (hε : ε ≤ 1)
    (hF : unitaryFidelity U₁ U₂ < 1) :
    Real.sqrt ((1 - ε ^ 2) / (1 - unitaryFidelity U₁ U₂ ^ 2)) ≤ (T : ℝ) := by
  have : Nonempty ι := nonempty_of_queryProcedure P
  have hε0 : 0 ≤ ε := oneSidedError_nonneg hdisc
  have hF0 : 0 ≤ unitaryFidelity U₁ U₂ := unitaryFidelity_nonneg hU₁ hU₂
  have hden : 0 < 1 - unitaryFidelity U₁ U₂ ^ 2 := by nlinarith
  have hnum : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have h1 := two_mul_sqrt_le_traceDistStep_final_of_oneSidedError hU₁ hU₂ hdisc hε
  have h2 := traceDistStep_final_le P hU₁ hU₂
  rw [Real.sqrt_div hnum, div_le_iff₀ (Real.sqrt_pos.mpr hden)]
  linarith

/-- If `U₁` and `U₂` are discriminated with bounded error `ε < 1/2`, then `Θ(U₁† U₂) > 0`
(they cannot differ solely by a global phase). -/
theorem eigenArcLength_pos_of_boundedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesBoundedError U₁ U₂ ε) (hε : ε < 1 / 2) :
    0 < eigenArcLength (U₁ᴴ * U₂) := by
  have : Nonempty ι := nonempty_of_queryProcedure P
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hΘ0 : 0 ≤ eigenArcLength (U₁ᴴ * U₂) := eigenArcLength_nonneg hW
  have h1 := two_mul_sqrt_le_traceDistStep_final_of_boundedError hU₁ hU₂ hdisc hε.le
  have h2 := traceDistStep_final_le P hU₁ hU₂
  have h3 := sqrt_one_sub_unitaryFidelity_sq_le_half_eigenArcLength hU₁ hU₂
  have hpos : 0 < 1 - 4 * ε * (1 - ε) := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * ε * (1 - ε)) := Real.sqrt_pos.mpr hpos
  have hprod : 0 < (T : ℝ) * eigenArcLength (U₁ᴴ * U₂) := by
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  by_contra hle
  push Not at hle
  have h0 : eigenArcLength (U₁ᴴ * U₂) = 0 := le_antisymm hle hΘ0
  rw [h0, mul_zero] at hprod
  exact lt_irrefl 0 hprod

/-- If `U₁` and `U₂` are discriminated with one-sided error `ε < 1`, then `Θ(U₁† U₂) > 0`. -/
theorem eigenArcLength_pos_of_oneSidedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ ε) (hε : ε < 1) :
    0 < eigenArcLength (U₁ᴴ * U₂) := by
  have : Nonempty ι := nonempty_of_queryProcedure P
  have hε0 : 0 ≤ ε := oneSidedError_nonneg hdisc
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hΘ0 : 0 ≤ eigenArcLength (U₁ᴴ * U₂) := eigenArcLength_nonneg hW
  have h1 := two_mul_sqrt_le_traceDistStep_final_of_oneSidedError hU₁ hU₂ hdisc hε.le
  have h2 := traceDistStep_final_le P hU₁ hU₂
  have h3 := sqrt_one_sub_unitaryFidelity_sq_le_half_eigenArcLength hU₁ hU₂
  have hpos : 0 < 1 - ε ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hprod : 0 < (T : ℝ) * eigenArcLength (U₁ᴴ * U₂) := by
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    nlinarith
  by_contra hle
  push Not at hle
  have h0 : eigenArcLength (U₁ᴴ * U₂) = 0 := le_antisymm hle hΘ0
  rw [h0, mul_zero] at hprod
  exact lt_irrefl 0 hprod

/-- **Theorem 1(i)** (`\label{Thm1}`, `main.tex:313-319`): if a `T`-query procedure discriminates
`U₁` and `U₂` with bounded error `ε ≤ 1/2` (and `Θ(U₁† U₂) > 0`), then
`T ≥ ⌈2 √(1 - 4ε(1 - ε)) / Θ(U₁† U₂)⌉`. -/
theorem query_lower_bound_boundedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesBoundedError U₁ U₂ ε) (hε : ε ≤ 1 / 2)
    (hΘ : 0 < eigenArcLength (U₁ᴴ * U₂)) :
    Nat.ceil (2 * Real.sqrt (1 - 4 * ε * (1 - ε)) / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  have : Nonempty ι := nonempty_of_queryProcedure P
  rw [Nat.ceil_le, div_le_iff₀ hΘ]
  have h1 := two_mul_sqrt_le_traceDistStep_final_of_boundedError hU₁ hU₂ hdisc hε
  have h2 := traceDistStep_final_le P hU₁ hU₂
  have h3 := sqrt_one_sub_unitaryFidelity_sq_le_half_eigenArcLength hU₁ hU₂
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

/-- **Theorem 1(i)** for nontrivial error `ε < 1/2`: `Θ(U₁† U₂) > 0` is deduced automatically. -/
theorem query_lower_bound_boundedError_of_lt_half {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesBoundedError U₁ U₂ ε) (hε : ε < 1 / 2) :
    Nat.ceil (2 * Real.sqrt (1 - 4 * ε * (1 - ε)) / eigenArcLength (U₁ᴴ * U₂)) ≤ T :=
  query_lower_bound_boundedError hU₁ hU₂ hdisc hε.le
    (eigenArcLength_pos_of_boundedError hU₁ hU₂ hdisc hε)

/-- **Theorem 1(i)** (existential Definition 1 form). -/
theorem discriminatedBoundedError_query_lower_bound {T : ℕ} {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : DiscriminatedBoundedError U₁ U₂ T ε) (hε : ε ≤ 1 / 2)
    (hΘ : 0 < eigenArcLength (U₁ᴴ * U₂)) :
    Nat.ceil (2 * Real.sqrt (1 - 4 * ε * (1 - ε)) / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  obtain ⟨_, P, hP⟩ := (discriminatedBoundedError_iff U₁ U₂ T ε).mp hdisc
  exact query_lower_bound_boundedError hU₁ hU₂ hP hε hΘ

/-- **Theorem 1(i)** (existential Definition 1 form for `ε < 1/2`, deriving `Θ(U₁† U₂) > 0`). -/
theorem discriminatedBoundedError_query_lower_bound_of_lt_half {T : ℕ}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : DiscriminatedBoundedError U₁ U₂ T ε) (hε : ε < 1 / 2) :
    Nat.ceil (2 * Real.sqrt (1 - 4 * ε * (1 - ε)) / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  obtain ⟨_, P, hP⟩ := (discriminatedBoundedError_iff U₁ U₂ T ε).mp hdisc
  exact query_lower_bound_boundedError_of_lt_half hU₁ hU₂ hP hε

/-- **Theorem 1(ii)** (`\label{Thm1}`, `main.tex:313-319`): if a `T`-query procedure discriminates
`U₁` and `U₂` with one-sided error `ε ≤ 1` (and `Θ(U₁† U₂) > 0`), then
`T ≥ ⌈2 √(1 - ε²) / Θ(U₁† U₂)⌉`. -/
theorem query_lower_bound_oneSidedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ ε) (hε : ε ≤ 1)
    (hΘ : 0 < eigenArcLength (U₁ᴴ * U₂)) :
    Nat.ceil (2 * Real.sqrt (1 - ε ^ 2) / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  have : Nonempty ι := nonempty_of_queryProcedure P
  rw [Nat.ceil_le, div_le_iff₀ hΘ]
  have h1 := two_mul_sqrt_le_traceDistStep_final_of_oneSidedError hU₁ hU₂ hdisc hε
  have h2 := traceDistStep_final_le P hU₁ hU₂
  have h3 := sqrt_one_sub_unitaryFidelity_sq_le_half_eigenArcLength hU₁ hU₂
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

/-- **Theorem 1(ii)** for nontrivial error `ε < 1`: `Θ(U₁† U₂) > 0` is deduced automatically. -/
theorem query_lower_bound_oneSidedError_of_lt_one {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ ε) (hε : ε < 1) :
    Nat.ceil (2 * Real.sqrt (1 - ε ^ 2) / eigenArcLength (U₁ᴴ * U₂)) ≤ T :=
  query_lower_bound_oneSidedError hU₁ hU₂ hdisc hε.le
    (eigenArcLength_pos_of_oneSidedError hU₁ hU₂ hdisc hε)

/-- **Theorem 1(ii)** (existential Definition 1 form). -/
theorem discriminatedOneSidedError_query_lower_bound {T : ℕ} {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : DiscriminatedOneSidedError U₁ U₂ T ε) (hε : ε ≤ 1)
    (hΘ : 0 < eigenArcLength (U₁ᴴ * U₂)) :
    Nat.ceil (2 * Real.sqrt (1 - ε ^ 2) / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  obtain ⟨_, P, hP⟩ := (discriminatedOneSidedError_iff U₁ U₂ T ε).mp hdisc
  exact query_lower_bound_oneSidedError hU₁ hU₂ hP hε hΘ

/-- **Theorem 1(ii)** (existential Definition 1 form for `ε < 1`, deriving `Θ(U₁† U₂) > 0`). -/
theorem discriminatedOneSidedError_query_lower_bound_of_lt_one {T : ℕ}
    {U₁ U₂ : Matrix ι ι ℂ} {ε : ℝ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : DiscriminatedOneSidedError U₁ U₂ T ε) (hε : ε < 1) :
    Nat.ceil (2 * Real.sqrt (1 - ε ^ 2) / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  obtain ⟨_, P, hP⟩ := (discriminatedOneSidedError_iff U₁ U₂ T ε).mp hdisc
  exact query_lower_bound_oneSidedError_of_lt_one hU₁ hU₂ hP hε

/-- **Remark 1** (`main.tex:345-347`), bounded-error perfect discrimination (`ε = 0`):
`T ≥ ⌈2 / Θ(U₁† U₂)⌉`. -/
theorem query_lower_bound_perfect_boundedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesBoundedError U₁ U₂ 0) :
    Nat.ceil (2 / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  have h := query_lower_bound_boundedError_of_lt_half hU₁ hU₂ hdisc (by norm_num)
  simpa using h

/-- **Remark 1** (`main.tex:345-347`), one-sided perfect discrimination (`ε = 0`):
`T ≥ ⌈2 / Θ(U₁† U₂)⌉`. -/
theorem query_lower_bound_perfect_oneSidedError {T : ℕ} {P : QueryProcedure ι κ T}
    {U₁ U₂ : Matrix ι ι ℂ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hdisc : P.DiscriminatesOneSidedError U₁ U₂ 0) :
    Nat.ceil (2 / eigenArcLength (U₁ᴴ * U₂)) ≤ T := by
  have h := query_lower_bound_oneSidedError_of_lt_one hU₁ hU₂ hdisc (by norm_num)
  simpa using h

end Theorem1

section CounterexampleAndWitnesses

private lemma pauliZ_mem_unitaryGroup :
    Matrix.diagonal (![(1 : ℂ), -1] : Fin 2 → ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> funext i <;> fin_cases i <;> simp

private lemma eigenArcLength_pauliZ :
    eigenArcLength (Matrix.diagonal (![(1 : ℂ), -1] : Fin 2 → ℂ)) = Real.pi := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  have hspec : spectrum ℂ Z = {1, -1} := by
    rw [spectrum_diagonal]
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [eq_comm]
  have hcov : spectrum ℂ Z ⊆ unitCircleArc 0 Real.pi := by
    rw [hspec]
    rintro z (rfl | rfl)
    · rw [mem_unitCircleArc_iff]
      exact ⟨0, ⟨le_refl 0, by linarith [Real.pi_pos]⟩, by simp⟩
    · rw [mem_unitCircleArc_iff]
      exact ⟨Real.pi, ⟨Real.pi_pos.le, by linarith⟩, by
        rw [mul_comm, Complex.exp_pi_mul_I]⟩
  apply le_antisymm
  · exact eigenArcLength_le Z Real.pi_pos.le hcov
  · refine le_eigenArcLength Z ⟨Real.pi, Real.pi_pos.le, 0, hcov⟩ ?_
    intro L hL0 α hα
    rw [hspec] at hα
    obtain ⟨θ₁, ⟨hθ₁a, hθ₁b⟩, h1⟩ :=
      mem_unitCircleArc_iff.mp (hα (Set.mem_insert 1 {-1}))
    obtain ⟨θ₂, ⟨hθ₂a, hθ₂b⟩, h2⟩ :=
      mem_unitCircleArc_iff.mp (hα (Set.mem_insert_of_mem 1 (Set.mem_singleton (-1))))
    have hratio : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) = -1 := by
      push_cast
      rw [mul_sub, Complex.exp_sub, ← h1, ← h2]
      norm_num
    have hexp_eq : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [hratio, mul_comm Complex.I, Complex.exp_pi_mul_I]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him := congrArg Complex.im hn
    have hmul : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      have : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re]
    have hleft : (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)).im = θ₂ - θ₁ := by simp
    have hright : (Complex.I * (Real.pi : ℂ)).im = Real.pi := by simp
    rw [Complex.add_im, hleft, hright, hmul] at him
    have habs : Real.pi ≤ |θ₂ - θ₁| := by
      rw [him]
      by_cases hn0 : 0 ≤ n
      · have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
        rw [abs_of_nonneg (by nlinarith [Real.pi_pos])]
        nlinarith [Real.pi_pos]
      · push Not at hn0
        have hn' : (n : ℝ) ≤ -1 := by
          have : n ≤ -1 := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by nlinarith [Real.pi_pos])]
        nlinarith [Real.pi_pos]
    have hle : |θ₂ - θ₁| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- **Sharpness counterexample (`ε > 1/2`)** (logged in `README.md` `## Formalization Notes`):
for every `ε ∈ (1/2, 1]`, the non-degenerate 2D unitaries `U₁ = I₂` and `U₂ = diag(1, -1)`
(with `Θ(U₁† U₂) = π > 0`) are discriminated with bounded error `ε` in `T = 0` queries by the
uniform coin-flip POVM `{½ I, ½ I}`, yet all three bounded-error inequalities — Lemma 1(i),
Lemma 3(i), and Theorem 1(i) — strictly fail. -/
theorem counterexample_boundedError_gt_half {ε : ℝ} (hε_gt : 1 / 2 < ε) (hε_le : ε ≤ 1) :
    ∃ (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ) (P : QueryProcedure (Fin 2) Unit 0),
      U₁ ∈ unitaryGroup (Fin 2) ℂ ∧
      U₂ ∈ unitaryGroup (Fin 2) ℂ ∧
      eigenArcLength (U₁ᴴ * U₂) = Real.pi ∧
      P.DiscriminatesBoundedError U₁ U₂ ε ∧
      2 * Real.sqrt (ε * (1 - ε)) < ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ ∧
      P.traceDistStep U₁ U₂ (Fin.last 0) < 2 * Real.sqrt (1 - 4 * ε * (1 - ε)) ∧
      0 < Nat.ceil (2 * Real.sqrt (1 - 4 * ε * (1 - ε)) / eigenArcLength (U₁ᴴ * U₂)) := by
  let U₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
  have hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ := one_mem _
  have hU₂ : U₂ ∈ unitaryGroup (Fin 2) ℂ := pauliZ_mem_unitaryGroup
  have hΘ : eigenArcLength (U₁ᴴ * U₂) = Real.pi := by
    simp only [U₁, conjTranspose_one, Matrix.one_mul, U₂, eigenArcLength_pauliZ]
  let P : QueryProcedure (Fin 2) Unit 0 := {
    initState := ket ((0 : Fin 2), ())
    norm_initState := norm_ket _
    auxUnitary := fun _ => 1
    unitary_auxUnitary := fun _ => one_mem _
  }
  let M : POVM Bool (Fin 2 × Unit) := {
    effect := fun _ => ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ)
    posSemidef := fun _ => by
      have h1 : (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ).PosSemidef := Matrix.PosSemidef.one
      have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by
        rw [Complex.nonneg_iff]
        exact ⟨by norm_num, by simp⟩
      exact h1.smul hhalf
    sum_effect := by
      rw [Fintype.sum_bool, ← add_smul]
      norm_num
  }
  have hΦ : ∀ U, P.finalState U = ket ((0 : Fin 2), ()) := fun U => by
    rw [QueryProcedure.finalState_eq_stateAt]
    change P.stateAt U 0 = ket ((0 : Fin 2), ())
    rw [QueryProcedure.stateAt_zero]
    change (Matrix.toLpLin 2 2 (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ))
      (ket ((0 : Fin 2), ())) = ket ((0 : Fin 2), ())
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  have hprob : ∀ U b, M.prob (P.finalState U) b = 1 / 2 := fun U b => by
    rw [hΦ]
    simp only [POVM.prob, M, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.star_dotProduct_self_eq_norm_sq, norm_ket, one_pow, Complex.ofReal_one,
      mul_one]
    norm_num
  have hdisc : P.DiscriminatesBoundedError U₁ U₂ ε :=
    (P.discriminatesBoundedError_iff U₁ U₂ ε).mpr
      ⟨M, by rw [hprob]; linarith, by rw [hprob]; linarith⟩
  have hinner : ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ = 1 := by
    rw [hΦ, hΦ, inner_self_eq_norm_sq_to_K, norm_ket]
    simp
  have hfail1 : 2 * Real.sqrt (ε * (1 - ε)) < ‖inner ℂ (P.finalState U₁) (P.finalState U₂)‖ := by
    rw [hinner]
    have hprod : 0 ≤ ε * (1 - ε) := by nlinarith
    have hsq : (2 * Real.sqrt (ε * (1 - ε))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hprod]
      nlinarith
    nlinarith [Real.sqrt_nonneg (ε * (1 - ε))]
  have hfail3 : P.traceDistStep U₁ U₂ (Fin.last 0) < 2 * Real.sqrt (1 - 4 * ε * (1 - ε)) := by
    change P.traceDistStep U₁ U₂ 0 < _
    rw [traceDistStep_zero]
    have hpos : 0 < 1 - 4 * ε * (1 - ε) := by nlinarith
    linarith [Real.sqrt_pos.mpr hpos]
  have hfailT :
      0 < Nat.ceil (2 * Real.sqrt (1 - 4 * ε * (1 - ε)) / eigenArcLength (U₁ᴴ * U₂)) := by
    rw [hΘ, Nat.ceil_pos]
    have hpos : 0 < 1 - 4 * ε * (1 - ε) := by nlinarith
    exact div_pos (by linarith [Real.sqrt_pos.mpr hpos]) Real.pi_pos
  exact ⟨U₁, U₂, P, hU₁, hU₂, hΘ, hdisc, hfail1, hfail3, hfailT⟩

private lemma phaseGate_mem_unitaryGroup :
    Matrix.diagonal (![(1 : ℂ), Complex.I] : Fin 2 → ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> funext i <;> fin_cases i <;> simp

private lemma eigenArcLength_phaseGate :
    eigenArcLength (Matrix.diagonal (![(1 : ℂ), Complex.I] : Fin 2 → ℂ)) = Real.pi / 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), Complex.I]
  have hspec : spectrum ℂ S = {1, Complex.I} := by
    rw [spectrum_diagonal]
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [eq_comm]
  have hI_exp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    push_cast
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hcov : spectrum ℂ S ⊆ unitCircleArc 0 (Real.pi / 2) := by
    rw [hspec]
    rintro z (rfl | rfl)
    · rw [mem_unitCircleArc_iff]
      exact ⟨0, ⟨le_refl 0, by linarith [Real.pi_pos]⟩, by simp⟩
    · rw [mem_unitCircleArc_iff]
      exact ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith⟩, hI_exp.symm⟩
  apply le_antisymm
  · exact eigenArcLength_le S (by linarith [Real.pi_pos]) hcov
  · refine le_eigenArcLength S ⟨Real.pi / 2, by linarith [Real.pi_pos], 0, hcov⟩ ?_
    intro L hL0 α hα
    rw [hspec] at hα
    obtain ⟨θ₁, ⟨hθ₁a, hθ₁b⟩, h1⟩ :=
      mem_unitCircleArc_iff.mp (hα (Set.mem_insert 1 {Complex.I}))
    obtain ⟨θ₂, ⟨hθ₂a, hθ₂b⟩, h2⟩ :=
      mem_unitCircleArc_iff.mp (hα (Set.mem_insert_of_mem 1 (Set.mem_singleton Complex.I)))
    have hratio : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) = Complex.I := by
      push_cast
      rw [mul_sub, Complex.exp_sub, ← h1, ← h2, div_one]
    have hexp_eq : Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [hratio, hI_exp]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hmul : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      have : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re]
    have hleft : (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)).im = θ₂ - θ₁ := by simp
    have hright : (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)).im = Real.pi / 2 := by simp
    have him := congrArg Complex.im hn
    rw [Complex.add_im, hleft, hright, hmul] at him
    have habs : Real.pi / 2 ≤ |θ₂ - θ₁| := by
      rw [him]
      by_cases hn0 : 0 ≤ n
      · have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
        rw [abs_of_nonneg (by nlinarith [Real.pi_pos])]
        nlinarith [Real.pi_pos]
      · push Not at hn0
        have hn' : (n : ℝ) ≤ -1 := by
          have : n ≤ -1 := by omega
          exact_mod_cast this
        rw [abs_of_nonpos (by nlinarith [Real.pi_pos])]
        nlinarith [Real.pi_pos]
    have hle : |θ₂ - θ₁| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- **Intended-domain joint non-vacuity witness** (`I₂` vs quantum phase gate `S = diag(1, i)`):
inhabits all hypotheses of Theorem 1(i) and Theorem 1(ii) simultaneously on a non-degenerate 2D
quantum system with `Θ(I₂† S) = π/2 ∈ (0, π)`, `F(I₂, S) = cos(π/4) > 0`, and `T = 2` queries,
achieving perfect discrimination (`ε = 0`) and attaining the integer lower bound
`⌈2 / (π/2)⌉ = 2 = T` with equality. -/
theorem nonvacuity_witness_phaseGate :
    ∃ (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ) (P : QueryProcedure (Fin 2) Unit 2),
      U₁ ∈ unitaryGroup (Fin 2) ℂ ∧
      U₂ ∈ unitaryGroup (Fin 2) ℂ ∧
      eigenArcLength (U₁ᴴ * U₂) = Real.pi / 2 ∧
      0 < unitaryFidelity U₁ U₂ ∧
      P.DiscriminatesBoundedError U₁ U₂ 0 ∧
      P.DiscriminatesOneSidedError U₁ U₂ 0 ∧
      Nat.ceil (2 / eigenArcLength (U₁ᴴ * U₂)) = 2 := by
  let U₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let U₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), Complex.I]
  have hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ := one_mem _
  have hU₂ : U₂ ∈ unitaryGroup (Fin 2) ℂ := phaseGate_mem_unitaryGroup
  have hΘ : eigenArcLength (U₁ᴴ * U₂) = Real.pi / 2 := by
    simp only [U₁, conjTranspose_one, Matrix.one_mul, U₂, eigenArcLength_phaseGate]
  have hF_pos : 0 < unitaryFidelity U₁ U₂ := by
    rw [unitaryFidelity_eq_cos_half_eigenArcLength hU₁ hU₂ (by rw [hΘ]; linarith [Real.pi_pos]),
      hΘ]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let plus : EuclideanSpace ℂ (Fin 2 × Unit) :=
    WithLp.toLp 2 (fun p : Fin 2 × Unit => if p.1 = 0 then c else c)
  let minus : EuclideanSpace ℂ (Fin 2 × Unit) :=
    WithLp.toLp 2 (fun p : Fin 2 × Unit => if p.1 = 0 then c else -c)
  have hc_sq : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hplus_norm : ‖plus‖ = 1 := by
    have hsq : ‖plus‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, Fin.sum_univ_two, plus,
        Fin.isValue, ↓reduceIte, one_ne_zero, hc_sq]
      norm_num
    nlinarith [norm_nonneg plus]
  have hminus_norm : ‖minus‖ = 1 := by
    have hsq : ‖minus‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, Fin.sum_univ_two, minus,
        Fin.isValue, ↓reduceIte, one_ne_zero, norm_neg, hc_sq]
      norm_num
    nlinarith [norm_nonneg minus]
  have hpm_orth : inner ℂ plus minus = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fin.sum_univ_two, plus, minus,
      Pi.star_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  have hmp_orth : inner ℂ minus plus = 0 := by
    rw [← inner_conj_symm, hpm_orth, map_zero]
  let P : QueryProcedure (Fin 2) Unit 2 := {
    initState := plus
    norm_initState := hplus_norm
    auxUnitary := fun _ => 1
    unitary_auxUnitary := fun _ => one_mem _
  }
  have htoLin_one : ∀ v : EuclideanSpace ℂ (Fin 2 × Unit),
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ).toEuclideanLin v = v := fun v => by
    change Matrix.toLpLin 2 2 (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ) v = v
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  have hΦ₁ : P.finalState U₁ = plus := by
    have h1 : U₁ ⊗ₖ (1 : Matrix Unit Unit ℂ) = 1 := one_kronecker_one
    rw [QueryProcedure.finalState_eq_stateAt]
    have hlast : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h1eq : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    rw [hlast, QueryProcedure.stateAt_succ, h1eq, QueryProcedure.stateAt_succ,
      Fin.castSucc_zero, QueryProcedure.stateAt_zero]
    dsimp only [P]
    rw [h1, htoLin_one, htoLin_one, htoLin_one, htoLin_one, htoLin_one]
  have hΦ₂ : P.finalState U₂ = minus := by
    rw [QueryProcedure.finalState_eq_stateAt]
    have hlast : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h1eq : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    rw [hlast, QueryProcedure.stateAt_succ, h1eq, QueryProcedure.stateAt_succ,
      Fin.castSucc_zero, QueryProcedure.stateAt_zero]
    dsimp only [P]
    rw [htoLin_one, htoLin_one, htoLin_one]
    ext ⟨i, ⟨⟩⟩
    change ((U₂ ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ ((U₂ ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ plus.ofLp))
      (i, ()) = minus.ofLp (i, ())
    rw [Matrix.mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one]
    have hU₂sq : U₂ * U₂ = Matrix.diagonal ![(1 : ℂ), -1] := by
      dsimp only [U₂]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j; fin_cases j <;> simp
    rw [hU₂sq]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        plus, minus]
  have hsum_proj : pureState plus + pureState minus = 1 := by
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    have hc2 : c * (starRingEnd ℂ) c = ((1 / 2 : ℝ) : ℂ) := by
      simp only [c, Complex.conj_ofReal]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
    fin_cases i <;> fin_cases j <;>
      simp [pureState_apply, plus, minus, hc2, hhalf]
  let M₂ : POVM Bool (Fin 2 × Unit) := {
    effect := fun b => bif b then pureState minus else pureState plus
    posSemidef := fun b => by cases b <;> simp [posSemidef_pureState]
    sum_effect := by rw [Fintype.sum_bool]; simpa [add_comm] using hsum_proj
  }
  have hprob_self : ∀ ψ : EuclideanSpace ℂ (Fin 2 × Unit), ‖ψ‖ = 1 →
      (star ψ.ofLp ⬝ᵥ (pureState ψ *ᵥ ψ.ofLp)).re = 1 := fun ψ hψ => by
    have h1 : star ψ.ofLp ⬝ᵥ (pureState ψ *ᵥ ψ.ofLp) = (1 : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.star_apply]
      have hsq : ∑ x : Fin 2 × Unit, star (ψ.ofLp x) * ψ.ofLp x = 1 := by
        simpa only [dotProduct, Pi.star_apply, hψ, one_pow, Complex.ofReal_one] using
          EuclideanSpace.star_dotProduct_self_eq_norm_sq ψ
      calc ∑ i, star (ψ.ofLp i) * ∑ j, ψ.ofLp i * star (ψ.ofLp j) * ψ.ofLp j
          = ∑ i, (star (ψ.ofLp i) * ψ.ofLp i) * ∑ j, star (ψ.ofLp j) * ψ.ofLp j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = (∑ i, star (ψ.ofLp i) * ψ.ofLp i) * (∑ j, star (ψ.ofLp j) * ψ.ofLp j) := by
              rw [← Finset.sum_mul]
        _ = 1 := by rw [hsq, one_mul]
    rw [h1]; simp
  have hprob_orth : ∀ ψ φ : EuclideanSpace ℂ (Fin 2 × Unit), inner ℂ ψ φ = 0 →
      (star φ.ofLp ⬝ᵥ (pureState ψ *ᵥ φ.ofLp)).re = 0 := fun ψ φ horth => by
    have h1 : star φ.ofLp ⬝ᵥ (pureState ψ *ᵥ φ.ofLp) = 0 := by
      have hdot : ∑ j, star (ψ.ofLp j) * φ.ofLp j = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
        convert horth using 1
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      simp only [Matrix.mulVec, dotProduct, pureState_apply, Pi.star_apply]
      calc ∑ i, star (φ.ofLp i) * ∑ j, ψ.ofLp i * star (ψ.ofLp j) * φ.ofLp j
          = ∑ i, (star (φ.ofLp i) * ψ.ofLp i) * ∑ j, star (ψ.ofLp j) * φ.ofLp j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = 0 := by simp only [hdot, mul_zero, Finset.sum_const_zero]
    rw [h1]; simp
  have hdisc2 : P.DiscriminatesBoundedError U₁ U₂ 0 := by
    rw [QueryProcedure.discriminatesBoundedError_iff]
    refine ⟨M₂, ?_, ?_⟩
    · simp only [hΦ₁, POVM.prob, M₂, Bool.cond_false, sub_zero]
      exact (hprob_self plus hplus_norm).ge
    · simp only [hΦ₂, POVM.prob, M₂, Bool.cond_true, sub_zero]
      exact (hprob_self minus hminus_norm).ge
  let M₃ : POVM (Fin 3) (Fin 2 × Unit) := {
    effect := ![0, pureState plus, pureState minus]
    posSemidef := fun i => by fin_cases i <;> simp [Matrix.PosSemidef.zero, posSemidef_pureState]
    sum_effect := by
      rw [Fin.sum_univ_three]
      simpa using hsum_proj
  }
  have hdisc3 : P.DiscriminatesOneSidedError U₁ U₂ 0 := by
    rw [QueryProcedure.discriminatesOneSidedError_iff]
    refine ⟨M₃, ?_, ?_, ?_, ?_⟩
    · simp only [hΦ₂, POVM.prob, M₃, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hprob_orth plus minus hpm_orth
    · simp only [hΦ₁, POVM.prob, M₃, Matrix.cons_val_two]
      exact hprob_orth minus plus hmp_orth
    · simp [POVM.prob, M₃]
    · simp [POVM.prob, M₃]
  have hceil : Nat.ceil (2 / eigenArcLength (U₁ᴴ * U₂)) = 2 := by
    rw [hΘ]
    have hgt1 : (1 : ℝ) < 2 / (Real.pi / 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [Real.pi_lt_four]
    have hle2 : 2 / (Real.pi / 2) ≤ (2 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.pi_gt_three]
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by exact_mod_cast hle2)
    · have hgt : 1 < Nat.ceil (2 / (Real.pi / 2)) := Nat.lt_ceil.mpr (by exact_mod_cast hgt1)
      omega
  exact ⟨U₁, U₂, P, hU₁, hU₂, hΘ, hF_pos, hdisc2, hdisc3, hceil⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2012_02944
