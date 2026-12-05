module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geovani Rizk, Igor Colin, Albert Thomas,
   Moez Draief, "Refined bounds for randomized experimental design", arXiv:2012.15726,
   https://arxiv.org/abs/2012.15726. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LiebConcavity
public import PaperLib.Probability.Concentration.MatrixChernoff
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Matrix Order, Functional Calculus, and Master Tail Bounds (`arxiv:2012.15726`)

Formalizes Appendix A.1 and the Master Tail Bound (Theorem `thm:master-bound`) from
Rizk–Colin–Thomas–Draief (`arXiv:2012.15726`), built on `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Conjugation and transfer rules**: `conjugation_rule` (`Q * M * Qᵀ ≤ Q * N * Qᵀ`),
   `transfer_rule` (`cfc f M ≤ cfc g M`), and `posPart` (`(X)_+ = cfc (max · 0) X`).
2. **Trace and eigenvalue monotonicity**: Weyl Loewner monotonicity of `eigenvalues₀`,
   `trace_cfc_mono_of_le` (`(cfc ψ M).trace ≤ (cfc ψ N).trace` for monotone `ψ`), and
   `trace_exp_le_of_le` (`(exp M).trace ≤ (exp N).trace`).
3. **Monotonicity of matrix logarithm and resolvents**: `(M + γ • 1)⁻¹` antitonicity and
   `log_mono_of_posDef_le` (`cfc Real.log M ≤ cfc Real.log N`).
4. **Master Tail Bounds**: upper tail for `lambdaMax` (`master_bound_lambdaMax`), PSD operator
   norm (`master_bound_norm_of_posSemidef`), lower tail for `lambdaMin`
   (`master_bound_lambdaMin`), and the 1×1 counterexample `not_master_bound_norm_symm` showing
   that replacing `lambdaMax` by `‖·‖` fails for general non-PSD symmetric matrices.

## Source correspondence

* `concentration.tex`:
  - `lma:conjugation-rule`: `conjugation_rule`.
  - `lma:transfer-rule`: `transfer_rule`.
  - `lma:trace-monotonicity`: `trace_cfc_mono_of_le`, `trace_exp_le_of_le`.
  - Log monotonicity lemma (`concentration.tex:69-104`): `resolvent_antitone_of_posDef_le`,
    `log_mono_of_posDef_le`.
  - `thm:master-bound`: `master_bound_lambdaMax`, `master_bound_norm_of_posSemidef`,
    `master_bound_lambdaMin`, `not_master_bound_norm_symm`.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2012_15726

/-! ### 1. Positive-Semidefinite Projection, Conjugation, and Transfer Rules -/

section UsefulLemmas

variable {d p : Type*} [Fintype d] [DecidableEq d]

/-- Orthogonal projection of a symmetric matrix onto the positive semidefinite cone via
functional calculus `cfc (fun x ↦ max x 0) M`. -/
def posPart (M : Matrix d d ℝ) : Matrix d d ℝ := cfc (fun x : ℝ ↦ max x 0) M

theorem posPart_def (M : Matrix d d ℝ) : posPart M = cfc (fun x : ℝ ↦ max x 0) M := by
  unfold posPart; rfl

lemma posPart_isSymm (M : Matrix d d ℝ) : (posPart M).IsSymm := by
  rw [posPart_def]
  exact Matrix.isHermitian_iff_isSymm.mp
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))

lemma posPart_posSemidef (M : Matrix d d ℝ) : (posPart M).PosSemidef := by
  by_cases hM : M.IsHermitian
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (posPart_isSymm M)) fun v ↦ ?_
    have h0 : (0 : Matrix d d ℝ) ≤ posPart M := by
      rw [← cfc_zero (R := ℝ) M, posPart_def]
      exact cfc_mono (fun x _ ↦ le_max_right x 0)
        (M.finite_real_spectrum.continuousOn _) (M.finite_real_spectrum.continuousOn _)
    simpa only [RCLike.re_to_real, sub_zero] using (Matrix.le_iff.mp h0).re_dotProduct_nonneg v
  · rw [posPart_def, cfc_apply_of_not_predicate M (fun h ↦ hM
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr h))]
    exact Matrix.PosSemidef.zero

omit [DecidableEq d] in
/-- **Conjugation Rule** (`lma:conjugation-rule`): if `M ≤ N` in the Loewner order on `Matrix d d ℝ`
and `Q : Matrix p d ℝ`, then `Q * M * Qᵀ ≤ Q * N * Qᵀ`. -/
theorem conjugation_rule [Finite p] {M N : Matrix d d ℝ} (hMN : M ≤ N) (Q : Matrix p d ℝ) :
    Q * M * Qᵀ ≤ Q * N * Qᵀ := by
  rw [Matrix.le_iff] at hMN ⊢
  have heq : Q * N * Qᵀ - Q * M * Qᵀ = Q * (N - M) * Qᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact hMN.mul_mul_conjTranspose_same Q

/-- **Transfer Rule** (`lma:transfer-rule`): for Hermitian `M : Matrix d d ℝ` and `f, g : ℝ → ℝ`
satisfying `f x ≤ g x` on `spectrum ℝ M`, one has `cfc f M ≤ cfc g M`. -/
theorem transfer_rule {M : Matrix d d ℝ} (_hM : M.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ spectrum ℝ M, f x ≤ g x) : cfc f M ≤ cfc g M := by
  have _ : ContinuousOn f (spectrum ℝ M) := M.finite_real_spectrum.continuousOn f
  have _ : ContinuousOn g (spectrum ℝ M) := M.finite_real_spectrum.continuousOn g
  exact cfc_mono hfg

/-- For real symmetric `M ≤ N`, every decreasingly ordered eigenvalue satisfies
`hM.eigenvalues₀ k ≤ hN.eigenvalues₀ k`. -/
theorem eigenvalues₀_mono_of_le {M N : Matrix d d ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M ≤ N) (k : Fin (Fintype.card d)) : hM.eigenvalues₀ k ≤ hN.eigenvalues₀ k := by
  have hD : (N - M).PosSemidef := Matrix.le_iff.mp hMN
  have hlt : 0 < Fintype.card d := Fin.pos k
  let last : Fin (Fintype.card d) := ⟨Fintype.card d - 1, Nat.sub_lt hlt Nat.one_pos⟩
  have hk_idx : (k : ℕ) + Fintype.card d ≤ (k : ℕ) + (last : ℕ) + 1 := by
    dsimp only [last]; omega
  have hle := hM.le_eigenvalues₀_add hD.isHermitian hk_idx
  have hnonneg : 0 ≤ hD.isHermitian.eigenvalues₀ last := hD.eigenvalues₀_nonneg last
  have hadd : (hM.add hD.isHermitian).eigenvalues₀ k = hN.eigenvalues₀ k := by
    congr 1; simp [add_sub_cancel]
  linarith

/-- **Monotonicity of trace under monotone functional calculus** (`lma:trace-monotonicity`): if
`M ≤ N` are Hermitian and `ψ : ℝ → ℝ` is monotone, then `(cfc ψ M).trace ≤ (cfc ψ N).trace`. -/
theorem trace_cfc_mono_of_le {M N : Matrix d d ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hMN : M ≤ N) {ψ : ℝ → ℝ} (hψ : Monotone ψ) : (cfc ψ M).trace ≤ (cfc ψ N).trace := by
  rw [hM.trace_cfc ψ, hN.trace_cfc ψ]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))
  rw [← e.sum_comp, ← e.sum_comp]
  refine Finset.sum_le_sum fun k _ ↦ hψ ?_
  have heqM : hM.eigenvalues (e k) = hM.eigenvalues₀ k := hM.eigenvalues_apply_equivOfCardEq k
  have heqN : hN.eigenvalues (e k) = hN.eigenvalues₀ k := hN.eigenvalues_apply_equivOfCardEq k
  simpa only [RCLike.ofReal_real_eq_id, id_eq, heqM, heqN] using
    eigenvalues₀_mono_of_le hM hN hMN k

/-- **Monotonicity of trace exponential** (`lma:trace-monotonicity`): if `M ≤ N` for symmetric
`M, N`, then `(exp M).trace ≤ (exp N).trace`. -/
theorem trace_exp_le_of_le {M N : Matrix d d ℝ} (hM : M.IsSymm) (hMN : M ≤ N) :
    (exp M).trace ≤ (exp N).trace :=
  Matrix.trace_exp_le_of_le_real hM hMN

/-- Resolvent antitonicity step from the proof of log monotonicity: for positive definite
`M ≤ N` and `γ ≥ 0`, `(N + γ • 1)⁻¹ ≤ (M + γ • 1)⁻¹`. -/
theorem resolvent_antitone_of_posDef_le {M N : Matrix d d ℝ} (hM : M.PosDef)
    (hMN : M ≤ N) {γ : ℝ} (hγ : 0 ≤ γ) :
    (N + γ • (1 : Matrix d d ℝ))⁻¹ ≤ (M + γ • (1 : Matrix d d ℝ))⁻¹ :=
  (hM.add_posSemidef (Matrix.PosDef.one.posSemidef.smul hγ)).inv_le_inv (add_le_add_left hMN _)

/-- **Monotonicity of the logarithm** (`concentration.tex:69-74`): if `M.PosDef` and `M ≤ N`,
then `cfc Real.log M ≤ cfc Real.log N`. -/
theorem log_mono_of_posDef_le {M N : Matrix d d ℝ} (hM : M.PosDef) (hMN : M ≤ N) :
    cfc Real.log M ≤ cfc Real.log N :=
  Matrix.cfc_log_le_cfc_log_of_le hM hMN

end UsefulLemmas

/-! ### 2. Master Tail Bounds (`thm:master-bound`) -/

section MasterBound

variable {d ι Ω : Type*} [Fintype d] [DecidableEq d] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype d] [DecidableEq d] in
private lemma isSymm_finsetSum_ml {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.isSymm_zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype d] [DecidableEq d] in
private lemma posSemidef_finsetSum_ml {s : Finset ι} {f : ι → Matrix d d ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => exact Matrix.PosSemidef.zero
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [Fintype d] [DecidableEq d] [IsProbabilityMeasure μ] in
private lemma aemeasurable_finsetSum_ml [Finite d] {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
  classical
  let _ : Fintype d := Fintype.ofFinite d
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hX_meas a).add ih

private lemma integrable_trace_exp_smul_sum_ml {X : ι → Ω → Matrix d d ℝ}
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (η : ℝ) :
    Integrable (fun ω ↦ (exp (η • ∑ i ∈ s, X i ω)).trace) μ := by
  classical
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hcont_exp : Continuous (exp : Matrix d d ℝ → Matrix d d ℝ) := NormedSpace.exp_continuous
  have hcont_tr : Continuous (Matrix.trace : Matrix d d ℝ → ℝ) := by
    change Continuous fun M : Matrix d d ℝ ↦ ∑ i : d, M i i; fun_prop
  have hS_meas := aemeasurable_finsetSum_ml hX_meas s
  refine Integrable.of_bound
    ((hcont_tr.comp (hcont_exp.comp (continuous_const_smul η))).measurable.comp_aemeasurable
      hS_meas).aestronglyMeasurable
    ((Fintype.card d : ℝ) * Real.exp (|η| * ((s.card : ℝ) * b))) ?_
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm,
    (ae_ball_iff s.countable_toSet).mpr hX_bdd] with ω hsymm hbdd
  have hS_symm : (η • ∑ i ∈ s, X i ω).IsSymm := (isSymm_finsetSum_ml hsymm).smul η
  have hS_bdd : ‖η • ∑ i ∈ s, X i ω‖ ≤ |η| * ((s.card : ℝ) * b) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg η)
    exact (norm_sum_le s fun i ↦ X i ω).trans
      ((Finset.sum_le_sum fun i hi ↦ hbdd i hi).trans (by simp))
  have hH : (η • ∑ i ∈ s, X i ω).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS_symm
  have hexp_norm : ‖exp (η • ∑ i ∈ s, X i ω)‖ ≤ Real.exp (|η| * ((s.card : ℝ) * b)) := by
    rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
    refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x), Real.exp_le_exp]
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hle : |hH.eigenvalues i| ≤ ‖η • ∑ i ∈ s, X i ω‖ := by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]; exact norm_le_pi_norm hH.eigenvalues i
    exact (le_abs_self _).trans (hle.trans hS_bdd)
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
    (mul_le_mul_of_nonneg_left hexp_norm (Nat.cast_nonneg _))

private lemma trace_exp_smul_sum_le_log_mgf {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (η : ℝ) :
    ∫ ω, (exp (η • ∑ i ∈ s, X i ω)).trace ∂μ ≤
      (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
  let Z : ι → Ω → Matrix d d ℝ := fun i ω ↦ η • X i ω
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ M ↦ η • M) (fun _ ↦ measurable_const_smul η)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (hX_meas i).const_smul η
  have hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hX_symm i hi] with ω hω; exact hω.smul η
  have hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ |η| * b := fun i hi ↦ by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa only [Z, norm_smul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hω (abs_nonneg η)
  have hmaster := Matrix.integral_trace_exp_add_sum_le hZ_ind hZ_meas hZ_symm hZ_bdd
    (H := 0) Matrix.isSymm_zero
  simpa only [Z, zero_add, ← Finset.smul_sum] using hmaster

private lemma trace_exp_smul_eq_sum_ml {A : Matrix d d ℝ} (hA : A.IsHermitian) (η : ℝ) :
    (exp (η • A)).trace = ∑ i : d, Real.exp (η * hA.eigenvalues i) := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  have hηA : (η • A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isHermitian_iff_isSymm.mp hA).smul η)
  rw [← CFC.real_exp_eq_normedSpace_exp hηA.isSelfAdjoint,
    ← cfc_comp_smul η Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    hA.trace_cfc]
  rfl

/-- **Master Upper-Tail Bound (`thm:master-bound`, upper tail)**: for mutually independent
bounded symmetric random matrices `X i` (`i ∈ s`), any `t : ℝ` and `η > 0`,
`μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
  exp (-η * t) * (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMax_of_pos [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      Real.exp (-η * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
  have hYs : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsSymm := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_symm] with ω hω
    exact isSymm_finsetSum_ml hω
  have hsub : {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ⊆
      {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} ∪
        {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := fun ω hω ↦ by
    by_cases hsy : (∑ i ∈ s, X i ω).IsSymm
    · refine Or.inl ?_
      have hH := Matrix.isHermitian_iff_isSymm.mpr hsy
      obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_lambdaMax
      change Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace
      rw [trace_exp_smul_eq_sum_ml hH η]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hω) hη.le)).trans
        (Finset.single_le_sum (f := fun i : d ↦ Real.exp (η * hH.eigenvalues i))
          (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
    · exact Or.inr hsy
  have hmeas_le : μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} := by
    have hnull : μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} = 0 := by
      simp [Measure.real, ae_iff.mp hYs]
    calc μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax}
        ≤ μ.real ({ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} ∪
            {ω | ¬ (∑ i ∈ s, X i ω).IsSymm}) := measureReal_mono hsub
      _ ≤ μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} +
            μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsSymm} := measureReal_union_le _ _
      _ = μ.real {ω | Real.exp (η * t) ≤ (exp (η • ∑ i ∈ s, X i ω)).trace} := by
            rw [hnull, add_zero]
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ (exp (η • ∑ i ∈ s, X i ω)).trace := by
    filter_upwards [hYs] with ω hsy
    rw [trace_exp_smul_eq_sum_ml (Matrix.isHermitian_iff_isSymm.mpr hsy) η]
    exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hmarkov : Real.exp (η * t) * μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      ∫ ω, (exp (η • ∑ i ∈ s, X i ω)).trace ∂μ :=
    (mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg hnn
        (integrable_trace_exp_smul_sum_ml hX_meas hX_symm hX_bdd η) (Real.exp (η * t)))
  have hmgf := trace_exp_smul_sum_le_log_mgf hX_ind hX_meas hX_symm hX_bdd η
  have hdiv := (le_div_iff₀' (Real.exp_pos (η * t))).mpr (hmarkov.trans hmgf)
  simpa only [div_eq_inv_mul, ← Real.exp_neg, neg_mul] using hdiv

/-- **Master Upper-Tail Bound (infimum form)** (`thm:master-bound`):
`μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
  ⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * t) *
    (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMax [Nonempty d] {X : ι → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) :
    μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ≤
      ⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace :=
  le_ciInf fun η ↦ master_bound_lambdaMax_of_pos hX_ind hX_meas hX_symm hX_bdd t η.2

/-- **Master Upper-Tail Bound for PSD sums (`‖∑ X i‖ = lambdaMax (∑ X i)`)**: when each `X i`
is a.e. positive semidefinite, `master_bound_lambdaMax` bounds `μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖}`
for every `t : ℝ`. -/
theorem master_bound_norm_of_posSemidef [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_psd : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).PosSemidef)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      ⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace := by
  have hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hX_psd i hi] with ω hω
    exact Matrix.isHermitian_iff_isSymm.mp hω.isHermitian
  have hS_psd : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).PosSemidef := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr hX_psd] with ω hω
    exact posSemidef_finsetSum_ml hω
  have hnull : μ.real {ω | ¬ (∑ i ∈ s, X i ω).PosSemidef} = 0 := by
    simp [Measure.real, ae_iff.mp hS_psd]
  have hsub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ⊆
      {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} ∪ {ω | ¬ (∑ i ∈ s, X i ω).PosSemidef} := fun ω hω ↦ by
    by_cases hp : (∑ i ∈ s, X i ω).PosSemidef
    · exact Or.inl (by dsimp only [mem_ofPred_eq] at hω ⊢; rwa [hp.lambdaMax_eq_norm])
    · exact Or.inr hp
  have hle : μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      μ.real {ω | t ≤ (∑ i ∈ s, X i ω).lambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  exact hle.trans (master_bound_lambdaMax hX_ind hX_meas hX_symm hX_bdd t)

/-- **Master Lower-Tail Bound (`thm:master-bound`, lower tail)**: for mutually independent
bounded symmetric random matrices `X i` (`i ∈ s`), any `t : ℝ` and `η < 0`,
`μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
  exp (-η * t) * (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMin_of_neg [Nonempty d] {X : ι → Ω → Matrix d d ℝ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) {η : ℝ} (hη : η < 0) :
    μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
      Real.exp (-η * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
  have hup := master_bound_lambdaMax_of_pos (X := fun i ω ↦ -X i ω)
    (hX_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hX_meas i).neg)
    (fun i hi ↦ by filter_upwards [hX_symm i hi] with ω hω; exact hω.neg)
    (fun i hi ↦ by filter_upwards [hX_bdd i hi] with ω hω; simpa only [norm_neg] using hω)
    (-t) (neg_pos.mpr hη)
  have hset : {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} =
      {ω | -t ≤ (∑ i ∈ s, -X i ω).lambdaMax} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.sum_neg_distrib, Matrix.lambdaMax_neg_eq_neg_lambdaMin,
      neg_le_neg_iff]
  rw [← hset] at hup
  have hup_eq : Real.exp (-(-η) * -t) *
      (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp ((-η) • (-X i ω)) ∂μ))).trace =
      Real.exp (-η * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace := by
    simp only [neg_neg, mul_neg, neg_mul, smul_neg, neg_smul]
  exact hup_eq ▸ hup

/-- **Master Lower-Tail Bound (infimum form)** (`thm:master-bound`):
`μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
  ⨅ η : Set.Iio (0 : ℝ), Real.exp (-η.1 * t) *
    (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace`. -/
theorem master_bound_lambdaMin [Nonempty d] {X : ι → Ω → Matrix d d ℝ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsSymm)
    {b : ℝ} (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ b) (t : ℝ) :
    μ.real {ω | (∑ i ∈ s, X i ω).lambdaMin ≤ t} ≤
      ⨅ η : Set.Iio (0 : ℝ), Real.exp (-η.1 * t) *
        (exp (∑ i ∈ s, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace :=
  le_ciInf fun η ↦ master_bound_lambdaMin_of_neg hX_ind hX_meas hX_symm hX_bdd t η.2

/-- **Erratum counterexample for `thm:master-bound`** (`concentration.tex:121-131`): for `d = 1`,
`n = 1`, and deterministic symmetric `X₁ = -1` under Dirac probability measure `Measure.dirac ()`,
`P(‖X₁‖ ≥ 1) = 1`, whereas `⨅ η > 0, exp (-η) * Tr exp (log E exp (η X₁)) = 0`. -/
theorem not_master_bound_norm_symm :
    let μ : Measure Unit := Measure.dirac ()
    let X : Fin 1 → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ -1
    IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ i, (X i ()).IsSymm) ∧
      (⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * 1) *
        (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace) <
        μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} := by
  intro μ X
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hind : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨h0, fun i _ ↦ Subsingleton.elim i 0⟩
      simp [hS]
    · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        rw [Subsingleton.elim i 0] at hi; exact h0 hi
      simp [hS]
  have hsymm : ∀ i, (X i ()).IsSymm := fun _ ↦ (Matrix.isSymm_one).neg
  have hLHS : μ.real {ω | (1 : ℝ) ≤ ‖∑ i : Fin 1, X i ω‖} = 1 := by
    have hnorm1 : ‖(-1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [norm_neg, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    simp only [X, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hnorm1, le_refl,
      Set.ofPred_true, Measure.real, measure_univ, ENNReal.toReal_one]
  have hterm (η : ℝ) : Real.exp (-η * 1) *
      (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η • X i ω) ∂μ))).trace =
      Real.exp (-(2 * η)) := by
    have h1 : (∫ ω, exp (η • (-1 : Matrix (Fin 1) (Fin 1) ℝ)) ∂μ) =
        exp ((-η) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [integral_dirac, smul_neg, neg_smul]
    have hH : ((-η) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul (-η))
    have htr : (exp ((-η) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace = Real.exp (-η) := by
      have h1h : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := Matrix.isHermitian_one
      have heig0 : h1h.eigenvalues 0 = 1 := by
        have htc := h1h.trace_cfc (id : ℝ → ℝ)
        simp only [cfc_id' ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.trace_one, Fintype.card_fin,
          Nat.cast_one, Finset.univ_unique, Fin.default_eq_zero, id_eq, Finset.sum_singleton] at htc
        exact htc.symm
      rw [trace_exp_smul_eq_sum_ml h1h (-η)]
      simp [heig0]
    simp only [X, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1,
      hH.cfc_log_exp, htr, mul_one, ← Real.exp_add]
    ring_nf
  have hinf : (⨅ η : Set.Ioi (0 : ℝ), Real.exp (-η.1 * 1) *
      (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η.1 • X i ω) ∂μ))).trace) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let η : ℝ := max 1 (-(Real.log ε) / 2)
    have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hη_le : Real.exp (-(2 * η)) ≤ ε := by
      have harg : -(2 * η) ≤ Real.log ε := by linarith [le_max_right (1 : ℝ) (-(Real.log ε) / 2)]
      exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log hε)
    have hbdd : BddBelow (Set.range fun η' : Set.Ioi (0 : ℝ) ↦ Real.exp (-η'.1 * 1) *
        (exp (∑ i : Fin 1, cfc Real.log (∫ ω, exp (η'.1 • X i ω) ∂μ))).trace) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨η', rfl⟩
      dsimp only
      rw [hterm η'.1]
      exact (Real.exp_pos _).le
    exact (ciInf_le hbdd ⟨η, hη_pos⟩).trans ((hterm η).le.trans hη_le)
  exact ⟨hprob, hind, hsymm, by linarith⟩

end MasterBound

end Papers.arxiv_2012_15726
